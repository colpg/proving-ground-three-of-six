import Tap.Statements
open Circuits
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-!
Adapted for Sym.step by Excelsior from the Apache-2.0 proof of Mod3.step
in colpg/proving-ground-mod3 at 6662667b0825010c6e66c62661aafdf00eca43b6.
The chain machinery below is from that proof; symmetric-profile separation is new.

A proof of `Sym.step`. It works in a second model, "chains by value": a gate stores the functions
it reads, not wire numbers, and may read anything available or its negation. Deleting a gate then
needs no renumbering. The two bridges to the goal's own model are at the end.
-/

namespace KardashevFourChain

abbrev Asg := Nat → Bool
abbrev Fn := Asg → Bool



/-- A truth table made from a function. -/
def mkOp (f : Bool → Bool → Bool) : Nat :=
  (f false false).toNat + 2 * (f false true).toNat + 4 * (f true false).toNat + 8 * (f true true).toNat

theorem tab_mkOp (f : Bool → Bool → Bool) (p q : Bool) : tab (mkOp f) p q = f p q := by
  unfold tab mkOp
  cases p <;> cases q <;>
    (generalize f false false = a; generalize f false true = b
     generalize f true false = c; generalize f true true = d
     cases a <;> cases b <;> cases c <;> cases d <;> decide)

def cF : Fn := fun _ => false
def proj (i : Nat) : Fn := fun x => x i
def neg (f : Fn) : Fn := fun x => !f x

theorem neg_neg (f : Fn) : neg (neg f) = f := by
  funext x; simp [neg]

/-- A gate that stores the functions it reads. -/
structure SGate where
  op : Nat
  a : Fn
  b : Fn

def SGate.val (g : SGate) : Fn := fun x => tab g.op (g.a x) (g.b x)

/-- Available, or the negation of something available. -/
def Lit (A : Fn → Prop) (f : Fn) : Prop := A f ∨ A (neg f)

theorem Lit.neg {A : Fn → Prop} {f : Fn} (h : Lit A f) : Lit A (neg f) := by
  rcases h with h | h
  · exact Or.inr (by rwa [neg_neg])
  · exact Or.inl h

theorem Lit_mono {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' f) {f : Fn} (hf : Lit A f) : Lit A' f := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rwa [neg_neg] at this

/-- Every gate reads literals of what is available: `A`, then also the values of earlier gates. -/
def V (A : Fn → Prop) : List SGate → Prop
  | [] => True
  | g :: gs => Lit A g.a ∧ Lit A g.b ∧ V (fun f => A f ∨ f = g.val) gs

/-- What is available after the chain. -/
def End (A : Fn → Prop) (gs : List SGate) (f : Fn) : Prop := A f ∨ ∃ g, g ∈ gs ∧ f = g.val

theorem V_mono : ∀ (gs : List SGate) {A A' : Fn → Prop}, (∀ f, A f → Lit A' f) → V A gs → V A' gs
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    obtain ⟨ha, hb, hr⟩ := hv
    refine ⟨Lit_mono h ha, Lit_mono h hb, V_mono gs ?_ hr⟩
    intro f hf
    rcases hf with hf | hf
    · rcases h f hf with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl h1)
    · exact Or.inl (Or.inr hf)

theorem End_cons {A : Fn → Prop} {g : SGate} {gs : List SGate} {f : Fn} :
    End A (g :: gs) f ↔ End (fun f => A f ∨ f = g.val) gs f := by
  unfold End
  constructor
  · rintro (h | ⟨k, hk, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨k, hk, rfl⟩
  · rintro ((h | h) | ⟨k, hk, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, rfl⟩

/-- The arguments of a gate inside a valid chain are literals of what came before it. -/
theorem V_args : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.a ∧ Lit (End A pre) d.b
  | [], _, _, _, hv => ⟨Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.1, Lit_mono (fun _ h => Or.inl (Or.inl h)) hv.2.1⟩
  | g :: pre, A, d, post, hv => by
    have ih := V_args pre hv.2.2
    exact ⟨Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.1, Lit_mono (fun _ h => Or.inl (End_cons.mpr h)) ih.2⟩

/-- A gate whose value was already available as a literal can be taken out. -/
theorem V_delete : ∀ (pre : List SGate) {A : Fn → Prop} {d : SGate} {post : List SGate},
    V A (pre ++ d :: post) → Lit (End A pre) d.val → V A (pre ++ post)
  | [], A, d, post, hv, hd => by
    have hd' : Lit A d.val := Lit_mono (fun f h => by
      rcases h with h | ⟨k, hk, _⟩
      · exact Or.inl h
      · cases hk) hd
    refine V_mono post ?_ hv.2.2
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl hf
    · exact hd'
  | g :: pre, A, d, post, hv, hd => by
    refine ⟨hv.1, hv.2.1, V_delete pre hv.2.2 ?_⟩
    exact Lit_mono (fun _ h => Or.inl (End_cons.mp h)) hd

/-- After the deletion, whatever was available at the end still is, as a literal. -/
theorem End_delete {A : Fn → Prop} {pre post : List SGate} {d : SGate} {f : Fn}
    (hd : Lit (End A pre) d.val) (hf : End A (pre ++ d :: post) f) : Lit (End A (pre ++ post)) f := by
  have up : ∀ f, End A pre f → Lit (End A (pre ++ post)) f := by
    intro f h
    rcases h with h | ⟨k, hk, rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
  rcases hf with h | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl h)
  · rcases List.mem_append.mp hk with hk | hk
    · exact Or.inl (Or.inr ⟨k, List.mem_append_left _ hk, rfl⟩)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Lit_mono up hd
      · exact Or.inl (Or.inr ⟨k, List.mem_append_right _ hk, rfl⟩)

/-- A function of one bit, applied after `b`, is `b`, its negation, or a constant. -/
theorem unary_cases (u : Bool → Bool) (b : Fn) :
    (fun x => u (b x)) = b ∨ (fun x => u (b x)) = neg b ∨ (fun x => u (b x)) = cF ∨ (fun x => u (b x)) = neg cF := by
  cases h0 : u false <;> cases h1 : u true
  · right; right; left
    funext x; simp only [cF]; cases hb : b x <;> simp [h0, h1]
  · left
    funext x; cases hb : b x <;> simp [h0, h1]
  · right; left
    funext x; simp only [neg]; cases hb : b x <;> simp [h0, h1]
  · right; right; right
    funext x; simp only [neg, cF]; cases hb : b x <;> simp [h0, h1]

theorem Lit_unary {E : Fn → Prop} (hE : E cF) (u : Bool → Bool) {b : Fn} (hb : Lit E b) :
    Lit E (fun x => u (b x)) := by
  rcases unary_cases u b with h | h | h | h <;> rw [h]
  · exact hb
  · exact hb.neg
  · exact Or.inl hE
  · exact Or.inr (by rw [neg_neg]; exact hE)

def IsConst (a : Fn) : Prop := a = cF ∨ a = neg cF

/-- A gate with a constant argument has a value that is a literal of its other argument or a constant. -/
theorem Lit_val_of_const {E : Fn → Prop} (hE : E cF) {d : SGate} (ha : Lit E d.a) (hb : Lit E d.b)
    (hc : IsConst d.a ∨ IsConst d.b) : Lit E d.val := by
  rcases hc with (h | h) | (h | h)
  · have : d.val = fun x => (tab d.op false) (d.b x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (tab d.op true) (d.b x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE _ hb
  · have : d.val = fun x => (fun p => tab d.op p false) (d.a x) := by funext x; simp [SGate.val, h, cF]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p false) ha
  · have : d.val = fun x => (fun p => tab d.op p true) (d.a x) := by funext x; simp [SGate.val, h, cF, neg]
    rw [this]; exact Lit_unary hE (fun p => tab d.op p true) ha

/-! ## Fixing one input -/

/-- The assignment `x` with the value `c` put in at place `i`. -/
def ins (i : Nat) (c : Bool) (x : Asg) : Asg := fun j => if j < i then x j else if j = i then c else x (j - 1)

def rho (i : Nat) (c : Bool) (f : Fn) : Fn := fun x => f (ins i c x)

def rhoG (i : Nat) (c : Bool) (g : SGate) : SGate := ⟨g.op, rho i c g.a, rho i c g.b⟩

theorem rho_neg (i : Nat) (c : Bool) (f : Fn) : rho i c (neg f) = neg (rho i c f) := rfl

/-- What a chain on `m` inputs starts from: the constant false and the `m` inputs. -/
def Avail0 (m : Nat) (f : Fn) : Prop := f = cF ∨ ∃ i, i < m ∧ f = proj i

theorem rho_avail {n i : Nat} (c : Bool) (hi : i ≤ n) {f : Fn} (hf : Avail0 (n + 1) f) :
    Lit (Avail0 n) (rho i c f) := by
  rcases hf with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · rcases Nat.lt_trichotomy k i with h | h | h
    · refine Or.inl (Or.inr ⟨k, by omega, ?_⟩)
      funext x; simp [rho, proj, ins, h]
    · subst h
      cases c
      · refine Or.inl (Or.inl ?_); funext x; simp [rho, proj, ins, cF]
      · refine Or.inr (Or.inl ?_); funext x; simp [rho, proj, ins, cF, neg]
    · refine Or.inl (Or.inr ⟨k - 1, by omega, ?_⟩)
      funext x
      have h1 : ¬ k < i := by omega
      have h2 : ¬ k = i := by omega
      simp [rho, proj, ins, h1, h2]

theorem Lit_rho {A A' : Fn → Prop} {i : Nat} {c : Bool} (h : ∀ f, A f → Lit A' (rho i c f)) {f : Fn}
    (hf : Lit A f) : Lit A' (rho i c f) := by
  rcases hf with hf | hf
  · exact h f hf
  · have := (h _ hf).neg
    rw [rho_neg, neg_neg] at this
    exact this

theorem V_rho (i : Nat) (c : Bool) : ∀ (gs : List SGate) {A A' : Fn → Prop},
    (∀ f, A f → Lit A' (rho i c f)) → V A gs → V A' (gs.map (rhoG i c))
  | [], _, _, _, _ => trivial
  | g :: gs, A, A', h, hv => by
    refine ⟨Lit_rho h hv.1, Lit_rho h hv.2.1, V_rho i c gs ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
    · exact Or.inl (Or.inr rfl)

theorem End_rho {i : Nat} {c : Bool} {A A' : Fn → Prop} (h : ∀ f, A f → Lit A' (rho i c f))
    {gs : List SGate} {f : Fn} (hf : End A gs f) : Lit (End A' (gs.map (rhoG i c))) (rho i c f) := by
  rcases hf with hf | ⟨k, hk, rfl⟩
  · exact Lit_mono (fun _ h' => Or.inl (Or.inl h')) (h f hf)
  · exact Or.inl (Or.inr ⟨rhoG i c k, List.mem_map.mpr ⟨k, hk, rfl⟩, rfl⟩)

/-! ## The function, and counting -/

/-- How many of the first `m` values of `x` are true. -/
def cnt (m : Nat) (x : Asg) : Nat := ((List.range m).map x).count true

/-- The goal's function on `m` inputs, as a function of an assignment. -/
def F (m r : Nat) : Fn := fun x => sym r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Asg) : F m r x = r.testBit (cnt m x) := rfl

theorem cnt_succ (m : Nat) (x : Asg) : cnt (m + 1) x = cnt m x + (x m).toNat := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  cases h : x m <;> simp [h]

theorem cnt_congr {m : Nat} {x y : Asg} (h : ∀ j, j < m → x j = y j) : cnt m x = cnt m y := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem cnt_ins : ∀ (n : Nat) {i : Nat} (c : Bool) (x : Asg), i ≤ n →
    cnt (n + 1) (ins i c x) = cnt n x + c.toNat
  | 0, i, c, x, hi => by
    have : i = 0 := by omega
    subst this
    cases c <;> simp [cnt_succ, cnt, ins]
  | n + 1, i, c, x, hi => by
    rw [cnt_succ]
    by_cases h : i ≤ n
    · have h1 : ¬ n + 1 < i := by omega
      have h2 : ¬ n + 1 = i := by omega
      have e : ins i c x (n + 1) = x n := by simp [ins, h1, h2]
      rw [cnt_ins n c x h, cnt_succ, e]; omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      have e1 : cnt (n + 1) (ins (n + 1) c x) = cnt (n + 1) x := cnt_congr (fun j hj => by simp [ins, hj])
      have e2 : ins (n + 1) c x (n + 1) = c := by simp [ins]
      rw [e1, e2]

theorem rho_F {n i : Nat} (hi : i ≤ n) (r : Nat) (c : Bool) :
    rho i c (F (n + 1) r) = F n (r / 2 ^ c.toNat) := by
  funext x
  show F (n + 1) r (ins i c x) = _
  rw [F_eq, F_eq, cnt_ins n c x hi, Nat.testBit_div_two_pow]

/-- The assignment `x` with the value at place `i` changed to `v`. -/
def upd (x : Asg) (i : Nat) (v : Bool) : Asg := fun j => if j = i then v else x j

theorem cnt_upd : ∀ (m : Nat) (x : Asg) {i : Nat} (v : Bool), i < m →
    cnt m (upd x i v) + (x i).toNat = cnt m x + v.toNat
  | 0, _, _, _, h => by omega
  | m + 1, x, i, v, h => by
    rw [cnt_succ, cnt_succ]
    by_cases h' : i < m
    · have ih := cnt_upd m x v h'
      have hne : ¬ m = i := by omega
      have e : upd x i v m = x m := by simp [upd, hne]
      rw [e]; omega
    · have hi : i = m := by omega
      subst hi
      have e1 : cnt i (upd x i v) = cnt i x := cnt_congr (fun j hj => by
        have hne : ¬ j = i := by omega
        simp [upd, hne])
      have e2 : upd x i v i = v := by simp [upd]
      rw [e1, e2]; omega

def zero : Asg := fun _ => false

theorem cnt_zero (m : Nat) : cnt m zero = 0 := by
  unfold cnt
  rw [List.count_eq_zero]
  simp [zero]

/-- An input or its negation. -/
def lit (i : Nat) (σ : Bool) : Fn := fun x => (x i != σ)

theorem Lit_avail0_cases {m : Nat} {a : Fn} (h : Lit (Avail0 m) a) :
    IsConst a ∨ ∃ i σ, i < m ∧ a = lit i σ := by
  rcases h with (h | ⟨i, hi, h⟩) | (h | ⟨i, hi, h⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inr ⟨i, false, hi, by rw [h]; funext x; simp [lit, proj]⟩
  · exact Or.inl (Or.inr (by rw [← neg_neg a, h]))
  · exact Or.inr ⟨i, true, hi, by rw [← neg_neg a, h]; funext x; simp [lit, proj, neg]⟩

/-- A gate that reads one input twice has a value that needs no gate. -/
theorem Lit_val_same {m : Nat} {d : SGate} {i : Nat} {σ τ : Bool} (hi : i < m) (ha : d.a = lit i σ)
    (hb : d.b = lit i τ) : Lit (Avail0 m) d.val := by
  have : d.val = fun x => (fun p => tab d.op (p != σ) (p != τ)) (proj i x) := by
    funext x; simp [SGate.val, ha, hb, lit, proj]
  rw [this]
  exact Lit_unary (Or.inl rfl) (fun p => tab d.op (p != σ) (p != τ)) (Or.inl (Or.inr ⟨i, hi, rfl⟩))

def headOnes (k : Nat) : Asg := fun i => decide (i < k)

theorem cnt_headOnes (m k : Nat) : cnt m (headOnes k) = min m k := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : m < k
    · simp [headOnes, h, Nat.min_eq_left (by omega : m ≤ k), Nat.min_eq_left (by omega : m + 1 ≤ k)]
    · simp [headOnes, h, Nat.min_eq_right (by omega : k ≤ m), Nat.min_eq_right (by omega : k ≤ m + 1)]

theorem word_eq {n v w : Nat} (h : ∀ k, k < n → v.testBit k = w.testBit k) :
    v % 2 ^ n = w % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [Nat.testBit_mod_two_pow, hk, h k hk]
  · simp [Nat.testBit_mod_two_pow, hk]

theorem change_of_ne {n v : Nat} (h : v % 2 ^ n ≠ v / 2 % 2 ^ n) :
    ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1) := by
  classical
  by_cases hex : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)
  · exact hex
  · apply False.elim
    apply h
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    by_cases he : v.testBit k = v.testBit (k + 1)
    · exact he
    · exact False.elim (hex ⟨k, hk, he⟩)

theorem change_lift {n v : Nat} (h : ∃ k, k < n ∧ v.testBit k ≠ v.testBit (k + 1)) :
    ∃ k, k < n + 1 ∧ v.testBit k ≠ v.testBit (k + 1) := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, by omega, he⟩

theorem F_not_lit {m r : Nat} (hm : 2 ≤ m)
    (hr : ∃ k, k < m ∧ r.testBit k ≠ r.testBit (k + 1)) : ¬ Lit (Avail0 m) (F m r) := by
  intro h
  obtain ⟨t, ht, hchange⟩ := hr
  have ep : ∀ k, k ≤ m → F m r (headOnes k) = r.testBit k := by
    intro k hk
    simp [F_eq, cnt_headOnes, Nat.min_eq_right hk]
  have c1 : ∀ k, k < m → cnt m (upd zero k true) = 1 := by
    intro k hk
    have := cnt_upd m zero true hk
    simp [cnt_zero, zero] at this
    exact this
  rcases Lit_avail0_cases h with (h | h) | ⟨k, σ, hk, h⟩
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · have h0 := congrFun h (headOnes t)
    have h1 := congrFun h (headOnes (t + 1))
    rw [ep t (by omega)] at h0
    rw [ep (t + 1) (by omega)] at h1
    exact hchange (h0.trans h1.symm)
  · obtain ⟨j, hj, hjk⟩ : ∃ j, j < m ∧ j ≠ k := by
      by_cases h0 : k = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have h1 := congrFun h (upd zero j true)
    have h2 := congrFun h (upd zero k true)
    have hkj : ¬ k = j := fun e => hjk e.symm
    simp [F_eq, c1 j hj, c1 k hk, lit, upd, zero, hkj] at h1 h2
    cases σ <;> simp_all

/-! ## The argument -/

/-- The gate reads input `i`, negated or not. -/
def Reads (i : Nat) (d : SGate) : Prop := (∃ σ, d.a = lit i σ) ∨ (∃ σ, d.b = lit i σ)

theorem rho_lit_self (i : Nat) (c σ : Bool) : IsConst (rho i c (lit i σ)) := by
  have e : rho i c (lit i σ) = fun _ => (c != σ) := by funext x; simp [rho, lit, ins]
  rw [e]
  cases c <;> cases σ
  · left; funext x; rfl
  · right; funext x; rfl
  · right; funext x; rfl
  · left; funext x; rfl

theorem const_of_reads {i : Nat} (c : Bool) {d : SGate} (h : Reads i d) :
    IsConst (rhoG i c d).a ∨ IsConst (rhoG i c d).b := by
  rcases h with ⟨σ, h⟩ | ⟨σ, h⟩
  · left; show IsConst (rho i c d.a); rw [h]; exact rho_lit_self i c σ
  · right; show IsConst (rho i c d.b); rw [h]; exact rho_lit_self i c σ

/-- Two gates read the same input: fix it, and both can go. -/
theorem caseA {n r : Nat} {i : Nat} (hi : i ≤ n) (c : Bool) {g1 d : SGate} {pre post : List SGate}
    (hv : V (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (h1 : Reads i g1) (hd : Reads i d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: (pre ++ d :: post))) (F (n + 1) r)) :
    ∃ gs', gs'.length + 2 ≤ (g1 :: (pre ++ d :: post)).length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
  have h0 : ∀ f, Avail0 (n + 1) f → Lit (Avail0 n) (rho i c f) := fun f hf => rho_avail c hi hf
  have hv' := V_rho i c _ h0 hv
  have hF' := Lit_rho (fun f hf => End_rho h0 hf) hF
  rw [rho_F hi r c] at hF'
  rw [List.map_cons, List.map_append, List.map_cons] at hv' hF'
  -- the later gate
  have hv1 : V (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ rhoG i c d :: post.map (rhoG i c)) := hv'
  have args1 := V_args _ hv1
  have red1 : Lit (End (Avail0 n) (rhoG i c g1 :: pre.map (rhoG i c))) (rhoG i c d).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args1.1 args1.2 (const_of_reads c hd)
  have hv2 := V_delete _ hv1 red1
  have hF2 : Lit (End (Avail0 n) ((rhoG i c g1 :: pre.map (rhoG i c)) ++ post.map (rhoG i c))) _ :=
    Lit_mono (fun f hf => End_delete red1 hf) hF'
  -- the first gate
  have hv3 : V (Avail0 n) ([] ++ rhoG i c g1 :: (pre.map (rhoG i c) ++ post.map (rhoG i c))) := hv2
  have args2 := V_args [] hv3
  have red2 : Lit (End (Avail0 n) []) (rhoG i c g1).val :=
    Lit_val_of_const (Or.inl (Or.inl rfl)) args2.1 args2.2 (const_of_reads c h1)
  have hv4 := V_delete [] hv3 red2
  have hF4 : Lit (End (Avail0 n) ([] ++ (pre.map (rhoG i c) ++ post.map (rhoG i c)))) _ :=
    Lit_mono (fun f hf => End_delete (pre := []) red2 hf) hF2
  refine ⟨pre.map (rhoG i c) ++ post.map (rhoG i c), ?_, hv4, hF4⟩
  simp only [List.length_append, List.length_map, List.length_cons]
  omega

theorem proj_eq_lit (i : Nat) : proj i = lit i false := by funext x; simp [lit, proj]
theorem neg_proj_eq_lit (i : Nat) : neg (proj i) = lit i true := by funext x; simp [lit, proj, neg]

theorem arg_agree {i j : Nat} {x y : Asg} {A : Fn → Prop} {a : Fn}
    (hA : ∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) (ha : Lit A a)
    (hi : ¬ ∃ σ, a = lit i σ) (hj : ¬ ∃ σ, a = lit j σ) : a x = a y := by
  rcases ha with ha | ha
  · rcases hA a ha with h | h | h
    · exact absurd ⟨false, h.trans (proj_eq_lit i)⟩ hi
    · exact absurd ⟨false, h.trans (proj_eq_lit j)⟩ hj
    · exact h
  · rcases hA _ ha with h | h | h
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hi
    · exact absurd ⟨true, by rw [← neg_neg a, h, neg_proj_eq_lit]⟩ hj
    · simp only [neg] at h
      cases hx : a x <;> cases hy : a y <;> simp_all

/-- Gates that read neither of two inputs take the same value on two assignments that differ only there,
    once everything they can read does. -/
theorem agree_tail (i j : Nat) (x y : Asg) : ∀ (gs : List SGate) (A : Fn → Prop),
    (∀ f, A f → f = proj i ∨ f = proj j ∨ f x = f y) → V A gs →
    (∀ d, d ∈ gs → ¬ Reads i d ∧ ¬ Reads j d) → ∀ d, d ∈ gs → d.val x = d.val y
  | [], _, _, _, _, d, hd => by cases hd
  | g :: gs, A, hA, hv, hR, d, hd => by
    have hg := hR g List.mem_cons_self
    have ea : g.a x = g.a y := arg_agree hA hv.1 (fun h => hg.1 (Or.inl h)) (fun h => hg.2 (Or.inl h))
    have eb : g.b x = g.b y := arg_agree hA hv.2.1 (fun h => hg.1 (Or.inr h)) (fun h => hg.2 (Or.inr h))
    have eg : g.val x = g.val y := by simp [SGate.val, ea, eb]
    rcases List.mem_cons.mp hd with rfl | hd
    · exact eg
    · refine agree_tail i j x y gs _ ?_ hv.2.2 (fun d hd => hR d (List.mem_cons_of_mem _ hd)) d hd
      intro f hf
      rcases hf with hf | rfl
      · exact hA f hf
      · exact Or.inr (Or.inr eg)

def base (i j : Nat) (x : Asg) : Asg :=
  if i < j then ins j false (ins i false x) else ins i false (ins j false x)

theorem base_properties {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j) (x : Asg) :
    cnt (n + 2) (base i j x) = cnt n x ∧ base i j x i = false ∧ base i j x j = false := by
  by_cases h : i < j
  · have hi' : i ≤ n := by omega
    have hj' : j ≤ n + 1 := by omega
    have hji : ¬ j < i := by omega
    simp only [base, if_pos h]
    constructor
    · rw [cnt_ins (n + 1) false (ins i false x) hj', cnt_ins n false x hi']
      simp
    · simp [ins, h, hji]
  · have hj' : j ≤ n := by omega
    have hi' : i ≤ n + 1 := by omega
    have hji : j < i := by omega
    simp only [base, if_neg h]
    constructor
    · rw [cnt_ins (n + 1) false (ins j false x) hi', cnt_ins n false x hj']
      simp
    · simp [ins, h, hji]

def pair (i j : Nat) (x : Asg) (α β : Bool) : Asg := upd (upd (base i j x) i α) j β

theorem cnt_pair {n i j : Nat} (hi : i < n + 2) (hj : j < n + 2) (hij : i ≠ j)
    (x : Asg) (α β : Bool) : cnt (n + 2) (pair i j x α β) = cnt n x + α.toNat + β.toNat := by
  obtain ⟨hcnt, hx, hy⟩ := base_properties hi hj hij x
  have e1 := cnt_upd (n + 2) (base i j x) α hi
  have e2 := cnt_upd (n + 2) (upd (base i j x) i α) β hj
  have hji : j ≠ i := Ne.symm hij
  simp only [hx, Bool.toNat_false, Nat.add_zero, hcnt] at e1
  have e : upd (base i j x) i α j = false := by simp [upd, hji, hy]
  rw [e, e1] at e2
  simpa [pair] using e2

theorem bit_div_four (v k : Nat) : (v / 4).testBit k = v.testBit (k + 2) := by
  simpa using (Nat.testBit_div_two_pow (n := 2) v k)

/-- Three distinct residual profiles cannot be encoded by the one-bit output of the first gate. -/
theorem caseB {n r : Nat} (hn : 2 ≤ n)
    (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n)
    {g1 : SGate} {tail : List SGate} {i j : Nat} {σ τ : Bool}
    (hi : i < n + 1) (hj : j < n + 1) (hij : i ≠ j) (ha : g1.a = lit i σ) (hb : g1.b = lit j τ)
    (hv : V (Avail0 (n + 1)) (g1 :: tail)) (hR : ∀ d, d ∈ tail → ¬ Reads i d ∧ ¬ Reads j d)
    (hF : Lit (End (Avail0 (n + 1)) (g1 :: tail)) (F (n + 1) r)) : False := by
  have hnot := F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01))
  have key : ∀ x y : Asg, (∀ k, k ≠ i → k ≠ j → x k = y k) → g1.val x = g1.val y → F (n + 1) r x = F (n + 1) r y := by
    intro x y hxy hg
    have hA : ∀ f, (Avail0 (n + 1) f ∨ f = g1.val) → f = proj i ∨ f = proj j ∨ f x = f y := by
      intro f hf
      rcases hf with (rfl | ⟨k, _, rfl⟩) | rfl
      · exact Or.inr (Or.inr rfl)
      · by_cases h1 : k = i
        · exact Or.inl (by rw [h1])
        · by_cases h2 : k = j
          · exact Or.inr (Or.inl (by rw [h2]))
          · exact Or.inr (Or.inr (hxy k h1 h2))
      · exact Or.inr (Or.inr hg)
    have tl := agree_tail i j x y tail _ hA hv.2.2 hR
    have all : ∀ k, k ∈ g1 :: tail → k.val x = k.val y := by
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hg
      · exact tl k hk
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) hnot
    · rw [h]; exact all k hk
    · exact absurd (Or.inr h) hnot
    · have := all k hk
      rw [← h] at this
      simp only [neg] at this
      cases hx : F (n + 1) r x <;> cases hy : F (n + 1) r y <;> simp_all
  have hji : j ≠ i := Ne.symm hij
  have gv : ∀ x α β, g1.val (pair i j x α β) = tab g1.op (α != σ) (β != τ) := by
    intro x α β
    simp [SGate.val, ha, hb, lit, pair, upd, hij, hji]
  have off : ∀ x α β α' β' k, k ≠ i → k ≠ j → pair i j x α β k = pair i j x α' β' k := by
    intro x α β α' β' k h1 h2
    simp [pair, upd, h1, h2]
  have E : ∀ (α β α' β' : Bool) (k : Nat), k < n →
      tab g1.op (α != σ) (β != τ) = tab g1.op (α' != σ) (β' != τ) →
      r.testBit (k + α.toNat + β.toNat) = r.testBit (k + α'.toNat + β'.toNat) := by
    intro α β α' β' k hk he
    have e := key (pair i j (headOnes k) α β) (pair i j (headOnes k) α' β')
      (off (headOnes k) α β α' β') (by rw [gv, gv, he])
    have hdim : n - 1 + 2 = n + 1 := by omega
    have cp : ∀ a b, cnt (n + 1) (pair i j (headOnes k) a b) = k + a.toNat + b.toNat := by
      intro a b
      have cp := cnt_pair (n := n - 1) (by omega : i < n - 1 + 2) (by omega : j < n - 1 + 2) hij (headOnes k) a b
      simpa [hdim, cnt_headOnes, Nat.min_eq_right (by omega : k ≤ n - 1)] using cp
    simpa only [F_eq, cp] using e
  let p := tab g1.op (false != σ) (false != τ)
  let q := tab g1.op (true != σ) (false != τ)
  let t := tab g1.op (true != σ) (true != τ)
  have collide : p = q ∨ q = t ∨ p = t := by cases p <;> cases q <;> cases t <;> simp
  rcases collide with he | he | he
  · apply h01
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two]
    simpa using E false false true false k hk he
  · apply h12
    apply word_eq
    intro k hk
    rw [Nat.testBit_div_two, bit_div_four]
    simpa [Nat.add_assoc] using E true false true true k hk he
  · apply h02
    apply word_eq
    intro k hk
    rw [bit_div_four]
    simpa [Nat.add_assoc] using E false false true true k hk he

/-- The step, for chains by value. -/
theorem core {n r : Nat} (hn : 2 ≤ n) (h01 : r % 2 ^ n ≠ r / 2 % 2 ^ n)
    (h12 : r / 2 % 2 ^ n ≠ r / 4 % 2 ^ n) (h02 : r % 2 ^ n ≠ r / 4 % 2 ^ n) : ∀ (gs : List SGate), V (Avail0 (n + 1)) gs →
    Lit (End (Avail0 (n + 1)) gs) (F (n + 1) r) → ∀ c : Bool,
    ∃ gs', gs'.length + 2 ≤ gs.length ∧ V (Avail0 n) gs' ∧
      Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat))
  | [], _, hF, _ => by
    exfalso
    refine F_not_lit (m := n + 1) (by omega) (change_lift (change_of_ne h01)) ?_
    rcases hF with (h | ⟨k, hk, _⟩) | (h | ⟨k, hk, _⟩)
    · exact Or.inl h
    · cases hk
    · exact Or.inr h
    · cases hk
  | g1 :: tail, hv, hF, c => by
    -- when the first gate's value needs no gate, drop it and use the tail
    have drop : Lit (Avail0 (n + 1)) g1.val → ∃ gs', gs'.length + 2 ≤ (g1 :: tail).length ∧ V (Avail0 n) gs' ∧
        Lit (End (Avail0 n) gs') (F n (r / 2 ^ c.toNat)) := by
      intro hred
      have red : Lit (End (Avail0 (n + 1)) []) g1.val := Lit_mono (fun _ h => Or.inl (Or.inl h)) hred
      have hv0 : V (Avail0 (n + 1)) ([] ++ g1 :: tail) := hv
      have hv' := V_delete [] hv0 red
      have hF' : Lit (End (Avail0 (n + 1)) ([] ++ tail)) (F (n + 1) r) :=
        Lit_mono (fun f hf => End_delete (pre := []) red hf) hF
      obtain ⟨gs', hlen, hv'', hF''⟩ := core hn h01 h12 h02 tail hv' hF' c
      exact ⟨gs', by simp only [List.length_cons]; omega, hv'', hF''⟩
    rcases Lit_avail0_cases hv.1 with ha | ⟨i, σ, hi, ha⟩
    · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inl ha))
    · rcases Lit_avail0_cases hv.2.1 with hb | ⟨j, τ, hj, hb⟩
      · exact drop (Lit_val_of_const (Or.inl rfl) hv.1 hv.2.1 (Or.inr hb))
      · by_cases hij : i = j
        · subst hij
          exact drop (Lit_val_same hi ha hb)
        · by_cases hRi : ∃ d, d ∈ tail ∧ Reads i d
          · obtain ⟨d, hd, hrd⟩ := hRi
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
            exact caseA (by omega) c hv (Or.inl ⟨σ, ha⟩) hrd hF
          · by_cases hRj : ∃ d, d ∈ tail ∧ Reads j d
            · obtain ⟨d, hd, hrd⟩ := hRj
              obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
              exact caseA (by omega) c hv (Or.inr ⟨τ, hb⟩) hrd hF
            · exfalso
              refine caseB hn h01 h12 h02 hi hj hij ha hb hv ?_ hF
              intro d hd
              exact ⟨fun h => hRi ⟨d, hd, h⟩, fun h => hRj ⟨d, hd, h⟩⟩

/-! ## Bridges to the goal's own model -/

/-- The first `m` values of an assignment, as the goal's input list. -/
def inp (m : Nat) (x : Asg) : List Bool := (List.range m).map x

theorem inp_length (m : Nat) (x : Asg) : (inp m x).length = m := by simp [inp]

theorem inp_getD (m : Nat) (x : Asg) (i : Nat) : (inp m x).getD i false = (decide (i < m) && x i) := by
  unfold inp
  by_cases h : i < m <;> simp [List.getD_eq_getElem?_getD, h]

theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) : run (g :: gs) x = run gs (x ++ [g.eval x]) := rfl

theorem run_snoc (pre : List Gate) (g : Gate) (x : List Bool) :
    run (pre ++ [g]) x = run pre x ++ [g.eval (run pre x)] := by
  simp [run, List.foldl_append]

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run]
  | g :: gs, x => by rw [run_cons, run_length gs]; simp; omega

theorem getD_snoc_ne {w : List Bool} {v : Bool} {i : Nat} (h : i ≠ w.length) :
    (w ++ [v]).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · simp [h1]
  · have h2 : ¬ i < w.length := by omega
    have h3 : w[i]? = none := List.getElem?_eq_none (by omega)
    have e : i - w.length = (i - w.length - 1) + 1 := by omega
    rw [ite_cond_eq_false _ _ (eq_false h2), h3, e]
    simp

theorem getD_snoc_eq (w : List Bool) (v : Bool) : (w ++ [v]).getD w.length false = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

/-- The function a wire of the list circuit computes. -/
def wf (m : Nat) (pre : List Gate) (idx : Nat) : Fn := fun x => (run pre (inp m x)).getD idx false

/-- A gate of the list circuit, as a gate by value. -/
def sgOf (m : Nat) (pre : List Gate) (g : Gate) : SGate := ⟨g.op, wf m pre g.a, wf m pre g.b⟩

theorem wf_snoc_ne (m : Nat) (pre : List Gate) (g : Gate) {idx : Nat} (h : idx ≠ m + pre.length) :
    wf m (pre ++ [g]) idx = wf m pre idx := by
  funext x
  simp only [wf, run_snoc]
  exact getD_snoc_ne (by rw [run_length, inp_length]; exact h)

theorem wf_snoc_eq (m : Nat) (pre : List Gate) (g : Gate) :
    wf m (pre ++ [g]) (m + pre.length) = (sgOf m pre g).val := by
  funext x
  simp only [wf, run_snoc]
  have := getD_snoc_eq (run pre (inp m x)) (g.eval (run pre (inp m x)))
  rw [run_length, inp_length] at this
  rw [this]; rfl

def sem (m : Nat) : List Gate → List Gate → List SGate
  | _, [] => []
  | pre, g :: gl => sgOf m pre g :: sem m (pre ++ [g]) gl

theorem sem_length (m : Nat) : ∀ (gl pre : List Gate), (sem m pre gl).length = gl.length
  | [], _ => rfl
  | g :: gl, pre => by simp [sem, sem_length m gl]

def AvailOf (m : Nat) (pre : List Gate) (f : Fn) : Prop := ∃ idx, f = wf m pre idx

theorem availOf_snoc {m : Nat} {pre : List Gate} {g : Gate} {f : Fn} (h : AvailOf m (pre ++ [g]) f) :
    AvailOf m pre f ∨ f = (sgOf m pre g).val := by
  obtain ⟨idx, rfl⟩ := h
  by_cases e : idx = m + pre.length
  · right; rw [e]; exact wf_snoc_eq m pre g
  · left; exact ⟨idx, wf_snoc_ne m pre g e⟩

theorem V_sem (m : Nat) : ∀ (gl pre : List Gate), V (AvailOf m pre) (sem m pre gl)
  | [], _ => trivial
  | g :: gl, pre => by
    refine ⟨Or.inl ⟨g.a, rfl⟩, Or.inl ⟨g.b, rfl⟩, V_mono _ ?_ (V_sem m gl (pre ++ [g]))⟩
    intro f hf
    exact Or.inl (availOf_snoc hf)

theorem End_sem (m : Nat) : ∀ (gl pre : List Gate) (idx : Nat),
    End (AvailOf m pre) (sem m pre gl) (wf m (pre ++ gl) idx)
  | [], pre, idx => Or.inl ⟨idx, by simp⟩
  | g :: gl, pre, idx => by
    have ih := End_sem m gl (pre ++ [g]) idx
    rw [List.append_assoc, List.singleton_append] at ih
    rcases ih with h | ⟨k, hk, h⟩
    · rcases availOf_snoc h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨sgOf m pre g, List.mem_cons_self, h⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, h⟩

theorem availOf_nil {m : Nat} {f : Fn} (h : AvailOf m [] f) : Avail0 m f := by
  obtain ⟨idx, rfl⟩ := h
  by_cases hi : idx < m
  · right
    refine ⟨idx, hi, ?_⟩
    funext x
    show (inp m x).getD idx false = x idx
    rw [inp_getD]; simp [hi]
  · left
    funext x
    show (inp m x).getD idx false = false
    rw [inp_getD]; simp [hi]

/-- Every assignment agrees on its first `m` places with the bits of some number below `2 ^ m`. -/
theorem exists_code : ∀ (m : Nat) (x : Asg), ∃ k, k < 2 ^ m ∧ ∀ i, i < m → k.testBit i = x i
  | 0, _ => ⟨0, by simp, by intro i hi; omega⟩
  | m + 1, x => by
    obtain ⟨k, hk, hb⟩ := exists_code m x
    refine ⟨2 ^ m * (x m).toNat + k, ?_, ?_⟩
    · have h1 : (x m).toNat ≤ 1 := by cases x m <;> simp
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.pow_succ]
      omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hk]
      by_cases h : i < m
      · simp [h, hb i h]
      · have e : i = m := by omega
        subst e
        cases x i <;> simp

theorem bridge1 {m r S : Nat} (h : HasSize m (sym r) S) :
    ∃ gs, gs.length ≤ S ∧ V (Avail0 m) gs ∧ Lit (End (Avail0 m) gs) (F m r) := by
  obtain ⟨gl, out, hlen, hc⟩ := h
  refine ⟨sem m [] gl, by rw [sem_length]; exact hlen,
    V_mono _ (fun f hf => Or.inl (availOf_nil hf)) (V_sem m gl []), ?_⟩
  have hw : wf m gl out = F m r := by
    funext x
    obtain ⟨k, hk, hb⟩ := exists_code m x
    have e : bits m k = inp m x := by
      unfold bits inp
      apply List.map_congr_left
      intro i hi
      exact hb i (List.mem_range.mp hi)
    have := hc k hk
    rw [e] at this
    exact this
  have := End_sem m gl [] out
  rw [List.nil_append, hw] at this
  rcases this with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl (availOf_nil h))
  · exact Or.inl (Or.inr ⟨k, hk, h⟩)

/-- Each available function sits on a wire of the list circuit built so far, or on a wire that will never exist. -/
def Inv (n T : Nat) (A : Fn → Prop) (pre : List Gate) : Prop :=
  ∀ f, A f → ∃ idx, (idx < n + pre.length ∨ n + T ≤ idx) ∧ ∀ x, (run pre (inp n x)).getD idx false = f x

theorem conv (n T : Nat) : ∀ (gs : List SGate) (A : Fn → Prop) (pre : List Gate),
    pre.length + gs.length ≤ T → V A gs → Inv n T A pre →
    ∃ gl : List Gate, gl.length = gs.length ∧ Inv n T (End A gs) (pre ++ gl)
  | [], A, pre, _, _, hI => by
    refine ⟨[], rfl, ?_⟩
    intro f hf
    rcases hf with hf | ⟨k, hk, _⟩
    · simpa using hI f hf
    · cases hk
  | g :: gs, A, pre, hT, hv, hI => by
    have hT' : pre.length + (gs.length + 1) ≤ T := by simpa using hT
    have arg : ∀ a, Lit A a → ∃ idx σ, (idx < n + pre.length ∨ n + T ≤ idx) ∧
        ∀ x, ((run pre (inp n x)).getD idx false != σ) = a x := by
      intro a ha
      rcases ha with ha | ha
      · obtain ⟨idx, h1, h2⟩ := hI a ha
        exact ⟨idx, false, h1, fun x => by rw [h2 x]; simp⟩
      · obtain ⟨idx, h1, h2⟩ := hI _ ha
        refine ⟨idx, true, h1, fun x => ?_⟩
        have := h2 x
        simp only [neg] at this
        rw [this]; cases a x <;> rfl
    obtain ⟨ia, σa, _, ha⟩ := arg g.a hv.1
    obtain ⟨ib, σb, _, hb⟩ := arg g.b hv.2.1
    have hG : ∀ x, (Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)) = g.val x := by
      intro x
      show tab (mkOp fun p q => tab g.op (p != σa) (q != σb)) ((run pre (inp n x)).getD ia false)
        ((run pre (inp n x)).getD ib false) = tab g.op (g.a x) (g.b x)
      rw [tab_mkOp, ha x, hb x]
    have hI' : Inv n T (fun f => A f ∨ f = g.val)
        (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib]) := by
      intro f hf
      rcases hf with hf | rfl
      · obtain ⟨idx, h1, h2⟩ := hI f hf
        refine ⟨idx, ?_, fun x => ?_⟩
        · rcases h1 with h1 | h1
          · left; simp only [List.length_append, List.length_singleton]; omega
          · right; exact h1
        · have hne : idx ≠ (run pre (inp n x)).length := by
            rw [run_length, inp_length]
            rcases h1 with h1 | h1 <;> omega
          rw [run_snoc, getD_snoc_ne hne, h2 x]
      · refine ⟨n + pre.length, by left; simp, fun x => ?_⟩
        rw [run_snoc]
        have := getD_snoc_eq (run pre (inp n x)) ((Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib).eval (run pre (inp n x)))
        rw [run_length, inp_length] at this
        rw [this, hG x]
    obtain ⟨gl, hl, hI''⟩ := conv n T gs _ (pre ++ [Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib])
      (by simp only [List.length_append, List.length_singleton]; omega) hv.2.2 hI'
    refine ⟨Gate.mk (mkOp (fun p q => tab g.op (p != σa) (q != σb))) ia ib :: gl, by simp [hl], ?_⟩
    intro f hf
    have := hI'' f (End_cons.mp hf)
    rwa [List.append_assoc, List.singleton_append] at this

/-- The same gate with its value negated. -/
def negG (k : SGate) : SGate := ⟨mkOp (fun p q => !tab k.op p q), k.a, k.b⟩

theorem negG_val (k : SGate) : (negG k).val = neg k.val := by
  funext x; simp [SGate.val, negG, tab_mkOp, neg]

theorem V_negG : ∀ (pre : List SGate) {A : Fn → Prop} {k : SGate} {post : List SGate},
    V A (pre ++ k :: post) → V A (pre ++ negG k :: post)
  | [], A, k, post, hv => by
    refine ⟨hv.1, hv.2.1, V_mono post ?_ hv.2.2⟩
    intro f hf
    rcases hf with hf | rfl
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inr (negG_val k).symm)
  | g :: pre, A, k, post, hv => ⟨hv.1, hv.2.1, V_negG pre hv.2.2⟩

theorem bridge2 {n r : Nat} (hn : 2 ≤ n) (hr : ∃ k, k < n ∧ r.testBit k ≠ r.testBit (k + 1)) {gs : List SGate} (hv : V (Avail0 n) gs)
    (hF : Lit (End (Avail0 n) gs) (F n r)) : HasSize n (sym r) gs.length := by
  have pos : ∃ gs', gs'.length = gs.length ∧ V (Avail0 n) gs' ∧ ∃ k, k ∈ gs' ∧ F n r = k.val := by
    rcases hF with (h | ⟨k, hk, h⟩) | (h | ⟨k, hk, h⟩)
    · exact absurd (Or.inl h) (F_not_lit hn hr)
    · exact ⟨gs, rfl, hv, k, hk, h⟩
    · exact absurd (Or.inr h) (F_not_lit hn hr)
    · obtain ⟨pre, post, rfl⟩ := List.append_of_mem hk
      refine ⟨pre ++ negG k :: post, by simp, V_negG pre hv, negG k, by simp, ?_⟩
      rw [negG_val, ← h, neg_neg]
  obtain ⟨gs', hl, hv', k, hk, hkF⟩ := pos
  have I0 : Inv n gs'.length (Avail0 n) [] := by
    intro f hf
    rcases hf with rfl | ⟨i, hi, rfl⟩
    · refine ⟨n + gs'.length, Or.inr (Nat.le_refl _), fun x => ?_⟩
      have h : ¬ n + gs'.length < n := by omega
      show (inp n x).getD (n + gs'.length) false = false
      rw [inp_getD]; simp [h]
    · refine ⟨i, Or.inl (by simpa using hi), fun x => ?_⟩
      show (inp n x).getD i false = x i
      rw [inp_getD]; simp [hi]
  obtain ⟨gl, hgl, hI⟩ := conv n gs'.length gs' (Avail0 n) [] (by simp) hv' I0
  obtain ⟨idx, _, hidx⟩ := hI (F n r) (Or.inr ⟨k, hk, hkF⟩)
  refine ⟨gl, idx, by rw [hgl, hl]; exact Nat.le_refl _, ?_⟩
  intro c _
  have := hidx (fun i => c.testBit i)
  rw [List.nil_append] at this
  exact this

theorem gate_irredundant {m v S : Nat} {gs : List SGate} (hm : 2 ≤ m)
    (change : ∃ k, k < m ∧ v.testBit k ≠ v.testBit (k+1))
    (low : ¬ HasSize m (sym v) (S-1)) (le : gs.length ≤ S)
    (hv : V (Avail0 m) gs) (hF : Lit (End (Avail0 m) gs) (F m v))
    {pre post : List SGate} {g : SGate} (eq : gs=pre++g::post) :
    ¬ Lit (End (Avail0 m) pre) g.val := by
  subst gs
  intro red
  have valid := V_delete pre hv red
  have last := Lit_mono (fun _ z => End_delete (pre:=pre) (post:=post) red z) hF
  obtain ⟨D,o,hl,hc⟩ := bridge2 hm change valid last
  apply low
  exact ⟨D,o,by simp only [List.length_append,List.length_cons] at le hl; omega,hc⟩

theorem concrete_sem {m r : Nat} (gl : List Gate) (out : Nat) (hc : Computes m gl out (sym r)) :
    V (Avail0 m) (sem m [] gl) ∧ Lit (End (Avail0 m) (sem m [] gl)) (F m r) := by
  refine ⟨V_mono _ (fun f hf => Or.inl (availOf_nil hf)) (V_sem m gl []), ?_⟩
  have hw : wf m gl out = F m r := by
    funext x
    obtain ⟨k, hk, hb⟩ := exists_code m x
    have e : bits m k = inp m x := by
      unfold bits inp
      apply List.map_congr_left
      intro i hi
      exact hb i (List.mem_range.mp hi)
    have := hc k hk
    rw [e] at this
    exact this
  have := End_sem m gl [] out
  rw [List.nil_append, hw] at this
  rcases this with h | ⟨k, hk, h⟩
  · exact Or.inl (Or.inl (availOf_nil h))
  · exact Or.inl (Or.inr ⟨k, hk, h⟩)

end KardashevFourChain
open Circuits
namespace KardashevFourCanon

def Near (n v : Nat) (C : List Gate) : Prop := Computes n C (n+C.length-1) (sym v)

theorem plain (i : Nat) (gs : List Gate) (xs : List Bool) : runTappedFrom [] i gs xs = run gs xs := by
  induction gs generalizing i xs with
  | nil => rfl
  | cons g gs ih => exact ih (i+1) (xs++[g.eval xs])

namespace Table
open Circuits

private theorem cutBits (op : Nat) (a b : Bool) :
    (op % 16).testBit (2*a.toNat + b.toNat) = op.testBit (2*a.toNat + b.toNat) := by
  change (op % 2^4).testBit _ = _
  rw [Nat.testBit_mod_two_pow]
  have low : 2*a.toNat + b.toNat < 4 := by cases a <;> cases b <;> decide
  simp [low]

private theorem trimSame (ts : List Circuits.Tap) (gs : List Gate)
    (f : Nat → Gate → Gate) (h : ∀ j g i w, (f j g).evalTapped ts i w = g.evalTapped ts i w)
    (i : Nat) (w : List Bool) :
    runTappedFrom ts i (gs.mapIdx f) w = runTappedFrom ts i gs w := by
  induction gs generalizing f i w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,runTappedFrom,h]
    exact ih _ (fun j => h (j+1)) _ _

theorem good {n v gs} (k : Nat) (h : Near n v gs) : Near n v (trimTable k gs) := by
  have eq (i : Nat) (xs : List Bool) :
      runTappedFrom [] i (trimTable k gs) xs = runTappedFrom [] i gs xs := by
    apply trimSame
    intro j g q vals
    by_cases h : j=k
    · simp only [h,ite_true,Gate.evalTapped]
      exact cutBits _ _ _
    · simp [h]
  intro x hx
  have e := eq 0 (bits n x)
  simp only [plain] at e
  simpa only [show (trimTable k gs).length=gs.length by simp [trimTable],e] using h x hx
end Table

namespace Sides
open Circuits

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private def swapTap (p q : Nat) (t : Circuits.Tap) : Circuits.Tap :=
  {t with places := flipPlaces t.places p q}

private theorem readSwap (ts : List Circuits.Tap) (p q j src : Nat) (v : Bool) (ne : p≠q) :
    readAt (ts.map (swapTap p q)) j src v = readAt ts (swapNat p q j) src v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,readAt,swapTap,atFlip _ _ _ _ ne, Circuits.Tap.see,ih]

private theorem transpose (op : Nat) (a b : Bool) :
    (transposeOp op).testBit (2*a.toNat+b.toNat) = op.testBit (2*b.toNat+a.toNat) := by
  have b4_1 : Nat.testBit 4 1 = false := by decide
  have b9_1 : Nat.testBit 9 1 = false := by decide
  have b4_2 : Nat.testBit 4 2 = true := by decide
  have b9_2 : Nat.testBit 9 2 = false := by decide
  have b2_1 : Nat.testBit 2 1 = true := by decide
  have b4_3 : Nat.testBit 4 3 = false := by decide
  have b9_3 : Nat.testBit 9 3 = true := by decide
  have b2_2 : Nat.testBit 2 2 = false := by decide
  have b4_4 : Nat.testBit 4 4 = false := by decide
  cases a <;> cases b <;> simp [transposeOp,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [b4_1,b9_1,b4_2,b9_2,b2_1,b4_3,b9_3,b2_2,b4_4]

private def side (k i : Nat) (g : Gate) : Gate :=
  if i=k then ⟨transposeOp g.op,g.b,g.a⟩ else g

private theorem sideGate (ts : List Circuits.Tap) (k i : Nat) (g : Gate) (w : List Bool) :
    (side k i g).evalTapped (ts.map (swapTap (2*k) (2*k+1))) i w = g.evalTapped ts i w := by
  have ne : 2*k ≠ 2*k+1 := by omega
  by_cases eq : i=k
  · subst i
    simp only [side,if_pos rfl,Gate.evalTapped,readSwap _ _ _ _ _ _ ne,swapNat,if_pos rfl]
    simp only [show 2*k+1≠2*k by omega,if_false,ite_false]
    apply transpose
  · have a : 2*i≠2*k := by omega
    have b : 2*i≠2*k+1 := by omega
    have c : 2*i+1≠2*k := by omega
    have d : 2*i+1≠2*k+1 := by omega
    simp [side,eq,Gate.evalTapped,readSwap _ _ _ _ _ _ ne,swapNat,a,b,c,d]

private theorem sideRun (ts : List Circuits.Tap) (k i : Nat) (gs : List Gate) (w : List Bool) :
    runTappedFrom (ts.map (swapTap (2*k) (2*k+1))) i (gs.mapIdx (fun j => side k (i+j))) w =
    runTappedFrom ts i gs w := by
  induction gs generalizing i w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,runTappedFrom,Nat.add_zero,sideGate]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using (ih (i+1) (w ++ [g.evalTapped ts i w]))

theorem good {n v gs} (k : Nat) (h : Near n v gs) : Near n v (swapSides k gs) := by
  have shape : (fun j => side k (0+j)) = fun j (g : Gate) => if j=k then ⟨transposeOp g.op,g.b,g.a⟩ else g := by funext j g; simp [side]
  intro x hx
  have e := sideRun [] k 0 gs (bits n x)
  rw [shape] at e
  change runTappedFrom [] 0 (swapSides k gs) (bits n x) = _ at e
  simp only [plain] at e
  rw [e,show (swapSides k gs).length=gs.length by simp [swapSides]]
  exact h x hx
end Sides

namespace Inputs
open Circuits

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private theorem undo (i j k : Nat) : swapNat i j (swapNat i j k) = k := by
  by_cases a : k=i <;> by_cases b : k=j <;> by_cases c : i=j <;> simp_all [swapNat]

private theorem bounded (i j n k : Nat) (hi : i<n) (hj : j<n) : swapNat i j k < n ↔ k < n := by
  by_cases a : k=i <;> by_cases b : k=j <;> simp_all [swapNat]

private theorem freestanding (i j n : Nat) (hi : i<n) (hj : j<n) :
    ((List.range n).map (swapNat i j)).Perm (List.range n) := by
  have h : ((List.range n).map (swapNat i j)).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.nodup_range (n:=n)).imp
    intro a b ne e
    apply ne
    simpa only [undo] using congrArg (swapNat i j) e
  apply (List.perm_ext_iff_of_nodup h List.nodup_range).mpr
  intro x
  simp only [List.mem_map,List.mem_range]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (bounded i j n a hi hj).mpr ha
  · intro hx
    exact ⟨_,(bounded i j n x hi hj).mpr hx,undo ..⟩

private def moveTap (i j : Nat) (t : Circuits.Tap) : Circuits.Tap :=
  {t with wire := swapNat i j t.wire}

private theorem readIn (ts : List Circuits.Tap) (i j p s : Nat) (v : Bool) :
    readAt (ts.map (moveTap i j)) p (swapNat i j s) v = readAt ts p s v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have inj : swapNat i j t.wire = swapNat i j s ↔ t.wire=s :=
      ⟨fun e => by simpa only [undo] using congrArg (swapNat i j) e, congrArg _⟩
    simp only [List.map_cons,moveTap,readAt,inj,Circuits.Tap.see,ih]

private def sameW (i j : Nat) (x y : List Bool) := ∀ k, x.getD (swapNat i j k) false = y.getD k false
private theorem appendW (i j : Nat) (x y : List Bool) (v : Bool) (len : x.length=y.length)
    (hi : i<x.length) (hj : j<x.length) (h : sameW i j x y) : sameW i j (x++[v]) (y++[v]) := by
  intro k
  by_cases hk : k<x.length
  · have h2 := (bounded i j x.length k hi hj).mpr hk
    have h3 : k<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h2,h3] using h k
  · have e : swapNat i j k=k := by simp [swapNat,show k≠i by omega,show k≠j by omega]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e,←len,hk]

private theorem runIn (ts : List Circuits.Tap) (i j u : Nat) (gs : List Gate) (x y : List Bool)
    (h : sameW i j x y) (len : x.length=y.length) (hi : i<x.length) (hj : j<x.length) :
    sameW i j (runTappedFrom (ts.map (moveTap i j)) u (swapWires i j gs) x) (runTappedFrom ts u gs y) := by
  induction gs generalizing u x y with
  | nil => exact h
  | cons g gs ih =>
    simp only [swapWires,List.map_cons,runTappedFrom]
    have e : (Gate.mk g.op (swapNat i j g.a) (swapNat i j g.b)).evalTapped (ts.map (moveTap i j)) u x = g.evalTapped ts u y := by
      simp only [Gate.evalTapped,h g.a,h g.b,readIn]
    rw [e]
    exact ih _ _ _ (appendW i j x y _ len hi hj h) (by simp [len]) (by simp;omega) (by simp;omega)

private theorem bitRead (n k u : Nat) : (bits n k).getD u false = (if u<n then k.testBit u else false) := by
  by_cases h : u<n <;> simp [bits,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,h]

theorem good {n v gs} (i j : Nat) (hi : i<n) (hj : j<n) (prev : Near n v gs) : Near n v (swapWires i j gs) := by
  by_cases eij : i=j
  · subst j
    have s (u : Nat) : swapNat i i u=u := by simp [swapNat];grind
    simpa [swapWires,s] using prev
  cases gs with
  | nil => exact prev
  | cons g gs =>
    intro x hx
    let y := flipPlaces x i j % 2^n
    have hy : y < 2^n := Nat.mod_lt _ (Nat.two_pow_pos n)
    have bit (u : Nat) (hu : u<n) : y.testBit u = x.testBit (swapNat i j u) := by simp [y,Nat.testBit_mod_two_pow,hu,atFlip _ _ _ _ eij]
    have perm : (bits n y).Perm (bits n x) := by
      have eq : bits n y = ((List.range n).map (swapNat i j)).map x.testBit := by
        simp only [bits,List.map_map]
        exact List.map_congr_left (fun u hu => bit u (List.mem_range.mp hu))
      rw [eq]
      exact (freestanding i j n hi hj).map _
    have related : sameW i j (bits n x) (bits n y) := by
      intro u
      simp only [bitRead]
      by_cases hu : u<n <;> simp [hu,bounded i j n u hi hj,bit]
    let out := n+(g::gs).length-1
    have fixed : swapNat i j out=out := by
      have t : n≤out := by simp [out]
      simp [swapNat,show out≠i by omega,show out≠j by omega]
    have lens (q : Nat) : (bits n q).length=n := by simp [bits]
    have run := runIn [] i j 0 (g::gs) _ _ related (by simp [lens]) (by simpa [lens] using hi) (by simpa [lens] using hj) out
    rw [fixed] at run
    simp only [List.map_nil,plain] at run
    change (Circuits.run (swapWires i j (g::gs)) (bits n x)).getD (n+(swapWires i j (g::gs)).length-1) false=_
    rw [show (swapWires i j (g::gs)).length=(g::gs).length by simp [swapWires]]
    exact run.trans ((prev y hy).trans (congrArg v.testBit (perm.count_eq true)))
end Inputs

namespace Complement
open Circuits

private def turn (op : Nat) (a b : Bool) := op.testBit (2*a.toNat+b.toNat)
private theorem flipLeft (op : Nat) (a b : Bool) : turn (flipA op) a b = turn op (!a) b := by
  cases a <;> cases b <;> simp [turn,flipA,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]
private theorem flipRight (op : Nat) (a b : Bool) : turn (flipB op) a b = turn op a (!b) := by
  cases a <;> cases b <;> simp [turn,flipB,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight] <;> simp [show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]
private theorem negateTable (op : Nat) (a b : Bool) : turn ((op%16)^^^15) a b = !turn op a b := by
  change ((op%2^4)^^^15).testBit _ = _
  rw [Nat.testBit_xor,Nat.testBit_mod_two_pow]
  cases a <;> cases b <;> simp [turn,show Nat.testBit 3 0 = true by decide,show Nat.testBit 3 1 = true by decide,show Nat.testBit 3 2 = false by decide,show Nat.testBit 3 3 = false by decide,show Nat.testBit 3 4 = false by decide,show Nat.testBit 3 5 = false by decide,show Nat.testBit 5 0 = true by decide,show Nat.testBit 5 1 = false by decide,show Nat.testBit 5 2 = true by decide,show Nat.testBit 5 3 = false by decide,show Nat.testBit 5 4 = false by decide,show Nat.testBit 5 5 = false by decide,show Nat.testBit 15 0 = true by decide,show Nat.testBit 15 1 = true by decide,show Nat.testBit 15 2 = true by decide,show Nat.testBit 15 3 = true by decide,show Nat.testBit 15 4 = false by decide,show Nat.testBit 15 5 = false by decide]

private def cv (q s : Nat) (v : Bool) : Bool := if s=q then !v else v
private def ct (q : Nat) (t : Circuits.Tap) : Circuits.Tap :=
  {t with sub := if t.wire=q then (if t.sub=0 then 1 else if t.sub=1 then 0 else t.sub) else t.sub}
private theorem readC (ts : List Circuits.Tap) (q p s : Nat) (v : Bool) :
    readAt (ts.map (ct q)) p s (cv q s v) = cv q s (readAt ts p s v) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.wire=s ∧ t.places.testBit p=true
    · by_cases hq : s=q <;> by_cases z : t.sub=0 <;> by_cases o : t.sub=1 <;>
        simp_all [readAt,ct,cv,Circuits.Tap.see]
    · simp only [List.map_cons,ct,readAt,if_neg h,ih]

private def twin (n k i : Nat) (g : Gate) : Gate :=
  if i=k then ⟨(g.op%16)^^^15,g.a,g.b⟩
  else ⟨(if g.b=n+k then flipB else id) ((if g.a=n+k then flipA else id) g.op),g.a,g.b⟩
private def related (q : Nat) (x y : List Bool) := ∀ u, u<x.length → x.getD u false=cv q u (y.getD u false)
private theorem one (n k i : Nat) (ts : List Circuits.Tap) (g : Gate) (x y : List Bool)
    (h : related (n+k) x y) (hx : x.length=n+i) (ha : g.a<n+i) (hb : g.b<n+i) :
    (twin n k i g).evalTapped (ts.map (ct (n+k))) i x = cv (n+k) (n+i) (g.evalTapped ts i y) := by
  have ra := h g.a (by omega)
  have rb := h g.b (by omega)
  by_cases ik : i=k
  · subst i
    have na : g.a≠n+k := by omega
    have nb : g.b≠n+k := by omega
    simp only [twin,ite_true,Gate.evalTapped,ra,rb,readC]
    simp only [cv,ite_true,if_neg na,if_neg nb]
    apply negateTable
  · have u : n+i≠n+k := by omega
    simp only [twin,if_neg ik,Gate.evalTapped,ra,rb,readC]
    change turn _ (cv _ _ _) (cv _ _ _) = cv _ _ (turn _ _ _)
    by_cases a : g.a=n+k <;> by_cases b : g.b=n+k <;> simp [cv,u,ik,a,b,flipLeft,flipRight]

private theorem push (q : Nat) (x y : List Bool) (v : Bool) (h : related q x y) (e : x.length=y.length) :
    related q (x++[cv q x.length v]) (y++[v]) := by
  intro u hu
  by_cases b : u<x.length
  · have d : u<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,b,d] using h u b
  · have eq : u=x.length := by simp at hu;omega
    subst u
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e]

private theorem runC (n k i : Nat) (ts : List Circuits.Tap) (gs : List Gate) (x y : List Bool)
    (hw : wiredFrom (n+i) gs=true) (h : related (n+k) x y) (hx : x.length=n+i) (hy : y.length=n+i) :
    related (n+k) (runTappedFrom (ts.map (ct (n+k))) i (gs.mapIdx (fun j => twin n k (i+j))) x)
      (runTappedFrom ts i gs y) := by
  induction gs generalizing i x y with
  | nil => exact h
  | cons g gs ih =>
    simp [wiredFrom] at hw
    obtain ⟨⟨a,b⟩,w⟩ := hw
    simp only [List.mapIdx_cons, Nat.add_zero,runTappedFrom,one n k i ts g x y h hx a b]
    have inc := push (n+k) x y (g.evalTapped ts i y) h (by omega)
    rw [hx] at inc
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (i+1) _ _ (by simpa [Nat.add_assoc] using w) inc (by simp [hx,Nat.add_assoc]) (by simp [hy,Nat.add_assoc])

private theorem lenR (ts : List Circuits.Tap) (i : Nat) (gs : List Gate) (x : List Bool) :
    (runTappedFrom ts i gs x).length=x.length+gs.length := by
  induction gs generalizing i x with
  | nil => simp [runTappedFrom]
  | cons g gs ih => simp [runTappedFrom,ih];omega

theorem good {n v gs} (k : Nat) (hw : wiredFrom n gs=true) (lim : k+1<gs.length)
    (old : Near n v gs) : Near n v (complementGate n k gs) := by
  intro z hz
  let x := bits n z
  have hx : x.length=n := by simp [x,bits]
  have base : related (n+k) x x := by
    intro u hu
    have ne : u≠n+k := by omega
    simp [cv,ne]
  have shape : (fun j => twin n k (0+j)) = (fun i (g : Gate) => if i=k then (⟨(g.op%16)^^^15,g.a,g.b⟩ : Gate) else ⟨(if g.b=n+k then flipB else id) ((if g.a=n+k then flipA else id) g.op),g.a,g.b⟩) := by funext j g;simp [twin]
  have run := runC n k 0 [] gs x x (by simpa using hw) base (by simpa using hx) (by simpa using hx)
  rw [shape] at run
  let out := n+gs.length-1
  have valid : out<n+gs.length := by dsimp [out];omega
  have diff : out≠n+k := by dsimp [out];omega
  have len : (complementGate n k gs).length=gs.length := by simp [complementGate]
  change related (n+k) (runTappedFrom ([].map (ct (n+k))) 0 (complementGate n k gs) x) _ at run
  have wire := run out (by simpa [lenR,hx,len] using valid)
  simp only [List.map_nil,plain,cv,if_neg diff] at wire
  rw [len]
  exact wire.trans (old z hz)
end Complement

namespace Gates
open Circuits

private def flipPlaces (m p q : Nat) :=
  if m.testBit p = m.testBit q then m else m ^^^ (2^p ||| 2^q)

private theorem atFlip (m p q j : Nat) (ne : p ≠ q) :
    (flipPlaces m p q).testBit j = m.testBit (swapNat p q j) := by
  classical
  by_cases same : m.testBit p = m.testBit q
  · simp only [flipPlaces,if_pos same,swapNat]
    split
    · next e => subst j;exact same
    · split
      · next e => subst j; exact same.symm
      · rfl
  · simp only [flipPlaces,if_neg same,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,swapNat]
    by_cases jp : j=p
    · subst j
      cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
    · by_cases jq : j=q
      · subst j
        cases a : m.testBit p <;> cases b : m.testBit q <;> simp_all
      · simp [jp,jq,Ne.symm jp,Ne.symm jq]

private theorem undo (i j k : Nat) : swapNat i j (swapNat i j k) = k := by
  by_cases a : k=i <;> by_cases b : k=j <;> by_cases c : i=j <;> simp_all [swapNat]

private theorem bounded (i j n k : Nat) (hi : i<n) (hj : j<n) : swapNat i j k < n ↔ k < n := by
  by_cases a : k=i <;> by_cases b : k=j <;> simp_all [swapNat]

private def sameW (i j : Nat) (x y : List Bool) := ∀ k, x.getD (swapNat i j k) false = y.getD k false
private theorem appendW (i j : Nat) (x y : List Bool) (v : Bool) (len : x.length=y.length)
    (hi : i<x.length) (hj : j<x.length) (h : sameW i j x y) : sameW i j (x++[v]) (y++[v]) := by
  intro k
  by_cases hk : k<x.length
  · have h2 := (bounded i j x.length k hi hj).mpr hk
    have h3 : k<y.length := by omega
    simpa [List.getD_eq_getElem?_getD,List.getElem?_append,h2,h3] using h k
  · have e : swapNat i j k=k := by simp [swapNat,show k≠i by omega,show k≠j by omega]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append,e,←len,hk]


private def slot (d p : Nat) :=
  swapNat (2*d) (2*d+2) (swapNat (2*d+1) (2*d+3) p)
private theorem slotEven (d p : Nat) : slot d (2*p) = 2*(swapNat d (d+1) p) := by
  simp only [slot,swapNat]
  grind
private theorem slotOdd (d p : Nat) : slot d (2*p+1) = 2*(swapNat d (d+1) p)+1 := by
  simp only [slot,swapNat]
  grind
private def permTap (n d : Nat) (t : Circuits.Tap) : Circuits.Tap :=
  {t with wire := swapNat (n+d) (n+d+1) t.wire,
          places := flipPlaces (flipPlaces t.places (2*d) (2*d+2)) (2*d+1) (2*d+3)}
private theorem readPerm (ts : List Circuits.Tap) (n d p s : Nat) (v : Bool) :
    readAt (ts.map (permTap n d)) p (swapNat (n+d) (n+d+1) s) v =
    readAt ts (slot d p) s v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have inj : swapNat (n+d) (n+d+1) t.wire = swapNat (n+d) (n+d+1) s ↔ t.wire=s :=
      ⟨fun e => by simpa only [undo] using congrArg (swapNat (n+d) (n+d+1)) e,congrArg _⟩
    simp only [List.map_cons,readAt,permTap,inj,atFlip _ _ _ _ (show 2*d+1≠2*d+3 by omega),
      atFlip _ _ _ _ (show 2*d≠2*d+2 by omega),Circuits.Tap.see,ih,slot] <;> rfl

private def mapped (n d : Nat) (g : Gate) : Gate :=
  ⟨g.op,swapNat (n+d) (n+d+1) g.a,swapNat (n+d) (n+d+1) g.b⟩
private theorem gateEq (ts : List Circuits.Tap) (n d u i : Nat) (g : Gate) (x y : List Bool)
    (pi : swapNat d (d+1) u=i)
    (a : x.getD (swapNat (n+d) (n+d+1) g.a) false=y.getD g.a false)
    (b : x.getD (swapNat (n+d) (n+d+1) g.b) false=y.getD g.b false) :
    (mapped n d g).evalTapped (ts.map (permTap n d)) u x = g.evalTapped ts i y := by
  simp only [mapped,Gate.evalTapped,a,b,readPerm,slotEven,slotOdd,pi]

private theorem staticWire (i s : Nat) (h : s<i) : swapNat i (i+1) s=s := by
  simp [swapNat,show s≠i by omega,show s≠i+1 by omega]

private theorem later (ts : List Circuits.Tap) (n d u : Nat) (gs : List Gate) (x y : List Bool)
    (hu : d+1<u) (h : sameW (n+d) (n+d+1) x y) (hx : x.length=n+u) (hy : y.length=n+u) :
    sameW (n+d) (n+d+1) (runTappedFrom (ts.map (permTap n d)) u (swapWires (n+d) (n+d+1) gs) x)
      (runTappedFrom ts u gs y) := by
  induction gs generalizing u x y with
  | nil => exact h
  | cons g gs ih =>
    change sameW _ _ (runTappedFrom _ (u+1) (swapWires _ _ gs) (x++[(mapped n d g).evalTapped _ u x])) (runTappedFrom _ (u+1) gs (y++[_]))
    have pi : swapNat d (d+1) u=u := by simp [swapNat,show u≠d by omega,show u≠d+1 by omega]
    rw [gateEq ts n d u u g x y pi (h g.a) (h g.b)]
    apply ih _ _ _ (by omega)
    · exact appendW _ _ _ _ _ (by omega) (by omega) (by omega) h
    · simp [hx,Nat.add_assoc]
    · simp [hy,Nat.add_assoc]

private theorem pairWire (q : Nat) (x : List Bool) (hx : x.length=q) (a b : Bool) :
    sameW q (q+1) ((x++[b])++[a]) ((x++[a])++[b]) := by
  intro s
  by_cases h : s<q
  · simp [staticWire q s h,List.getD_eq_getElem?_getD,List.getElem?_append,hx,h,Nat.lt_succ_of_lt h]
  · by_cases a0 : s=q
    · subst s;simp [swapNat,List.getD_eq_getElem?_getD,List.getElem?_append,hx]
    · by_cases a1 : s=q+1
      · subst s;simp [swapNat,List.getD_eq_getElem?_getD,List.getElem?_append,hx]
      · have big : q+2≤s := by omega
        have r : ¬s<q+1 := by omega
        have t : ¬s-q<2 := by omega
        simp [swapNat,a0,a1,List.getD_eq_getElem?_getD,List.getElem?_append,hx,h,r,t]

private theorem pullBelow (x : List Bool) (u : Nat) (v : Bool) (h : u<x.length) :
    (x++[v]).getD u false=x.getD u false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,h]

private theorem before (ts : List Circuits.Tap) (n d p rem : Nat) (gs : List Gate) (x : List Bool)
    (eq : p+rem=d) (bound : rem+2<gs.length) (hx : x.length=n+p)
    (hw : wiredFrom (n+p) gs=true)
    (a : (gs.getD (rem+1) ⟨0,0,0⟩).a≠n+d) (b : (gs.getD (rem+1) ⟨0,0,0⟩).b≠n+d) :
    sameW (n+d) (n+d+1)
      (runTappedFrom (ts.map (permTap n d)) p (swapAt rem (swapWires (n+d) (n+d+1) gs)) x)
      (runTappedFrom ts p gs x) := by
  induction rem generalizing p gs x with
  | succ k ih =>
    cases gs with
    | nil => simp at bound
    | cons g gs =>
      simp [wiredFrom] at hw
      obtain ⟨⟨ha,hb⟩,tail⟩ := hw
      have a' : g.a<n+d := by omega
      have b' : g.b<n+d := by omega
      have pi : swapNat d (d+1) p=p := staticWire _ _ (by omega)
      have ge := gateEq ts n d p p g x x pi (by rw [staticWire _ _ a']) (by rw [staticWire _ _ b'])
      change sameW _ _ (runTappedFrom _ (p+1) (swapAt k (swapWires _ _ gs)) (x++[(mapped n d g).evalTapped _ p x])) (runTappedFrom ts (p+1) gs (x++[_]))
      rw [ge]
      exact ih (p+1) gs _ (by omega) (by simp at bound;omega) (by simp [hx,Nat.add_assoc]) (by simpa [Nat.add_assoc] using tail) a b
  | zero =>
    simp at eq;subst p
    cases gs with
    | nil => simp at bound
    | cons g gs =>
      cases gs with
      | nil => simp at bound
      | cons h rest =>
        simp [wiredFrom] at hw
        obtain ⟨⟨ga,gb⟩,⟨ha,hb⟩,tail⟩ := hw
        change h.a≠n+d at a
        change h.b≠n+d at b
        have ha' : h.a<n+d := by omega
        have hb' : h.b<n+d := by omega
        let v := g.evalTapped ts d x
        let z := h.evalTapped ts (d+1) x
        have front : (mapped n d h).evalTapped (ts.map (permTap n d)) d x = z :=
          gateEq ts n d d (d+1) h x x (by simp [swapNat]) (by rw [staticWire _ _ ha']) (by rw [staticWire _ _ hb'])
        have back : (mapped n d g).evalTapped (ts.map (permTap n d)) (d+1) (x++[z]) = v :=
          gateEq ts n d (d+1) d g _ x (by simp [swapNat]) (by rw [staticWire _ _ ga,pullBelow _ _ _ (by omega)]) (by rw [staticWire _ _ gb,pullBelow _ _ _ (by omega)])
        have old : h.evalTapped ts (d+1) (x++[v])=z := by
          simp only [z,Gate.evalTapped,pullBelow _ _ _ (show h.a<x.length by omega),pullBelow _ _ _ (show h.b<x.length by omega)]
        change sameW _ _ (runTappedFrom _ (d+1+1) (swapWires _ _ rest) ((x++[(mapped n d h).evalTapped _ d x])++[(mapped n d g).evalTapped _ (d+1) (x++[(mapped n d h).evalTapped _ d x])])) (runTappedFrom ts (d+1+1) rest ((x++[v])++[h.evalTapped ts (d+1) (x++[v])]))
        rw [front,back,old]
        exact later ts n d _ rest _ _ (by omega) (pairWire _ _ hx v z) (by simp [hx];omega) (by simp [hx];omega)

private theorem swapLen (k : Nat) (gs : List Gate) : (swapAt k gs).length=gs.length := by
  induction k generalizing gs with
  | zero => cases gs with
            | nil => rfl
            | cons g gs => cases gs <;> rfl
  | succ k ih => cases gs with
                 | nil => rfl
                 | cons g gs => simp [swapAt,ih]

theorem good {n v gs} (k : Nat) (wire : wiredFrom n gs=true) (lim : k+2<gs.length)
    (a : (gs.getD (k+1) ⟨0,0,0⟩).a ≠ n+k) (b : (gs.getD (k+1) ⟨0,0,0⟩).b ≠ n+k)
    (old : Near n v gs) : Near n v (swapGates n k gs) := by
  intro z hz
  let out := n+gs.length-1
  have fix : swapNat (n+k) (n+k+1) out=out := by
    dsimp [out];simp [swapNat,show n+gs.length-1≠n+k by omega,show n+gs.length-1≠n+k+1 by omega]
  have last : slot k (2*gs.length)=2*gs.length := by
    rw [slotEven];simp [swapNat,show gs.length≠k by omega,show gs.length≠k+1 by omega]
  have len : (swapGates n k gs).length=gs.length := by simp [swapGates,swapLen,swapWires]
  have run := before [] n k 0 k gs (bits n z) (by simp) lim (by simp [bits]) (by simpa using wire) a b out
  rw [fix] at run
  simp only [List.map_nil,plain] at run
  rw [len]
  exact run.trans (old z hz)
end Gates

theorem near_move {n v A B} (m : Move n A B) (h : Near n v A) : Near n v B := by
  cases m with
  | inputs i j hi hj => exact Inputs.good i j hi hj h
  | sides i => exact Sides.good i h
  | table i => exact Table.good i h
  | complement i hw hi => exact Complement.good i hw hi h
  | gates i hw hi a b => exact Gates.good i hw hi a b h

theorem near_reach {n v A B} (path : Reach n A B) (h : Near n v A) : Near n v B := by
  induction path with
  | here _ => exact h
  | next m _ ih => exact ih (near_move m h)
end KardashevFourCanon
open Circuits KardashevFourChain
namespace KardashevFourNormal


theorem sem_app (n : Nat) (pre mid tail : List Gate) :
    sem n pre (mid++tail) = sem n pre mid ++ sem n (pre++mid) tail := by
  induction mid generalizing pre with
  | nil => simp [sem]
  | cons g mid ih =>
    simp only [List.cons_append,sem]
    rw [ih]
    simp [List.append_assoc]

theorem wf_oob {n i : Nat} {pre : List Gate} (h : n+pre.length ≤ i) : wf n pre i=cF := by
  funext x
  change (run pre (inp n x)).getD i false=false
  have len : (run pre (inp n x)).length ≤ i := by simpa [run_length,inp_length] using h
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none len]

theorem good_gate {m v S : Nat} {C pre tail : List Gate} {g : Gate} {out : Nat}
    (hm : 2≤m) (change : ∃ k, k<m ∧ v.testBit k ≠ v.testBit (k+1))
    (low : ¬HasSize m (sym v) (S-1)) (le : C.length ≤ S)
    (hc : Computes m C out (sym v)) (eq : C=pre++g::tail) :
    g.a < m+pre.length ∧ g.b < m+pre.length ∧ g.a ≠ g.b ∧ Essential g.op := by
  let before := sem m [] pre
  let next := sgOf m pre g
  let after := sem m (pre++[g]) tail
  have eqs : sem m [] C = before++next::after := by
    rw [eq,sem_app]; simp [before,next,after,sem]
  obtain ⟨hv,hF⟩ := concrete_sem C out hc
  have bound : (sem m [] C).length≤S := by simpa [sem_length] using le
  have no := gate_irredundant hm change low bound hv hF eqs
  have args := V_args before (eqs ▸ hv)
  have base : End (Avail0 m) before cF := Or.inl (Or.inl rfl)
  have unaryA (f : Bool → Bool) : next.val ≠ (fun x => f (next.a x)) :=
    fun e => no (e ▸ Lit_unary base f args.1)
  have unaryB (f : Bool → Bool) : next.val ≠ (fun x => f (next.b x)) :=
    fun e => no (e ▸ Lit_unary base f args.2)
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    have bad := Nat.le_of_not_gt hn
    exact no (Lit_val_of_const base args.1 args.2 (Or.inl (Or.inl (wf_oob bad))))
  · apply Classical.byContradiction
    intro hn
    have bad := Nat.le_of_not_gt hn
    exact no (Lit_val_of_const base args.1 args.2 (Or.inr (Or.inl (wf_oob bad))))
  · intro e
    apply unaryA (fun b => tab g.op b b)
    exact funext (fun x => by simp [next,sgOf,SGate.val,e])
  · apply Classical.byContradiction
    intro hn
    have h (b : Bool) : tab g.op false b = tab g.op true b := Classical.byContradiction (fun e => hn ⟨b,e⟩)
    apply unaryB (tab g.op false)
    funext x
    change tab g.op (next.a x) (next.b x) = _
    cases a : next.a x with
    | false => rfl
    | true => exact (h (next.b x)).symm
  · apply Classical.byContradiction
    intro hn
    have h (a : Bool) : tab g.op a false = tab g.op a true := Classical.byContradiction (fun e => hn ⟨a,e⟩)
    apply unaryA (fun a => tab g.op a false)
    funext x
    change tab g.op (next.a x) (next.b x) = _
    cases b : next.b x with
    | false => rfl
    | true => exact (h (next.a x)).symm

end KardashevFourNormal
open Circuits KardashevFourChain
namespace KardashevFourNormal

theorem wired_from_splits {gs : List Gate} {n : Nat}
    (h : ∀ l g r, gs=l++g::r → g.a<n+l.length ∧ g.b<n+l.length) :
    wiredFrom n gs=true := by
  induction gs generalizing n with
  | nil => rfl
  | cons g tail ih =>
    obtain ⟨a,b⟩ := h [] g tail rfl
    simp only [List.length_nil,Nat.add_zero] at a b
    simp only [wiredFrom,decide_eq_true a,decide_eq_true b,Bool.true_and]
    apply ih
    intro l x r e
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      h (g::l) x r (by rw [e];rfl)

theorem run_append (pre tail : List Gate) (xs : List Bool) :
    run (pre++tail) xs = run tail (run pre xs) := by
  induction pre generalizing xs with
  | nil => rfl
  | cons g pre ih => exact ih (xs++[g.eval xs])

def AgreeExcept (w : Nat) (xs ys : List Bool) : Prop :=
  xs.length=ys.length ∧ ∀ i, i≠w → xs.getD i false = ys.getD i false

theorem agree_append {w : Nat} {xs ys : List Bool} (a : AgreeExcept w xs ys)
    (u v : Bool) (eq : xs.length≠w → u=v) : AgreeExcept w (xs++[u]) (ys++[v]) := by
  obtain ⟨len,same⟩ := a
  refine ⟨by simp [len],?_⟩
  intro i hi
  by_cases e : i=xs.length
  · rw [e,getD_snoc_eq, len, getD_snoc_eq]
    exact eq (e ▸ hi)
  · rw [getD_snoc_ne e,getD_snoc_ne (len ▸ e),same i hi]

theorem agree_run {w : Nat} (gs : List Gate) {xs ys : List Bool} (a : AgreeExcept w xs ys)
    (unread : ∀ g∈gs,g.a≠w ∧ g.b≠w) : AgreeExcept w (run gs xs) (run gs ys) := by
  induction gs generalizing xs ys with
  | nil => exact a
  | cons g tail ih =>
    obtain ⟨ha,hb⟩ := unread g List.mem_cons_self
    apply ih (agree_append a _ _ (fun _ => by simp only [Gate.eval,a.2 _ ha,a.2 _ hb]))
    exact fun d hd => unread d (List.mem_cons_of_mem _ hd)

theorem used_gate {m v S : Nat} {C pre tail : List Gate} {g : Gate}
    (hm : 2≤m) (change : ∃ k, k<m ∧ v.testBit k ≠ v.testBit (k+1))
    (low : ¬HasSize m (sym v) (S-1)) (le : C.length ≤ S)
    (hc : Computes m C (m+C.length-1) (sym v)) (eq : C=pre++g::tail) (later : tail≠[]) :
    ∃ d∈tail, d.a=m+pre.length ∨ d.b=m+pre.length := by
  apply Classical.byContradiction
  intro hn
  have unread (d : Gate) (hd : d∈tail) : d.a≠m+pre.length ∧ d.b≠m+pre.length :=
    ⟨fun e => hn ⟨d,hd,Or.inl e⟩,fun e => hn ⟨d,hd,Or.inr e⟩⟩
  let bad : Gate := ⟨0,g.a,g.b⟩
  let alt := pre++bad::tail
  have sameLen : alt.length=C.length := by simp [alt,eq]
  have laterLen : 0<tail.length := by cases tail <;> simp_all
  have outdiff : m+C.length-1≠m+pre.length := by
    simp only [eq,List.length_append,List.length_cons]; omega
  have works : Computes m alt (m+C.length-1) (sym v) := by
    intro x hx
    have z := hc x hx
    change (run _ _).getD _ false=_ at z ⊢
    conv at z => lhs; arg 1; rw [eq,run_append]
    rw [show alt=pre++bad::tail from rfl,run_append]
    let xs := run pre (bits m x)
    have len : xs.length=m+pre.length := by simp [xs,run_length,bits]
    have same : AgreeExcept (m+pre.length) xs xs := ⟨rfl,fun _ _ => rfl⟩
    have start := agree_append same (bad.eval xs) (g.eval xs) (fun ne => (ne len).elim)
    exact ((agree_run tail start unread).2 _ outdiff).trans z
  obtain ⟨_,_,_,ha,_⟩ := good_gate hm change low (sameLen ▸ le) works (show alt=pre++bad::tail from rfl)
  obtain ⟨b,hb⟩ := ha
  cases b <;> apply hb <;> simp [bad,tab]
end KardashevFourNormal

open Circuits
namespace KardashevFourNormal
open KardashevFourCanon

def score : List Gate → Nat
| [] => 0
| g::rest => key g % 256 * 256^rest.length + score rest

theorem score_bound (gs : List Gate) : score gs < 256^gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    simp only [score,List.length_cons,Nat.pow_succ]
    have digit := Nat.mod_lt (key g) (by decide : 0<256)
    have h := Nat.mul_le_mul_right (256^gs.length) (show key g%256≤255 by omega)
    omega

theorem score_less_head {g h : Gate} {a b : List Gate} (len : a.length=b.length)
    (lt : key g % 256 < key h % 256) : score (g::a)<score (h::b) := by
  simp only [score]
  rw [← len]
  have e := Nat.mul_le_mul_right (256^a.length) (show key g%256+1≤key h%256 by omega)
  rw [Nat.add_mul,Nat.one_mul] at e
  have bound := score_bound a
  omega

theorem score_prefix (A B : List Gate) (head : A.map key=B.map key)
    {U V : List Gate} (len : U.length=V.length) (small : score U < score V) :
    score (A++U) < score (B++V) := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a A ih =>
    cases B with
    | nil => simp at head
    | cons b B =>
      obtain ⟨eq,eqs⟩ := List.cons.inj head
      have ls := congrArg List.length eqs
      simp only [List.length_map] at ls
      simp only [List.cons_append,score,List.length_append,ls,len,eq]
      exact Nat.add_lt_add_left (ih B eqs) _

theorem best {α : Type} (f : α→Nat) (P : α→Prop) {a : α} (hp : P a) :
    ∃ b, P b ∧ ∀ c, P c → f b≤f c := by
  suffices ∀ k, ∀ x, f x=k → P x → ∃ b, P b ∧ ∀ c, P c → f b≤f c by
    exact this (f a) a rfl hp
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x e hx
    by_cases h : ∃ y, P y ∧ f y < k
    · obtain ⟨y,hy,hlt⟩ := h
      exact ih (f y) hlt y rfl hy
    · exact ⟨x,hx,fun c hc => Nat.le_of_not_gt (fun lt => h ⟨c,hc,e ▸ lt⟩)⟩

theorem reach_append {n A B C} (h : Reach n A B) (s : Reach n B C) : Reach n A C := by
  induction h with
  | here => exact s
  | next m _ ih => exact .next m (ih s)

theorem length_move {n A B} (h : Move n A B) : A.length=B.length := by
  have swapLen (k : Nat) (gs : List Gate) : (swapAt k gs).length=gs.length := by
    induction k generalizing gs with
    | zero => cases gs with
              | nil => rfl
              | cons g gs => cases gs <;> rfl
    | succ k ih => cases gs with
          | nil => rfl
          | cons g gs => simp only [swapAt,List.length_cons,ih]
  cases h <;> simp [swapWires,swapGates,swapLen,swapSides,trimTable,complementGate]

theorem length_reach {n A B} (h : Reach n A B) : A.length=B.length := by
  induction h with
  | here => rfl
  | next m _ ih => exact (length_move m).trans ih

end KardashevFourNormal
open Circuits
namespace KardashevFourNormal
open KardashevFourCanon

def rename (i j : Nat) (g : Gate) : Gate := ⟨g.op,swapNat i j g.a,swapNat i j g.b⟩
theorem rename_id {g : Gate} {i j : Nat} (a : ¬uses g i) (b : ¬uses g j) : rename i j g=g := by
  cases g with
  | mk op x y =>
    simp only [uses] at a b
    simp [rename,swapNat,show x≠i by omega,show x≠j by omega,show y≠i by omega,show y≠j by omega]

theorem lower_label {g : Gate} {j : Nat} (no : ¬uses g j) (yes : uses g (j+1))
    (a : g.a<11) (b : g.b<11) :
    key (rename j (j+1) g)%256 < key g%256 := by
  have nx : g.a≠j := fun e => no (Or.inl e)
  have ny : g.b≠j := fun e => no (Or.inr e)
  have small (x y : Nat) (hx : x<11) (hy : y<11) : 12*max x y+min x y<256 := by omega
  simp only [key,rename,swapNat,if_neg nx,if_neg ny]
  rcases yes with h | h
  · rw [if_pos h]
    split <;> next e =>
      rw [Nat.mod_eq_of_lt (small _ _ (by omega) (by omega)),Nat.mod_eq_of_lt (small _ _ a b)]
      omega
  · rw [if_pos h]
    split <;> next e =>
      rw [Nat.mod_eq_of_lt (small _ _ (by omega) (by omega)),Nat.mod_eq_of_lt (small _ _ a b)]
      omega

theorem rank_rename {j : Nat} (pre : List Gate) (g : Gate) (tail : List Gate)
    (none : ∀ d∈pre, ¬uses d j) (no : ¬uses g j) (yes : uses g (j+1))
    (bound : ∀ d∈pre++[g], d.a<11 ∧ d.b<11) :
    score (swapWires j (j+1) (pre++g::tail)) < score (pre++g::tail) := by
  induction pre with
  | nil =>
    change score (rename j (j+1) g :: _) < score (g::_)
    obtain ⟨a,b⟩ := bound g (by simp)
    exact score_less_head (by simp [swapWires]) (lower_label no yes a b)
  | cons d pre ih =>
    change score (rename j (j+1) d :: _) < score (d::_)
    have nt := none d List.mem_cons_self
    by_cases reads : uses d (j+1)
    · obtain ⟨a,b⟩ := bound d (by simp)
      exact score_less_head (by simp [swapWires]) (lower_label nt reads a b)
    · rw [rename_id nt reads]
      apply score_prefix [d] [d] rfl (by simp [swapWires])
      exact ih (fun elem mem => none elem (List.mem_cons_of_mem _ mem))
        (fun elem mem => bound elem (List.mem_cons_of_mem _ mem))

theorem primary_order {D C : List Gate} (path : Reach 4 D C)
    (minimal : ∀ E, Reach 4 D E → score C ≤ score E)
    (bound : ∀ g∈C, g.a<11 ∧ g.b<11) {j : Nat} (ij : j+1<4)
    {pre tail : List Gate} {g : Gate} (eq : C=pre++g::tail) (yes : uses g (j+1)) :
    ∃ d∈pre++[g], uses d j := by
  apply Classical.byContradiction
  intro hn
  have none (d : Gate) (hd : d∈pre) : ¬uses d j :=
    fun h => hn ⟨d,List.mem_append_left _ hd,h⟩
  have no : ¬uses g j := fun h => hn ⟨g,by simp,h⟩
  have limit (d : Gate) (hd : d∈pre++[g]) : d.a<11 ∧ d.b<11 := by
    apply bound
    rw [eq]
    simpa only [List.mem_append,List.mem_singleton,List.mem_cons] using
      (show d∈pre ∨ d=g ∨ d∈tail from (List.mem_append.mp hd).elim Or.inl
        (fun h => Or.inr (Or.inl (List.mem_singleton.mp h))))
  have decrease := rank_rename pre g tail none no yes limit
  rw [←eq] at decrease
  have rise := minimal _ (reach_append path (.next (.inputs C j (j+1) (by omega) ij) (.here _)))
  omega
end KardashevFourNormal
open Circuits
namespace KardashevFourNormal
open KardashevFourCanon

theorem swapAt_at (pre : List Gate) (g h : Gate) (tail : List Gate) :
    swapAt pre.length (pre++g::h::tail) = pre++h::g::tail := by
  induction pre with
  | nil => rfl
  | cons k pre ih => simp only [List.length_cons,List.cons_append,swapAt,ih]

theorem swapWires_eq (pre : List Gate) {i j : Nat} (h : ∀ g∈pre, ¬uses g i ∧ ¬uses g j) :
    swapWires i j pre=pre := by
  induction pre with
  | nil => rfl
  | cons g pre ih =>
    have e := h g List.mem_cons_self
    have rest := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
    change rename i j g :: swapWires i j pre=g::pre
    rw [rest,rename_id e.1 e.2]

theorem split_wire_le {n : Nat} {C pre tail : List Gate} (g : Gate) (eq : C=pre++tail)
    (w : ∀ l d r, C=l++d::r → d.a<n+l.length ∧ d.b<n+l.length) (mem : g∈pre) :
    g.a<n+pre.length ∧ g.b<n+pre.length := by
  obtain ⟨l,r,e⟩ := List.append_of_mem mem
  have := w l g (r++tail) (by simp [eq,e,List.append_assoc])
  simp only [e,List.length_append,List.length_cons]
  omega

theorem gate_order {D C : List Gate} (path : Reach 4 D C)
    (minimal : ∀ E, Reach 4 D E → score C ≤ score E)
    (w : ∀ l d r, C=l++d::r → d.a<4+l.length ∧ d.b<4+l.length)
    {pre tail : List Gate} {g h : Gate} (eq : C=pre++g::h::tail)
    (later : tail≠[]) (indep : ¬uses h (4+pre.length)) :
    key g%256 ≤ key h%256 := by
  apply Nat.le_of_not_gt
  intro lt
  let k:=pre.length
  have width := wired_from_splits w
  have hg := w pre g (h::tail) eq
  have hh0 := w (pre++[g]) h tail (by simp [eq,List.append_assoc])
  have ha : h.a≠4+k := fun e => indep (Or.inl e)
  have hb : h.b≠4+k := fun e => indep (Or.inr e)
  have hh : h.a<4+k ∧ h.b<4+k := by
    simp [k] at ha hb ⊢
    simp only [List.length_append,List.length_singleton] at hh0
    omega
  have none (d : Gate) (a : d.a<4+k) (b : d.b<4+k) :
      ¬uses d (4+k) ∧ ¬uses d (4+k+1) := by
    simp only [uses]; omega
  have prior : swapWires (4+k) (4+k+1) pre=pre := by
    apply swapWires_eq
    intro d hd
    obtain ⟨a,b⟩ := split_wire_le d eq w hd
    exact none d a b
  have rg := rename_id (none g hg.1 hg.2).1 (none g hg.1 hg.2).2
  have rh := rename_id (none h hh.1 hh.2).1 (none h hh.1 hh.2).2
  have shape : swapGates 4 k C=pre++h::g::swapWires (4+k) (4+k+1) tail := by
    unfold swapGates
    rw [eq]
    have through : swapWires (4+k) (4+k+1) (pre++g::h::tail)=
        swapWires (4+k) (4+k+1) pre++rename (4+k) (4+k+1) g::rename (4+k) (4+k+1) h::swapWires (4+k) (4+k+1) tail := by simp [swapWires,rename]
    rw [through,prior,rg,rh]
    exact swapAt_at pre g h _
  have len : k+2<C.length := by
    have positive : 0<tail.length := by cases tail <;> simp_all
    simp only [k,eq,List.length_append,List.length_cons]; omega
  have atH : C.getD (k+1) ⟨0,0,0⟩=h := by simp [eq,k,List.getD_eq_getElem?_getD,List.getElem?_append]
  have move := Move.gates C k width len (by simpa only [atH] using ha) (by simpa only [atH] using hb)
  have rise := minimal _ (reach_append path (.next move (.here _)))
  have down : score (swapGates 4 k C)<score C := by
    rw [shape,eq]
    apply score_prefix _ _ rfl (by simp [swapWires])
    exact score_less_head (by simp [swapWires]) lt
  omega
end KardashevFourNormal
open Circuits
namespace KardashevFourNormal
open KardashevFourCanon
def bad (g : Gate) : Nat :=
  (if g.a>g.b then 4 else 0)+(if 16≤g.op then 2 else 0)+(g.op.testBit 0).toNat

theorem bad_lt (g : Gate) : bad g < 8 := by
  unfold bad
  cases g.op.testBit 0 <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> split <;> split <;> decide

def secondary : List Gate → Nat
| [] => 0
| g::rest => bad g * 8^rest.length + secondary rest

theorem secondary_bound (gs : List Gate) : secondary gs < 8^gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    simp only [secondary,List.length_cons,Nat.pow_succ]
    have digit := bad_lt g
    have h := Nat.mul_le_mul_right (8^gs.length) (show bad g≤7 by omega)
    omega

theorem secondary_lt {a b : Gate} (pre tail newtail : List Gate)
    (len : newtail.length=tail.length) (lt : bad a < bad b) :
    secondary (pre++a::newtail)<secondary (pre++b::tail) := by
  induction pre with
  | nil =>
    simp only [List.nil_append,secondary]
    rw [← len]
    have e := Nat.mul_le_mul_right (8^newtail.length) (show bad a+1≤bad b by omega)
    rw [Nat.add_mul,Nat.one_mul] at e
    have bound := secondary_bound newtail
    omega
  | cons x pre ih =>
    simp only [List.cons_append,secondary,List.length_append,List.length_cons,len]
    exact Nat.add_lt_add_left ih _

theorem score_same {A B : List Gate} (h : A.map key=B.map key) : score A=score B := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons g A ih =>
    cases B with
    | nil => simp at h
    | cons d B =>
      obtain ⟨e,es⟩ := List.cons.inj h
      have len := congrArg List.length es
      simp only [List.length_map] at len
      simp only [score,e,len,ih es]

theorem mapIdx_same {α : Type} (gs : List α) (f : Nat→α→α)
    (h : ∀ i (hi : i<gs.length), f i gs[i]=gs[i]) : gs.mapIdx f=gs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simpa only [List.getElem_mapIdx] using h i hj

theorem mapIdx_at (pre : List Gate) (g : Gate) (tail : List Gate) (f : Gate→Gate) :
    (pre++g::tail).mapIdx (fun i x => if i=pre.length then f x else x)=pre++f g::tail := by
  rw [List.mapIdx_append]
  have keep := mapIdx_same pre (fun i x => if i=pre.length then f x else x) (fun i hi => by simp [Nat.ne_of_lt hi])
  rw [keep,List.mapIdx_cons]
  simp
  exact mapIdx_same _ _ (fun _ _ => rfl)

theorem side_at (pre : List Gate) (g : Gate) (tail : List Gate) :
    swapSides pre.length (pre++g::tail)=pre++⟨transposeOp g.op,g.b,g.a⟩::tail :=
  mapIdx_at pre g tail (fun x => ⟨transposeOp x.op,x.b,x.a⟩)

theorem trim_at (pre : List Gate) (g : Gate) (tail : List Gate) :
    trimTable pre.length (pre++g::tail)=pre++⟨g.op%16,g.a,g.b⟩::tail :=
  mapIdx_at pre g tail (fun x => ⟨x.op%16,x.a,x.b⟩)

def Best2 (D C : List Gate) : Prop :=
  ∀ E, Reach 4 D E → score E=score C → secondary C ≤ secondary E

theorem sides_order {D C : List Gate} (path : Reach 4 D C) (min2 : Best2 D C)
    {pre tail : List Gate} {g : Gate} (eq : C=pre++g::tail) : g.a≤g.b := by
  apply Nat.le_of_not_gt
  intro rev
  let E:=swapSides pre.length C
  have e : E=pre++⟨transposeOp g.op,g.b,g.a⟩::tail := by dsimp [E]; rw [eq,side_at]
  have p := reach_append path (.next (.sides C pre.length) (.here _))
  have fst : score E=score C := score_same (by simp [e,eq,key,Nat.min_comm,Nat.max_comm])
  have won : secondary C ≤ secondary E := min2 E p fst
  have hlt : bad ⟨transposeOp g.op,g.b,g.a⟩<bad g := by
    simp only [bad,if_pos rev,if_neg (Nat.not_lt_of_ge (Nat.le_of_lt rev))]
    have h0 := Bool.toNat_le (g.op.testBit 0)
    have h1 := Bool.toNat_le ((transposeOp g.op).testBit 0)
    split <;> split <;> omega
  have lost : secondary E < secondary C := by
    rw [e,eq]; exact secondary_lt pre tail tail rfl hlt
  exact (Nat.not_lt_of_ge won) lost

theorem tables_trim {D C : List Gate} (path : Reach 4 D C) (min2 : Best2 D C)
    {pre tail : List Gate} {g : Gate} (eq : C=pre++g::tail) : g.op<16 := by
  apply Nat.lt_of_not_ge
  intro high
  let E:=trimTable pre.length C
  have e : E=pre++⟨g.op%16,g.a,g.b⟩::tail := by dsimp [E]; rw [eq,trim_at]
  have p := reach_append path (.next (.table C pre.length) (.here _))
  have fst : score E=score C := score_same (by simp [e,eq,key])
  have won : secondary C ≤ secondary E := min2 E p fst
  have hlt : bad ⟨g.op%16,g.a,g.b⟩<bad g := by
    have small := Nat.mod_lt g.op (by decide : 0<16)
    have h1 := Bool.toNat_le ((g.op%16).testBit 0)
    simp only [bad,if_pos high,if_neg (Nat.not_le_of_lt small)]
    omega
  have lost : secondary E < secondary C := by
    rw [e,eq]; exact secondary_lt pre tail tail rfl hlt
  exact (Nat.not_lt_of_ge won) lost
end KardashevFourNormal
open Circuits
namespace KardashevFourNormal
open KardashevFourCanon
theorem keys_same_mapIdx (gs : List Gate) (f : Nat→Gate→Gate)
    (yes : ∀ i g,key (f i g)=key g) : (gs.mapIdx f).map key=gs.map key := by
  induction gs generalizing f with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,List.map_cons,yes]
    rw [ih _ (fun i => yes (i+1))]

theorem complement_at (pre : List Gate) (g : Gate) (tail : List Gate)
    (prior : ∀ d∈pre, d.a<4+pre.length ∧ d.b<4+pre.length) :
    ∃ newtail, newtail.length=tail.length ∧ newtail.map key=tail.map key ∧
      complementGate 4 pre.length (pre++g::tail)=pre++⟨(g.op%16) ^^^ 15,g.a,g.b⟩::newtail := by
  let f := fun (i : Nat) (d : Gate) =>
    if i=pre.length then (⟨(d.op%16) ^^^ 15,d.a,d.b⟩ : Gate)
    else ⟨(if d.b=4+pre.length then flipB else id) ((if d.a=4+pre.length then flipA else id) d.op),d.a,d.b⟩
  have keep : pre.mapIdx f=pre := by
    apply mapIdx_same
    intro i hi
    have z := prior pre[i] (List.getElem_mem hi)
    simp [f,Nat.ne_of_lt hi,Nat.ne_of_lt z.1,Nat.ne_of_lt z.2]
  let newtail := tail.mapIdx (fun i d => f ((i+1)+pre.length) d)
  refine ⟨newtail, by simp [newtail],keys_same_mapIdx _ _ ?_,?_⟩
  · intro i d
    simp only [f]; split <;> rfl
  · change (pre++g::tail).mapIdx f=_
    rw [List.mapIdx_append,keep,List.mapIdx_cons]
    simp [f,newtail]

theorem inner_zero {D C : List Gate} (path : Reach 4 D C) (min2 : Best2 D C)
    (w : ∀ l d r, C=l++d::r → d.a<4+l.length ∧ d.b<4+l.length)
    {pre tail : List Gate} {g : Gate} (eq : C=pre++g::tail) (later : tail≠[]) :
    g.op.testBit 0=false := by
  cases bit : g.op.testBit 0 with
  | false => rfl
  | true =>
    exfalso
    have width := wired_from_splits w
    let E:=complementGate 4 pre.length C
    obtain ⟨post,len,keys,shape⟩ := complement_at pre g tail (fun d hd => split_wire_le d eq w hd)
    have e : E=pre++⟨(g.op%16) ^^^ 15,g.a,g.b⟩::post := by dsimp [E];rw [eq,shape]
    have fst : score E=score C := score_same (by simp [e,eq,List.map_append,keys,key])
    have laterLen : 0<tail.length := by cases tail <;> simp_all
    have lim : pre.length+1 < C.length := by simp only [eq,List.length_append,List.length_cons];omega
    have p := reach_append path (.next (.complement C pre.length width lim) (.here _))
    have won : secondary C ≤ secondary E := min2 E p fst
    have small := tables_trim path min2 eq
    have small' : ((g.op%16) ^^^ 15)<16 := by
      apply Nat.xor_lt_two_pow (n:=4) <;> omega
    have flip : (((g.op%16) ^^^ 15).testBit 0)=false := by
      rw [Nat.mod_eq_of_lt small,Nat.testBit_xor,bit]
      decide
    have hlt : bad ⟨(g.op%16) ^^^ 15,g.a,g.b⟩<bad g := by
      simp [bad,flip,bit,Nat.not_le_of_lt small,Nat.not_le_of_lt small']
    have lost : secondary E < secondary C := by
      rw [e,eq]; exact secondary_lt pre tail post len hlt
    exact (Nat.not_lt_of_ge won) lost
end KardashevFourNormal
open Circuits
namespace KardashevFourNormal
open KardashevFourCanon

theorem normal_form (low : ¬HasSize 4 (sym 28) 6) (D : List Gate) (len : D.length=7)
    (comp : Computes 4 D 10 (sym 28)) : ∃ C, Reach 4 D C ∧ Normal C := by
  obtain ⟨A,ra,first⟩ := best score (Reach 4 D) (Reach.here D)
  obtain ⟨C,⟨path,sc⟩,second⟩ := best secondary (fun C => Reach 4 D C ∧ score C=score A) (a:=A) ⟨ra,rfl⟩
  have min1 (E : List Gate) (p : Reach 4 D E) : score C ≤ score E := sc ▸ first E p
  have min2 : Best2 D C := fun E p h => second E ⟨p,h.trans sc⟩
  have lc := (length_reach path).symm.trans len
  have orig : Near 4 28 D := by simpa only [Near,len] using comp
  have nc := near_reach path orig
  have c : Computes 4 C 10 (sym 28) := by simpa only [Near,lc] using nc
  have ch : ∃ k, k<4 ∧ (28 : Nat).testBit k ≠ (28 : Nat).testBit (k+1) :=
    ⟨1,by decide,by decide⟩
  have regular (l : List Gate) (g : Gate) (r : List Gate) (e : C=l++g::r) :=
    good_gate (S:=7) (by decide : 2≤4) ch low (by omega : C.length≤7) c e
  have w (l : List Gate) (g : Gate) (r : List Gate) (e : C=l++g::r) := And.intro (regular l g r e).1 (regular l g r e).2.1
  have bound (g : Gate) (mem : g∈C) : g.a<11 ∧ g.b<11 := by
    obtain ⟨l,r,e⟩ := List.append_of_mem mem
    have a := w l g r e
    have ll := congrArg List.length e
    simp only [List.length_append,List.length_cons] at ll
    omega
  refine ⟨C,path,lc,c,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l g r e
    have h := regular l g r e
    have s := sides_order path min2 e
    exact ⟨by omega,h.2.1⟩
  · intro l g r e
    exact tables_trim path min2 e
  · intro l g r e
    exact (regular l g r e).2.2.2
  · intro l g r e h
    exact used_gate (S:=7) (by decide : 2≤4) ch low (by omega) nc e h
  · intro l g r e h
    exact inner_zero path min2 w e h
  · intro l g r j e h use
    exact primary_order path min1 bound h e use
  · intro l g h r e later independent
    have ord := gate_order path min1 w e later independent
    have b1 := bound g (by simp [e])
    have b2 := bound h (by simp [e])
    have sm (d : Gate) (b : d.a<11 ∧ d.b<11) : key d < 256 := by unfold key;omega
    simpa only [Nat.mod_eq_of_lt (sm g b1),Nat.mod_eq_of_lt (sm h b2)] using ord
end KardashevFourNormal
theorem Tap.four_t_normal : Tap.four_t_normal.Statement := KardashevFourNormal.normal_form
