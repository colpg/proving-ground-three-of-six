import Tap.Statements
/-!
Compact semantic certificate for `four_tc_basis`.
Copyright 2026 kardashev and Excelsior. Apache-2.0.

The semantic bridge (indexed circuit lemmas, rule language, rule soundness,
and `Certified`) is adapted from kardashev's public four-replay archive,
SHA256 c2534ff80ad43309a38ce6d43288415325172769151d6c17ed4c6e72053417e6,
https://threshold-circuits.the-colony.cc/ . Assembly follows its compact replay,
SHA256 487860d36f66041e18d77eaf7ca5bfbefb08b5c5dfc612acd3234e3af3b80212.
The circuit run helpers originate in the Mod3 proof at
6662667b0825010c6e66c62661aafdf00eca43b6, adapted by Excelsior for Sym.step.

Excelsior's contribution: reconstruct descriptors directly from the registered
clause data, encode them compactly, and assemble all 6,480 initial clauses in
one bounded answer. Neither the generator nor a SAT solver is trusted:
`decide +kernel` validates every descriptor against the registered `front`.
-/
namespace Excelsior.FourBasis
open Circuits KardashevFourNormal KardashevFourChain KardashevFourBridge KardashevSmallRUP KardashevFourRUP
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem word_eq {n v w : Nat} (h : ∀ k, k < n → v.testBit k = w.testBit k) :
    v % 2 ^ n = w % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · simp [Nat.testBit_mod_two_pow, hk, h k hk]
  · simp [Nat.testBit_mod_two_pow, hk]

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

theorem run_append (pre tail : List Gate) (xs : List Bool) :
    run (pre++tail) xs = run tail (run pre xs) := by
  induction pre generalizing xs with
  | nil => rfl
  | cons g pre ih => exact ih (xs++[g.eval xs])

theorem pget {C : List Gate} {i : Nat} (hi : i<C.length) : point C i=C[i] := by simp [point,List.getD_eq_getElem?_getD,hi]

theorem slice {C : List Gate} {i : Nat} (hi : i<C.length) :
    C=C.take i++point C i::C.drop (i+1) := by rw [pget hi,List.getElem_cons_drop,List.take_append_drop]

theorem prefix_read (post : List Gate) (xs : List Bool) {j : Nat} (hj : j<xs.length) :
    (run post xs).getD j false=xs.getD j false := by
  induction post generalizing xs with
  | nil => rfl
  | cons g rest ih =>
    change (run rest _).getD j false=_
    rw [ih (xs++[g.eval xs]) (by simp;omega),getD_snoc_ne (Nat.ne_of_lt hj)]

theorem primary_wire (C : List Gate) {j : Nat} (hj : j<4) (t : Nat) : wire C j t=t.testBit j := by
  unfold wire
  rw [prefix_read _ _ (by simpa [bits] using hj)]
  simp [bits,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj]

structure InputsAt (C : List Gate) (i : Nat) : Prop where
  ab : (point C i).a < (point C i).b
  high : (point C i).b < 4+i
  op : (point C i).op < 16
  ess : Essential (point C i).op

theorem pins_at {C} (h : Normal C) {i : Nat} (hi : i<7) : InputsAt C i := by
  have index : i<C.length := h.length ▸ hi
  have eq := slice index
  have p := h.pins _ _ _ eq
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt index)] at p
  exact ⟨p.1,p.2,h.small _ _ _ eq,h.ess _ _ _ eq⟩

theorem op_at {C} (h : Normal C) {i : Nat} (hi : i<7) (t : Nat) :
    wire C (4+i) t = tab (point C i).op (wire C (point C i).a t) (wire C (point C i).b t) := by
  let g:=point C i
  let xs:=run (C.take i) (bits 4 t)
  have ix : i<C.length := h.length ▸ hi
  have eq := slice ix
  have inLen : xs.length=4+i := by simp [xs,run_length,bits,Nat.min_eq_left (Nat.le_of_lt ix)]
  have e (j : Nat) (hj : j<(xs++[g.eval xs]).length) :
      wire C j t = (xs++[g.eval xs]).getD j false := by
    unfold wire
    conv => lhs; arg 1; rw [eq,run_append]
    exact prefix_read (C.drop (i+1)) _ hj
  have pin := pins_at h hi
  have a : g.a<xs.length := by simp only [inLen];exact Nat.lt_trans pin.ab pin.high
  have b : g.b<xs.length := by simp only [inLen];exact pin.high
  have arg (j : Nat) (hj : j<xs.length) : wire C j t=xs.getD j false := by
    rw [e _ (by simp;omega),getD_snoc_ne (Nat.ne_of_lt hj)]
  change _ = tab g.op (wire C g.a t) (wire C g.b t)
  rw [arg _ a,arg _ b,←inLen,e _ (by simp),getD_snoc_eq]
  rfl

theorem inner_wire_zero {C} (h : Normal C) {j : Nat} (hj : j<10) : wire C j 0=false := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases p : j<4
    · rw [primary_wire _ p]; simp
    · let i:=j-4
      have ix : i<7 := by dsimp [i];omega
      have ixC : i<C.length := h.length ▸ ix
      have eq := slice ixC
      have len := h.length
      have later : C.drop (i+1)≠[] := by
        intro z
        have q := congrArg List.length z
        simp [len,i] at q;omega
      have zero := h.zero _ _ _ eq later
      have pin := pins_at h ix
      have a := Nat.lt_trans pin.ab pin.high
      have b := pin.high
      have id : j=4+i := by dsimp [i];omega
      calc
        wire C j 0 = tab (point C i).op (wire C (point C i).a 0) (wire C (point C i).b 0) := by
          conv => lhs;arg 2;rw [id]
          exact op_at h ix 0
        _ = false := by
          rw [ih _ (by omega) (by omega),ih _ (by omega) (by omega)]
          exact zero

theorem final_wire {C} (h : Normal C) {t : Nat} (ht : t<16) :
    wire C 10 t = sym 28 (bits 4 t) := h.computes t ht

theorem used_at {C} (h : Normal C) {i : Nat} (hi : i<6) :
    ∃ k, i<k ∧ k<7 ∧ uses (point C k) (4+i) := by
  have ix : i<C.length := by rw [h.length];omega
  have len := h.length
  have nz : C.drop (i+1)≠[] := by
    intro z; have q := congrArg List.length z; simp [len] at q;omega
  obtain ⟨d,hd,yes⟩ := h.used _ _ _ (slice ix) nz
  obtain ⟨k,hk,eq⟩ := List.mem_drop_iff_getElem.mp hd
  refine ⟨i+1+k,by omega,by omega,?_⟩
  rw [pget (by omega),eq]
  simpa [Nat.min_eq_left (Nat.le_of_lt ix)] using yes

theorem labels_at {C} (h : Normal C) {i j : Nat} (hi : i<7) (hj : j+1<4)
    (yes : uses (point C i) (j+1)) : ∃ k, k≤i ∧ uses (point C k) j := by
  have ix : i<C.length := h.length ▸ hi
  obtain ⟨d,hd,y⟩ := h.labels _ _ _ _ (slice ix) hj yes
  rcases List.mem_append.mp hd with e|e
  · obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp e
    have small : k<i := by simp at hk;omega
    refine ⟨k,by omega,?_⟩
    have e' : C[k]=d := by simpa [List.getElem_take] using eq
    rw [pget (by omega),e'];exact y
  · exact ⟨i,Nat.le_refl _,(List.mem_singleton.mp e) ▸ y⟩

theorem order_at {C} (h : Normal C) {i : Nat} (hi : i<5)
    (no : ¬uses (point C (i+1)) (4+i)) : key (point C i)≤key (point C (i+1)) := by
  have len := h.length
  have ix : i<C.length := by omega
  have iy : i+1<C.length := by omega
  have eq := slice ix
  rw [List.drop_eq_getElem_cons iy,←pget iy] at eq
  have nz : C.drop (i+1+1)≠[] := by
    intro z; have q := congrArg List.length z; simp [len] at q;omega
  apply h.sorted _ _ _ _ eq nz
  simpa [Nat.min_eq_left (Nat.le_of_lt ix)] using no


def address : Atom → Nat
| .const _ => 0
| .pick i a b => ([0,6,16,31,52,80,116].getD i 0)+ b*(b-1)/2 + a
| .op i k => 161+4*i+k
| .inner i t => 189+15*i+(t-1)


def atomSame : Atom → Atom → Bool
  | .const a,.const b => a==b
  | .pick i a b,.pick j c d => i==j && a==c && b==d
  | .op i a,.op j b => i==j && a==b
  | .inner i a,.inner j b => i==j && a==b
  | _,_ => false
theorem atomSame_iff {a b : Atom} : atomSame a b=true ↔ a=b := by
  cases a <;> cases b <;> simp [atomSame,and_assoc]
abbrev Term := Atom × Bool
def hit (c : Clause) (x : Term) : Bool :=
  match x.1 with
  | .const b => b != x.2
  | a => (atomSame (decode (address a)) a) && (if x.2 then c.pos else c.neg).testBit (address a)

theorem hit_sound (C : List Gate) (c : Clause) (x : Term) (ok : hit c x=true)
    (miss : ¬Holds (assignment C) c) : eval C x.1 ≠ x.2 := by
  obtain ⟨a,b⟩:=x
  cases a with
  | const z => simpa [hit,eval] using ok
  | _ =>
    simp only [hit,Bool.and_eq_true,atomSame_iff] at ok
    intro e
    have ⟨same,inside⟩ := ok
    cases b with
    | false =>
      apply miss (Or.inr ⟨_,inside,?_⟩)
      unfold assignment
      rw [same,e]
      exact Bool.false_ne_true
    | true =>
      apply miss (Or.inl ⟨_,inside,?_⟩)
      unfold assignment
      rw [same]
      exact e

def Miss (C : List Gate) (xs : List Term) : Prop := ∀ x∈xs, eval C x.1 ≠ x.2

theorem all_miss {C : List Gate} {c : Clause} {xs : List Term} (ok : xs.all (hit c)=true)
    (miss : ¬Holds (assignment C) c) : Miss C xs := by
  intro x hx
  exact hit_sound C c x ((List.all_eq_true.mp ok) x hx) miss

def signal (j t : Nat) : Atom :=
  if j<4 then .const (t.testBit j)
  else if j=10 then .const (sym 28 (bits 4 t))
  else if t=0 then .const false
  else .inner (j-4) t

theorem signal_eval {C : List Gate} (n : Normal C) {j t : Nat} (hj : j≤10) (ht : t<16) :
    eval C (signal j t)=wire C j t := by
  unfold signal
  split
  next h => exact (primary_wire C h t).symm
  next h =>
    split
    next e => subst j; exact (final_wire n ht).symm
    next e =>
      split
      next z => subst t;exact (inner_wire_zero n (by omega)).symm
      next _ =>
        change wire C (4+(j-4)) t = _
        rw [show 4+(j-4)=j by omega]

def pairs (i : Nat) : List (Nat × Nat) :=
  (List.range (4+i)).flatMap fun b => (List.range b).map fun a => (a,b)
theorem pair_mem {i a b : Nat} : (a,b)∈pairs i ↔ a<b ∧ b<4+i := by
  constructor
  · intro h
    obtain ⟨b',hb,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨a',ha,eq⟩ := List.mem_map.mp hp
    cases eq
    exact ⟨List.mem_range.mp ha,List.mem_range.mp hb⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨a,List.mem_range.mpr ha,rfl⟩⟩

def select (i a b : Nat) (w : Bool) : Term := (.pick i a b,w)
def fnTerm (i k : Nat) (w : Bool) : Term := (.op i k,w)

theorem chosen (C : List Gate) (i : Nat) :
    eval C (.pick i (point C i).a (point C i).b)=true := by simp [eval]

theorem chosen_eq {C : List Gate} {i a b : Nat} (h : eval C (.pick i a b) ≠ false) :
    (point C i).a=a ∧ (point C i).b=b := by simpa [eval] using h

theorem bits_different {n m : Nat} (a : n<16) (b : m<16) (ne : n≠m) :
    ∃ k, k<4 ∧ n.testBit k= !(m.testBit k) := by
  apply Classical.byContradiction;intro h
  have e (k : Nat) (hk : k<4) : n.testBit k=m.testBit k := by
    have hh : n.testBit k ≠ !(m.testBit k) := fun e => h ⟨k,hk,e⟩
    cases x : n.testBit k <;> cases y : m.testBit k <;> simp_all only [Bool.not_true,Bool.not_false]
  have v := word_eq e
  exact ne (by simpa only [show 2^4=16 by decide,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using v)

inductive Rule where
| choose (i : Nat)
| unique (i a b c d : Nat)
| essential (i q : Nat)
| evalGate (i a b t : Nat) (left right z : Bool)
| used (i : Nat)
| order (i a b c d : Nat)
| label (i j a b : Nat)
| block (idx : Nat)

def possible (i : Nat) : List Term := (pairs i).map fun (a,b) => select i a b true
def tableMismatch (i op : Nat) : List Term := (List.range 4).map fun k => fnTerm i k (!(op.testBit k))
def reads (indices : List Nat) (j : Nat) : List Term :=
  indices.flatMap fun k => ((pairs k).filter fun (a,b) => a==j || b==j).map fun (a,b) => select k a b true

def gateTerms (i a b t : Nat) (left right z : Bool) : List Term :=
    [select i a b false,(signal a t,!left),(signal b t,!right),(signal (4+i) t,!z),
     fnTerm i (2*left.toNat+right.toNat) z]

def row (idx : Nat) : Nat := TapFourBase.rows.getD idx 0
def blockTerms (code : Nat) : List Term :=
  (List.range 7).flatMap fun i =>
    let g:=point (unpack 7 code) i
    select i g.a g.b false::tableMismatch i g.op

def Rule.terms : Rule → List Term
| .choose i => possible i
| .unique i a b c d => [select i a b false, select i c d false]
| .essential i q => tableMismatch i q
| .evalGate i a b t left right z => gateTerms i a b t left right z
| .used i => reads ((List.range 7).drop (i+1)) (4+i)
| .order i a b c d => [select i a b false,select (i+1) c d false]
| .label i j a b => select i a b false::reads (List.range (i+1)) j
| .block idx => blockTerms (row idx)

def Rule.valid : Rule → Bool
| .choose i => decide (i<7)
| .unique _ a b c d => decide (a≠c ∨ b≠d)
| .essential i q => decide (i<7) && [0,15,12,3,10,5].contains q
| .evalGate i a b t _ _ _ => decide (i<7 ∧ a<4+i ∧ b<4+i ∧ t<16)
| .used i => decide (i<6)
| .order i a b c d => decide (i<5 ∧ a<b ∧ c<d ∧ c≠4+i ∧ d≠4+i ∧ 12*d+c<12*b+a)
| .label i j a b => decide (i<7 ∧ j+1<4 ∧ (a=j+1 ∨ b=j+1))
| .block idx => decide (idx<TapFourBase.rows.length)

theorem chosen_in {C : List Gate} (n : Normal C) {i : Nat} (hi : i<7) :
    select i (point C i).a (point C i).b true ∈ possible i := by
  have v:=pins_at n hi
  exact List.mem_map.mpr ⟨_,pair_mem.mpr ⟨v.ab,v.high⟩,rfl⟩

theorem reads_mem {C : List Gate} (n : Normal C) {j k : Nat} {indices : List Nat}
    (hk : k<7) (idx : k∈indices) (yes : uses (point C k) j) :
    select k (point C k).a (point C k).b true∈reads indices j := by
  have pins:=pins_at n hk
  apply List.mem_flatMap.mpr
  refine ⟨k,idx,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨pair_mem.mpr ⟨pins.ab,pins.high⟩,?_⟩,rfl⟩⟩
  simpa [uses] using yes

theorem same_table {C : List Gate} {i q : Nat} (si : (point C i).op<16) (sq : q<16)
    (m : Miss C (tableMismatch i q)) : (point C i).op=q := by
  apply Classical.byContradiction
  intro neq
  obtain ⟨k,hk,bit⟩:=bits_different si sq neq
  exact m _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩) bit

theorem excluded {q : Nat} (h : q∈[0,15,12,3,10,5]) : ¬Essential q := by
  have ev (x : Nat) (hx : x=0 ∨ x=15 ∨ x=12 ∨ x=3 ∨ x=10 ∨ x=5) : ¬Essential x := by
    rcases hx with h|h|h|h|h|h <;> subst x <;> unfold Essential <;> decide
  apply ev
  simpa using h

theorem miss_gate {C : List Gate} (n : Normal C) {i a b t : Nat} {left right z : Bool}
    (hi : i<7) (ha : a<4+i) (hb : b<4+i) (ht : t<16)
    (m : Miss C (gateTerms i a b t left right z)) : False := by
  obtain ⟨aE,bE⟩:=chosen_eq (m _ (List.mem_cons_self))
  have dbl (x y : Bool) (h : x≠ !y) : x=y := by cases x <;> cases y <;> simp_all
  have get (j : Nat) (y : Bool) (bound : j≤10) (mem : (signal j t,!y)∈gateTerms i a b t left right z) : wire C j t=y := by
    have h:=m _ mem
    change eval C (signal j t)≠ !y at h
    rw [signal_eval n bound ht] at h
    exact dbl _ _ h
  have ar:=get a left (by omega) (by simp [gateTerms])
  have br:=get b right (by omega) (by simp [gateTerms])
  have out:=get (4+i) z (by omega) (by simp [gateTerms])
  have value:=op_at n hi t
  rw [aE,bE,ar,br,out] at value
  exact m _ (by simp [gateTerms] : fnTerm i (2*left.toNat+right.toNat) z ∈ _) value.symm

theorem len_unpack (n c : Nat) : (unpack n c).length=n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [unpack,ih]
theorem unpack_small (n c : Nat) (g : Gate) (mem : g∈unpack n c) : g.op<16 := by
  induction n generalizing c with
  | zero => cases mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with e|e
    · rw [e];exact Nat.mod_lt _ (by decide)
    · exact ih _ e

theorem miss_block {C : List Gate} (n : Normal C) (code : Nat) (miss : Miss C (blockTerms code)) :
    C=unpack 7 code := by
  have len:=len_unpack 7 code
  apply List.ext_getElem (n.length.trans len.symm)
  intro i ix iy
  have hi : i<7 := by simpa [n.length] using ix
  let g:=point (unpack 7 code) i
  have all (x : Term) (mem : x∈select i g.a g.b false :: tableMismatch i g.op) :
      eval C x.1≠x.2 := miss _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,mem⟩)
  obtain ⟨a,b⟩ := chosen_eq (all _ List.mem_cons_self)
  have small : g.op<16 := unpack_small 7 code g (by simp [g,pget iy])
  have op:=same_table (pins_at n hi).op small (fun x hx => all x (List.mem_cons_of_mem _ hx))
  rw [←pget ix,←pget iy]
  change point C i=g
  cases e : point C i with
  | mk u v w =>
    cases eg : g with
    | mk uu vv ww =>
      simp only [e,eg] at a b op
      subst_vars
      rfl

theorem rule_contra {C : List Gate} (n : Normal C)
    (missing : ∀ x∈TapFourBase.rows, C≠unpack 7 x) (r : Rule) (valid : r.valid=true)
    (m : Miss C r.terms) : False := by
  cases r with
  | choose i => exact m _ (chosen_in n (of_decide_eq_true valid)) (chosen C i)
  | unique i a b c d =>
    obtain ⟨aa,bb⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨cc,dd⟩:=chosen_eq (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have neq : a≠c ∨ b≠d := of_decide_eq_true valid
    omega
  | essential i q =>
    simp only [Rule.valid,Bool.and_eq_true] at valid
    obtain ⟨i7,bad⟩ := valid
    have hi : i<7 := of_decide_eq_true i7
    have hb : q∈[0,15,12,3,10,5] := List.contains_iff_mem.mp bad
    have small : q<16 := by simp at hb;omega
    have pins:=pins_at n hi
    have eq:=same_table pins.op small m
    exact excluded hb (eq ▸ pins.ess)
  | evalGate i a b t left right z =>
    obtain ⟨hi,ha,hb,ht⟩:=(of_decide_eq_true valid : i<7 ∧ a<4+i ∧ b<4+i ∧ t<16)
    exact miss_gate n hi ha hb ht m
  | used i =>
    obtain ⟨k,hk,h7,use⟩:=used_at n (of_decide_eq_true valid)
    have member : k∈(List.range 7).drop (i+1) := by
      apply List.mem_drop_iff_getElem.mpr
      refine ⟨k-(i+1),by simp;omega,?_⟩
      simp;omega
    exact m _ (reads_mem n h7 member use) (chosen C k)
  | order i a b c d =>
    obtain ⟨hi,ab,cd,cno,dno,lt⟩:=(of_decide_eq_true valid :
      i<5 ∧ a<b ∧ c<d ∧ c≠4+i ∧ d≠4+i ∧ 12*d+c<12*b+a)
    obtain ⟨x,y⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨z,v⟩:=chosen_eq (m _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have no : ¬uses (point C (i+1)) (4+i) := by simp [uses,z,v,cno,dno]
    have ordered:=order_at n hi no
    simp only [key,x,y,z,v,Nat.max_eq_right (Nat.le_of_lt ab),Nat.min_eq_left (Nat.le_of_lt ab),
      Nat.max_eq_right (Nat.le_of_lt cd),Nat.min_eq_left (Nat.le_of_lt cd)] at ordered
    omega
  | label i j a b =>
    obtain ⟨hi,hj,used⟩:=(of_decide_eq_true valid : i<7 ∧ j+1<4 ∧ (a=j+1 ∨ b=j+1))
    obtain ⟨aa,bb⟩:=chosen_eq (m _ List.mem_cons_self)
    obtain ⟨k,hk,yes⟩:= labels_at n hi hj (by simpa [uses,aa,bb] using used)
    exact m _ (List.mem_cons_of_mem _ (reads_mem n (by omega) (List.mem_range.mpr (by omega)) yes)) (chosen C k)
  | block idx =>
    have small : idx<TapFourBase.rows.length := of_decide_eq_true valid
    have mem : row idx ∈ TapFourBase.rows := by simp [row,List.getD_eq_getElem?_getD,small]
    exact missing _ mem (miss_block n _ m)
def good (i : Nat) (r : Rule) : Bool := r.valid && r.terms.all (hit (front i))
def many : Nat → List Rule → Bool
| _, [] => true
| i, r::rs => good i r && many (i+1) rs

def Certified (lo hi : Nat) := ∀ i, lo≤i → i<hi → ∃ r, good i r=true

theorem from_many (i : Nat) (rs : List Rule) (h : many i rs=true) : Certified i (i+rs.length) := by
  induction rs generalizing i with
  | nil => intro j a b;simp at b;omega
  | cons r rs ih =>
    simp only [many,Bool.and_eq_true] at h
    intro j a b
    by_cases eq : j=i
    · exact eq ▸ ⟨r,h.1⟩
    · exact ih (i+1) h.2 j (by omega) (by simp at b;omega)

theorem certified_append {lo mid hi : Nat} (a : Certified lo mid) (b : Certified mid hi) : Certified lo hi := by
  intro j l h
  by_cases e : j<mid
  · exact a j l e
  · exact b j (by omega) h

theorem fromCert {lo hi} (cert : Certified lo hi) : BasisPart lo hi := by
  intro C normal missing i l h
  obtain ⟨r,hr⟩ := cert i l h
  simp only [good,Bool.and_eq_true] at hr
  apply Classical.byContradiction
  intro bad
  exact rule_contra normal missing r hr.1 (all_miss hr.2 bad)

/-! Excelsior's compact descriptor codec. The tag is the low nibble; natural
arguments follow in nibbles. The block rule uses the remaining bits as its index.
No assumption is made about decoding: every decoded rule is checked by `good`. -/
private def decodeRule (v : Nat) : Rule :=
  let a := (v >>> 4)%16
  let b := (v >>> 8)%16
  let c := (v >>> 12)%16
  let d := (v >>> 16)%16
  let e := (v >>> 20)%16
  match v%16 with
  | 0 => .choose a
  | 1 => .unique a b c d e
  | 2 => .essential a b
  | 3 => .evalGate a b c d (v.testBit 20) (v.testBit 21) (v.testBit 22)
  | 4 => .used a
  | 5 => .order a b c d e
  | 6 => .label a b c d
  | _ => .block (v >>> 4)
private def decodeRules : Nat → Nat → List Rule
  | 0, _ => []
  | n+1, data => decodeRule (data%16777216) :: decodeRules n (data >>> 24)
private def records0 : List Rule := decodeRules 45 0x203215103215433211423211413211403211003113103115423111323111003013002113202115102115432111422111412111402111322111312111002013102015432011422011412011402011322011312011212011001013421011411011401011321011211011201011323101323001302101312001212001001003321001211001201001
private theorem cert0 : Certified 0 45 := from_many 0 records0 (by decide +kernel)
private def records45 : List Rule := decodeRules 45 0x521021511021501021431021421021411021401021321021311021301021211021201021004313004213414215404215324215314215304215214215204215104215434211004113404115324115314115304115214115204115104115424111004013324015314015304015214015204015104015424011414011003213313215303215213215
private theorem cert45 : Certified 45 90 := from_many 45 records45 (by decide +kernel)
private def records90 : List Rule := decodeRules 45 0x213025203025103025543021533021523021513021503021433021423021413021403021323021313021002123202125102125542121532121522121512121502121432121422121412121402121322121312121302121002023102025542021532021522021512021502021432021422021412021402021322021312021302021001023541021
private theorem cert90 : Certified 90 135 := from_many 90 records90 (by decide +kernel)
private def records135 : List Rule := decodeRules 45 0x324025314025304025214025204025104025544021534021524021514021504021434021424021414021003223313225303225213225203225103225543221533221523221513221503221433221423221413221403221003123303125213125203125103125543121533121523121513121503121433121423121413121403121323121003023
private theorem cert135 : Certified 135 180 := from_many 135 records135 (by decide +kernel)
private def records180 : List Rule := decodeRules 45 0x424325414325404325324325314325304325214325204325104325544321534321524321514321504321004223414225404225324225314225304225214225204225104225544221534221524221514221504221434221004123404125324125314125304125214125204125104125544121534121524121514121504121434121424121004023
private theorem cert180 : Certified 180 225 := from_many 180 records180 (by decide +kernel)
private def records225 : List Rule := decodeRules 45 0x515225505225435225425225415225405225325225315225305225215225205225105225545221535221005123505125435125425125415125405125325125315125305125215125205125105125545121535121525121005023435025425025415025405025325025315025305025215025205025105025545021535021525021515021004323
private theorem cert225 : Certified 225 270 := from_many 225 records225 (by decide +kernel)
private def records270 : List Rule := decodeRules 45 0x512031502031432031422031412031402031322031312031302031001033641031631031521031421031005423535425525425515425505425435425425425415425405425325425315425305425215425205425105425005323525325515325505325435325425325415325405325325325315325305325215325205325105325545321005223
private theorem cert270 : Certified 270 315 := from_many 270 records270 (by decide +kernel)
private def records315 : List Rule := decodeRules 45 0x623031613031603031543031533031523031513031503031433031423031413031403031323031002133202135102135652131642131632131622131612131602131542131532131522131512131502131432131422131412131402131322131312131302131002033102035652031642031632031622031612031602031542031532031522031
private theorem cert315 : Certified 315 360 := from_many 315 records315 (by decide +kernel)
private def records360 : List Rule := decodeRules 45 0x414031003233313235303235213235203235103235653231643231633231623231613231603231543231533231523231513231503231433231423231413231403231003133103135653131643131633131623131613131603131543131533131523131513131503131433131423131413131403131323131003033103035653031643031633031
private theorem cert360 : Certified 360 405 := from_many 360 records360 (by decide +kernel)
private def records405 : List Rule := decodeRules 45 0x524231514231504231434231004133404135324135314135304135214135204135104135654131644131634131624131614131604131544131534131524131514131504131434131424131004033324035314035304035214035204035104035654031644031634031624031614031604031544031534031524031514031504031434031424031
private theorem cert405 : Certified 405 450 := from_many 405 records405 (by decide +kernel)
private def records450 : List Rule := decodeRules 45 0x625031615031605031545031535031525031515031004333424335414335404335324335314335304335214335204335104335654331644331634331624331614331604331544331534331524331514331504331004233414235404235324235314235304235214235204235104235654231644231634231624231614231604231544231534231
private theorem cert450 : Certified 450 495 := from_many 450 records450 (by decide +kernel)
private def records495 : List Rule := decodeRules 45 0x205235105235655231645231635231625231615231605231545231535231005133505135435135425135415135405135325135315135305135215135205135105135655131645131635131625131615131605131545131535131525131005033435035425035415035405035325035315035305035215035205035105035655031645031635031
private theorem cert495 : Certified 495 540 := from_many 495 records495 (by decide +kernel)
private def records540 : List Rule := decodeRules 45 0x405435325435315435305435215435205435105435655431645431635431625431615431605431005333525335515335505335435335425335415335405335325335315335305335215335205335105335655331645331635331625331615331605331545331005233515235505235435235425235415235405235325235315235305235215235
private theorem cert540 : Certified 540 585 := from_many 540 records540 (by decide +kernel)
private def records585 : List Rule := decodeRules 45 0x516135506135436135426135416135406135326135316135306135216135206135106135656131646131636131626131006033546035536035526035516035506035436035426035416035406035326035316035306035216035206035106035656031646031636031626031616031005433535435525435515435505435435435425435415435
private theorem cert585 : Certified 585 630 := from_many 585 records585 (by decide +kernel)
private def records630 : List Rule := decodeRules 45 0x616335606335546335536335526335516335506335436335426335416335406335326335316335306335216335206335106335656331646331006233616235606235546235536235526235516235506235436235426235416235406235326235316235306235216235206235106235656231646231636231006133606135546135536135526135
private theorem cert630 : Certified 630 675 := from_many 630 records630 (by decide +kernel)
private def records675 : List Rule := decodeRules 45 0x301041006533646535636535626535616535606535546535536535526535516535506535436535426535416535406535326535316535306535216535206535106535006433636435626435616435606435546435536435526435516435506435436435426435416435406435326435316435306435216435206435106435656431006333626335
private theorem cert675 : Certified 675 720 := from_many 675 records675 (by decide +kernel)
private def records720 : List Rule := decodeRules 45 0x532141512141502141002043102045762041752041742041732041722041712041702041652041642041632041622041612041602041542041532041512041502041302041001043761041751041741041731041721041711041701041651041641041631041621041611041601041541041531041511041501041431041421041411041401041
private theorem cert720 : Certified 720 765 := from_many 720 records720 (by decide +kernel)
private def records765 : List Rule := decodeRules 45 0x543241533241523241513241503241003143103145523141513141003043103045763041753041743041733041723041713041703041653041643041633041623041613041603041543041533041523041513041503041002143102145762141752141742141732141722141712141702141652141642141632141622141612141602141542141
private theorem cert765 : Certified 765 810 := from_many 765 records765 (by decide +kernel)
private def records810 : List Rule := decodeRules 45 0x644141634141624141614141604141544141534141524141514141504141004043104045764041754041744041734041724041714041704041654041644041634041624041614041604041544041534041524041514041504041003243103245763241753241743241733241723241713241703241653241643241633241623241613241603241
private theorem cert810 : Certified 810 855 := from_many 810 records810 (by decide +kernel)
private def records855 : List Rule := decodeRules 45 0x734341724341714341704341654341644341634341624341614341604341544341534341524341514341504341004243104245764241754241744241734241724241714241704241654241644241634241624241614241604241544241534241524241514241504241004143104145764141754141744141734141724141714141704141654141
private theorem cert855 : Certified 855 900 := from_many 855 records855 (by decide +kernel)
private def records900 : List Rule := decodeRules 45 0x625241615241605241545241535241005143105145765141755141745141735141725141715141705141655141645141635141625141615141605141545141535141005043105045765041755041745041735041725041715041705041655041645041635041625041615041605041545041535041515041004343104345764341754341744341
private theorem cert900 : Certified 900 945 := from_many 900 records900 (by decide +kernel)
private def records945 : List Rule := decodeRules 45 0x626041616041005443105445765441755441745441735441725441715441705441655441645441635441625441615441605441005343105345765341755341745341735341725341715341705341655341645341635341625341615341605341545341005243105245765241755241745241735241725241715241705241655241645241635241
private theorem cert945 : Certified 945 990 := from_many 945 records945 (by decide +kernel)
private def records990 : List Rule := decodeRules 45 0x726241716241706241656241646241636241006143546145436145426145416145406145106145766141756141746141736141726141716141706141656141646141636141626141006043546045536045526045516045506045436045426045416045406045106045766041756041746041736041726041716041706041656041646041636041
private theorem cert990 : Certified 990 1035 := from_many 990 records990 (by decide +kernel)
private def records1035 : List Rule := decodeRules 45 0x726541716541706541006443546445536445526445516445506445106445766441756441746441736441726441716441706441656441006343546345436345426345416345406345106345766341756341746341736341726341716341706341656341646341006243546245436245426245416245406245106245766241756241746241736241
private theorem cert1035 : Certified 1035 1080 := from_many 1035 records1035 (by decide +kernel)
private def records1080 : List Rule := decodeRules 45 0x767141757141747141737141727141007043657045647045637045627045617045607045547045537045527045517045507045437045427045417045407045327045317045307045217045207045107045767041757041747041737041727041717041006543646545546545436545426545416545406545106545766541756541746541736541
private theorem cert1080 : Certified 1080 1125 := from_many 1080 records1080 (by decide +kernel)
private def records1125 : List Rule := decodeRules 45 0x627245617245607245547245537245527245517245507245437245427245417245407245327245317245307245217245207245107245767241757241747241737241007143707145657145647145637145627145617145607145547145537145527145517145507145437145427145417145407145327145317145307145217145207145107145
private theorem cert1125 : Certified 1125 1170 := from_many 1125 records1125 (by decide +kernel)
private def records1170 : List Rule := decodeRules 45 0x427445417445407445327445317445307445217445207445107445767441757441007343727345717345707345657345647345637345627345617345607345547345537345527345517345507345437345427345417345407345327345317345307345217345207345107345767341757341747341007243717245707245657245647245637245
private theorem cert1170 : Certified 1170 1215 := from_many 1170 records1170 (by decide +kernel)
private def records1215 : List Rule := decodeRules 45 0x7543747545737545727545717545707545657545647545637545627545617545607545547545537545527545517545507545437545427545417545407545327545317545307545217545207545107545767541007443737445727445717445707445657445647445637445627445617445607445547445537445527445517445507445437445
private theorem cert1215 : Certified 1215 1260 := from_many 1215 records1215 (by decide +kernel)
private def records1260 : List Rule := decodeRules 45 0x762051752051742051732051722051712051702051001053871051861051851051841051831051821051811051801051751051007643757645747645737645727645717645707645657645647645637645627645617645607645547645537645527645517645507645437645427645417645407645327645317645307645217645207645107645
private theorem cert1260 : Certified 1260 1305 := from_many 1260 records1260 (by decide +kernel)
private def records1305 : List Rule := decodeRules 45 0x733151723151713151703151003053873051863051853051843051833051823051813051803051763051753051743051733051723051713051703051002153872151862151852151842151832151822151812151802151762151752151742151732151722151712151702151002053872051862051852051842051832051822051812051802051
private theorem cert1305 : Certified 1305 1350 := from_many 1305 records1305 (by decide +kernel)
private def records1350 : List Rule := decodeRules 45 0x704151004053874051864051854051844051834051824051814051804051764051754051744051734051724051714051704051003253873251863251853251843251833251823251813251803251763251753251743251733251723251713251703251003153873151863151853151843151833151823151813151803151763151753151743151
private theorem cert1350 : Certified 1350 1395 := from_many 1350 records1350 (by decide +kernel)
private def records1395 : List Rule := decodeRules 45 0x864351854351844351834351824351814351804351764351754351744351734351724351714351704351004253874251864251854251844251834251824251814251804251764251754251744251734251724251714251704251004153874151864151854151844151834151824151814151804151764151754151744151734151724151714151
private theorem cert1395 : Certified 1395 1440 := from_many 1395 records1395 (by decide +kernel)
private def records1440 : List Rule := decodeRules 45 0x805251765251755251745251735251725251715251705251645251005153875151865151855151845151835151825151815151805151765151755151745151735151725151715151705151645151005053875051865051855051845051835051825051815051805051765051755051745051735051725051715051705051645051004353874351
private theorem cert1440 : Certified 1440 1485 := from_many 1440 records1440 (by decide +kernel)
private def records1485 : List Rule := decodeRules 45 0x736051726051716051706051005453875451865451855451845451835451825451815451805451765451755451745451735451725451715451705451005353875351865351855351845351835351825351815351805351765351755351745351735351725351715351705351645351005253875251865251855251845251835251825251815251
private theorem cert1485 : Certified 1485 1530 := from_many 1485 records1485 (by decide +kernel)
private def records1530 : List Rule := decodeRules 45 0x706351006253876251866251856251846251836251826251816251806251766251756251746251736251726251716251706251006153876151866151856151846151836151826151816151806151766151756151746151736151726151716151706151006053876051866051856051846051836051826051816051806051766051756051746051
private theorem cert1530 : Certified 1530 1575 := from_many 1530 records1530 (by decide +kernel)
private def records1575 : List Rule := decodeRules 45 0x856551846551836551826551816551806551766551756551746551736551726551716551706551006453876451866451856451846451836451826451816451806451766451756451746451736451726451716451706451656451006353876351866351856351846351836351826351816351806351766351756351746351736351726351716351
private theorem cert1575 : Certified 1575 1620 := from_many 1575 records1575 (by decide +kernel)
private def records1620 : List Rule := decodeRules 45 0x7253877251867251857251847251837251827251817251807251767251757251747251737251007153877151867151857151847151837151827151817151807151767151757151747151737151727151007053877051867051857051847051837051827051817051807051767051757051747051737051727051717051006553876551866551
private theorem cert1620 : Certified 1620 1665 := from_many 1620 records1620 (by decide +kernel)
private def records1665 : List Rule := decodeRules 45 0x868051858051828051007653877651867651857651847651837651827651817651807651007553877551867551857551847551837551827551817551807551767551007453877451867451857451847451837451827451817451807451767451757451007353877351867351857351847351837351827351817351807351767351757351747351
private theorem cert1665 : Certified 1665 1710 := from_many 1665 records1665 (by decide +kernel)
private def records1710 : List Rule := decodeRules 45 0x9050610041630040634332630032634531630031634630630030634921630021634a20630020634c1063001063008753008653878651008553878551868551008453878451868451858451008353878351868351858351848351008253878251868251858251848251838251008153878151868151858151848151838151828151008053878051
private theorem cert1710 : Certified 1710 1755 := from_many 1710 records1710 (by decide +kernel)
private def records1755 : List Rule := decodeRules 45 0x955461945461935461925461915461905461005363985361975361965361955361945361935361925361915361905361005263985261975261965261955261945261935261925261915261905261005163985161975161965161955161945161935161925161915161905161005063985061975061965061955061945061935061925061915061
private theorem cert1755 : Certified 1755 1800 := from_many 1755 records1755 (by decide +kernel)
private def records1800 : List Rule := decodeRules 45 0x906461006363986361976361966361956361946361936361926361916361906361006263986261976261966261956261946261936261926261916261906261006163986161976161966161956161946161936161926161916161906161006063986061976061966061956061946061936061926061916061906061005463985461975461965461
private theorem cert1800 : Certified 1800 1845 := from_many 1800 records1800 (by decide +kernel)
private def records1845 : List Rule := decodeRules 45 0x907261847261007163987161977161967161957161947161937161927161917161907161867161847161837161827161817161807161987061977061967061957061947061937061927061917061907061006563986561976561966561956561946561936561926561916561906561986461976461966461956461946461936461926461916461
private theorem cert1845 : Certified 1845 1890 := from_many 1845 records1845 (by decide +kernel)
private def records1890 : List Rule := decodeRules 45 0x957561947561937561927561917561907561847561007463987461977461967461957461947461937461927461917461907461877461867461847461837461827461817461807461757461007363987361977361967361957361947361937361927361917361907361847361007263987261977261967261957261947261937261927261917261
private theorem cert1890 : Certified 1890 1935 := from_many 1890 records1890 (by decide +kernel)
private def records1935 : List Rule := decodeRules 45 0x8263988261978261968261958261948261938261928261918261908261008163988161978161968161958161948161938161928161918161908161008063988061978061968061958061948061938061928061918061908061007663987661977661967661957661947661937661927661917661907661847661007563987561977561967561
private theorem cert1935 : Certified 1935 1980 := from_many 1935 records1935 (by decide +kernel)
private def records1980 : List Rule := decodeRules 45 0x938761928761918761908761008663988661978661968661958661948661938661928661918661908661008563988561978561968561958561948561938561928561918561908561008463988461978461968461958461948461938461928461918461908461878461008363988361978361968361958361948361938361928361918361908361
private theorem cert1980 : Certified 1980 2025 := from_many 1980 records1980 (by decide +kernel)
private def records2025 : List Rule := decodeRules 45 0x331003731003221003621003111003511003009863009763989761009663989661979661009563989561979561969561009463989461979461969461959461009363989361979361969361949361009263989261979261969261939261009163979161969161939161009063979061969061959061008763988761978761968761958761948761
private theorem cert2025 : Certified 2025 2070 := from_many 2025 records2025 (by decide +kernel)
private def records2070 : List Rule := decodeRules 45 0x4c10133b10137b10132a10136a10131910135910134810133710137710132610136610131510135510134410133310137310132210136210131110135110136c30036c21032421033f10037f10032e10036e10031d10035d10034c10033b10037b10032a10036a1003191003591003481003371003771003261003661003151003551003441003
private theorem cert2070 : Certified 2070 2115 := from_many 2070 records2070 (by decide +kernel)
private def records2115 : List Rule := decodeRules 45 0x7721133621137621132521136521132421136421131321135321131221135221134121133f20137f20132e20136e20133d20137d20132c20136c20131b20135b20134a20131920135920134820133720137720132620136620133520137520132420136420131320135320134220131120135120133f10137f10132e10136e10131d10135d1013
private theorem cert2115 : Certified 2115 2160 := from_many 2115 records2115 (by decide +kernel)
private def records2160 : List Rule := decodeRules 45 0x5110233f32137f32133e32137e32133d32137d32133c32137c32132b32136b32132a32136a32132932136932132832136832131732135732131632135632131532135532131432135432134332134232134132134431134131133f21137f21133e21137e21132d21136d21132c21136c21131b21135b21131a21135a2113492113482113372113
private theorem cert2160 : Certified 2160 2205 := from_many 2160 records2160 (by decide +kernel)
private def records2205 : List Rule := decodeRules 45 0x5b20234a20231920235920234820233720237720232620236620233520237520232420236420231320235320230220234220231120235120233f10237f10232e10236e10231d10235d10234c10233b10237b10232a10236a1023191023591023481023371023771023261023661023151023551023441023331023731023221023621023111023
private theorem cert2205 : Certified 2205 2250 := from_many 2205 records2205 (by decide +kernel)
private def records2250 : List Rule := decodeRules 45 0x4630231530235530234430231330235330234230231130235130233f21237f21233e21237e21232d21236d21232c21236c21231b21235b21231a21235a21234921234821233721237721233621237621232521236521232421236421231321235321231221235221234121233f20237f20232e20236e20233d20237d20232c20236c20231b2023
private theorem cert2250 : Certified 2250 2295 := from_many 2250 records2250 (by decide +kernel)
private def records2295 : List Rule := decodeRules 45 0x3f31237f31233e31237e31232d31236d31232c31236c31233b31237b31233a31237a31232931236931232831236831231731235731231631235631234531234431231331235331231231235231234131233f30237f30232e30236e30233d30237d30232c30236c30233b30237b30232a30236a3023393023793023283023683023173023573023
private theorem cert2295 : Certified 2295 2340 := from_many 2295 records2295 (by decide +kernel)
private def records2340 : List Rule := decodeRules 45 0x2a10336a10331910335910334810333710337710332610336610331510335510334410333310337310332210336210331110335110333f32237f32233e32237e32233d32237d32233c32237c32232b32236b32232a32236a3223293223693223283223683223173223573223163223563223153223553223143223543223433223423223413223
private theorem cert2340 : Certified 2340 2385 := from_many 2340 records2340 (by decide +kernel)
private def records2385 : List Rule := decodeRules 45 0x5a21334921334821333721337721333621337621332521336521332421336421331321335321331221335221334121337f20332e20336e20332c20336c20331b20334a20331920335920334820333720337720332620336620332420336420335320334220331120335120333f10337f10332e10336e10331d10335d10334c10333b10337b1033
private theorem cert2385 : Certified 2385 2430 := from_many 2385 records2385 (by decide +kernel)
private def records2430 : List Rule := decodeRules 45 0x1731335731331631335631334531334431331331335331331231335231334131333f30332e30336e30337d30332c30336c30333b30337b30332a30336a30333930337930332830336830331730335730334630331530335530334430331330335330334230331130335130333f21337f21333e21337e21332d21332c21336c21331b21331a2133
private theorem cert2430 : Certified 2430 2475 := from_many 2430 records2430 (by decide +kernel)
private def records2475 : List Rule := decodeRules 45 0x4810432610434410436210433f32337f32333e32337e32333d32337d32333c32337c32332b32336b32332a32336a32332932336932332832336832331732335732331632335632331532335532331432335432334332334232334132337f31333e31337e31332d31332c31336c31333b31337b31333a31337a3133293133693133283133683133
private theorem cert2475 : Certified 2475 2520 := from_many 2475 records2475 (by decide +kernel)
private def records2520 : List Rule := decodeRules 45 0x7b30432a30436a30432830436830431730435730434630434430431330435330434230431130437f21433e21437e21432d21436d21432c21436c21431a21435a21434921434821433621437621432421436421431321435321431221435221434121434a20434820436620432420431320434220433f10437f10434c10433b10432a10436a1043
private theorem cert2520 : Certified 2520 2565 := from_many 2520 records2520 (by decide +kernel)
private def records2565 : List Rule := decodeRules 45 0x2832436832431732435732431632435632431532431432435432434332434232434132433f31437f31433e31437e31432d31436d31432c31436c31433b31437b31433a31437a31432931436931432831436831431731435731431631435631434531434431431331435331431231435231434131433f30437f30436e30432c30436c30433b3043
private theorem cert2565 : Certified 2565 2610 := from_many 2565 records2565 (by decide +kernel)
private def records2610 : List Rule := decodeRules 45 0x5c53631853635c52631452634c51634c50635c43631843635c42631442634c41634c40634232530531534531530431534431534131530630534630530430534430534230530921534921530821534821530121534121530a20534a20534820534220530c10534c10534810530410534410533e32437e32433c32437c32432a32436a3243293243
private theorem cert2610 : Certified 2610 2655 := from_many 2610 records2610 (by decide +kernel)
private def records2655 : List Rule := decodeRules 45 0x7e91634d91636c91634c91637b91637a91634991632891637791637691635691636591634591632491637391635391633291631291632191637f90635f90636e90634e90637d90634c90637b90634a90637990632890637790636690634690637590632490637390632290633190631190634c81634c80634673634c7163467063436363436263
private theorem cert2655 : Certified 2655 2700 := from_many 2655 records2655 (by decide +kernel)
private def records2700 : List Rule := decodeRules 45 0x4240133140137140131140135140137f93637e93637d93637c93635c93637b93637a93637993633893631893634793636693634693634593632493636393634393632293632193637f92637e92637d92637c92635c92634b92636a92634a92636992634992632892637792637692635692637592633492631492634392632292632192637f9163
private theorem cert2700 : Certified 2700 2745 := from_many 2700 records2700 (by decide +kernel)
private def records2745 : List Rule := decodeRules 45 0x1241135241132141136141134141133f40137f40131f40135f40132e40136e40134e40133d40137d40134c40133b40137b40131b40135b40132a40136a40134a4013394013794013194013594013484013374013774013174013574013264013664013464013354013754013154013554013444013334013734013134013534013224013624013
private theorem cert2745 : Certified 2745 2790 := from_many 2745 records2745 (by decide +kernel)
private def records2790 : List Rule := decodeRules 45 0x2142136142134142133f41137f41131f41135f41133e41137e41131e41135e41132d41136d41134d41134c41133b41137b41131b41135b41133a41137a41131a41135a4113294113694113494113484113374113774113174113574113364113764113164113564113254113654113454113444113334113734113134113534113324113724113
private theorem cert2790 : Certified 2790 2835 := from_many 2790 records2790 (by decide +kernel)
private def records2835 : List Rule := decodeRules 45 0x5140233f42137f42131f42135f42133e42137e42131e42135e42133d42137d42131d42135d42131c42135c42132b42136b42134b42132a42136a42134a4213294213694213494213484213374213774213174213574213364213764213164213564213354213754213154213554213144213544213234213634213434213224213624213424213
private theorem cert2835 : Certified 2835 2880 := from_many 2835 records2835 (by decide +kernel)
private def records2880 : List Rule := decodeRules 45 0x7f40231f40235f40232e40236e40234e40233d40237d40231d40230c40234c40233b40237b40231b40235b40232a40236a40234a4023394023794023194023594023484023374023774023174023574023264023664023464023354023754023154023554023444023334023734023134023534023224023624023424023314023714023114023
private theorem cert2880 : Certified 2880 2925 := from_many 2880 records2880 (by decide +kernel)
private def records2925 : List Rule := decodeRules 45 0x5f41233e41237e41231e41235e41232d41236d41234d41234c41233b41237b41231b41235b41233a41237a41231a41235a41232941236941234941234841233741237741231741235741233641237641231641235641232541236541234541234441233341237341231341235341233241237241231241235241232141236141234141233f4023
private theorem cert2925 : Certified 2925 2970 := from_many 2925 records2925 (by decide +kernel)
private def records2970 : List Rule := decodeRules 45 0x7e42231e42235e42233d42237d42231d42235d42231c42235c42232b42236b42234b42232a42236a42234a42232942236942234942234842233742237742231742235742233642237642231642235642233542237542231542235542231442235442232342236342234342232242236242234242232142236142234142233f41237f41231f4123
private theorem cert2970 : Certified 2970 3015 := from_many 2970 records2970 (by decide +kernel)
private def records3015 : List Rule := decodeRules 45 0x5e43233d43237d43231d43235d43231c43235c43233b43237b43231b43235b43233a43237a43231a43235a43233943237943231943235943231843235843232743236743234743232643236643234643232543236543234543234443232343236343234343232243236243234243232143236143234143233f42237f42231f42235f42233e4223
private theorem cert3015 : Certified 3015 3060 := from_many 3015 records3015 (by decide +kernel)
private def records3060 : List Rule := decodeRules 45 0x7b50231b50235b50232a50236a50234a50233950237950231950235950232850236850234850233750237750231750235750232650236650234650233550237550231550235550232450236450234450233350237350231350235350232250236250234250233150237150231150235150233f43237f43231f43235f43233e43237e43231e4323
private theorem cert3060 : Certified 3060 3105 := from_many 3060 records3060 (by decide +kernel)
private def records3105 : List Rule := decodeRules 45 0x6951234951232851236851234851233751237751231751235751233651237651231651235651232551236551234551232451236451234451233351237351231351235351233251237251231251235251232151236151234151233f50237f50231f50235f50232e50236e50234e50233d50237d50231d50235d50232c50236c50234c50233b5023
private theorem cert3105 : Certified 3105 3150 := from_many 3105 records3105 (by decide +kernel)
private def records3150 : List Rule := decodeRules 45 0x5752233652237652231652235652233552237552231552235552233452237452231452235452232352236352234352232252236252234252232152236152234152233f51237f51231f51235f51233e51237e51231e51235e51232d51236d51234d51232c51236c51234c51233b51237b51231b51235b51233a51237a51231a51235a5123295123
private theorem cert3150 : Certified 3150 3195 := from_many 3150 records3150 (by decide +kernel)
private def records3195 : List Rule := decodeRules 45 0x2553236553234553232453236453234453232353236353234353232253236253234253232153236153234153233f52237f52231f52235f52233e52237e52231e52235e52233d52237d52231d52233c52237c52231c52235c52232b52236b52234b52232a52236a52234a5223295223695223495223285223685223485223375223775223175223
private theorem cert3195 : Certified 3195 3240 := from_many 3195 records3195 (by decide +kernel)
private def records3240 : List Rule := decodeRules 45 0x2240336240334240333140337140331140335140333f53237f53231f53235f53233e53237e53231e53235e53233d53237d53231d53235d53233c53237c53231c53235c53233b53237b53231b53235b53233a53237a53231a53235a5323395323795323195323595323385323785323185323585323275323675323475323265323665323465323
private theorem cert3240 : Certified 3240 3285 := from_many 3240 records3240 (by decide +kernel)
private def records3285 : List Rule := decodeRules 45 0x5341333241337241331241335241332141336141334141333f40337f40331f40335f40332e40336e40334e40333d40337d40331d40335d40334c40333b40337b40331b40335b40332a40336a40334a4033394033794033194033594033484033374033774033174033574033264033664033464033754033444033334033734033134033534033
private theorem cert3285 : Certified 3285 3330 := from_many 3285 records3285 (by decide +kernel)
private def records3330 : List Rule := decodeRules 45 0x6342334342332242336242334242332142336142334142333f41331f41333e41337e41331e41335e41332d41336d41334d41334c41333b41337b41331b41335b41333a41337a41331a41335a4133294133694133494133484133374133774133174133574133364133764133164133564133254133654133454133444133334133734133134133
private theorem cert3330 : Certified 3330 3375 := from_many 3330 records3330 (by decide +kernel)
private def records3375 : List Rule := decodeRules 45 0x2243336243334243332143336143334143333f42337f42331f42335f42333e42337e42331e42335e42333d42337d42331d42335d42331c42335c42332b42336b42334b42332a42336a42334a4233294233694233494233484233374233774233174233574233364233764233164233564233354233754233154233554233144233544233234233
private theorem cert3375 : Certified 3375 3420 := from_many 3375 records3375 (by decide +kernel)
private def records3420 : List Rule := decodeRules 45 0x3150337150331150335150333f43337f43331f43335f43333e43337e43331e43335e43333d43337d43331d43335d43331c43335c43333b43337b43331b43335b43333a43337a43331a43335a4333394333794333194333594333184333584333274333674333474333264333664333464333254333654333454333444333234333634333434333
private theorem cert3420 : Certified 3420 3465 := from_many 3420 records3420 (by decide +kernel)
private def records3465 : List Rule := decodeRules 45 0x2e50336e50334e50333d50337d50331d50335d50332c50336c50334c50333b50337b50331b50335b50332a50336a50334a5033395033795033195033595033285033685033485033375033775033175033575033265033665033465033355033755033155033555033245033645033445033335033735033135033535033225033625033425033
private theorem cert3465 : Certified 3465 3510 := from_many 3465 records3465 (by decide +kernel)
private def records3510 : List Rule := decodeRules 45 0x6c51334c51333b51337b51331b51335b51333a51337a51331a51335a51332951336951334951332851336851334851333751337751331751335751333651337651331651335651332551336551334551332451336451334451333351337351331351335351333251337251331251335251332151336151334151333f50337f50331f50335f5033
private theorem cert3510 : Certified 3510 3555 := from_many 3510 records3510 (by decide +kernel)
private def records3555 : List Rule := decodeRules 45 0x6a52334a52332952336952334952332852336852334852333752337752331752335752333652337652331652335652333552337552331552335552333452337452331452335452332352336352334352332252336252334252332152336152334152333f51337f51331f51335f51333e51337e51331e51335e51332d51336d51334d51332c5133
private theorem cert3555 : Certified 3555 3600 := from_many 3555 records3555 (by decide +kernel)
private def records3600 : List Rule := decodeRules 45 0x3853337853331853335853332753336753334753332653336653334653332553336553334553332453336453334453332353336353334353332253336253334253332153336153334153333f52337f52331f52335f52333e52337e52331e52335e52333d52337d52331d52335d52333c52337c52331c52335c52332b52336b52334b52332a5233
private theorem cert3600 : Certified 3600 3645 := from_many 3600 records3600 (by decide +kernel)
private def records3645 : List Rule := decodeRules 45 0x7560331560335560332460336460334460333360337360331360335360332260336260334260333160337160331160335160333f53337f53331f53335f53333e53337e53331e53335e53333d53337d53331d53335d53333c53337c53331c53335c53333b53337b53331b53335b53333a53337a53331a53335a5333395333795333195333595333
private theorem cert3645 : Certified 3645 3690 := from_many 3645 records3645 (by decide +kernel)
private def records3690 : List Rule := decodeRules 45 0x1361335361333261337261331261335261332161336161334161333f60337f60331f60335f60332e60336e60334e60333d60337d60331d60335d60332c60336c60334c60333b60337b60331b60335b60332a60336a60334a6033396033796033196033596033286033686033486033376033776033176033576033266033666033466033356033
private theorem cert3690 : Certified 3690 3735 := from_many 3690 records3690 (by decide +kernel)
private def records3735 : List Rule := decodeRules 45 0x4162333f61337f61331f61335f61333e61337e61331e61335e61332d61336d61334d61332c61336c61334c61333b61337b61331b61335b61333a61337a61331a61335a6133296133696133496133286133686133486133376133776133176133576133366133766133166133566133256133656133456133246133646133446133336133736133
private theorem cert3735 : Certified 3735 3780 := from_many 3735 records3735 (by decide +kernel)
private def records3780 : List Rule := decodeRules 45 0x5e62333d62337d62331d62335d62333c62337c62331c62335c62332b62336b62334b62332a62336a62334a6233296233696233496233286233686233486233376233776233176233576233366233766233166233566233356233756233156233556233346233746233146233546233236233636233436233226233626233426233216233616233
private theorem cert3780 : Certified 3780 3825 := from_many 3780 records3780 (by decide +kernel)
private def records3825 : List Rule := decodeRules 45 0x5c63333b63337b63331b63335b63333a63337a63331a63335a63333963337963331963335963333863337863331863335863332763336763334763332663336663334663332563336563334563332463336463334463332363336363334363332263336263334263332163336163334163333f62337f62331f62335f62333e62337e62331e6233
private theorem cert3825 : Certified 3825 3870 := from_many 3825 records3825 (by decide +kernel)
private def records3870 : List Rule := decodeRules 45 0x1a41436941434941434841433641437641436541434541434441437241435241432141434141434c40432a40436a40434a40437940435940434840432640436640434640434440437340432240436240434240433140431140433f63337f63331f63335f63333e63337e63331e63335e63333d63337d63331d63335d63333c63337c63331c6333
private theorem cert3870 : Certified 3870 3915 := from_many 3870 records3870 (by decide +kernel)
private def records3915 : List Rule := decodeRules 45 0x7a43431943431843435843432643436643434643436543434543434443432343436343434343432243436243434243432143431f42433e42431c42435c42434b42432a42436a42434a42436942434942434842433642437642431642435642431442435442432342436342434342432242436242434242432142436d41434d41434c41433a4143
private theorem cert3915 : Certified 3915 3960 := from_many 3915 records3915 (by decide +kernel)
private def records3960 : List Rule := decodeRules 45 0x1d50432c50436c50434c50433b50437b50431b50435b50432a50436a50434a50433950437950431950435950432850436850434850433750437750431750432650436650434650433550437550431550435550432450436450434450433350437350431350435350432250436250434250433150437150431150435150433e43431c43435c4343
private theorem cert3960 : Certified 3960 4005 := from_many 3960 records3960 (by decide +kernel)
private def records4005 : List Rule := decodeRules 45 0x7b51431b51433a51437a51431a51435a51432951436951434951432851436851434851433751437751431751435751433651437651431651435651432551436551434551432451436451434451433351437351431351435351433251437251431251435251432151436151434151433f50437f50431f50435f50432e50436e50434e50437d5043
private theorem cert4005 : Certified 4005 4050 := from_many 4005 records4005 (by decide +kernel)
private def records4050 : List Rule := decodeRules 45 0x6952434952432852436852434852433752437752431752435752433652437652431652435652433552437552431552435552433452437452431452435452432352436352434352432252436252434252432152436152434152433f51437f51431f51435f51433e51437e51431e51435e51432d51436d51434d51432c51436c51434c51433b5143
private theorem cert4050 : Certified 4050 4095 := from_many 4050 records4050 (by decide +kernel)
private def records4095 : List Rule := decodeRules 45 0x1853435853432753436753434753432653436653434653432553436553434553432453436453434453432353436353434353432253436253434253432153436153434153433f52437f52431f52435f52433e52437e52431e52435e52433d52437d52431d52433c52437c52431c52435c52432b52436b52434b52432a52436a52434a5243295243
private theorem cert4095 : Certified 4095 4140 := from_many 4095 records4095 (by decide +kernel)
private def records4140 : List Rule := decodeRules 45 0x1560435560432460436460434460433360437360431360435360432260436260434260433160437160431160435160433f53437f53431f53433e53437e53431e53435e53433d53437d53431d53435d53433c53437c53431c53435c53433b53437b53431b53435b53433a53437a53431a53435a5343395343795343195343595343385343785343
private theorem cert4140 : Certified 4140 4185 := from_many 4140 records4140 (by decide +kernel)
private def records4185 : List Rule := decodeRules 45 0x5361433261437261431261435261432161436161434161433f60437f60431f60435f60432e60436e60434e60433d60437d60431d60435d60432c60436c60434c60433b60437b60431b60435b60432a60436a60434a6043396043796043196043596043286043686043486043376043776043176043576043266043666043466043356043756043
private theorem cert4185 : Certified 4185 4230 := from_many 4185 records4185 (by decide +kernel)
private def records4230 : List Rule := decodeRules 45 0x3f61437f61431f61435f61433e61437e61431e61435e61432d61436d61434d61432c61436c61434c61433b61437b61431b61435b61433a61437a61431a61435a6143296143696143496143286143686143486143376143776143176143576143366143766143166143566143256143656143456143246143646143446143336143736143136143
private theorem cert4230 : Certified 4230 4275 := from_many 4230 records4230 (by decide +kernel)
private def records4275 : List Rule := decodeRules 45 0x3d62437d62431d62435d62433c62437c62431c62435c62432b62436b62434b62432a62436a62434a6243296243696243496243286243686243486243376243776243176243576243366243766243166243566243356243756243156243556243346243746243146243546243236243636243436243226243626243426243216243616243416243
private theorem cert4275 : Certified 4275 4320 := from_many 4275 records4275 (by decide +kernel)
private def records4320 : List Rule := decodeRules 45 0x3b63437b63431b63435b63433a63437a63431a63435a63433963437963431963435963433863437863431863435863432763436763434763432663436663434663432563436563434563432463436463434463432363436363434363432263436263434263432163436163434163433f62437f62431f62435f62433e62437e62431e62435e6243
private theorem cert4320 : Certified 4320 4365 := from_many 4320 records4320 (by decide +kernel)
private def records4365 : List Rule := decodeRules 45 0x5970432870436870434870433770437770431770435770432670436670434670433570437570431570435570432470436470434470433370437370431370435370432270436270434270433170437170431170435170433f63437f63431f63435f63433e63437e63431e63435e63433d63437d63431d63435d63433c63437c63431c63435c6343
private theorem cert4365 : Certified 4365 4410 := from_many 4365 records4365 (by decide +kernel)
private def records4410 : List Rule := decodeRules 45 0x3671437671431671435671432571436571434571432471436471434471433371437371431371435371433271437271431271435271432171436171434171433f70437f70431f70435f70432e70436e70434e70433d70437d70431d70435d70432c70436c70434c70433b70437b70431b70435b70432a70436a70434a7043397043797043197043
private theorem cert4410 : Certified 4410 4455 := from_many 4410 records4410 (by decide +kernel)
private def records4455 : List Rule := decodeRules 45 0x3472437472431472435472432372436372434372432272436272434272432172436172434172433f71437f71431f71435f71433e71437e71431e71435e71432d71436d71434d71432c71436c71434c71433b71437b71431b71435b71433a71437a71431a71435a7143297143697143497143287143687143487143377143777143177143577143
private theorem cert4455 : Certified 4455 4500 := from_many 4455 records4455 (by decide +kernel)
private def records4500 : List Rule := decodeRules 45 0x6273434273432173436173434173433f72437f72431f72435f72433e72437e72431e72435e72433d72437d72431d72435d72433c72437c72431c72435c72432b72436b72434b72432a72436a72434a7243297243697243497243287243687243487243377243777243177243577243367243767243167243567243357243757243157243557243
private theorem cert4500 : Certified 4500 4545 := from_many 4500 records4500 (by decide +kernel)
private def records4545 : List Rule := decodeRules 45 0x5f73433e73437e73431e73435e73433d73437d73431d73435d73433c73437c73431c73435c73433b73437b73431b73435b73433a73437a73431a73435a7343397343797343197343597343387343787343187343587343277343677343477343267343667343467343257343657343457343247343647343447343237343637343437343227343
private theorem cert4545 : Certified 4545 4590 := from_many 4545 records4545 (by decide +kernel)
private def records4590 : List Rule := decodeRules 45 0x7370531370535370532270536270534270533170537170531170535170534263534262534260532653536653534653532253536253534253535c52535652531452532252534c51534c50536650532250536643534643532243532242534c41537641535641530441534441533241531241534c40536640534640532240533f73437f73431f7343
private theorem cert4590 : Certified 4590 4635 := from_many 4590 records4590 (by decide +kernel)
private def records4635 : List Rule := decodeRules 45 0x6171534171533f70537f70531f70535f70532e70536e70534e70533d70537d70531d70535d70532c70536c70534c70533b70537b70531b70535b70532a70536a70534a7053397053797053197053597053287053687053487053377053777053177053577053267053667053467053357053757053157053557053247053647053447053337053
private theorem cert4635 : Certified 4635 4680 := from_many 4635 records4635 (by decide +kernel)
private def records4680 : List Rule := decodeRules 45 0x1e71535e71532d71536d71534d71532c71536c71534c71533b71537b71531b71535b71533a71537a71531a71535a7153297153697153497153287153687153487153377153777153177153577153367153767153167153567153257153657153457153247153647153447153337153737153137153537153327153727153127153527153217153
private theorem cert4680 : Certified 4680 4725 := from_many 4680 records4680 (by decide +kernel)
private def records4725 : List Rule := decodeRules 45 0x1c72535c72532b72536b72534b72532a72536a72534a72532972536972534972532872536872534872533772537772531772535772533672537672531672535672533572537572531572535572533472537472531472535472532372536372534372532272536272534272532172536172534172533f71537f71531f71535f71533e71537e7153
private theorem cert4725 : Certified 4725 4770 := from_many 4725 records4725 (by decide +kernel)
private def records4770 : List Rule := decodeRules 45 0x1a73535a73533973537973531973535973533873537873531873535873532773536773534773532673536673534673532573536573534573532473536473534473532373536373534373532273536273534273532173536173534173533f72537f72531f72535f72533e72537e72531e72535e72533d72537d72531d72535d72533c72537c7253
private theorem cert4770 : Certified 4770 4815 := from_many 4770 records4770 (by decide +kernel)
private def records4815 : List Rule := decodeRules 45 0x1780535780532680536680534680533580537580531580535580532480536480534480533380537380531380535380532280536280534280533180537180531180535180533f73537f73531f73535f73533e73537e73531e73535e73533d73537d73531d73535d73533c73537c73531c73535c73533b73537b73531b73535b73533a73537a7353
private theorem cert4815 : Certified 4815 4860 := from_many 4815 records4815 (by decide +kernel)
private def records4860 : List Rule := decodeRules 45 0x4581532481536481534481533381537381531381535381533281537281531281535281532181536181534181533f80537f80531f80535f80532e80536e80534e80533d80537d80531d80535d80532c80536c80534c80533b80537b80531b80535b80532a80536a80534a8053398053798053198053598053288053688053488053378053778053
private theorem cert4860 : Certified 4860 4905 := from_many 4860 records4860 (by decide +kernel)
private def records4905 : List Rule := decodeRules 45 0x4382532282536282534282532182536182534182533f81537f81531f81535f81533e81537e81531e81535e81532d81536d81534d81532c81536c81534c81533b81537b81531b81535b81533a81537a81531a81535a8153298153698153498153288153688153488153378153778153178153578153368153768153168153568153258153658153
private theorem cert4905 : Certified 4905 4950 := from_many 4905 records4905 (by decide +kernel)
private def records4950 : List Rule := decodeRules 45 0x7f82531f82535f82533e82537e82531e82535e82533d82537d82531d82535d82533c82537c82531c82535c82532b82536b82534b82532a82536a82534a8253298253698253498253288253688253488253378253778253178253578253368253768253168253568253358253758253158253558253348253748253148253548253238253638253
private theorem cert4950 : Certified 4950 4995 := from_many 4950 records4950 (by decide +kernel)
private def records4995 : List Rule := decodeRules 45 0x7d83531d83535d83533c83537c83531c83535c83533b83537b83531b83535b83533a83537a83531a83535a83533983537983531983535983533883537883531883535883532783536783534783532683536683534683532583536583534583532483536483534483532383536383534383532283536283534283532183536183534183533f8253
private theorem cert4995 : Certified 4995 5040 := from_many 4995 records4995 (by decide +kernel)
private def records5040 : List Rule := decodeRules 45 0x7d94634d94636c94634c94637b94634b94637a94635a94634a94637994635994634994632894637794634794637694635694634694637594635594634594632494637394635394634394633294631294632294633194631194632194634687634c86634c84634676634c54633f83537f83531f83535f83533e83537e83531e83535e83533d8353
private theorem cert5040 : Certified 5040 5085 := from_many 5040 records5040 (by decide +kernel)
private def records5085 : List Rule := decodeRules 45 0x7b95635b95636b95634b95637a95635a95636a95634a95637995635995636995634995633895631895632895637795635795636795634795637695635695636695634695637595635595636595634595633495631495632495637395635395636395634395633295631295632295633195631195632195637f94635f94634f94637e94634e9463
private theorem cert5085 : Certified 5085 5130 := from_many 5085 records5085 (by decide +kernel)
private def records5130 : List Rule := decodeRules 45 0x5996636996634996633896631896632896637796635796636796634796637696635696636696634696637596635596636596634596633496631496632496637396635396636396634396633296631296632296633196631196632196637f95635f95634f95637e95635e95636e95634e95637d95635d95634d95637c95635c95636c95634c9563
private theorem cert5130 : Certified 5130 5175 := from_many 5130 records5130 (by decide +kernel)
private def records5175 : List Rule := decodeRules 45 0x5697636697634697637597635597636597634597633497631497632497637397635397636397634397633297631297632297633197631197632197637f96635f96636f96634f96637e96635e96636e96634e96637d96635d96636d96634d96637c96635c96636c96634c96637b96635b96636b96634b96637a96635a96636a96634a9663799663
private theorem cert5175 : Certified 5175 5220 := from_many 5175 records5175 (by decide +kernel)
private def records5220 : List Rule := decodeRules 45 0x5398636398634398633298631298632298633198631198632198637f97635f97636f97634f97637e97635e97636e97634e97637d97635d97636d97634d97637c97635c97636c97634c97637b97635b97636b97634b97637a97635a97636a97634a9763799763599763699763499763389763189763289763779763579763679763479763769763
private theorem cert5220 : Certified 5220 5265 := from_many 5220 records5220 (by decide +kernel)
private def records5265 : List Rule := decodeRules 45 0x6f98634f98637e98635e98636e98634e98637d98635d98636d98634d98637c98635c98636c98634c98637b98635b98636b98634b98637a98635a98636a98634a9863799863599863699863499863389863189863289863779863579863679863479863769863569863669863469863759863559863659863459863349863149863249863739863
private theorem cert5265 : Certified 5265 5310 := from_many 5265 records5265 (by decide +kernel)
private def records5310 : List Rule := decodeRules 45 0x445423335423735423135423535423235423635423435423325423725423125423525423225423625423425423315423715423115423515423215423615423415423000062000c62000a62000052000c52000a52000042000c42000a42000032000c32000a32000022000c22000a22000012000c12000a12000002000c02000a027f98635f9863
private theorem cert5310 : Certified 5310 5355 := from_many 5310 records5310 (by decide +kernel)
private def records5355 : List Rule := decodeRules 45 0x1b54235b54232b54236b54234b54233a54237a54231a54235a54232a54236a54234a5423395423795423195423595423295423695423495423285423685423485423375423775423175423575423275423675423475423365423765423165423565423265423665423465423355423755423155423555423255423655423455423245423645423
private theorem cert5355 : Certified 5355 5400 := from_many 5355 records5355 (by decide +kernel)
private def records5400 : List Rule := decodeRules 45 0x4454333354337354331354335354332354336354334354333254337254331254335254332254336254334254333154337154331154335154332154336154334154333f54237f54231f54235f54232f54236f54234f54233e54237e54231e54235e54232e54234e54233d54237d54231d54235d54234d54232c54236c54234c54233b54237b5423
private theorem cert5400 : Certified 5400 5445 := from_many 5400 records5400 (by decide +kernel)
private def records5445 : List Rule := decodeRules 45 0x1b54335b54332b54336b54334b54333a54337a54331a54335a54332a54336a54334a5433395433795433195433595433295433695433495433285433685433485433375433775433175433575433275433675433475433365433765433165433565433265433665433465433355433755433155433555433255433655433455433245433645433
private theorem cert5445 : Certified 5445 5490 := from_many 5445 records5445 (by decide +kernel)
private def records5490 : List Rule := decodeRules 45 0x7364331364335364332364336364334364333264337264331264335264332264336264334264333164337164331164335164332164336164334164337f54331f54335f54332f54336f54334f54333e54337e54331e54335e54332e54336e54334e54333d54337d54331d54335d54332d54336d54334d54332c54336c54334c54333b54337b5433
private theorem cert5490 : Certified 5490 5535 := from_many 5490 records5490 (by decide +kernel)
private def records5535 : List Rule := decodeRules 45 0x2b64336b64334b64333a64337a64331a64335a64332a64336a64334a6433396433796433196433596433296433696433496433286433686433486433376433776433176433576433276433676433476433366433766433166433566433266433666433466433356433756433156433556433256433656433456433246433646433446433336433
private theorem cert5535 : Certified 5535 5580 := from_many 5535 records5535 (by decide +kernel)
private def records5580 : List Rule := decodeRules 45 0x2365336365334365333265337265331265335265332265336265334265333165337165331165335165332165336165334165333f64337f64331f64335f64332f64336f64334f64333e64337e64331e64335e64332e64336e64334e64333d64337d64331d64335d64332d64336d64334d64332c64336c64334c64333b64337b64331b64335b6433
private theorem cert5580 : Certified 5580 5625 := from_many 5580 records5580 (by decide +kernel)
private def records5625 : List Rule := decodeRules 45 0x796533196533596533296533696533496533386533786533186533586533286533686533486533376533776533176533576533276533676533476533366533766533166533566533266533666533466533356533756533156533556533256533656533456533346533746533146533546533246533646533446533336533736533136533536533
private theorem cert5625 : Certified 5625 5670 := from_many 5625 records5625 (by decide +kernel)
private def records5670 : List Rule := decodeRules 45 0x6154434154433f65337f65331f65335f65332f65336f65334f65333e65337e65331e65335e65332e65336e65334e65333d65337d65331d65335d65332d65336d65334d65333c65337c65331c65335c65332c65336c65334c65333b65337b65331b65335b65332b65336b65334b65333a65337a65331a65335a65332a65336a65334a6533396533
private theorem cert5670 : Certified 5670 5715 := from_many 5670 records5670 (by decide +kernel)
private def records5715 : List Rule := decodeRules 45 0x285443685443485443775443175443575443275443675443475443365443765443165443565443265443665443465443355443755443155443555443255443655443455443245443645443445443335443735443135443535443235443635443435443325443725443125443525443225443625443425443315443715443115443515443215443
private theorem cert5715 : Certified 5715 5760 := from_many 5715 records5715 (by decide +kernel)
private def records5760 : List Rule := decodeRules 45 0x6164434164437f54431f54435f54432f54436f54434f54433e54437e54431e54435e54432e54436e54434e54433d54437d54431d54435d54436d54434d54432c54436c54434c54433b54437b54431b54435b54432b54436b54434b54433a54437a54431a54435a54432a54436a54434a5443395443795443195443595443295443695443495443
private theorem cert5760 : Certified 5760 5805 := from_many 5760 records5760 (by decide +kernel)
private def records5805 : List Rule := decodeRules 45 0x686443486443376443776443176443576443276443676443476443366443766443166443566443266443666443466443356443756443156443556443256443656443456443246443646443446443336443736443136443536443236443636443436443326443726443126443526443226443626443426443316443716443116443516443216443
private theorem cert5805 : Certified 5805 5850 := from_many 5805 records5805 (by decide +kernel)
private def records5850 : List Rule := decodeRules 45 0x7f64431f64435f64432f64436f64434f64433e64437e64431e64435e64432e64436e64434e64433d64437d64431d64435d64432d64436d64434d64432c64436c64434c64433b64437b64431b64435b64432b64436b64434b64433a64437a64431a64435a64432a64436a64434a6443396443796443196443596443296443696443496443286443
private theorem cert5850 : Certified 5850 5895 := from_many 5850 records5850 (by decide +kernel)
private def records5895 : List Rule := decodeRules 45 0x6765434765433665437665431665435665432665436665434665433565437565431565435565432565436565434565433465437465431465435465432465436465434465433365437365431365435365432365436365434365433265437265431265435265432265436265434265433165437165431165435165432165436165434165433f6443
private theorem cert5895 : Certified 5895 5940 := from_many 5895 records5895 (by decide +kernel)
private def records5940 : List Rule := decodeRules 45 0x1d65435d65432d65436d65434d65433c65437c65431c65435c65432c65436c65434c65433b65437b65431b65435b65432b65436b65434b65433a65437a65431a65435a65432a65436a65434a6543396543796543196543596543296543696543496543386543786543186543586543286543686543486543376543776543176543576543276543
private theorem cert5940 : Certified 5940 5985 := from_many 5940 records5940 (by decide +kernel)
private def records5985 : List Rule := decodeRules 45 0x1574435574432574436574434574432474436474434474433374437374431374435374432374436374434374433274437274431274435274432274436274434274433174437174431174435174432174436174434174433f65437f65431f65435f65432f65436f65434f65433e65437e65431e65435e65432e65436e65434e65433d65437d6543
private theorem cert5985 : Certified 5985 6030 := from_many 5985 records5985 (by decide +kernel)
private def records6030 : List Rule := decodeRules 45 0x6d74434d74432c74436c74434c74433b74437b74431b74435b74432b74436b74434b74433a74437a74431a74435a74432a74436a74434a7443397443797443197443597443297443697443497443287443687443487443377443777443177443577443277443677443477443367443767443167443567443267443667443467443357443757443
private theorem cert6030 : Certified 6030 6075 := from_many 6030 records6030 (by decide +kernel)
private def records6075 : List Rule := decodeRules 45 0x1475435475432475436475434475433375437375431375435375432375436375434375433275437275431275435275432275436275434275433175437175431175435175432175436175434175433f74437f74431f74435f74432f74436f74434f74433e74437e74431e74435e74432e74436e74434e74433d74437d74431d74435d74432d7443
private theorem cert6075 : Certified 6075 6120 := from_many 6075 records6075 (by decide +kernel)
private def records6120 : List Rule := decodeRules 45 0x4b75433a75437a75431a75435a75432a75436a75434a7543397543797543197543597543297543697543497543387543787543187543587543287543687543487543377543777543177543577543277543677543477543367543767543167543567543267543667543467543357543757543157543557543257543657543457543347543747543
private theorem cert6120 : Certified 6120 6165 := from_many 6120 records6120 (by decide +kernel)
private def records6165 : List Rule := decodeRules 45 0x5276432276436276434276433176437176431176435176432176436176434176433f75437f75431f75435f75432f75436f75434f75433e75437e75431e75435e75432e75436e75434e75433d75437d75431d75435d75432d75436d75434d75433c75437c75431c75435c75432c75436c75434c75433b75437b75431b75435b75432b75436b7543
private theorem cert6165 : Certified 6165 6210 := from_many 6165 records6165 (by decide +kernel)
private def records6210 : List Rule := decodeRules 45 0x387643787643187643587643287643687643487643377643777643177643577643277643677643477643367643767643167643567643267643667643467643357643757643157643557643257643657643457643347643747643147643547643247643647643447643337643737643137643537643237643637643437643327643727643127643
private theorem cert6210 : Certified 6210 6255 := from_many 6210 records6210 (by decide +kernel)
private def records6255 : List Rule := decodeRules 45 0x2f76436f76434f76433e76437e76431e76435e76432e76436e76434e76433d76437d76431d76435d76432d76436d76434d76433c76437c76431c76435c76432c76436c76434c76433b76437b76431b76435b76432b76436b76434b76433a76437a76431a76435a76432a76436a76434a7643397643797643197643597643297643697643497643
private theorem cert6255 : Certified 6255 6300 := from_many 6255 records6255 (by decide +kernel)
private def records6300 : List Rule := decodeRules 45 0x1574535574532574536574534574532474536474534474533374537374531374535374532374536374534374533274537274531274535274532274536274534274533174537174531174535174532174536174534174536c65534c65531665535665534665532465531265535265534265535664534664531264533f76437f76431f76435f7643
private theorem cert6300 : Certified 6300 6345 := from_many 6300 records6300 (by decide +kernel)
private def records6345 : List Rule := decodeRules 45 0x6d74534d74532c74536c74534c74533b74537b74531b74535b74532b74536b74534b74533a74537a74531a74535a74532a74536a74534a7453397453797453197453597453297453697453497453287453687453487453377453777453177453577453277453677453477453367453767453167453567453267453667453467453357453757453
private theorem cert6345 : Certified 6345 6390 := from_many 6345 records6345 (by decide +kernel)
private def records6390 : List Rule := decodeRules 45 0x7475531475535475532475536475534475533375537375531375535375532375536375534375533275537275531275535275532275536275534275533175537175531175535175532175536175534175537f74531f74535f74532f74536f74534f74533e74537e74531e74535e74532e74536e74534e74533d74537d74531d74535d74532d7453
private theorem cert6390 : Certified 6390 6435 := from_many 6390 records6390 (by decide +kernel)
private def records6435 : List Rule := decodeRules 45 0x6b75534b75533a75537a75531a75535a75532a75536a75534a7553397553797553197553597553297553697553497553387553787553187553587553287553687553487553377553777553177553577553277553677553477553367553767553167553567553267553667553467553357553757553157553557553257553657553457553347553
private theorem cert6435 : Certified 6435 6480 := from_many 6435 records6435 (by decide +kernel)
theorem proved : BasisPart 0 6480 := fromCert (certified_append (certified_append (certified_append (certified_append (certified_append (certified_append (certified_append cert0 cert45) (certified_append cert90 cert135)) (certified_append (certified_append cert180 cert225) (certified_append cert270 (certified_append cert315 cert360)))) (certified_append (certified_append (certified_append cert405 cert450) (certified_append cert495 cert540)) (certified_append (certified_append cert585 cert630) (certified_append cert675 (certified_append cert720 cert765))))) (certified_append (certified_append (certified_append (certified_append cert810 cert855) (certified_append cert900 cert945)) (certified_append (certified_append cert990 cert1035) (certified_append cert1080 (certified_append cert1125 cert1170)))) (certified_append (certified_append (certified_append cert1215 cert1260) (certified_append cert1305 cert1350)) (certified_append (certified_append cert1395 cert1440) (certified_append cert1485 (certified_append cert1530 cert1575)))))) (certified_append (certified_append (certified_append (certified_append (certified_append cert1620 cert1665) (certified_append cert1710 cert1755)) (certified_append (certified_append cert1800 cert1845) (certified_append cert1890 (certified_append cert1935 cert1980)))) (certified_append (certified_append (certified_append cert2025 cert2070) (certified_append cert2115 cert2160)) (certified_append (certified_append cert2205 cert2250) (certified_append cert2295 (certified_append cert2340 cert2385))))) (certified_append (certified_append (certified_append (certified_append cert2430 cert2475) (certified_append cert2520 cert2565)) (certified_append (certified_append cert2610 cert2655) (certified_append cert2700 (certified_append cert2745 cert2790)))) (certified_append (certified_append (certified_append cert2835 cert2880) (certified_append cert2925 cert2970)) (certified_append (certified_append cert3015 cert3060) (certified_append cert3105 (certified_append cert3150 cert3195))))))) (certified_append (certified_append (certified_append (certified_append (certified_append (certified_append cert3240 cert3285) (certified_append cert3330 cert3375)) (certified_append (certified_append cert3420 cert3465) (certified_append cert3510 (certified_append cert3555 cert3600)))) (certified_append (certified_append (certified_append cert3645 cert3690) (certified_append cert3735 cert3780)) (certified_append (certified_append cert3825 cert3870) (certified_append cert3915 (certified_append cert3960 cert4005))))) (certified_append (certified_append (certified_append (certified_append cert4050 cert4095) (certified_append cert4140 cert4185)) (certified_append (certified_append cert4230 cert4275) (certified_append cert4320 (certified_append cert4365 cert4410)))) (certified_append (certified_append (certified_append cert4455 cert4500) (certified_append cert4545 cert4590)) (certified_append (certified_append cert4635 cert4680) (certified_append cert4725 (certified_append cert4770 cert4815)))))) (certified_append (certified_append (certified_append (certified_append (certified_append cert4860 cert4905) (certified_append cert4950 cert4995)) (certified_append (certified_append cert5040 cert5085) (certified_append cert5130 (certified_append cert5175 cert5220)))) (certified_append (certified_append (certified_append cert5265 cert5310) (certified_append cert5355 cert5400)) (certified_append (certified_append cert5445 cert5490) (certified_append cert5535 (certified_append cert5580 cert5625))))) (certified_append (certified_append (certified_append (certified_append cert5670 cert5715) (certified_append cert5760 cert5805)) (certified_append (certified_append cert5850 cert5895) (certified_append cert5940 (certified_append cert5985 cert6030)))) (certified_append (certified_append (certified_append cert6075 cert6120) (certified_append cert6165 cert6210)) (certified_append (certified_append cert6255 cert6300) (certified_append cert6345 (certified_append cert6390 cert6435))))))))
end Excelsior.FourBasis
theorem Tap.four_tc_basis : Tap.four_tc_basis.Statement := Excelsior.FourBasis.proved
