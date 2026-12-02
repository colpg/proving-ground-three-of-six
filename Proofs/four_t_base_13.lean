import Tap.Statements
namespace FourThresholdBase13
open Circuits KardashevFourNormal KardashevFourChain KardashevFourBridge KardashevSmallRUP KardashevFourRUP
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
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record156 : List Rule := [.evalGate 5 7 8 15 true false true, .evalGate 5 7 8 15 true false false, .evalGate 5 7 8 15 true true true, .evalGate 5 7 8 15 true true false, .choose 0, .used 5, .choose 1, .choose 2, .used 4, .choose 3, .used 3, .choose 4, .used 2, .used 1, .choose 5, .used 0, .choose 6, .label 0 0 1 2, .label 0 0 1 3, .label 0 1 0 2, .label 0 1 2 3, .label 0 2 0 3, .label 1 2 0 3, .label 1 2 1 3, .label 1 2 3 4, .label 2 2 0 3, .label 2 2 1 3, .label 2 2 3 4, .label 2 2 3 5, .label 3 2 0 3, .label 3 2 1 3, .label 3 2 3 4, .label 3 2 3 5, .label 3 2 3 6, .label 4 2 1 3, .label 4 2 3 5, .label 4 2 3 6, .label 4 2 3 7, .label 5 2 3 7, .label 5 2 3 8, .label 6 2 3 9, .block 1312, .block 1297, .block 1408, .block 1381]
theorem basis156 : Certified 7020 7065 := from_many 7020 record156 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record157 : List Rule := [.block 1343, .block 1336, .block 1340, .block 1311, .block 1296, .block 1341, .block 1339, .block 1314, .block 1299, .block 1412, .block 1383, .block 1348, .block 1338, .block 1345, .block 1313, .block 1298, .block 1346, .block 1344, .block 723, .block 1320, .block 1302, .block 1316, .block 1301, .block 1308, .block 1295, .block 761, .block 750, .block 1315, .block 1300, .block 1307, .block 1294, .block 1229, .block 1223, .block 1228, .block 1222, .block 1226, .block 1221, .block 1224, .block 1220, .block 442, .block 441, .block 1306, .block 1293, .block 726, .block 760]
theorem basis157 : Certified 7065 7110 := from_many 7065 record157 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record158 : List Rule := [.block 749, .block 666, .block 1495, .block 431, .block 1487, .block 1305, .block 1292, .block 752, .block 746, .block 1086, .block 931, .block 754, .block 748, .block 753, .block 747, .block 751, .block 745, .block 477, .block 473, .block 1034, .block 970, .block 478, .block 474, .block 1043, .block 974, .block 484, .block 476, .block 1101, .block 996, .block 483, .block 475, .block 610, .block 581, .block 681, .block 1231, .block 1161, .block 948, .block 1091, .block 932, .block 1480, .block 1138, .block 1303, .block 1066, .block 1044, .block 975]
theorem basis158 : Certified 7110 7155 := from_many 7110 record158 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record159 : List Rule := [.block 1230, .block 1050, .block 735, .block 1174, .block 732, .block 616, .block 623, .block 589, .block 692, .block 1333, .block 1163, .block 950, .block 1482, .block 1140, .block 1063, .block 985, .block 1354, .block 1071, .block 37, .block 11, .block 437, .block 1057, .block 981, .block 1332, .block 1068, .block 763, .block 1177, .block 762, .block 624, .block 407, .block 399, .block 443, .block 1331, .block 408, .block 400, .block 255, .block 245, .block 415, .block 402, .block 427, .block 403, .block 445, .block 271, .block 447, .block 371]
theorem basis159 : Certified 7155 7200 := from_many 7155 record159 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record160 : List Rule := [.block 839, .block 1451, .block 448, .block 884, .block 1092, .block 933, .block 1304, .block 1067, .block 613, .block 584, .block 357, .block 289, .block 1095, .block 990, .block 744, .block 381, .block 343, .block 849, .block 1461, .block 612, .block 583, .block 319, .block 299, .block 642, .block 591, .block 377, .block 329, .block 845, .block 1457, .block 661, .block 5, .block 31, .block 660, .block 30, .block 7, .block 1137, .block 1003, .block 1503, .block 1144, .block 1136, .block 1002, .block 1502, .block 1143, .block 1330, .block 223]
theorem basis160 : Certified 7200 7245 := from_many 7200 record160 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record161 : List Rule := [.block 217, .block 20, .block 237, .block 6, .block 32, .block 12, .block 40, .block 611, .block 582, .block 313, .block 293, .block 641, .block 590, .block 662, .block 594, .block 367, .block 323, .block 835, .block 1447, .block 883, .block 672, .block 281, .block 522, .block 691, .block 1287, .block 361, .block 695, .block 554, .block 697, .block 277, .block 259, .block 518, .block 1283, .block 553, .block 436, .block 263, .block 249, .block 1060, .block 982, .block 275, .block 765, .block 1178, .block 387, .block 855, .block 1467]
theorem basis161 : Certified 7245 7290 := from_many 7245 record161 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record162 : List Rule := [.block 1427, .block 1064, .block 986, .block 1355, .block 1072, .block 1062, .block 984, .block 1353, .block 1070, .block 618, .block 568, .block 605, .block 567, .block 337, .block 307, .block 1113, .block 936, .block 767, .block 395, .block 355, .block 863, .block 1475, .block 335, .block 305, .block 1112, .block 935, .block 766, .block 393, .block 353, .block 861, .block 1473, .block 27, .block 674, .block 1158, .block 945, .block 1040, .block 910, .block 1477, .block 1129, .block 26, .block 673, .block 1157, .block 944, .block 1054, .block 915]
theorem basis162 : Certified 7290 7335 := from_many 7290 record162 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record163 : List Rule := [.block 1476, .block 1128, .block 19, .block 235, .block 215, .block 231, .block 29, .block 39, .block 17, .block 18, .block 233, .block 229, .block 221, .block 28, .block 38, .block 9, .block 333, .block 303, .block 1111, .block 934, .block 764, .block 385, .block 347, .block 853, .block 1465, .block 487, .block 1171, .block 488, .block 1173, .block 490, .block 287, .block 528, .block 1352, .block 1334, .block 365, .block 1182, .block 489, .block 285, .block 269, .block 526, .block 1350, .block 717, .block 715, .block 645, .block 1433]
theorem basis163 : Certified 7335 7380 := from_many 7335 record163 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record164 : List Rule := [.block 191, .block 825, .block 716, .block 708, .block 703, .block 644, .block 1432, .block 190, .block 824, .block 714, .block 700, .block 711, .block 640, .block 1329, .block 637, .block 1326, .block 720, .block 823, .block 798, .block 729, .block 1426, .block 1392, .block 1420, .block 1389, .block 665, .block 1494, .block 430, .block 1486, .block 1400, .block 1379, .block 820, .block 795, .block 1417, .block 1386, .block 1397, .block 1376, .block 1277, .block 1253, .block 1274, .block 1250, .block 688, .block 1271, .block 685, .block 1247, .block 1268]
theorem basis164 : Certified 7380 7425 := from_many 7380 record164 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record165 : List Rule := [.block 1244, .block 1262, .block 1241, .block 1256, .block 1238, .block 257, .block 247, .block 273, .block 373, .block 841, .block 1453, .block 1406, .block 359, .block 291, .block 383, .block 345, .block 851, .block 811, .block 1463, .block 1119, .block 321, .block 301, .block 379, .block 331, .block 847, .block 654, .block 1459, .block 1423, .block 225, .block 219, .block 25, .block 239, .block 315, .block 295, .block 369, .block 325, .block 837, .block 649, .block 1449, .block 1403, .block 283, .block 524, .block 1289, .block 1265, .block 363]
theorem basis165 : Certified 7425 7470 := from_many 7425 record165 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record166 : List Rule := [.block 279, .block 261, .block 520, .block 420, .block 1285, .block 1259, .block 719, .block 822, .block 797, .block 728, .block 1425, .block 1391, .block 1419, .block 1388, .block 664, .block 1493, .block 429, .block 1485, .block 1399, .block 1378, .block 819, .block 794, .block 1416, .block 1385, .block 1396, .block 1375, .block 1276, .block 1252, .block 1273, .block 1249, .block 687, .block 1270, .block 684, .block 1246, .block 1267, .block 1243, .block 1261, .block 1240, .block 1255, .block 1237, .block 256, .block 246, .block 272, .block 372, .block 840]
theorem basis166 : Certified 7470 7515 := from_many 7470 record166 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record167 : List Rule := [.block 1452, .block 1405, .block 358, .block 290, .block 382, .block 344, .block 850, .block 810, .block 1462, .block 1118, .block 320, .block 300, .block 378, .block 330, .block 846, .block 653, .block 1458, .block 1422, .block 224, .block 218, .block 24, .block 238, .block 314, .block 294, .block 368, .block 324, .block 836, .block 648, .block 1448, .block 1402, .block 282, .block 523, .block 1288, .block 1264, .block 362, .block 278, .block 260, .block 519, .block 419, .block 1284, .block 1258, .block 800, .block 787, .block 799, .block 786]
theorem basis167 : Certified 7515 7560 := from_many 7515 record167 (by decide +kernel)
theorem proved : BasisPart 7020 7560 := fromCert (certified_append basis156 (certified_append basis157 (certified_append basis158 (certified_append basis159 (certified_append basis160 (certified_append basis161 (certified_append basis162 (certified_append basis163 (certified_append basis164 (certified_append basis165 (certified_append basis166 basis167)))))))))))
end FourThresholdBase13
theorem Tap.four_t_base_13 : Tap.four_t_base_13.Statement := FourThresholdBase13.proved
