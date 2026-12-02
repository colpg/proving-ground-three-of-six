import Tap.Statements
namespace FourThresholdBase12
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
private def record144 : List Rule := [.evalGate 5 5 7 11 false true false, .evalGate 5 5 7 11 true false true, .evalGate 5 5 7 11 true false false, .evalGate 5 5 7 11 true true true, .evalGate 5 5 7 11 true true false, .evalGate 5 5 7 12 false false true, .evalGate 5 5 7 12 false true true, .evalGate 5 5 7 12 false true false, .evalGate 5 5 7 12 true false true, .evalGate 5 5 7 12 true false false, .evalGate 5 5 7 12 true true true, .evalGate 5 5 7 12 true true false, .evalGate 5 5 7 13 false false true, .evalGate 5 5 7 13 false true true, .evalGate 5 5 7 13 false true false, .evalGate 5 5 7 13 true false true, .evalGate 5 5 7 13 true false false, .evalGate 5 5 7 13 true true true, .evalGate 5 5 7 13 true true false, .evalGate 5 5 7 14 false false true, .evalGate 5 5 7 14 false true true, .evalGate 5 5 7 14 false true false, .evalGate 5 5 7 14 true false true, .evalGate 5 5 7 14 true false false, .evalGate 5 5 7 14 true true true, .evalGate 5 5 7 14 true true false, .evalGate 5 5 7 15 false false true, .evalGate 5 5 7 15 false true true, .evalGate 5 5 7 15 false true false, .evalGate 5 5 7 15 true false true, .evalGate 5 5 7 15 true false false, .evalGate 5 5 7 15 true true true, .evalGate 5 5 7 15 true true false, .evalGate 5 6 7 1 false false true, .evalGate 5 6 7 1 false true true, .evalGate 5 6 7 1 false true false, .evalGate 5 6 7 1 true false true, .evalGate 5 6 7 1 true false false, .evalGate 5 6 7 1 true true true, .evalGate 5 6 7 1 true true false, .evalGate 5 6 7 2 false false true, .evalGate 5 6 7 2 false true true, .evalGate 5 6 7 2 false true false, .evalGate 5 6 7 2 true false true, .evalGate 5 6 7 2 true false false]
theorem basis144 : Certified 6480 6525 := from_many 6480 record144 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record145 : List Rule := [.evalGate 5 6 7 2 true true true, .evalGate 5 6 7 2 true true false, .evalGate 5 6 7 3 false false true, .evalGate 5 6 7 3 false true true, .evalGate 5 6 7 3 false true false, .evalGate 5 6 7 3 true false true, .evalGate 5 6 7 3 true false false, .evalGate 5 6 7 3 true true true, .evalGate 5 6 7 3 true true false, .evalGate 5 6 7 4 false false true, .evalGate 5 6 7 4 false true true, .evalGate 5 6 7 4 false true false, .evalGate 5 6 7 4 true false true, .evalGate 5 6 7 4 true false false, .evalGate 5 6 7 4 true true true, .evalGate 5 6 7 4 true true false, .evalGate 5 6 7 5 false false true, .evalGate 5 6 7 5 false true true, .evalGate 5 6 7 5 false true false, .evalGate 5 6 7 5 true false true, .evalGate 5 6 7 5 true false false, .evalGate 5 6 7 5 true true true, .evalGate 5 6 7 5 true true false, .evalGate 5 6 7 6 false false true, .evalGate 5 6 7 6 false true true, .evalGate 5 6 7 6 false true false, .evalGate 5 6 7 6 true false true, .evalGate 5 6 7 6 true false false, .evalGate 5 6 7 6 true true true, .evalGate 5 6 7 6 true true false, .evalGate 5 6 7 7 false false true, .evalGate 5 6 7 7 false true true, .evalGate 5 6 7 7 false true false, .evalGate 5 6 7 7 true false true, .evalGate 5 6 7 7 true false false, .evalGate 5 6 7 7 true true true, .evalGate 5 6 7 7 true true false, .evalGate 5 6 7 8 false false true, .evalGate 5 6 7 8 false true true, .evalGate 5 6 7 8 false true false, .evalGate 5 6 7 8 true false true, .evalGate 5 6 7 8 true false false, .evalGate 5 6 7 8 true true true, .evalGate 5 6 7 8 true true false, .evalGate 5 6 7 9 false false true]
theorem basis145 : Certified 6525 6570 := from_many 6525 record145 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record146 : List Rule := [.evalGate 5 6 7 9 false true true, .evalGate 5 6 7 9 false true false, .evalGate 5 6 7 9 true false true, .evalGate 5 6 7 9 true false false, .evalGate 5 6 7 9 true true true, .evalGate 5 6 7 9 true true false, .evalGate 5 6 7 10 false false true, .evalGate 5 6 7 10 false true true, .evalGate 5 6 7 10 false true false, .evalGate 5 6 7 10 true false true, .evalGate 5 6 7 10 true false false, .evalGate 5 6 7 10 true true true, .evalGate 5 6 7 10 true true false, .evalGate 5 6 7 11 false false true, .evalGate 5 6 7 11 false true true, .evalGate 5 6 7 11 false true false, .evalGate 5 6 7 11 true false true, .evalGate 5 6 7 11 true false false, .evalGate 5 6 7 11 true true true, .evalGate 5 6 7 11 true true false, .evalGate 5 6 7 12 false false true, .evalGate 5 6 7 12 false true true, .evalGate 5 6 7 12 false true false, .evalGate 5 6 7 12 true false true, .evalGate 5 6 7 12 true false false, .evalGate 5 6 7 12 true true true, .evalGate 5 6 7 12 true true false, .evalGate 5 6 7 13 false false true, .evalGate 5 6 7 13 false true true, .evalGate 5 6 7 13 false true false, .evalGate 5 6 7 13 true false true, .evalGate 5 6 7 13 true false false, .evalGate 5 6 7 13 true true true, .evalGate 5 6 7 13 true true false, .evalGate 5 6 7 14 false false true, .evalGate 5 6 7 14 false true true, .evalGate 5 6 7 14 false true false, .evalGate 5 6 7 14 true false true, .evalGate 5 6 7 14 true false false, .evalGate 5 6 7 14 true true true, .evalGate 5 6 7 14 true true false, .evalGate 5 6 7 15 false false true, .evalGate 5 6 7 15 false true true, .evalGate 5 6 7 15 false true false, .evalGate 5 6 7 15 true false true]
theorem basis146 : Certified 6570 6615 := from_many 6570 record146 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record147 : List Rule := [.evalGate 5 6 7 15 true false false, .evalGate 5 6 7 15 true true true, .evalGate 5 6 7 15 true true false, .evalGate 5 4 8 1 false false true, .evalGate 5 4 8 1 false true true, .evalGate 5 4 8 1 false true false, .evalGate 5 4 8 1 true false true, .evalGate 5 4 8 1 true false false, .evalGate 5 4 8 1 true true true, .evalGate 5 4 8 1 true true false, .evalGate 5 4 8 2 false false true, .evalGate 5 4 8 2 false true true, .evalGate 5 4 8 2 false true false, .evalGate 5 4 8 2 true false true, .evalGate 5 4 8 2 true false false, .evalGate 5 4 8 2 true true true, .evalGate 5 4 8 2 true true false, .evalGate 5 4 8 3 false false true, .evalGate 5 4 8 3 false true true, .evalGate 5 4 8 3 false true false, .evalGate 5 4 8 3 true false true, .evalGate 5 4 8 3 true false false, .evalGate 5 4 8 3 true true true, .evalGate 5 4 8 3 true true false, .evalGate 5 4 8 4 false false true, .evalGate 5 4 8 4 false true true, .evalGate 5 4 8 4 false true false, .evalGate 5 4 8 5 false false true, .evalGate 5 4 8 5 false true true, .evalGate 5 4 8 5 false true false, .evalGate 5 4 8 5 true false true, .evalGate 5 4 8 5 true false false, .evalGate 5 4 8 5 true true true, .evalGate 5 4 8 5 true true false, .evalGate 5 4 8 6 false false true, .evalGate 5 4 8 6 false true true, .evalGate 5 4 8 6 false true false, .evalGate 5 4 8 6 true false true, .evalGate 5 4 8 6 true false false, .evalGate 5 4 8 6 true true true, .evalGate 5 4 8 6 true true false, .evalGate 5 4 8 7 false false true, .evalGate 5 4 8 7 false true true, .evalGate 5 4 8 7 false true false, .evalGate 5 4 8 7 true false true]
theorem basis147 : Certified 6615 6660 := from_many 6615 record147 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record148 : List Rule := [.evalGate 5 4 8 7 true false false, .evalGate 5 4 8 7 true true true, .evalGate 5 4 8 7 true true false, .evalGate 5 4 8 8 false false true, .evalGate 5 4 8 8 false true true, .evalGate 5 4 8 8 false true false, .evalGate 5 4 8 9 false false true, .evalGate 5 4 8 9 false true true, .evalGate 5 4 8 9 false true false, .evalGate 5 4 8 9 true false true, .evalGate 5 4 8 9 true false false, .evalGate 5 4 8 9 true true true, .evalGate 5 4 8 9 true true false, .evalGate 5 4 8 10 false false true, .evalGate 5 4 8 10 false true true, .evalGate 5 4 8 10 false true false, .evalGate 5 4 8 10 true false true, .evalGate 5 4 8 10 true false false, .evalGate 5 4 8 10 true true true, .evalGate 5 4 8 10 true true false, .evalGate 5 4 8 11 false false true, .evalGate 5 4 8 11 false true true, .evalGate 5 4 8 11 false true false, .evalGate 5 4 8 11 true false true, .evalGate 5 4 8 11 true false false, .evalGate 5 4 8 11 true true true, .evalGate 5 4 8 11 true true false, .evalGate 5 4 8 12 false false true, .evalGate 5 4 8 12 false true true, .evalGate 5 4 8 12 false true false, .evalGate 5 4 8 13 false false true, .evalGate 5 4 8 13 false true false, .evalGate 5 4 8 13 true false true, .evalGate 5 4 8 13 true false false, .evalGate 5 4 8 13 true true true, .evalGate 5 4 8 13 true true false, .evalGate 5 4 8 14 false false true, .evalGate 5 4 8 14 false true false, .evalGate 5 4 8 14 true false true, .evalGate 5 4 8 14 true false false, .evalGate 5 4 8 14 true true true, .evalGate 5 4 8 14 true true false, .evalGate 5 4 8 15 false false true, .evalGate 5 4 8 15 false true true, .evalGate 5 4 8 15 false true false]
theorem basis148 : Certified 6660 6705 := from_many 6660 record148 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record149 : List Rule := [.evalGate 5 4 8 15 true false true, .evalGate 5 4 8 15 true false false, .evalGate 5 4 8 15 true true true, .evalGate 5 4 8 15 true true false, .evalGate 5 5 8 1 false false true, .evalGate 5 5 8 1 false true true, .evalGate 5 5 8 1 false true false, .evalGate 5 5 8 1 true false true, .evalGate 5 5 8 1 true false false, .evalGate 5 5 8 1 true true true, .evalGate 5 5 8 1 true true false, .evalGate 5 5 8 2 false false true, .evalGate 5 5 8 2 false true true, .evalGate 5 5 8 2 false true false, .evalGate 5 5 8 2 true false true, .evalGate 5 5 8 2 true false false, .evalGate 5 5 8 2 true true true, .evalGate 5 5 8 2 true true false, .evalGate 5 5 8 3 false false true, .evalGate 5 5 8 3 false true true, .evalGate 5 5 8 3 false true false, .evalGate 5 5 8 3 true false true, .evalGate 5 5 8 3 true false false, .evalGate 5 5 8 3 true true true, .evalGate 5 5 8 3 true true false, .evalGate 5 5 8 4 false false true, .evalGate 5 5 8 4 false true true, .evalGate 5 5 8 4 false true false, .evalGate 5 5 8 4 true false true, .evalGate 5 5 8 4 true false false, .evalGate 5 5 8 4 true true true, .evalGate 5 5 8 4 true true false, .evalGate 5 5 8 5 false false true, .evalGate 5 5 8 5 false true true, .evalGate 5 5 8 5 false true false, .evalGate 5 5 8 5 true false true, .evalGate 5 5 8 5 true false false, .evalGate 5 5 8 5 true true true, .evalGate 5 5 8 5 true true false, .evalGate 5 5 8 6 false false true, .evalGate 5 5 8 6 false true true, .evalGate 5 5 8 6 false true false, .evalGate 5 5 8 6 true false true, .evalGate 5 5 8 6 true false false, .evalGate 5 5 8 6 true true true]
theorem basis149 : Certified 6705 6750 := from_many 6705 record149 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record150 : List Rule := [.evalGate 5 5 8 6 true true false, .evalGate 5 5 8 7 false false true, .evalGate 5 5 8 7 false true true, .evalGate 5 5 8 7 false true false, .evalGate 5 5 8 7 true false true, .evalGate 5 5 8 7 true false false, .evalGate 5 5 8 7 true true true, .evalGate 5 5 8 7 true true false, .evalGate 5 5 8 8 false false true, .evalGate 5 5 8 8 false true true, .evalGate 5 5 8 8 false true false, .evalGate 5 5 8 8 true false true, .evalGate 5 5 8 8 true false false, .evalGate 5 5 8 8 true true true, .evalGate 5 5 8 8 true true false, .evalGate 5 5 8 9 false false true, .evalGate 5 5 8 9 false true true, .evalGate 5 5 8 9 false true false, .evalGate 5 5 8 9 true false true, .evalGate 5 5 8 9 true false false, .evalGate 5 5 8 9 true true true, .evalGate 5 5 8 9 true true false, .evalGate 5 5 8 10 false false true, .evalGate 5 5 8 10 false true true, .evalGate 5 5 8 10 false true false, .evalGate 5 5 8 10 true false true, .evalGate 5 5 8 10 true false false, .evalGate 5 5 8 10 true true true, .evalGate 5 5 8 10 true true false, .evalGate 5 5 8 11 false false true, .evalGate 5 5 8 11 false true true, .evalGate 5 5 8 11 false true false, .evalGate 5 5 8 11 true false true, .evalGate 5 5 8 11 true false false, .evalGate 5 5 8 11 true true true, .evalGate 5 5 8 11 true true false, .evalGate 5 5 8 12 false false true, .evalGate 5 5 8 12 false true true, .evalGate 5 5 8 12 false true false, .evalGate 5 5 8 12 true false true, .evalGate 5 5 8 12 true false false, .evalGate 5 5 8 12 true true true, .evalGate 5 5 8 12 true true false, .evalGate 5 5 8 13 false false true, .evalGate 5 5 8 13 false true true]
theorem basis150 : Certified 6750 6795 := from_many 6750 record150 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record151 : List Rule := [.evalGate 5 5 8 13 false true false, .evalGate 5 5 8 13 true false true, .evalGate 5 5 8 13 true false false, .evalGate 5 5 8 13 true true true, .evalGate 5 5 8 13 true true false, .evalGate 5 5 8 14 false false true, .evalGate 5 5 8 14 false true true, .evalGate 5 5 8 14 false true false, .evalGate 5 5 8 14 true false true, .evalGate 5 5 8 14 true false false, .evalGate 5 5 8 14 true true true, .evalGate 5 5 8 14 true true false, .evalGate 5 5 8 15 false false true, .evalGate 5 5 8 15 false true true, .evalGate 5 5 8 15 false true false, .evalGate 5 5 8 15 true false true, .evalGate 5 5 8 15 true false false, .evalGate 5 5 8 15 true true true, .evalGate 5 5 8 15 true true false, .evalGate 5 6 8 1 false false true, .evalGate 5 6 8 1 false true true, .evalGate 5 6 8 1 false true false, .evalGate 5 6 8 1 true false true, .evalGate 5 6 8 1 true false false, .evalGate 5 6 8 1 true true true, .evalGate 5 6 8 1 true true false, .evalGate 5 6 8 2 false false true, .evalGate 5 6 8 2 false true true, .evalGate 5 6 8 2 false true false, .evalGate 5 6 8 2 true false true, .evalGate 5 6 8 2 true false false, .evalGate 5 6 8 2 true true true, .evalGate 5 6 8 2 true true false, .evalGate 5 6 8 3 false false true, .evalGate 5 6 8 3 false true true, .evalGate 5 6 8 3 false true false, .evalGate 5 6 8 3 true false true, .evalGate 5 6 8 3 true false false, .evalGate 5 6 8 3 true true true, .evalGate 5 6 8 3 true true false, .evalGate 5 6 8 4 false false true, .evalGate 5 6 8 4 false true true, .evalGate 5 6 8 4 false true false, .evalGate 5 6 8 4 true false true, .evalGate 5 6 8 4 true false false]
theorem basis151 : Certified 6795 6840 := from_many 6795 record151 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record152 : List Rule := [.evalGate 5 6 8 4 true true true, .evalGate 5 6 8 4 true true false, .evalGate 5 6 8 5 false false true, .evalGate 5 6 8 5 false true true, .evalGate 5 6 8 5 false true false, .evalGate 5 6 8 5 true false true, .evalGate 5 6 8 5 true false false, .evalGate 5 6 8 5 true true true, .evalGate 5 6 8 5 true true false, .evalGate 5 6 8 6 false false true, .evalGate 5 6 8 6 false true true, .evalGate 5 6 8 6 false true false, .evalGate 5 6 8 6 true false true, .evalGate 5 6 8 6 true false false, .evalGate 5 6 8 6 true true true, .evalGate 5 6 8 6 true true false, .evalGate 5 6 8 7 false false true, .evalGate 5 6 8 7 false true true, .evalGate 5 6 8 7 false true false, .evalGate 5 6 8 7 true false true, .evalGate 5 6 8 7 true false false, .evalGate 5 6 8 7 true true true, .evalGate 5 6 8 7 true true false, .evalGate 5 6 8 8 false false true, .evalGate 5 6 8 8 false true true, .evalGate 5 6 8 8 false true false, .evalGate 5 6 8 8 true false true, .evalGate 5 6 8 8 true false false, .evalGate 5 6 8 8 true true true, .evalGate 5 6 8 8 true true false, .evalGate 5 6 8 9 false false true, .evalGate 5 6 8 9 false true true, .evalGate 5 6 8 9 false true false, .evalGate 5 6 8 9 true false true, .evalGate 5 6 8 9 true false false, .evalGate 5 6 8 9 true true true, .evalGate 5 6 8 9 true true false, .evalGate 5 6 8 10 false false true, .evalGate 5 6 8 10 false true true, .evalGate 5 6 8 10 false true false, .evalGate 5 6 8 10 true false true, .evalGate 5 6 8 10 true false false, .evalGate 5 6 8 10 true true true, .evalGate 5 6 8 10 true true false, .evalGate 5 6 8 11 false false true]
theorem basis152 : Certified 6840 6885 := from_many 6840 record152 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record153 : List Rule := [.evalGate 5 6 8 11 false true true, .evalGate 5 6 8 11 false true false, .evalGate 5 6 8 11 true false true, .evalGate 5 6 8 11 true false false, .evalGate 5 6 8 11 true true true, .evalGate 5 6 8 11 true true false, .evalGate 5 6 8 12 false false true, .evalGate 5 6 8 12 false true true, .evalGate 5 6 8 12 false true false, .evalGate 5 6 8 12 true false true, .evalGate 5 6 8 12 true false false, .evalGate 5 6 8 12 true true true, .evalGate 5 6 8 12 true true false, .evalGate 5 6 8 13 false false true, .evalGate 5 6 8 13 false true true, .evalGate 5 6 8 13 false true false, .evalGate 5 6 8 13 true false true, .evalGate 5 6 8 13 true false false, .evalGate 5 6 8 13 true true true, .evalGate 5 6 8 13 true true false, .evalGate 5 6 8 14 false false true, .evalGate 5 6 8 14 false true true, .evalGate 5 6 8 14 false true false, .evalGate 5 6 8 14 true false true, .evalGate 5 6 8 14 true false false, .evalGate 5 6 8 14 true true true, .evalGate 5 6 8 14 true true false, .evalGate 5 6 8 15 false false true, .evalGate 5 6 8 15 false true true, .evalGate 5 6 8 15 false true false, .evalGate 5 6 8 15 true false true, .evalGate 5 6 8 15 true false false, .evalGate 5 6 8 15 true true true, .evalGate 5 6 8 15 true true false, .evalGate 5 7 8 1 false false true, .evalGate 5 7 8 1 false true true, .evalGate 5 7 8 1 false true false, .evalGate 5 7 8 1 true false true, .evalGate 5 7 8 1 true false false, .evalGate 5 7 8 1 true true true, .evalGate 5 7 8 1 true true false, .evalGate 5 7 8 2 false false true, .evalGate 5 7 8 2 false true true, .evalGate 5 7 8 2 false true false, .evalGate 5 7 8 2 true false true]
theorem basis153 : Certified 6885 6930 := from_many 6885 record153 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record154 : List Rule := [.evalGate 5 7 8 2 true false false, .evalGate 5 7 8 2 true true true, .evalGate 5 7 8 2 true true false, .evalGate 5 7 8 3 false false true, .evalGate 5 7 8 3 false true true, .evalGate 5 7 8 3 false true false, .evalGate 5 7 8 3 true false true, .evalGate 5 7 8 3 true false false, .evalGate 5 7 8 3 true true true, .evalGate 5 7 8 3 true true false, .evalGate 5 7 8 4 false false true, .evalGate 5 7 8 4 false true true, .evalGate 5 7 8 4 false true false, .evalGate 5 7 8 4 true false true, .evalGate 5 7 8 4 true false false, .evalGate 5 7 8 4 true true true, .evalGate 5 7 8 4 true true false, .evalGate 5 7 8 5 false false true, .evalGate 5 7 8 5 false true true, .evalGate 5 7 8 5 false true false, .evalGate 5 7 8 5 true false true, .evalGate 5 7 8 5 true false false, .evalGate 5 7 8 5 true true true, .evalGate 5 7 8 5 true true false, .evalGate 5 7 8 6 false false true, .evalGate 5 7 8 6 false true true, .evalGate 5 7 8 6 false true false, .evalGate 5 7 8 6 true false true, .evalGate 5 7 8 6 true false false, .evalGate 5 7 8 6 true true true, .evalGate 5 7 8 6 true true false, .evalGate 5 7 8 7 false false true, .evalGate 5 7 8 7 false true true, .evalGate 5 7 8 7 false true false, .evalGate 5 7 8 7 true false true, .evalGate 5 7 8 7 true false false, .evalGate 5 7 8 7 true true true, .evalGate 5 7 8 7 true true false, .evalGate 5 7 8 8 false false true, .evalGate 5 7 8 8 false true true, .evalGate 5 7 8 8 false true false, .evalGate 5 7 8 8 true false true, .evalGate 5 7 8 8 true false false, .evalGate 5 7 8 8 true true true, .evalGate 5 7 8 8 true true false]
theorem basis154 : Certified 6930 6975 := from_many 6930 record154 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record155 : List Rule := [.evalGate 5 7 8 9 false false true, .evalGate 5 7 8 9 false true true, .evalGate 5 7 8 9 false true false, .evalGate 5 7 8 9 true false true, .evalGate 5 7 8 9 true false false, .evalGate 5 7 8 9 true true true, .evalGate 5 7 8 9 true true false, .evalGate 5 7 8 10 false false true, .evalGate 5 7 8 10 false true true, .evalGate 5 7 8 10 false true false, .evalGate 5 7 8 10 true false true, .evalGate 5 7 8 10 true false false, .evalGate 5 7 8 10 true true true, .evalGate 5 7 8 10 true true false, .evalGate 5 7 8 11 false false true, .evalGate 5 7 8 11 false true true, .evalGate 5 7 8 11 false true false, .evalGate 5 7 8 11 true false true, .evalGate 5 7 8 11 true false false, .evalGate 5 7 8 11 true true true, .evalGate 5 7 8 11 true true false, .evalGate 5 7 8 12 false false true, .evalGate 5 7 8 12 false true true, .evalGate 5 7 8 12 false true false, .evalGate 5 7 8 12 true false true, .evalGate 5 7 8 12 true false false, .evalGate 5 7 8 12 true true true, .evalGate 5 7 8 12 true true false, .evalGate 5 7 8 13 false false true, .evalGate 5 7 8 13 false true true, .evalGate 5 7 8 13 false true false, .evalGate 5 7 8 13 true false true, .evalGate 5 7 8 13 true false false, .evalGate 5 7 8 13 true true true, .evalGate 5 7 8 13 true true false, .evalGate 5 7 8 14 false false true, .evalGate 5 7 8 14 false true true, .evalGate 5 7 8 14 false true false, .evalGate 5 7 8 14 true false true, .evalGate 5 7 8 14 true false false, .evalGate 5 7 8 14 true true true, .evalGate 5 7 8 14 true true false, .evalGate 5 7 8 15 false false true, .evalGate 5 7 8 15 false true true, .evalGate 5 7 8 15 false true false]
theorem basis155 : Certified 6975 7020 := from_many 6975 record155 (by decide +kernel)
theorem proved : BasisPart 6480 7020 := fromCert (certified_append basis144 (certified_append basis145 (certified_append basis146 (certified_append basis147 (certified_append basis148 (certified_append basis149 (certified_append basis150 (certified_append basis151 (certified_append basis152 (certified_append basis153 (certified_append basis154 basis155)))))))))))
end FourThresholdBase12
theorem Tap.four_t_base_12 : Tap.four_t_base_12.Statement := FourThresholdBase12.proved
