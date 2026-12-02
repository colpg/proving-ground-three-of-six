import Tap.Statements
namespace FourThresholdBase14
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
private def record168 : List Rule := [.block 1097, .block 992, .block 1442, .block 1107, .block 1096, .block 991, .block 1441, .block 1106, .block 172, .block 626, .block 171, .block 625, .block 602, .block 566, .block 598, .block 564, .block 630, .block 570, .block 597, .block 563, .block 629, .block 569, .block 601, .block 565, .block 743, .block 620, .block 742, .block 619, .block 174, .block 182, .block 508, .block 450, .block 460, .block 195, .block 3, .block 173, .block 181, .block 506, .block 457, .block 453, .block 194, .block 1, .block 544, .block 536, .block 1150]
theorem basis168 : Certified 7560 7605 := from_many 7560 record168 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record169 : List Rule := [.block 943, .block 831, .block 558, .block 548, .block 891, .block 1511, .block 542, .block 534, .block 1149, .block 942, .block 830, .block 556, .block 546, .block 889, .block 1509, .block 658, .block 1431, .block 656, .block 1429, .block 203, .block 804, .block 699, .block 710, .block 201, .block 802, .block 698, .block 709, .block 657, .block 1430, .block 655, .block 1428, .block 202, .block 803, .block 707, .block 702, .block 200, .block 801, .block 706, .block 701, .block 639, .block 1328, .block 636, .block 1325, .block 638, .block 1327]
theorem basis169 : Certified 7605 7650 := from_many 7605 record169 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record170 : List Rule := [.block 635, .block 1324, .block 875, .block 869, .block 873, .block 867, .block 540, .block 532, .block 562, .block 552, .block 895, .block 881, .block 1515, .block 1156, .block 538, .block 530, .block 560, .block 550, .block 893, .block 879, .block 1513, .block 1154, .block 36, .block 482, .block 466, .block 472, .block 34, .block 480, .block 470, .block 468, .block 874, .block 868, .block 872, .block 866, .block 539, .block 531, .block 561, .block 551, .block 894, .block 880, .block 1514, .block 1155, .block 537, .block 529, .block 559]
theorem basis170 : Certified 7650 7695 := from_many 7650 record170 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record171 : List Rule := [.block 549, .block 892, .block 878, .block 1512, .block 1153, .block 35, .block 481, .block 465, .block 471, .block 33, .block 479, .block 469, .block 467, .block 871, .block 865, .block 870, .block 864, .block 189, .block 507, .block 449, .block 459, .block 188, .block 505, .block 456, .block 452, .block 543, .block 535, .block 557, .block 547, .block 890, .block 877, .block 1510, .block 1152, .block 541, .block 533, .block 555, .block 545, .block 888, .block 876, .block 1508, .block 1151, .block 604, .block 576, .block 607, .block 578]
theorem basis171 : Certified 7695 7740 := from_many 7695 record171 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record172 : List Rule := [.block 603, .block 575, .block 606, .block 577, .block 1029, .block 903, .block 1014, .block 897, .block 1078, .block 923, .block 1013, .block 896, .block 1077, .block 922, .block 1028, .block 902, .block 1031, .block 905, .block 1016, .block 899, .block 1080, .block 925, .block 1015, .block 898, .block 1079, .block 924, .block 1030, .block 904, .block 251, .block 241, .block 1037, .block 973, .block 253, .block 243, .block 1047, .block 978, .block 250, .block 240, .block 1036, .block 972, .block 252, .block 242, .block 1046, .block 977, .block 411]
theorem basis172 : Certified 7740 7785 := from_many 7740 record172 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record173 : List Rule := [.block 267, .block 417, .block 205, .block 212, .block 410, .block 265, .block 416, .block 210, .block 207, .block 1133, .block 999, .block 1505, .block 1146, .block 1132, .block 998, .block 1504, .block 1145, .block 1033, .block 907, .block 1018, .block 901, .block 424, .block 2, .block 423, .block 0, .block 413, .block 628, .block 1082, .block 927, .block 1017, .block 900, .block 1291, .block 1059, .block 412, .block 627, .block 1081, .block 926, .block 1032, .block 906, .block 1290, .block 1058, .block 341, .block 311, .block 1116, .block 939]
theorem basis173 : Certified 7785 7830 := from_many 7785 record173 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record174 : List Rule := [.block 391, .block 351, .block 859, .block 1471, .block 887, .block 339, .block 309, .block 1115, .block 938, .block 389, .block 349, .block 857, .block 1469, .block 886, .block 266, .block 422, .block 204, .block 211, .block 264, .block 421, .block 209, .block 206, .block 340, .block 310, .block 390, .block 350, .block 858, .block 815, .block 1470, .block 1122, .block 338, .block 308, .block 388, .block 348, .block 856, .block 814, .block 1468, .block 1121, .block 1407, .block 1380, .block 1342, .block 1335, .block 705, .block 704, .block 725]
theorem basis174 : Certified 7830 7875 := from_many 7830 record174 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record175 : List Rule := [.block 722, .block 1322, .block 1410, .block 1213, .block 1188, .block 1203, .block 734, .block 731, .block 1219, .block 739, .block 736, .block 1214, .block 1217, .block 1209, .block 1187, .block 1202, .block 669, .block 1498, .block 434, .block 1490, .block 1208, .block 1186, .block 1201, .block 1207, .block 1185, .block 1200, .block 668, .block 1497, .block 433, .block 1489, .block 1205, .block 1184, .block 1199, .block 451, .block 461, .block 463, .block 462, .block 316, .block 296, .block 374, .block 326, .block 842, .block 650, .block 1454, .block 1409]
theorem basis175 : Certified 7875 7920 := from_many 7875 record175 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record176 : List Rule := [.block 226, .block 208, .block 1411, .block 1382, .block 1347, .block 1337, .block 713, .block 712, .block 724, .block 721, .block 1321, .block 1414, .block 1212, .block 1198, .block 1193, .block 733, .block 730, .block 1218, .block 740, .block 737, .block 1216, .block 1215, .block 1211, .block 1197, .block 1192, .block 670, .block 1499, .block 435, .block 1491, .block 1210, .block 1196, .block 1191, .block 1206, .block 1195, .block 1190, .block 667, .block 1496, .block 432, .block 1488, .block 1204, .block 1194, .block 1189, .block 458, .block 454, .block 464]
theorem basis176 : Certified 7920 7965 := from_many 7920 record176 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record177 : List Rule := [.block 455, .block 317, .block 297, .block 375, .block 327, .block 843, .block 651, .block 1455, .block 1413, .block 227, .block 213, .block 718, .block 821, .block 796, .block 727, .block 1424, .block 1390, .block 1418, .block 1387, .block 663, .block 1492, .block 428, .block 1484, .block 1398, .block 1377, .block 818, .block 793, .block 1415, .block 1384, .block 1395, .block 1374, .block 1275, .block 1251, .block 1272, .block 1248, .block 686, .block 1269, .block 683, .block 1245, .block 1266, .block 1242, .block 1260, .block 1239, .block 1254, .block 1236]
theorem basis177 : Certified 7965 8010 := from_many 7965 record177 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record178 : List Rule := [.block 806, .block 790, .block 1114, .block 937, .block 808, .block 792, .block 807, .block 791, .block 805, .block 789, .block 503, .block 499, .block 1035, .block 971, .block 504, .block 500, .block 1045, .block 976, .block 510, .block 502, .block 1065, .block 987, .block 509, .block 501, .block 254, .block 244, .block 270, .block 370, .block 838, .block 1450, .block 1404, .block 356, .block 288, .block 380, .block 342, .block 848, .block 809, .block 1460, .block 1117, .block 318, .block 298, .block 376, .block 328, .block 844, .block 652]
theorem basis178 : Certified 8010 8055 := from_many 8010 record178 (by decide +kernel)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000000
private def record179 : List Rule := [.block 1456, .block 1421, .block 222, .block 216, .block 23, .block 236, .block 312, .block 292, .block 366, .block 322, .block 834, .block 647, .block 1446, .block 1401, .block 280, .block 521, .block 1286, .block 1263, .block 360, .block 276, .block 258, .block 517, .block 418, .block 1282, .block 1257, .block 262, .block 248, .block 274, .block 386, .block 854, .block 813, .block 1466, .block 336, .block 306, .block 394, .block 354, .block 862, .block 817, .block 1474, .block 1124, .block 334, .block 304, .block 392, .block 352, .block 860]
theorem basis179 : Certified 8055 8100 := from_many 8055 record179 (by decide +kernel)
theorem proved : BasisPart 7560 8100 := fromCert (certified_append basis168 (certified_append basis169 (certified_append basis170 (certified_append basis171 (certified_append basis172 (certified_append basis173 (certified_append basis174 (certified_append basis175 (certified_append basis176 (certified_append basis177 (certified_append basis178 basis179)))))))))))
end FourThresholdBase14
theorem Tap.four_t_base_14 : Tap.four_t_base_14.Statement := FourThresholdBase14.proved
