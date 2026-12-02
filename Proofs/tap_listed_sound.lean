import Tap.Statements
-- Direct correctness proof of the listed-tap checker, with the compiler and semantics from this goal.
namespace KardashevListedLanes
open Circuits
structure Frame where
  count : Nat
  all : Nat
  gates : List SGate
  output : Nat
  one : Nat
  complement : Nat
  mask : Nat

def frame (n : Nat) (gs : List Gate) (out : Nat) : Frame :=
  let L := gs.length
  let W := n+L
  let fan := fanoutsP out gs
  offsetsK fan W W 1 0 fun off t =>
    let all := (1<<<(t*t))-1
    let blk := (1<<<t)-1
    let low := lowBits t t
    prepareK n t all blk low fan off 0 0 gs fun cnt sgs =>
      selK t all blk low ((off>>>(32*out)) &&& 0xFFFFFFFF) ((fan>>>(8*out)) &&& 255) ((cnt>>>(8*out)) &&& 255) fun a b c =>
        ⟨t,all,sgs,W-1-out,a,b,c⟩

def read (lane a b c : Nat) (v : Bool) : Bool :=
  a.testBit lane || (b.testBit lane ^^ (v && c.testBit lane))
def gate (lane : Nat) (g : SGate) (xs : List Bool) : Bool :=
  let a := read lane g.ka1 g.kac g.kax (xs.getD g.ia false)
  let b := read lane g.kb1 g.kbc g.kbx (xs.getD g.ib false)
  (g.m0.testBit lane ^^ (b && g.x01.testBit lane)) ^^ (a && (g.m02.testBit lane ^^ (b && g.xx.testBit lane)))
def runOne (lane : Nat) : List SGate → List Bool → List Bool
  | [],xs => xs
  | g::gs,xs => runOne lane gs (gate lane g xs::xs)
def value (p : Frame) (n lane r : Nat) : Bool :=
  read lane p.one p.complement p.mask ((runOne lane p.gates (bits n r).reverse).getD p.output false)
end KardashevListedLanes
abbrev KardashevListedCase.scalar.Statement : Prop :=
  ∀ (p : KardashevListedLanes.Frame) (n lane : Nat) (rows : List (Nat × Bool)),
    p.all.testBit lane = true → (∀ q ∈ rows, KardashevListedLanes.value p n lane q.1 = q.2) →
    (Circuits.surviveS p.all n p.gates p.output p.one p.complement p.mask rows p.all).testBit lane = true

abbrev KardashevListedCase.pair.Statement : Prop :=
  ∀ (n : Nat) (gs : List Circuits.Gate) (out : Nat), Circuits.wiredFrom n gs = true →
    out < n + gs.length → gs.length ≤ 100 → (KardashevListedLanes.frame n gs out).count < 2^32 →
    ∀ a ∈ Circuits.tapsOf gs out (n+gs.length), ∀ b ∈ Circuits.tapsOf gs out (n+gs.length),
    ∃ lane, (KardashevListedLanes.frame n gs out).all.testBit lane = true ∧
      ∀ r, KardashevListedLanes.value (KardashevListedLanes.frame n gs out) n lane r =
        Circuits.valueTapped [a,b] gs out (Circuits.bits n r)
open Circuits KardashevListedLanes
private theorem withVal {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
private theorem wire (xs : List Nat) (i lane : Nat) :
    (nth xs i).testBit lane=(xs.map (fun v => v.testBit lane)).getD i false := by
  induction xs generalizing i with
  | nil => cases i <;> simp [nth]
  | cons v xs ih => cases i <;> simp [nth,ih,List.getD_eq_getElem?_getD]

private theorem rc (a b c v lane : Nat) : (a ||| (b ^^^ (v &&& c))).testBit lane =
    read lane a b c (v.testBit lane) := by simp [KardashevListedLanes.read,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
private theorem xorB (a b j : Nat) : (Nat.xor a b).testBit j=(a.testBit j ^^ b.testBit j) := Nat.testBit_xor a b j
private theorem andB (a b j : Nat) : (Nat.land a b).testBit j=(a.testBit j && b.testBit j) := Nat.testBit_and a b j
private theorem orB (a b j : Nat) : (Nat.lor a b).testBit j=(a.testBit j || b.testBit j) := Nat.testBit_or a b j
private theorem projRun (gs : List SGate) (xs : List Nat) (lane : Nat) :
    (runS gs xs).map (fun v => v.testBit lane)=runOne lane gs (xs.map (fun v => v.testBit lane)) := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    simp only [runS,withVal,runOne,ih,List.map_cons]
    congr 2
    simp only [gate,xorB,andB,orB,KardashevListedLanes.read,wire]
private theorem bitInput (m n i lane : Nat) (hm : m.testBit lane=true) :
    (bitAll m n i).testBit lane=n.testBit i := by
  have h : (n>>>i)%2<2 := Nat.mod_lt _ (by decide)
  have e : n.testBit i = decide ((n>>>i)%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  by_cases z : (n>>>i)%2=1
  · simp [bitAll,hm,z,e]
  · have zero : (n>>>i)%2=0 := by omega
    simp [bitAll,zero,e]
private theorem projInput (m n r lane : Nat) (hm : m.testBit lane=true) :
    (inputsS m r n).map (fun v => v.testBit lane)=(bits n r).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [inputsS,List.map_cons,bitInput _ _ _ _ hm,ih,bits,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
private theorem agrees (p : Frame) (n lane r : Nat) (hm : p.all.testBit lane=true) :
    (agreeS p.all n p.gates p.output p.one p.complement p.mask r (value p n lane r)).testBit lane=true := by
  have readEq : (p.one ||| (p.complement ^^^ (nth (runS p.gates (inputsS p.all r n)) p.output &&& p.mask))).testBit lane=value p n lane r := by
    simp only [value,rc,wire,projRun,projInput _ _ _ _ hm]
  cases v : value p n lane r <;> simp [agreeS,Nat.testBit_xor,readEq,v,hm]

theorem KardashevListedCase.scalarProof : KardashevListedCase.scalar.Statement := by
  intro p n lane rows hm wanted
  have go (xs : List (Nat × Bool)) (alive : Nat) (live : alive.testBit lane=true)
      (h : ∀ q ∈ xs, value p n lane q.1=q.2) :
      (surviveS p.all n p.gates p.output p.one p.complement p.mask xs alive).testBit lane=true := by
    induction xs generalizing alive with
    | nil => exact live
    | cons q xs ih =>
      obtain ⟨r,v⟩ := q
      have eq := h (r,v) (List.mem_cons_self ..)
      have next := agrees p n lane r hm
      change value p n lane r=v at eq;rw [eq] at next
      have bit : (alive &&& agreeS p.all n p.gates p.output p.one p.complement p.mask r v).testBit lane=true := by simp [Nat.testBit_and,live,next]
      change (Nat.land alive (agreeS p.all n p.gates p.output p.one p.complement p.mask r v)).testBit lane=true at bit
      unfold surviveS
      split
      · next h0 => rw [h0] at bit;simpa using bit
      · next k hk =>
          apply ih _ (hk ▸ bit)
          intro q mem;exact h q (List.mem_cons_of_mem _ mem)
  exact go rows p.all hm wanted
open Circuits KardashevListedLanes
private theorem evalWith {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
private theorem overOffset {α β : Type} (fan W k acc pk : Nat) (f : Nat → Nat → α) (g : α → β) :
    g (offsetsK fan W k acc pk f)=offsetsK fan W k acc pk (fun a b => g (f a b)) := by
  induction k generalizing acc pk with
  | zero => rfl
  | succ k ih => simp only [offsetsK,evalWith,ih]
private theorem overSelect {α β : Type} (t all blk low off k e : Nat) (f : Nat → Nat → Nat → α) (g : α → β) :
    g (selK t all blk low off k e f)=selK t all blk low off k e (fun a b c => g (f a b c)) := by
  simp only [selK,evalWith]
private theorem overPrepare {α β : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate)
    (f : Nat → List SGate → α) (g : α → β) :
    g (prepareK n t all blk low fan off i cnt gs f)=prepareK n t all blk low fan off i cnt gs (fun a b => g (f a b)) := by
  induction gs generalizing i cnt f with
  | nil => rfl
  | cons gate gs ih =>
    simp only [prepareK,selK,evalWith]
    exact ih _ _ _
private def checked (n : Nat) (rows : List (Nat × Bool)) (p : Frame) :=
  decide (p.count < 2^32) &&
    (surviveS p.all n p.gates p.output p.one p.complement p.mask rows p.all == 0)

private theorem factor (n : Nat) (gs : List Gate) (out : Nat) (rows : List (Nat × Bool)) :
    tapFreeB n gs out rows = (wiredFrom n gs && decide (out < n+gs.length) && decide (gs.length ≤ 100) && checked n rows (frame n gs out)) := by
  simp only [tapFreeB,evalWith,frame]
  apply congrArg (fun v => wiredFrom n gs && decide (out < n+gs.length) && decide (gs.length ≤ 100) && v)
  rw [overOffset (fanoutsP out gs) (n+gs.length) (n+gs.length) 1 0 _ (checked n rows)]
  apply congrArg (offsetsK (fanoutsP out gs) (n+gs.length) (n+gs.length) 1 0)
  funext off t
  -- The budget guard is known before the prepared gates are traversed.
  let a := (1<<<(t*t))-1
  let b := (1<<<t)-1
  let low := lowBits t t
  let cnt := fanoutsP out gs
  let mk (nread : Nat) (sgs : List SGate) := selK t a b low ((off>>>(32*out)) &&& 0xFFFFFFFF) ((cnt>>>(8*out)) &&& 255) ((nread>>>(8*out)) &&& 255) (fun x y z => (⟨t,a,sgs,n+gs.length-1-out,x,y,z⟩ : Frame))
  change (decide (t<2^32) && prepareK n t a b low cnt off 0 0 gs _) = checked n rows (prepareK n t a b low cnt off 0 0 gs mk)
  rw [overPrepare n t a b low cnt off 0 0 gs mk (checked n rows)]
  have pre (f : Nat → List SGate → Bool) : (decide (t<2^32) && prepareK n t a b low cnt off 0 0 gs f) =
      prepareK n t a b low cnt off 0 0 gs (fun i gs => decide (t<2^32) && f i gs) :=
    overPrepare _ _ _ _ _ _ _ _ _ _ _ (fun v => decide (t<2^32) && v)
  rw [pre]
  apply congrArg (prepareK n t a b low cnt off 0 0 gs)
  funext ix gates
  dsimp only [mk]
  simp only [selK,evalWith,checked] <;> rfl

private theorem bitsMod (n k : Nat) : bits n (k%2^n)=bits n k := by
  unfold bits
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_mod_two_pow,List.mem_range.mp hi]

theorem KardashevListedCase.link (packed : KardashevListedCase.pair.Statement) (scalar : KardashevListedCase.scalar.Statement) :
    Tap.tap_listed_sound.Statement := by
  intro n gs out f rows yes agree a ma b mb computes
  rw [factor] at yes
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
  obtain ⟨⟨⟨hw,ho⟩,limit⟩,count,empty⟩ := yes
  obtain ⟨lane,lit,interpret⟩ := packed n gs out hw ho limit count a ma b mb
  have wanted (q : Nat × Bool) (hq : q∈rows) : value (frame n gs out) n lane q.1=q.2 := by
    have eq := computes (q.1%2^n) (Nat.mod_lt _ (Nat.two_pow_pos n))
    rw [bitsMod] at eq
    exact (interpret _).trans (eq.trans (agree q hq))
  have final := scalar _ n lane rows lit wanted
  rw [empty] at final
  simp at final
open Circuits
namespace KardashevListedMasks

def Allowed (k e q : Nat) : Prop := q<2^k ∧ (e<k → q.testBit e=true)
private theorem hiBit (k r : Nat) (lt : r<2^k) : (2^k+r).testBit k=true := by
  simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow lt]

theorem allowed_succ (k e q : Nat) : Allowed (k+1) e q ↔
    (e≠k ∧ Allowed k e q) ∨ ∃ r, Allowed k e r ∧ q=2^k+r := by
  constructor
  · rintro ⟨sz,s⟩
    rw [Nat.pow_succ] at sz
    by_cases lt : q<2^k
    · left
      refine ⟨?_,lt,fun ek => s (by omega)⟩
      intro eq;subst e
      have := s (by omega : k<k+1)
      simp [Nat.testBit_lt_two_pow lt] at this
    · right;let r:=q-2^k
      have eq : q=2^k+r := by dsimp [r];omega
      refine ⟨r,⟨by dsimp [r];omega,?_⟩,eq⟩
      intro ek
      have h:=s (show e<k+1 by omega)
      rw [eq,Nat.testBit_two_pow_add_gt ek] at h;exact h
  · rintro (⟨ne,lt,h⟩ | ⟨r,⟨lt,h⟩,rfl⟩)
    · exact ⟨by rw [Nat.pow_succ];omega,fun ek => h (by omega)⟩
    · refine ⟨by rw [Nat.pow_succ];omega,?_⟩
      intro ek;by_cases eq : e=k
      · subst e;exact hiBit k r lt
      · have small : e<k := by omega
        rw [Nat.testBit_two_pow_add_gt small];exact h small

private theorem sh (x off p : Nat) : (x <<< off).testBit p =true ↔
    ∃ u, x.testBit u=true ∧ u+off=p := by
  change (x <<< off).testBit p=true ↔ _
  rw [Nat.testBit_shiftLeft]
  by_cases h : off≤p
  · simp [h]
    constructor
    · intro hit;exact ⟨p-off,hit,by omega⟩
    · rintro ⟨u,hit,eq⟩
      have : p-off=u := by omega
      rwa [this]
  · simp [h]
    intro i _;omega

theorem lowBits_iff (t k p : Nat) : (lowBits t k).testBit p=true ↔ ∃ i, i<k ∧ p=i*t := by
  induction k with
  | zero => simp [lowBits]
  | succ k ih =>
    change ((lowBits t k)|||(1<<<(k*t))).testBit p=true ↔ _
    simp only [Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · rintro (⟨i,lt,e⟩ | e)
      · exact ⟨i,by omega,e⟩
      · exact ⟨k,by omega,by omega⟩
    · rintro ⟨i,lt,e⟩
      by_cases low : i<k
      · exact Or.inl ⟨i,low,e⟩
      · right;have eq : i=k := by omega
        subst i;exact e.symm

private theorem patWith {α : Type} (x : Nat) (f : Nat → α) : withNat x f=f x := by cases x <;> rfl
theorem pat_iff (x w e k p : Nat) : (pat x w e k).testBit p=true ↔
    ∃ q v, Allowed k e q ∧ x.testBit v=true ∧ v+q*3*w=p := by
  induction k generalizing p with
  | zero =>
    simp only [pat]
    constructor
    · intro h;exact ⟨0,p,⟨by decide,by omega⟩,h,by simp⟩
    · rintro ⟨q,v,⟨lim,_⟩,hit,eq⟩
      have z : q=0 := by simpa using lim
      subst q;simp at eq;simpa [eq] using hit
  | succ k ih =>
    let delta := (2^k)*3*w
    have shifted : ((pat x w e k) <<< delta).testBit p=true ↔
        ∃ r v, Allowed k e r ∧ x.testBit v=true ∧ v+(2^k+r)*3*w=p := by
      rw [sh]
      constructor
      · rintro ⟨u,hit,eq⟩
        obtain ⟨r,v,ok,bit,base⟩ := (ih u).mp hit
        refine ⟨r,v,ok,bit,?_⟩
        simp only [Nat.add_mul]
        dsimp [delta] at eq;omega
      · rintro ⟨r,v,ok,bit,eq⟩
        refine ⟨v+r*3*w,(ih _).mpr ⟨r,v,ok,bit,rfl⟩,?_⟩
        simp only [Nat.add_mul] at eq;dsimp [delta];omega
    simp only [pat,patWith]
    change (if k=e then (pat x w e k <<< delta) else (pat x w e k ||| (pat x w e k <<< delta))).testBit p=true ↔ _
    by_cases eq : k=e
    · subst e;simp only [ite_true,shifted]
      constructor
      · rintro ⟨r,v,valid,bit,pos⟩;exact ⟨_,v,(allowed_succ ..).mpr (Or.inr ⟨r,valid,rfl⟩),bit,pos⟩
      · rintro ⟨q,v,valid,bit,pos⟩
        rcases (allowed_succ ..).mp valid with ⟨ne,_⟩ | ⟨r,ok,rfl⟩
        · contradiction
        · exact ⟨r,v,ok,bit,pos⟩
    · simp only [if_neg eq,Nat.testBit_or,Bool.or_eq_true,ih,shifted]
      constructor
      · rintro (⟨q,v,ok,bit,pos⟩ | ⟨r,v,ok,bit,pos⟩)
        · exact ⟨q,v,(allowed_succ ..).mpr (Or.inl ⟨Ne.symm eq,ok⟩),bit,pos⟩
        · exact ⟨_,v,(allowed_succ ..).mpr (Or.inr ⟨r,ok,rfl⟩),bit,pos⟩
      · rintro ⟨q,v,valid,bit,pos⟩
        rcases (allowed_succ ..).mp valid with ⟨_,ok⟩ | ⟨r,ok,rfl⟩
        · exact Or.inl ⟨q,v,ok,bit,pos⟩
        · exact Or.inr ⟨r,v,ok,bit,pos⟩
end KardashevListedMasks
namespace KardashevListedMasks

def Used (k e q : Nat) := Allowed k (k-1-e) q
private theorem positiveUsed {k e q : Nat} (eBound : e<k) (a : Used k e q) : 0<q := by
  by_cases z : q=0
  · have bit := a.2 (show k-1-e<k by omega)
    simp [z] at bit
  · omega

def classAt (off k e c i : Nat) : Prop := ∃ q, Used k e q ∧ i+3=off+c+q*3

private theorem digitsUnique (t i j u v : Nat) (hj : j<t) (hv : v<t)
    (h : i*t+j=u*t+v) : i=u ∧ j=v := by
  have ht : t>0 := by omega
  rw [Nat.mul_comm i t,Nat.mul_comm u t] at h
  constructor
  · simpa only [Nat.mul_add_div ht,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt hv,Nat.add_zero] using congrArg (fun x=>x/t) h
  · simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hv] using congrArg (fun x=>x%t) h

def selectorA (t off k e c : Nat) :=
  ((((pat ((1<<<t)-1) t (k-1-e) k) >>> (3*t)) <<< (off*t)) <<< (c*t))

theorem selectorA_iff (t off k e c i j : Nat) (hj : j<t) (he : e<k) :
    (selectorA t off k e c).testBit (i*t+j)=true ↔ classAt off k e c i := by
  unfold selectorA
  constructor
  · intro h
    obtain ⟨u,h0,et⟩ := (sh ..).mp h
    obtain ⟨v,h1,eo⟩ := (sh ..).mp h0
    rw [Nat.testBit_shiftRight] at h1
    obtain ⟨q,b,used,blk,en⟩ := (pat_iff ..).mp h1
    have hb : b<t := by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using blk
    have combo : (i+3)*t+j=(off+c+q*3)*t+b := by simp only [Nat.add_mul];omega
    exact ⟨q,used,(digitsUnique _ _ _ _ _ hj hb combo).1⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    let d:=q*3-3
    have rest : i=d+off+c := by dsimp [d];omega
    have q3 : q*3=d+3 := by dsimp [d];omega
    apply (sh ..).mpr
    refine ⟨(d+off)*t+j,?_,by rw [rest];simp [Nat.add_mul];omega⟩
    apply (sh ..).mpr
    refine ⟨d*t+j,?_,by simp [Nat.add_mul];omega⟩
    rw [Nat.testBit_shiftRight]
    exact (pat_iff ..).mpr ⟨q,j,used,by simpa [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one] using hj,by rw [q3];simp only [Nat.add_mul];omega⟩

def selectorB (t off k e c : Nat) :=
  ((((pat (lowBits t t) 1 (k-1-e) k) >>> 3) <<< off) <<< c)

theorem selectorB_iff (t off k e c i j : Nat) (hi : i<t) (hj : j<t) (he : e<k) (hc : c<3)
    (fits : off+3*(2^k-1)≤t) :
    (selectorB t off k e c).testBit (i*t+j)=true ↔ classAt off k e c j := by
  unfold selectorB;constructor
  · intro h
    obtain ⟨u,h0,et⟩ := (sh ..).mp h
    obtain ⟨v,h1,eo⟩ := (sh ..).mp h0
    rw [Nat.testBit_shiftRight] at h1
    obtain ⟨q,b,used,low,en⟩ := (pat_iff ..).mp h1
    obtain ⟨row,rowBound,rfl⟩ := (lowBits_iff ..).mp low
    have qBound := used.1
    have pos:=positiveUsed he used
    let d:=off+c+q*3-3
    have eq : off+c+q*3=d+3 := by dsimp [d];omega
    have small : d<t := by dsimp [d];omega
    simp only [Nat.mul_one] at en
    have combo : i*t+j=row*t+d := by omega
    have jEq := (digitsUnique t i j row d hj small combo).2
    exact ⟨q,used,by omega⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    let d:=q*3-3
    have rest : j=d+off+c := by dsimp [d];omega
    have q3 : q*3=d+3 := by dsimp [d];omega
    apply (sh ..).mpr
    refine ⟨i*t+d+off,?_,by omega⟩
    apply (sh ..).mpr
    refine ⟨i*t+d,?_,by omega⟩
    rw [Nat.testBit_shiftRight]
    exact (pat_iff ..).mpr ⟨q,i*t,used,(lowBits_iff ..).mpr ⟨i,hi,rfl⟩,by simp [q3];omega⟩
end KardashevListedMasks
namespace KardashevListedMasks
private def bclass (off k e c i : Nat) : Bool :=
  let val:=i-(off+c)
  let q:=val/3+1
  decide (off+c≤i) && (val%3==0) && decide (q<2^k) && q.testBit (k-1-e)
private theorem bclass_spec (off k e c i : Nat) (he : e<k) : bclass off k e c i=true ↔ classAt off k e c i := by
  simp only [bclass,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨le,mod⟩,limit⟩,bit⟩
    exact ⟨_,⟨limit,fun _ => bit⟩,by omega⟩
  · rintro ⟨q,used,eq⟩
    have pos:=positiveUsed he used
    have id : (i-(off+c))/3+1=q := by omega
    refine ⟨⟨⟨by omega,by omega⟩,id ▸ used.1⟩,?_⟩
    rw [id];exact used.2 (by omega)

private theorem boolEq (x y : Bool) : (x=true ↔ y=true) → x=y := by cases x <;> cases y <;> simp

private def policy (a0 a1 a2 b0 b1 b2 v : Bool) : Bool :=
  let ignored := !(a0 || a1 || a2)
  let one := a1 || (ignored && b1)
  let comp := a2 || (ignored && b2)
  let mask := comp ^^ (ignored && !(b0 || b1 || b2))
  one || (comp ^^ (v && mask))

private theorem tagPolicy (first second : Option (Fin 3)) (v : Bool) :
    policy (decide (first=some 0)) (decide (first=some 1)) (decide (first=some 2))
      (decide (second=some 0)) (decide (second=some 1)) (decide (second=some 2)) v =
    (match first.orElse (fun _ => second) with
    | none => v
    | some c => if c=0 then false else if c=1 then true else !v) := by
  have cases3 (a : Option (Fin 3)) : a=none ∨ a=some 0 ∨ a=some 1 ∨ a=some 2 := by
    cases a with
    | none => simp
    | some c =>
      have : c=0 ∨ c=1 ∨ c=2 := by
        have : c.val=0 ∨ c.val=1 ∨ c.val=2 := by omega
        rcases this with l | l | l
        · exact Or.inl (Fin.ext l)
        · exact Or.inr (Or.inl (Fin.ext l))
        · exact Or.inr (Or.inr (Fin.ext l))
      simp_all
  rcases cases3 first with rfl|rfl|rfl|rfl <;> rcases cases3 second with rfl|rfl|rfl|rfl <;> cases v <;> decide

theorem selection (t off k e i j : Nat) (hi : i<t) (hj : j<t) (he : e<k) (fits : off+3*(2^k-1)≤t)
    (first second : Option (Fin 3)) (v : Bool)
    (fa : ∀ c : Fin 3, classAt off k e c.val i ↔ first=some c)
    (fb : ∀ c : Fin 3, classAt off k e c.val j ↔ second=some c) :
    selK t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) off k e
        (fun one inv mask => one.testBit (i*t+j) || (inv.testBit (i*t+j) ^^ (v && mask.testBit (i*t+j)))) =
      (match first.orElse (fun _ => second) with
       | none => v
       | some c => if c=0 then false else if c=1 then true else !v) := by
  let lane:=i*t+j
  let all:=(1<<<(t*t))-1
  let A:=((pat ((1<<<t)-1) t (k-1-e) k) >>> (3*t)) <<< (off*t)
  let B:=((pat (lowBits t t) 1 (k-1-e) k) >>> 3) <<< off
  have bitA (c : Fin 3) : (A <<< (c.val*t)).testBit lane = decide (first=some c) := by
    apply boolEq
    simpa only [decide_eq_true_eq,selectorA,A,lane] using (selectorA_iff t off k e c i j hj he).trans (fa c)
  have bitB (c : Fin 3) : (B <<< c.val).testBit lane = decide (second=some c) := by
    apply boolEq
    simpa only [decide_eq_true_eq,selectorB,B,lane] using (selectorB_iff t off k e c i j hi hj he c.isLt fits).trans (fb c)
  have a0 : A.testBit lane=decide (first=some 0) := by simpa using bitA 0
  have a1 : (A<<<t).testBit lane=decide (first=some 1) := by simpa using bitA 1
  have a2 : (A<<<(2*t)).testBit lane=decide (first=some 2) := bitA 2
  have b0 : B.testBit lane=decide (second=some 0) := by simpa using bitB 0
  have b1 : (B<<<1).testBit lane=decide (second=some 1) := bitB 1
  have b2 : (B<<<2).testBit lane=decide (second=some 2) := bitB 2
  have lim : lane<t*t := by
    have le := Nat.mul_le_mul_right t (show i+1≤t by omega)
    rw [Nat.add_mul] at le;dsimp [lane];simp at le;omega
  have full : all.testBit lane=true := by simp [all,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,lim]
  let an:=all ^^^ (A ||| (A<<<t) ||| (A<<<(2*t)))
  let one:=(A<<<t) ||| (an &&& (B<<<1))
  let inv:=(A<<<(2*t)) ||| (an &&& (B<<<2))
  let mask:=inv ^^^ (an &&& (all ^^^ (B ||| (B<<<1) ||| (B<<<2))))
  simp only [selK,patWith]
  change (one.testBit lane || (inv.testBit lane ^^ (v && mask.testBit lane)))=_
  rw [← tagPolicy first second v]
  simp only [one,inv,mask,an,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,a0,a1,a2,b0,b1,b2,full,policy,Bool.true_xor]
end KardashevListedMasks
namespace KardashevListedMasks
open Circuits
def code (m : Nat) : List Nat → Nat
  | [] => 0
  | p::ps => if m.testBit p then 2^ps.length+code m ps else code m ps
theorem codeBound (m : Nat) (ps : List Nat) : code m ps<2^ps.length := by
  induction ps with
  | nil => simp [code]
  | cons p ps ih => simp only [code,List.length_cons,Nat.pow_succ];split <;> omega
theorem codeAt (m : Nat) (ps : List Nat) (e p : Nat) (loc : ps[e]?=some p) :
    (code m ps).testBit (ps.length-1-e)=m.testBit p := by
  induction ps generalizing e with
  | nil => simp at loc
  | cons a ps ih =>
    cases e with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at loc;subst p
      simp only [List.length_cons,Nat.add_one_sub_one,Nat.sub_zero,code]
      cases bit : m.testBit a
      · simp [Nat.testBit_lt_two_pow (codeBound m ps)]
      · simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (codeBound m ps)]
    | succ e =>
      simp only [List.getElem?_cons_succ] at loc
      have size : e<ps.length := List.getElem?_eq_some_iff.mp loc |>.choose
      have id : (a::ps).length-1-(e+1)=ps.length-1-e := by simp;omega
      rw [id];simp only [code]
      cases bit : m.testBit a <;> simp [Nat.testBit_two_pow_add_gt (show ps.length-1-e<ps.length by omega),ih e loc]

private theorem support (ps : List Nat) (m : Nat) (mem : m∈subsets ps) (i : Nat) (bit : m.testBit i=true) :
    i∈ps := by
  induction ps generalizing m with
  | nil => simp [subsets] at mem;subst m;simp at bit
  | cons p ps ih =>
    rw [subsets,List.mem_append] at mem
    rcases mem with prior | added
    · exact List.mem_cons_of_mem _ (ih m prior bit)
    · obtain ⟨m,h,rfl⟩:=List.mem_map.mp added
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      rcases bit with prior | eq
      · exact List.mem_cons_of_mem _ (ih m h prior)
      · exact List.mem_cons.mpr (Or.inl eq.symm)

theorem codePositive (m : Nat) (ps : List Nat) (mem : m∈subsets ps) (ne : m≠0) : 0<code m ps := by
  by_cases z : code m ps=0
  · exfalso;apply ne;apply Nat.eq_of_testBit_eq
    intro i
    by_cases b : m.testBit i=true
    · obtain ⟨e,he,rfl⟩:=List.mem_iff_getElem.mp (support ps m mem i b)
      have eq := codeAt m ps e ps[e] (by simp [he])
      simp [z,b] at eq
    · simp [Bool.eq_false_iff.mpr b]
  · omega

def start (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | s+1 => start f s + 3*(2^(f s)-1)
theorem startMono (f : Nat → Nat) {x y : Nat} (h : x≤y) : start f x≤start f y := by
  induction y with
  | zero =>
    have eq : x=0 := by omega
    simp [eq]
  | succ y ih =>
    by_cases eq : x=y+1
    · subst x;omega
    · have p:=ih (show x≤y by omega)
      simp [start];omega
theorem startPos (f : Nat → Nat) (s : Nat) : 0<start f s := by
  have h:=startMono f (Nat.zero_le s);change 1≤start f s at h;omega

def tag (t : Circuits.Tap) (p s : Nat) : Option (Fin 3) :=
  if t.wire=s ∧ t.places.testBit p=true then some (if t.sub=0 then 0 else if t.sub=1 then 1 else 2) else none
private theorem classBounds {f : Nat → Nat} {s e i : Nat} (c : Fin 3) (he : e<f s) (h : classAt (start f s) (f s) e c i) :
    start f s≤i ∧ i<start f (s+1) := by
  obtain ⟨q,ok,eq⟩:=h;have pos:=positiveUsed he ok;have upper:=ok.1;have cBound:=c.isLt
  simp only [start];omega

theorem positionOfTap (gs : List Gate) (out W : Nat) (tap : Circuits.Tap) (present : tap∈tapsOf gs out W) :
    let f := fun s => (placesOf gs out s).length
    ∃ idx, idx < start f W ∧ ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p →
      ∀ c : Fin 3, classAt (start f s) (f s) e c idx ↔ tag tap p s=some c := by
  let f := fun s => (placesOf gs out s).length
  change ∃ idx, idx < start f W ∧ _ 
  rcases List.mem_cons.mp present with empty | someWire
  · subst tap
    refine ⟨0,startPos f W,?_⟩
    intro s hs e p mem c
    change classAt (start f s) (f s) e c 0 ↔ tag ⟨0,0,0⟩ p s=some c
    have he : e<f s := List.getElem?_eq_some_iff.mp mem |>.choose
    have no : ¬classAt (start f s) (f s) e c 0 := by
      intro h;have b:=(classBounds c he h).1;have := startPos f s;omega
    simp [no,tag]
  · obtain ⟨wire,range,tapIn⟩:=List.mem_flatMap.mp someWire
    have wBound:=List.mem_range.mp range
    obtain ⟨m,ad,tapCase⟩:=List.mem_flatMap.mp tapIn
    obtain ⟨sub,ne⟩:=List.mem_filter.mp ad
    have nonzero : m≠0 := by simpa using ne
    have info : tap.wire=wire ∧ tap.places=m ∧ tap.sub<3 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at tapCase
      rcases tapCase with rfl | rfl | rfl <;> exact ⟨rfl,rfl,by dsimp;omega⟩
    obtain ⟨sw,mEq,sc⟩:=info
    let cls : Fin 3 := ⟨tap.sub,sc⟩
    let q:=code m (placesOf gs out wire)
    have positive : 0<q := codePositive m _ sub nonzero
    have bound : q<2^(f wire) := codeBound m _
    let idx:=start f wire+(q-1)*3+cls.val
    have own : start f wire≤idx ∧ idx<start f (wire+1) := by
      dsimp only [idx];rw [start];have := cls.isLt;omega
    refine ⟨idx,Nat.lt_of_lt_of_le own.2 (startMono f (show wire+1≤W by omega)),?_⟩
    intro s hs e p mem c
    change classAt (start f s) (f s) e c idx ↔ tag tap p s=some c
    have he : e<f s := List.getElem?_eq_some_iff.mp mem |>.choose
    by_cases same : wire=s
    · subst s
      have atP : q.testBit (f wire-1-e) = m.testBit p := codeAt m _ e p mem
      have tagCode : (if tap.sub=0 then (0:Fin 3) else if tap.sub=1 then 1 else 2)=cls := by
        apply Fin.ext
        by_cases z : tap.sub=0 <;> by_cases o : tap.sub=1 <;> simp [z,o,cls] <;> omega
      simp only [tag,sw,mEq,true_and,tagCode]
      constructor
      · rintro ⟨q',match_,pos⟩
        have cB:=c.isLt;have clB:=cls.isLt
        have en : q'=q ∧ c.val=cls.val := by dsimp only [idx] at pos;omega
        have bit:=match_.2 (show f wire-1-e < f wire by omega)
        rw [en.1,atP] at bit
        simp [bit,Fin.ext en.2]
      · intro hit
        by_cases bit : m.testBit p=true
        · have eq : cls=c := by simpa [bit] using hit
          subst c
          exact ⟨q,⟨bound,fun _ => atP.trans bit⟩,by dsimp [idx];omega⟩
        · simp [bit] at hit
    · have no : ¬classAt (start f s) (f s) e c idx := by
        intro cl
        have extents:=classBounds c he cl
        rcases Nat.lt_or_gt_of_ne same with less | greater
        · have := startMono f (show wire+1≤s by omega);omega
        · have := startMono f (show s+1≤wire by omega);omega
      simp [no,tag,sw,same]
end KardashevListedMasks
namespace KardashevListedMasks
open Circuits
def pack (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | W+1,f => f 0 + base * pack base W (fun j => f (j+1))
theorem packAdd (base W : Nat) (f g : Nat → Nat) :
    pack base W (fun i=>f i+g i)=pack base W f+pack base W g := by
  induction W generalizing f g with
  | zero => rfl
  | succ W ih =>
    simp only [pack,ih (fun j=>f (j+1)) (fun j=>g (j+1)),Nat.mul_add]
    omega
theorem packZero (base W : Nat) : pack base W (fun _=>0)=0 := by
  induction W with | zero => rfl | succ W ih => simp [pack,ih]
private theorem packCong (base W : Nat) (f g : Nat → Nat) (eq : ∀ i, i<W → f i=g i) :
    pack base W f=pack base W g := by
  induction W generalizing f g with
  | zero => rfl
  | succ W ih =>
    simp only [pack,eq 0 (by omega)]
    rw [ih (fun j=>f (j+1)) (fun j=>g (j+1)) (fun j hj=>eq (j+1) (by omega))]
def tick (w s : Nat) : Nat := if w=s then 1 else 0
theorem packTick (base W k : Nat) (bound : k<W) : pack base W (tick k)=base^k := by
  induction W generalizing k with
  | zero => omega
  | succ W ih =>
    cases k with
    | zero =>
      simp only [pack,tick,ite_true,Nat.pow_zero]
      have eq : (fun j : Nat => if 0=j+1 then 1 else 0)=(fun _=>0) := by funext j;simp
      rw [eq,packZero];simp
    | succ k =>
      change tick (k+1) 0 + base * pack base W (fun j=>tick (k+1) (j+1))=_
      have e : (fun j=>tick (k+1) (j+1))=tick k := by funext j;simp [tick]
      rw [e,ih k (by omega)]
      simp [tick,Nat.pow_succ,Nat.mul_comm]

theorem packDigit (base W s : Nat) (f : Nat → Nat) (small : ∀ j, j<W → f j<base)
    (inBounds : s<W) : pack base W f / base^s % base=f s := by
  induction W generalizing s f with
  | zero => omega
  | succ W ih =>
    have first:=small 0 (by omega)
    cases s with
    | zero => simp [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt first]
    | succ s =>
      have div : (f 0+base*pack base W (fun j=>f (j+1)))/base=pack base W (fun j=>f (j+1)) := by
        simp [Nat.add_mul_div_left _ _ (show 0<base by omega),Nat.div_eq_of_lt first]
      rw [pack,Nat.pow_succ,Nat.mul_comm (base^s) base,← Nat.div_div_eq_div_mul,div]
      exact ih s _ (fun j h=>small (j+1) (by omega)) (by omega)

private theorem field8 (W s : Nat) (f : Nat→Nat) (small : ∀ j,j<W → f j<256) (bound : s<W) :
    ((pack 256 W f >>> (8*s)) &&& 255)=f s := by
  change ((pack 256 W f >>> (8*s)) &&& (2^8-1))=f s
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact packDigit 256 W s f small bound
private theorem field32 (W s : Nat) (f : Nat→Nat) (small : ∀ j,j<W → f j<2^32) (bound : s<W) :
    ((pack (2^32) W f >>> (32*s)) &&& 0xffffffff)=f s := by
  change ((pack (2^32) W f >>> (32*s)) &&& (2^32-1))=f s
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,Nat.pow_mul]
  exact packDigit _ W s f small bound
private theorem increment (W s : Nat) (f : Nat→Nat) (bound : s<W) :
    pack 256 W f+(1<<<(8*s))=pack 256 W (fun j=>f j+tick s j) := by
  rw [packAdd,packTick _ _ _ bound,Nat.one_shiftLeft,Nat.pow_mul]

def degree (s : Nat) : List Gate → Nat
  | [] => 0
  | g::gs => tick g.a s+tick g.b s+degree s gs
theorem degrees (s i : Nat) (gs : List Gate) : (placesFrom i gs s).length=degree s gs := by
  induction gs generalizing i with
  | nil => rfl
  | cons g gs ih =>
    by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp [placesFrom,degree,tick,a,b,ih] <;> omega
theorem fanEq (gs : List Gate) (out s : Nat) : (placesOf gs out s).length=degree s gs+tick out s := by
  by_cases h : out=s <;> simp [placesOf,tick,h,degrees]
theorem degreeBound (gs : List Gate) (s : Nat) : degree s gs≤2*gs.length := by
  induction gs with
  | nil => simp [degree]
  | cons g gs ih =>
    simp only [degree,List.length_cons]
    by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp [tick,a,b] <;> omega
theorem fanSmall (gs : List Gate) (out s : Nat) (size : gs.length≤100) : (placesOf gs out s).length<256 := by
  rw [fanEq];have := degreeBound gs s
  by_cases eq : out=s <;> simp [tick,eq] <;> omega
theorem fanPacked (W i out : Nat) (gs : List Gate) (ho : out<W) (lim : i+gs.length≤W) (hw : wiredFrom i gs=true) :
    fanoutsP out gs=pack 256 W (fun s=>degree s gs+tick out s) := by
  induction gs generalizing i with
  | nil =>
    have eq : (fun s=>degree s []+tick out s)=tick out := by funext s;simp [degree]
    rw [eq,packTick _ _ _ ho];change 1<<<(8*out)=256^out
    rw [Nat.one_shiftLeft,Nat.pow_mul]
  | cons g gs ih =>
    simp [wiredFrom] at hw;simp only [List.length_cons] at lim
    have ca : g.a<W := by omega
    have cb : g.b<W := by omega
    have eq : (fun s=>degree s (g::gs)+tick out s)=(fun s=>(tick g.a s+tick g.b s)+(degree s gs+tick out s)) := by funext s;simp [degree,Nat.add_assoc]
    change (1<<<(8*g.a))+(1<<<(8*g.b))+fanoutsP out gs=_
    rw [eq,packAdd,packAdd,packTick _ _ _ ca,packTick _ _ _ cb,ih (i+1) (by omega) hw.2]
    simp only [Nat.one_shiftLeft,Nat.pow_mul]
end KardashevListedMasks
namespace KardashevListedMasks
open Circuits
private theorem snoc (B W : Nat) (f : Nat→Nat) :
    pack B (W+1) f=pack B W f+f W*B^W := by
  induction W generalizing f with
  | zero => simp [pack]
  | succ W ih =>
    change f 0+B*pack B (W+1) (fun s=>f (s+1))=(f 0+B*pack B W (fun s=>f (s+1)))+f (W+1)*B^(W+1)
    rw [ih,Nat.mul_add,Nat.pow_succ];ac_rfl
private theorem packBound (B W : Nat) (f : Nat→Nat) (small : ∀ s, s<W → f s<B) : pack B W f<B^W := by
  induction W generalizing f with
  | zero => simp [pack]
  | succ W ih =>
    have head:=small 0 (show 0<W+1 by omega)
    have tail:=ih (fun s=>f (s+1)) (fun j h=>small (j+1) (by omega))
    have bound := Nat.mul_le_mul_left B (show pack B W (fun s=>f (s+1))+1≤B^W by omega)
    rw [Nat.mul_add,Nat.mul_one] at bound
    change f 0+B*pack B W (fun s=>f (s+1)) < B^(W+1)
    rw [Nat.pow_succ,Nat.mul_comm (B^W) B];omega

def offWord (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => offWord f i ||| ((start f i) <<< (32*i))
private theorem offPacked (f : Nat → Nat) (W : Nat) (small : ∀ i, i<W → start f i<2^32) :
    offWord f W=pack (2^32) W (start f) := by
  induction W with
  | zero => rfl
  | succ W ih =>
    have olds (i : Nat) (h : i<W) := small i (by omega)
    have lower := packBound (2^32) W (start f) olds
    have asPow : (2^(32*W):Nat)=(2^32)^W := Nat.pow_mul _ _ _
    change (_ ||| (_ <<< _))=_
    rw [ih olds,snoc,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (asPow ▸ lower)]
    simp [Nat.shiftLeft_eq,Nat.pow_mul,Nat.add_comm]

private theorem offWith {α : Type} (v : Nat) (f : Nat → α) : withNat v f=f v := by cases v <;> rfl
theorem offsets_eval {α : Type} (fan W : Nat) (f : Nat→Nat)
    (fanAt : ∀ s, s<W → (fan >>> (8*s) &&& 255)=f s) (i k : Nat) (end_ : i+k=W) (kont : Nat→Nat→α) :
    offsetsK fan W k (start f i) (offWord f i) kont=kont (offWord f W) (start f W) := by
  induction k generalizing i with
  | zero => simp at end_;subst i;rfl
  | succ k ih =>
    have ix : Nat.sub W (Nat.succ k)=i := by change W-(k+1)=i; omega
    have read : (Nat.land (Nat.shiftRight fan (Nat.mul 8 i)) 255)=f i := fanAt i (by omega)
    simp only [offsetsK,offWith,ix,read]
    exact ih (i+1) (by omega)

def prepared (n t all blk low fan offsets : Nat) (gs : List Gate) : Nat × List SGate :=
  prepareK n t all blk low fan offsets 0 0 gs Prod.mk
def sel (t all blk low off k e : Nat) : Nat × Nat × Nat :=
  selK t all blk low off k e (fun a b c=>(a,b,c))
theorem selectCall {α : Type} (t all blk low off k e : Nat) (g : Nat→Nat→Nat→α) :
    selK t all blk low off k e g = let s:=sel t all blk low off k e;g s.1 s.2.1 s.2.2 := by
  simp only [sel,selK,offWith]

private theorem offMapSel {α β : Type} (t all blk low off k e : Nat) (f : Nat → Nat → Nat → α) (g : α → β) :
    g (selK t all blk low off k e f)=selK t all blk low off k e (fun a b c => g (f a b c)) := by
  simp only [selK,offWith]
private theorem offMapPrep {α β : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate)
    (f : Nat → List SGate → α) (g : α → β) :
    g (prepareK n t all blk low fan off i cnt gs f)=prepareK n t all blk low fan off i cnt gs (fun a b => g (f a b)) := by
  induction gs generalizing i cnt f with
  | nil => rfl
  | cons gate gs ih =>
    simp only [prepareK,selK,offWith]
    exact ih _ _ _
private theorem prepCall {α : Type} (n t all blk low fan offsets i cnt : Nat) (gs : List Gate)
    (g : Nat→List SGate→α) : prepareK n t all blk low fan offsets i cnt gs g =
    let z:=prepareK n t all blk low fan offsets i cnt gs Prod.mk;g z.1 z.2 := by
  exact (offMapPrep n t all blk low fan offsets i cnt gs Prod.mk (fun z => g z.1 z.2)).symm

def direct (n : Nat) (gs : List Gate) (out : Nat) (fan off t : Nat) : KardashevListedLanes.Frame :=
  let all := (1<<<(t*t))-1
  let blk := (1<<<t)-1
  let low := lowBits t t
  let prep := prepared n t all blk low fan off gs
  let pick := sel t all blk low ((off>>>(32*out)) &&& 0xffffffff) ((fan>>>(8*out)) &&& 255) ((prep.1>>>(8*out)) &&& 255)
  ⟨t,all,prep.2,n+gs.length-1-out,pick.1,pick.2.1,pick.2.2⟩

theorem frame_data (n : Nat) (gs : List Gate) (out : Nat) (hw : wiredFrom n gs=true)
    (ho : out<n+gs.length) (size : gs.length≤100) :
    let W:=n+gs.length
    let f:=fun s=>(placesOf gs out s).length
    KardashevListedLanes.frame n gs out=direct n gs out (fanoutsP out gs) (offWord f W) (start f W) := by
  let W:=n+gs.length
  let f:=fun s=>(placesOf gs out s).length
  have fields (s : Nat) (hs : s<W) : ((fanoutsP out gs >>> (8*s)) &&& 255)=f s := by
    have eq : fanoutsP out gs=pack 256 W f := by
      rw [fanPacked W n out gs ho (by omega) hw];apply packCong;intro j _;exact (fanEq gs out j).symm
    rw [eq];exact field8 W s f (fun j _ => fanSmall gs out j size) hs
  unfold KardashevListedLanes.frame
  let fan:=fanoutsP out gs
  let build (off t : Nat) := prepareK n t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off 0 0 gs (fun cnt steps =>
    selK t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) ((off>>>(32*out)) &&& 0xffffffff) ((fan>>>(8*out)) &&& 255) ((cnt>>>(8*out)) &&& 255)
      (fun o c m=>(⟨t,(1<<<(t*t))-1,steps,W-1-out,o,c,m⟩ : KardashevListedLanes.Frame)))
  change offsetsK fan W W (start f 0) (offWord f 0) build=_
  rw [offsets_eval fan W f fields 0 W (by omega)]
  dsimp only [build,direct,prepared]
  rw [prepCall _ _ _ _ _ _ _ _ _ _ (fun _ _ => selK _ _ _ _ _ _ _ _)]
  rw [selectCall]

end KardashevListedMasks
namespace KardashevListedMasks
open Circuits

def visit (cnt s : Nat) := cnt+(1<<<(8*s))
def getPort (t all blk low fan off cnt s : Nat) :=
  sel t all blk low ((off>>>(32*s)) &&& 0xffffffff) ((fan>>>(8*s)) &&& 255) ((cnt>>>(8*s)) &&& 255)
def mkStage (n i all : Nat) (g : Gate) (pa pb : Nat × Nat × Nat) : SGate :=
  let m0:=bitAll all g.op 0
  let x01:=m0 ^^^ bitAll all g.op 1
  ⟨n+i-1-g.a,n+i-1-g.b,pa.1,pa.2.1,pa.2.2,pb.1,pb.2.1,pb.2.2,m0,x01,m0 ^^^ bitAll all g.op 2,(x01 ^^^ bitAll all g.op 2) ^^^ bitAll all g.op 3⟩

def compile (n t all blk low fan off : Nat) : Nat → Nat → List Gate → Nat × List SGate
  | _,cnt,[] => (cnt,[])
  | i,cnt,g::gs =>
    let pa:=getPort t all blk low fan off cnt g.a
    let cnt1:=visit cnt g.a
    let pb:=getPort t all blk low fan off cnt1 g.b
    let rest:=compile n t all blk low fan off (i+1) (visit cnt1 g.b) gs
    (rest.1,mkStage n i all g pa pb :: rest.2)
theorem compile_spec {α : Type} (n t all blk low fan off i cnt : Nat) (gs : List Gate) (kont : Nat→List SGate→α) :
    prepareK n t all blk low fan off i cnt gs kont =
    let pair:=compile n t all blk low fan off i cnt gs;kont pair.1 pair.2 := by
  induction gs generalizing i cnt kont with
  | nil => rfl
  | cons g gs ih =>
    simp only [prepareK,offWith,selectCall,compile,visit,getPort,mkStage,ih]
    rfl

private theorem degreeAppend (s : Nat) (as bs : List Gate) : degree s (as++bs)=degree s as+degree s bs := by
  induction as with
  | nil => simp [degree]
  | cons g as ih => simp [degree,ih,Nat.add_assoc]
private theorem placesAppend (i s : Nat) (as bs : List Gate) :
    placesFrom i (as++bs) s=placesFrom i as s ++ placesFrom (i+as.length) bs s := by
  induction as generalizing i with
  | nil => simp [placesFrom]
  | cons g as ih =>
    simp only [List.cons_append,placesFrom,ih,List.length_cons,List.append_assoc]
    rw [show i+1+as.length=i+(as.length+1) by omega]

theorem leftOccurrence (pre tail : List Gate) (g : Gate) (out : Nat) :
    (placesOf (pre++g::tail) out g.a)[degree g.a pre]?=some (2*pre.length) := by
  unfold placesOf
  rw [placesAppend,List.append_assoc,←degrees g.a 0 pre]
  simp [placesFrom, List.getElem?_append]
theorem rightOccurrence (pre tail : List Gate) (g : Gate) (out : Nat) :
    (placesOf (pre++g::tail) out g.b)[degree g.b pre+tick g.a g.b]?=some (2*pre.length+1) := by
  unfold placesOf
  rw [placesAppend,List.append_assoc,←degrees g.b 0 pre]
  by_cases eq : g.a=g.b <;> simp [placesFrom,tick,eq,List.getElem?_append]
theorem outputOccurrence (gs : List Gate) (out : Nat) :
    (placesOf gs out out)[degree out gs]?=some (2*gs.length) := by
  simp [placesOf,←degrees out 0 gs,List.getElem?_append]

private theorem fullBit (t i j : Nat) (hi : i<t) (hj : j<t) : ((1<<<(t*t))-1 : Nat).testBit (i*t+j)=true := by
  have le:=Nat.mul_le_mul_right t (show i+1≤t by omega)
  rw [Nat.add_mul] at le;simp at le
  have lt : i*t+j<t*t := by omega
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,lt]
private theorem seeTag (a b : Circuits.Tap) (p s : Nat) (v : Bool) :
    (match (tag a p s).orElse (fun _=>tag b p s) with
     | none => v
     | some c => if c=0 then false else if c=1 then true else !v)= readAt [a,b] p s v := by
  by_cases ha : a.wire=s ∧ a.places.testBit p=true <;> by_cases hb : b.wire=s ∧ b.places.testBit p=true <;>
    by_cases az : a.sub=0 <;> by_cases ao : a.sub=1 <;> by_cases bz : b.sub=0 <;> by_cases bo : b.sub=1 <;> simp [tag,readAt,Circuits.Tap.see,ha,hb,az,ao,bz,bo]

private theorem portReads (t off k e i j p s : Nat) (hi : i<t) (hj : j<t) (he : e<k)
    (fits : off+3*(2^k-1)≤t) (a b : Circuits.Tap) (v : Bool)
    (fa : ∀ c : Fin 3, classAt off k e c i ↔ tag a p s=some c)
    (fb : ∀ c : Fin 3, classAt off k e c j ↔ tag b p s=some c) :
    let pick:=sel t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) off k e
    KardashevListedLanes.read (i*t+j) pick.1 pick.2.1 pick.2.2 v = readAt [a,b] p s v := by
  have result := selection t off k e i j hi hj he fits (tag a p s) (tag b p s) v fa fb
  rw [selectCall] at result
  exact result.trans (seeTag ..)

private theorem revWire (xs : List Bool) (u : Nat) (le : u<xs.length) :
    xs.reverse.getD (xs.length-1-u) false=xs.getD u false := by
  have b : xs.length-1-u<xs.length := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_reverse,b,le,show xs.length-1-(xs.length-1-u)=u by omega]

private theorem valBit (m n i lane : Nat) (hm : m.testBit lane=true) :
    (bitAll m n i).testBit lane=n.testBit i := by
  have h : (n>>>i)%2<2 := Nat.mod_lt _ (by decide)
  have e : n.testBit i = decide ((n>>>i)%2=1) := by simp [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  by_cases z : (n>>>i)%2=1
  · simp [bitAll,hm,z,e]
  · have zero : (n>>>i)%2=0 := by omega
    simp [bitAll,zero,e]
private theorem anf (op : Nat) (a b : Bool) :
    (((op.testBit 0) ^^ (b && ((op.testBit 0) ^^ (op.testBit 1)))) ^^
      (a && (((op.testBit 0) ^^ (op.testBit 2)) ^^ (b && (((op.testBit 0 ^^ op.testBit 1) ^^ op.testBit 2) ^^ op.testBit 3))))) =
    op.testBit (2*a.toNat+b.toNat) := by
  cases a <;> cases b <;> cases h0 : op.testBit 0 <;> cases h1 : op.testBit 1 <;>
    cases h2 : op.testBit 2 <;> cases h3 : op.testBit 3 <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.zero_add,h0,h1,h2,h3] <;> rfl

private theorem stageEq (n i all lane : Nat) (g : Gate) (pa pb : Nat × Nat × Nat) (xs : List Bool)
    (ts : List Circuits.Tap) (len : xs.length=n+i) (ha : g.a<n+i) (hb : g.b<n+i) (live : all.testBit lane=true)
    (aRead : ∀v, KardashevListedLanes.read lane pa.1 pa.2.1 pa.2.2 v=readAt ts (2*i) g.a v)
    (bRead : ∀v, KardashevListedLanes.read lane pb.1 pb.2.1 pb.2.2 v=readAt ts (2*i+1) g.b v) :
    KardashevListedLanes.gate lane (mkStage n i all g pa pb) xs.reverse=g.evalTapped ts i xs := by
  have ra : xs.reverse.getD (n+i-1-g.a) false=xs.getD g.a false := by rw [←len];exact revWire xs _ (by omega)
  have rb : xs.reverse.getD (n+i-1-g.b) false=xs.getD g.b false := by rw [←len];exact revWire xs _ (by omega)
  simp only [KardashevListedLanes.gate,mkStage,ra,rb,aRead,bRead,Nat.testBit_xor,valBit _ _ _ _ live,Gate.evalTapped]
  exact anf .. 
end KardashevListedMasks
namespace KardashevListedMasks
open Circuits
private def fans (gs : List Gate) (out s : Nat) := (placesOf gs out s).length
private def counts (W : Nat) (pre : List Gate) := pack 256 W (fun s=>degree s pre)
private structure Layout (gs : List Gate) (out W t fan off I J : Nat) (a b : Circuits.Tap) : Prop where
  hi : I<t
  hj : J<t
  size : gs.length≤100
  fanAt : ∀ s, s<W → (fan>>>(8*s) &&& 255)=fans gs out s
  offAt : ∀ s, s<W → (off>>>(32*s) &&& 0xffffffff)=start (fans gs out) s
  fits : ∀ s, s<W → start (fans gs out) s+3*(2^fans gs out s-1)≤t
  first : ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p → ∀ c : Fin 3,
    classAt (start (fans gs out) s) (fans gs out s) e c I ↔ tag a p s=some c
  second : ∀ s, s<W → ∀ e p, (placesOf gs out s)[e]?=some p → ∀ c : Fin 3,
    classAt (start (fans gs out) s) (fans gs out s) e c J ↔ tag b p s=some c

private theorem Layout.read {gs out W t fan off I J a b} (l : Layout gs out W t fan off I J a b)
    (s e p cnt : Nat) (hs : s<W) (loc : (placesOf gs out s)[e]?=some p)
    (digit : (cnt>>>(8*s) &&& 255)=e) (v : Bool) :
    let port:=getPort t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off cnt s
    KardashevListedLanes.read (I*t+J) port.1 port.2.1 port.2.2 v=readAt [a,b] p s v := by
  dsimp only [getPort]
  rw [l.fanAt s hs,l.offAt s hs,digit]
  exact portReads _ _ _ _ _ _ _ _ l.hi l.hj (List.getElem?_eq_some_iff.mp loc |>.choose) (l.fits s hs) a b v (l.first s hs e p loc) (l.second s hs e p loc)

private theorem sim {gs out W t fan off I J a b} (l : Layout gs out W t fan off I J a b)
    (n : Nat) (Wsize : n+gs.length=W) (pre todo : List Gate) (decomp : gs=pre++todo)
    (w : List Bool) (len : w.length=n+pre.length) (wired : wiredFrom (n+pre.length) todo=true) :
    let rep:=compile n t ((1<<<(t*t))-1) ((1<<<t)-1) (lowBits t t) fan off pre.length (counts W pre) todo
    rep.1=counts W gs ∧ KardashevListedLanes.runOne (I*t+J) rep.2 w.reverse=(runTappedFrom [a,b] pre.length todo w).reverse := by
  induction todo generalizing pre w with
  | nil => simp only [List.append_nil] at decomp;subst gs;exact ⟨rfl,rfl⟩
  | cons g tail ih =>
    let all:=(1<<<(t*t))-1
    let blk:=(1<<<t)-1
    let low:=lowBits t t
    let k:=pre.length
    let cnt:=counts W pre
    let cnt1:=visit cnt g.a
    let pa:=getPort t all blk low fan off cnt g.a
    let pb:=getPort t all blk low fan off cnt1 g.b
    let after:=pre++[g]
    have extend : gs=after++tail := by simpa [after] using decomp
    have lv : after.length=k+1 := by simp [after,k]
    have prefixLen : pre.length+1≤gs.length := by simp [decomp]
    have overall:=l.size
    simp only [wiredFrom,Bool.and_eq_true,decide_eq_true_eq] at wired
    obtain ⟨⟨ha,hb⟩,restW⟩:=wired
    have sa : g.a<W := by omega
    have sb : g.b<W := by omega
    have next : cnt1=pack 256 W (fun s=>degree s pre + tick g.a s) := increment W g.a _ sa
    have second : visit cnt1 g.b=counts W after := by
      rw [next];unfold visit
      rw [increment W g.b _ sb];apply packCong
      intro s _;simp [after,degreeAppend,degree,Nat.add_assoc]
    have smallPre (s : Nat) : degree s pre<255 := by have := degreeBound pre s;omega
    have da : (cnt >>> (8*g.a) &&& 255)=degree g.a pre := field8 W g.a _ (fun s _ => by have:=smallPre s;omega) sa
    have db : (cnt1 >>> (8*g.b) &&& 255)=degree g.b pre + tick g.a g.b := by
      rw [next];apply field8
      · intro s _;have :=smallPre s;by_cases eq : g.a=s <;> simp [tick,eq] <;> omega
      · exact sb
    have atA := leftOccurrence pre tail g out
    have atB := rightOccurrence pre tail g out
    rw [←decomp] at atA atB
    have eval : KardashevListedLanes.gate (I*t+J) (mkStage n k all g pa pb) w.reverse=g.evalTapped [a,b] k w :=
      stageEq n k all _ g pa pb w [a,b] len ha hb (fullBit t I J l.hi l.hj)
        (fun v=>l.read g.a _ _ cnt sa atA da v) (fun v=>l.read g.b _ _ cnt1 sb atB db v)
    have step:=ih after extend (w++[g.evalTapped [a,b] k w]) (by simp [len,lv,k,Nat.add_assoc]) (by simpa [lv,k,Nat.add_assoc] using restW)
    dsimp only at step ⊢
    rw [lv] at step
    change (compile n t all blk low fan off (k+1) (visit cnt1 g.b) tail).1=counts W gs ∧
      KardashevListedLanes.runOne (I*t+J) (mkStage n k all g pa pb :: (compile n t all blk low fan off (k+1) (visit cnt1 g.b) tail).2) w.reverse =
      (runTappedFrom [a,b] (k+1) tail (w++[g.evalTapped [a,b] k w])).reverse
    rw [second]
    simp only [KardashevListedLanes.runOne,eval]
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] using step

theorem pair_lane : KardashevListedCase.pair.Statement := by
  intro n gs out hw ho size limit a ma b mb
  let W:=n+gs.length
  let f:=fans gs out
  let fan:=fanoutsP out gs
  let off:=offWord f W
  let t:=start f W
  have fr : KardashevListedLanes.frame n gs out = direct n gs out fan off t := frame_data n gs out hw ho size
  rw [fr] at limit
  change t<2^32 at limit
  obtain ⟨I,hi,aWorks⟩:=positionOfTap gs out W a ma
  obtain ⟨J,hj,bWorks⟩:=positionOfTap gs out W b mb
  change I<t at hi;change J<t at hj
  have fGood (s : Nat) (hs : s<W) : (fan>>>(8*s) &&& 255)=f s := by
    have e : fan=pack 256 W f := by
      dsimp only [fan]
      rw [fanPacked W n out gs ho (by omega) hw]
      apply packCong;intro j _;exact (fanEq gs out j).symm
    rw [e];exact field8 W s f (fun j _=>fanSmall gs out j size) hs
  have offsSmall (j : Nat) (h : j<W) : start f j<2^32 :=
    Nat.lt_of_le_of_lt (startMono f (Nat.le_of_lt h)) limit
  have offEq : off=pack (2^32) W (start f) := offPacked f W offsSmall
  have aligned : Layout gs out W t fan off I J a b :=
    ⟨hi,hj,size,fGood,fun s hs=>offEq ▸ field32 W s _ offsSmall hs,
      fun s hs=>startMono f (show s+1≤W by omega),aWorks,bWorks⟩
  let all:=(1<<<(t*t))-1
  let blk:=(1<<<t)-1
  let low:=lowBits t t
  let rep:=compile n t all blk low fan off 0 0 gs
  have correct : prepared n t all blk low fan off gs=rep := by
    unfold prepared;rw [compile_spec]
  have clean : counts W []=0 := by change pack 256 W (fun _=>0)=0;exact packZero ..
  have run (r : Nat) : rep.1=counts W gs ∧ KardashevListedLanes.runOne (I*t+J) rep.2 (bits n r).reverse=(runTappedFrom [a,b] 0 gs (bits n r)).reverse := by
    have z:=sim aligned n rfl [] gs (by simp) (bits n r) (by simp [bits]) (by simpa using hw)
    simpa only [List.length_nil,clean] using z
  have dOut : (rep.1 >>> (8*out) &&& 255)=degree out gs := by
    rw [(run 0).1]
    exact field8 W out _ (fun j _=>by have:=degreeBound gs j;omega) ho
  refine ⟨I*t+J,?_,?_⟩
  · rw [fr];exact fullBit t I J hi hj
  · intro r
    rw [fr]
    let vals:=runTappedFrom [a,b] 0 gs (bits n r)
    have len (ts : List Circuits.Tap) (i : Nat) (g : List Gate) (x : List Bool) : (runTappedFrom ts i g x).length=x.length+g.length := by
      induction g generalizing i x with
      | nil => simp [runTappedFrom]
      | cons gate g ih => simp [runTappedFrom,ih];omega
    have vl : vals.length=W := by simp [vals,len,bits,W]
    have vx : vals.reverse.getD (W-1-out) false=vals.getD out false := by rw [←vl];exact revWire vals out (by omega)
    dsimp only [KardashevListedLanes.value,direct]
    change KardashevListedLanes.read (I*t+J) _ _ _ ((KardashevListedLanes.runOne (I*t+J) (prepared n t all blk low fan off gs).2 (bits n r).reverse).getD (W-1-out) false)=_
    rw [correct,(run r).2]
    change KardashevListedLanes.read (I*t+J) _ _ _ (vals.reverse.getD (W-1-out) false)=_
    rw [vx]
    exact aligned.read out _ _ rep.1 ho (outputOccurrence gs out) dOut _
end KardashevListedMasks
theorem Tap.tap_listed_sound : Tap.tap_listed_sound.Statement :=
  KardashevListedCase.link KardashevListedMasks.pair_lane KardashevListedCase.scalarProof
