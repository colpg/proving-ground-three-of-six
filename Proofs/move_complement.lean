import Tap.Statements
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

theorem Tap.move_complement : Tap.move_complement.Statement := by
  rintro n gs k w hw hk ⟨a,b,old⟩
  refine ⟨ct (n+k) a,ct (n+k) b,?_⟩
  intro z hz
  let x := bits n z
  have hx : x.length=n := by simp [x,bits]
  have base : related (n+k) x x := by
    intro u hu
    have ne : u≠n+k := by omega
    simp [cv,ne]
  have shape : (fun j => twin n k (0+j)) = (fun i (g : Gate) => if i=k then (⟨(g.op%16)^^^15,g.a,g.b⟩ : Gate) else ⟨(if g.b=n+k then flipB else id) ((if g.a=n+k then flipA else id) g.op),g.a,g.b⟩) := by funext j g;simp [twin]
  have run := runC n k 0 [a,b] gs x x (by simpa using hw) base (by simpa using hx) (by simpa using hx)
  rw [shape] at run
  let out := n+gs.length-1
  have valid : out<n+gs.length := by dsimp [out];omega
  have diff : out≠n+k := by dsimp [out];omega
  have len : (complementGate n k gs).length=gs.length := by simp [complementGate]
  change related (n+k) (runTappedFrom ([a,b].map (ct (n+k))) 0 (complementGate n k gs) x) _ at run
  have wire := run out (by simpa [lenR,hx,len] using valid)
  change valueTapped _ _ _ _ = _
  simp only [valueTapped,len]
  change readAt ([a,b].map (ct (n+k))) _ out ((runTappedFrom ([a,b].map (ct (n+k))) 0 (complementGate n k gs) x).getD out false) = _
  rw [wire,readC]
  simp only [cv,if_neg diff]
  exact old z hz
