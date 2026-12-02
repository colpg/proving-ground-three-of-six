import Tap.Statements
open Circuits

-- Formalization of the padding argument reported by the independent reviewer in the goal's note.
private def stray (g : Gate) : Prop := g.a=16 ∨ g.b=16
private def hasStray (gs : List Gate) : Prop := ∃ g ∈ gs, stray g

private theorem noStray (gs : List Gate) (n : Nat) (wired : wiredFrom n gs=true) (small : n+gs.length≤16) : ¬hasStray gs := by
  induction gs generalizing n with
  | nil => simp [hasStray]
  | cons g gs ih =>
    simp [wiredFrom] at wired
    simp only [List.length_cons] at small
    rintro ⟨u,mem,bad⟩
    rcases List.mem_cons.mp mem with e | m
    · subst u;rcases bad with z | z <;> omega
    · exact ih (n+1) wired.2 (by omega) ⟨u,m,bad⟩

private theorem mapKeeps (gs : List Gate) (f : Nat → Gate → Gate) (p : ∀ i g, stray g → stray (f i g))
    (h : hasStray gs) : hasStray (gs.mapIdx f) := by
  obtain ⟨g,m,hg⟩ := h
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp m
  refine ⟨_,List.mem_iff_getElem.mpr ⟨i,by simp [hi],rfl⟩,?_⟩
  simpa [List.getElem_mapIdx,eq] using p i g hg

private theorem stable (gs ds : List Gate) (mv : Move 5 gs ds) (len : gs.length=10) (h : hasStray gs) :
    ds.length=10 ∧ hasStray ds := by
  cases mv with
  | inputs i j hi hj =>
    refine ⟨by simp [swapWires,len],?_⟩
    obtain ⟨g,m,bad⟩ := h
    refine ⟨_,List.mem_map.mpr ⟨g,m,rfl⟩,?_⟩
    have fixed : swapNat i j 16=16 := by simp [swapNat,show 16≠i by omega,show 16≠j by omega]
    rcases bad with z | z
    · exact Or.inl (z ▸ fixed)
    · exact Or.inr (z ▸ fixed)
  | sides k =>
    refine ⟨by simp [swapSides,len],mapKeeps _ _ ?_ h⟩
    intro i g q
    change stray (if i=k then (⟨transposeOp g.op,g.b,g.a⟩ : Gate) else g)
    split
    · exact q.elim Or.inr Or.inl
    · exact q
  | table k =>
    refine ⟨by simp [trimTable,len],mapKeeps _ _ ?_ h⟩
    intro i g q
    change stray (if i=k then (⟨g.op%16,g.a,g.b⟩ : Gate) else g)
    split <;> exact q
  | complement k hw _ => exact False.elim (noStray _ 5 hw (by omega) h)
  | gates k hw _ _ _ => exact False.elim (noStray _ 5 hw (by omega) h)

private theorem keeps (gs ds : List Gate) (r : Reach 5 gs ds) (len : gs.length=10) (h : hasStray gs) : hasStray ds := by
  induction r with
  | here => exact h
  | next mv _ ih => obtain ⟨l,b⟩ := stable _ _ mv len h;exact ih l b

private theorem packedSmall (m x : Nat) : ¬hasStray (unpack m x) := by
  induction m generalizing x with
  | zero => simp [unpack,hasStray]
  | succ m ih =>
    rintro ⟨g,mem,bad⟩
    rcases List.mem_cons.mp mem with eq | tail
    · subst g; rcases bad with z | z <;> dsimp at z <;> omega
    · exact ih _ ⟨g,tail,bad⟩

private theorem runAppend (gs ds : List Gate) (x : List Bool) :
    run (gs++ds) x=run ds (run gs x) := by simp [run,List.foldl_append]
private theorem lengthRun (gs : List Gate) (x : List Bool) : (run gs x).length=x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (x++[g.eval x])).length=_
    rw [ih];simp;omega
private theorem zeroFill (k : Nat) (x : List Bool) :
    run (List.replicate k (⟨0,0,0⟩ : Gate)) x=x++List.replicate k false := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [List.replicate_succ]
    change run _ (x++[(⟨0,0,0⟩ : Gate).eval x])=_
    rw [ih]
    simp [Gate.eval,List.replicate_succ,List.append_assoc]
private theorem padRead (x : List Bool) (k u : Nat) : (x++List.replicate k false).getD u false=x.getD u false := by
  by_cases hu : u<x.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,hu]
  · by_cases t : u-x.length<k <;> simp [List.getD_eq_getElem?_getD,List.getElem?_append,List.getElem?_replicate,hu,t]
private theorem project (a b : Bool) : Nat.testBit 12 (2*a.toNat+b.toNat)=a := by cases a <;> cases b <;> decide
private theorem copyOut (out : Nat) (x : List Bool) : (⟨12,out,16⟩ : Gate).eval x=x.getD out false :=
  project .. 

theorem Tap.two_of_five_by_listing (h : Tap.list_complete.Statement) : Tap.two_of_five_low.Statement := by
  rintro ⟨gs,out,small,decides⟩
  let P := gs ++ List.replicate (9-gs.length) (⟨0,0,0⟩ : Gate)
  let D := P++[⟨12,out,16⟩]
  have pLen : P.length=9 := by dsimp [P];simp;omega
  have dLen : D.length=10 := by simp [D,pLen]
  have bad : hasStray D := ⟨⟨12,out,16⟩,List.mem_append_right _ (List.mem_cons_self ..),Or.inr rfl⟩
  have comp : Computes 5 D 14 (sym 0b111100) := by
    intro z hz
    let x := bits 5 z
    have len : (run P x).length=14 := by simp [lengthRun,pLen,x,bits]
    have read : (run P x).getD out false=(run gs x).getD out false := by
      simp only [P,runAppend,zeroFill,padRead]
    change (run (P++[_]) x).getD 14 false=_
    rw [runAppend]
    change ((run P x)++[(⟨12,out,16⟩ : Gate).eval (run P x)]).getD 14 false=_
    simp only [copyOut]
    have e (x : List Bool) (h : x.length=14) (v : Bool) : (x++[v]).getD 14 false=v := by
      simp [List.getD_eq_getElem?_getD,List.getElem?_append,h]
    rw [e _ len,read]
    exact decides z hz
  obtain ⟨x,_,reach⟩ := h D dLen comp
  exact packedSmall 10 x (keeps D _ reach dLen bad)
