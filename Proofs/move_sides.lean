import Tap.Statements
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

theorem Tap.move_sides : Tap.move_sides.Statement := by
  intro n gs k v premise
  by_cases hk : k < gs.length
  · obtain ⟨a,b,p⟩ := premise
    let f := swapTap (2*k) (2*k+1)
    refine ⟨f a,f b,?_⟩
    have len : (swapSides k gs).length = gs.length := by simp [swapSides]
    have same (x : List Bool) : runTappedFrom [f a,f b] 0 (swapSides k gs) x = runTappedFrom [a,b] 0 gs x := by
      have form : (fun j => side k (0+j)) = (fun i (g : Gate) => if i=k then (⟨transposeOp g.op,g.b,g.a⟩ : Gate) else g) := by funext j g; simp [side]
      have h := sideRun [a,b] k 0 gs x
      rw [form] at h
      exact h
    intro x hx
    change valueTapped [f a,f b] _ _ _ = _
    unfold valueTapped
    rw [len,same]
    have ne : 2*k≠2*k+1 := by omega
    have s1 : 2*gs.length ≠ 2*k := by omega
    have s2 : 2*gs.length ≠ 2*k+1 := by omega
    change readAt ([a,b].map f) _ _ _ = _
    rw [readSwap _ _ _ _ _ _ ne]
    simp only [swapNat,if_neg s1,if_neg s2]
    exact p x hx
  · have same : swapSides k gs = gs := by
      apply List.ext_getElem
      · simp [swapSides]
      · intro i h1 h2
        have ne : i≠k := by omega
        simp [swapSides,List.getElem_mapIdx,ne]
    rwa [same]
