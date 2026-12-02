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

theorem Tap.move_inputs : Tap.move_inputs.Statement := by
  intro n gs i j w hi hj prev
  by_cases eij : i=j
  · subst j
    have s (u : Nat) : swapNat i i u=u := by simp [swapNat]; grind
    simpa [swapWires,s] using prev
  cases gs with
  | nil => exact prev
  | cons g gs =>
    obtain ⟨a,b,old⟩ := prev
    refine ⟨moveTap i j a, moveTap i j b,?_⟩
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
    have run := runIn [a,b] i j 0 (g::gs) _ _ related (by simp [lens]) (by simpa [lens] using hi) (by simpa [lens] using hj) out
    rw [fixed] at run
    have output (v : Bool) : readAt ([a,b].map (moveTap i j)) (2*(g::gs).length) out v = readAt [a,b] (2*(g::gs).length) out v := by
      simpa only [fixed] using readIn [a,b] i j (2*(g::gs).length) out v
    have finish := old y hy
    change valueTapped _ _ _ _ = _
    simp only [valueTapped,show (swapWires i j (g::gs)).length=(g::gs).length by simp [swapWires]]
    change readAt ([a,b].map (moveTap i j)) _ out _ = _
    rw [output]
    exact (congrArg (readAt [a,b] (2*(g::gs).length) out) run).trans (finish.trans (congrArg w.testBit (perm.count_eq true)))

