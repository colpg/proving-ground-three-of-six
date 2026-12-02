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

theorem Tap.move_gates : Tap.move_gates.Statement := by
  rintro n gs k w wire lim a b ⟨t,u,old⟩
  refine ⟨permTap n k t,permTap n k u,?_⟩
  intro z hz
  let out := n+gs.length-1
  have fix : swapNat (n+k) (n+k+1) out=out := by
    dsimp [out];simp [swapNat,show n+gs.length-1≠n+k by omega,show n+gs.length-1≠n+k+1 by omega]
  have last : slot k (2*gs.length)=2*gs.length := by
    rw [slotEven];simp [swapNat,show gs.length≠k by omega,show gs.length≠k+1 by omega]
  have len : (swapGates n k gs).length=gs.length := by simp [swapGates,swapLen,swapWires]
  have run := before [t,u] n k 0 k gs (bits n z) (by simp) lim (by simp [bits]) (by simpa using wire) a b out
  rw [fix] at run
  have final (v : Bool) : readAt ([t,u].map (permTap n k)) (2*gs.length) out v=readAt [t,u] (2*gs.length) out v := by
    simpa only [fix,last] using readPerm [t,u] n k (2*gs.length) out v
  change valueTapped _ _ _ _ = _
  simp only [valueTapped,len]
  exact (congrArg (readAt ([t,u].map (permTap n k)) (2*gs.length) out) run).trans ((final _).trans (old z hz))
