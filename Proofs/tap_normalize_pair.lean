import Tap.Statements
open Circuits
private def mask (ps : List Nat) (m : Nat) : Nat :=
  match ps with
  | [] => 0
  | p::tail => if m.testBit p then mask tail m ||| (1<<<p) else mask tail m

private theorem memberMask (ps : List Nat) (m : Nat) : mask ps m ∈ subsets ps := by
  induction ps with
  | nil => simp [mask,subsets]
  | cons p ps ih =>
    unfold mask; split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

private theorem atMask (ps : List Nat) (m u : Nat) :
    (mask ps m).testBit u = (decide (u∈ps) && m.testBit u) := by
  induction ps with
  | nil => simp [mask]
  | cons p ps ih =>
    by_cases h : u=p
    · subst u;cases b : m.testBit p <;> simp [mask,b,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih]
    · cases b : m.testBit p <;> simp [mask,b,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,ih,h,Ne.symm h]

private def substCode (s : Nat) := if s=0 then 0 else if s=1 then 1 else 2
private def canon (gs : List Gate) (out W : Nat) (a : Circuits.Tap) : Circuits.Tap :=
  let m := mask (placesOf gs out a.wire) a.places
  if a.wire<W ∧ m≠0 then ⟨a.wire,m,substCode a.sub⟩ else ⟨0,0,0⟩

private theorem listed (gs : List Gate) (out W : Nat) (a : Circuits.Tap) : canon gs out W a ∈ tapsOf gs out W := by
  unfold canon
  dsimp only
  split
  · next h =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      refine ⟨a.wire,List.mem_range.mpr h.1,?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨_,List.mem_filter.mpr ⟨memberMask _ _,by simpa using h.2⟩,?_⟩
      by_cases z : a.sub=0 <;> by_cases o : a.sub=1 <;> simp [substCode,z,o]
  · exact List.mem_cons_self

private def pick (t : Circuits.Tap) (p s : Nat) (v fallback : Bool) :=
  if t.wire=s ∧ t.places.testBit p=true then t.see v else fallback
private theorem samePick (gs : List Gate) (out W : Nat) (a : Circuits.Tap) (p s : Nat) (v fallback : Bool)
    (hs : s<W) (hp : p∈placesOf gs out s) : pick (canon gs out W a) p s v fallback=pick a p s v fallback := by
  by_cases w : a.wire=s
  · have mem : p∈placesOf gs out a.wire := w ▸ hp
    have h := atMask (placesOf gs out a.wire) a.places p
    simp [mem] at h
    by_cases z : mask (placesOf gs out a.wire) a.places=0
    · rw [z] at h
      have f : a.places.testBit p=false := by simpa using h.symm
      simp only [canon,z,ne_eq,not_true_eq_false, and_false,ite_false,pick,f,Nat.zero_testBit];simp
    · have pos : a.wire<W := by omega
      by_cases z0 : a.sub=0 <;> by_cases z1 : a.sub=1 <;>
        simp only [canon,if_pos (And.intro pos z),pick,h,Circuits.Tap.see,substCode] <;> simp [z0,z1]
  · unfold canon;dsimp only
    split <;> simp [pick,w]

private theorem pairRead (gs : List Gate) (out W : Nat) (a b : Circuits.Tap) (p s : Nat) (v : Bool)
    (hs : s<W) (hp : p∈placesOf gs out s) :
    readAt [canon gs out W a,canon gs out W b] p s v=readAt [a,b] p s v := by
  change pick _ p s v (pick _ p s v v)=pick _ p s v (pick _ p s v v)
  rw [samePick gs out W b p s v v hs hp,samePick gs out W a p s v _ hs hp]

private theorem relevant (gs : List Gate) (i : Nat) (x : List Bool) (ts us : List Circuits.Tap)
    (agree : ∀ s p, p∈placesFrom i gs s → ∀ v, readAt ts p s v=readAt us p s v) :
    runTappedFrom ts i gs x=runTappedFrom us i gs x := by
  induction gs generalizing i x with
  | nil => rfl
  | cons g gs ih =>
    have a := agree g.a (2*i) (by simp [placesFrom])
    have b := agree g.b (2*i+1) (by simp [placesFrom])
    have eq : g.evalTapped ts i x=g.evalTapped us i x := by simp only [Gate.evalTapped,a,b]
    simp only [runTappedFrom,eq]
    apply ih
    intro s p hp
    exact agree s p (by simp [placesFrom,hp])

private theorem wireBound (gs : List Gate) (n i s p : Nat) (w : wiredFrom n gs=true) (mem : p∈placesFrom i gs s) : s<n+gs.length := by
  induction gs generalizing n i with
  | nil => simp [placesFrom] at mem
  | cons g gs ih =>
    simp [wiredFrom] at w
    have tail : p∈placesFrom (i+1) gs s ∨ g.a=s ∨ g.b=s := by
      by_cases a : g.a=s <;> by_cases b : g.b=s <;> simp_all [placesFrom]
    rcases tail with tail | a | b
    · have := ih (n+1) (i+1) w.2 tail
      simp;omega
    · simp;omega
    · simp;omega

theorem Tap.tap_normalize_pair : Tap.tap_normalize_pair.Statement := by
  intro n gs out f a b hw ho old
  let W := n+gs.length
  let c := canon gs out W
  refine ⟨c a,listed ..,c b,listed ..,?_⟩
  intro z hz
  have run := relevant gs 0 (bits n z) [c a,c b] [a,b] (by
    intro s p mem v
    exact pairRead gs out W a b p s v (wireBound gs n 0 s p hw mem) (List.mem_append_left _ mem))
  have last (v : Bool) := pairRead gs out W a b (2*gs.length) out v ho (by simp [placesOf])
  change valueTapped _ _ _ _ = _
  unfold valueTapped
  rw [run,last]
  exact old z hz
