import Tap.Statements
open Circuits

namespace KardashevTwoTapRender

structure Unary where
  lo : Bool
  hi : Bool
deriving DecidableEq

def Unary.act (u : Unary) (x : Bool) := if x then u.hi else u.lo
def identity : Unary := ⟨false,true⟩
theorem identity_act (x : Bool) : identity.act x = x := by cases x <;> rfl

structure Mark where
  wire : Nat
  action : Unary
deriving DecidableEq

def applySite (site : Option Mark) (w : Nat) (x : Bool) : Bool :=
  match site with
  | none => x
  | some m => if m.wire = w then m.action.act x else x

def positions (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => (positions f k) ||| (if f k then 2^k else 0)

theorem positions_bit (f : Nat → Bool) (bound p : Nat) :
    (positions f bound).testBit p = (decide (p < bound) && f p) := by
  induction bound with
  | zero => simp [positions]
  | succ k ih =>
    rw [positions,Nat.testBit_or,ih]
    cases h : f k <;> by_cases e : p=k <;> by_cases lt : p<k <;>
      simp_all [Nat.testBit_two_pow,show p < k+1 ↔ p<k ∨ p=k by omega] <;> grind

def Mark.asTap (m : Mark) (site : Nat → Option Mark) (bound : Nat) : Tap :=
  let mask := positions (fun k => decide (site k = some m)) bound
  ⟨m.wire, if m.action = identity then 0 else mask,
    if m.action.lo then (if m.action.hi then 1 else 2) else 0⟩

theorem one (m : Mark) (site : Nat → Option Mark) (bound p w : Nat) (v deflt : Bool)
    (hp : p < bound) :
    (if (m.asTap site bound).wire = w ∧ (m.asTap site bound).places.testBit p = true then
       (m.asTap site bound).see v else deflt) =
    (if site p = some m ∧ m.wire=w ∧ m.action ≠ identity then m.action.act v else deflt) := by
  rcases m with ⟨a,⟨lo,hi⟩⟩
  cases lo <;> cases hi <;> cases v <;>
    simp [Mark.asTap,positions_bit,hp,identity,Unary.act,Tap.see] <;> grind

theorem pair (a b : Mark) (site : Nat → Option Mark) (bound : Nat)
    (cover : ∀ p, p < bound → ∀ x, site p = some x → x=a ∨ x=b) :
    ∃ t1 t2 : Tap, ∀ p, p<bound → ∀ w z, readAt [t1,t2] p w z = applySite (site p) w z := by
  refine ⟨a.asTap site bound,b.asTap site bound,?_⟩
  intro p hp w z
  simp only [readAt]
  rw [one b site bound p w z z hp, one a site bound p w z _ hp]
  cases hs : site p with
  | none => simp [applySite]
  | some m =>
    obtain rfl | rfl := cover p hp _ hs
    all_goals
      simp only [Option.some.injEq,applySite]
      by_cases h : m.action = identity
      · simp_all [identity_act] <;> grind
      · grind

#print axioms pair
end KardashevTwoTapRender

namespace KardashevTwoTapRender
structure Node where
  g : Gate
  left : Option Mark
  right : Option Mark

def Node.eval (d : Node) (ws : List Bool) : Bool :=
  d.g.op.testBit (2*(applySite d.left d.g.a (ws.getD d.g.a false)).toNat+
    (applySite d.right d.g.b (ws.getD d.g.b false)).toNat)

def routed (ds : List Node) (ws : List Bool) : List Bool := ds.foldl (fun s g => s++[g.eval s]) ws

def layout (z : Option Mark) : List Node → Nat → Option Mark
  | [],0 => z
  | [],_+1 => none
  | g::_,0 => g.left
  | g::_,1 => g.right
  | _::ds,p+2 => layout z ds p

theorem layout_output (z : Option Mark) (ds : List Node) : layout z ds (2*ds.length)=z := by
  induction ds with
  | nil => rfl
  | cons g ds ih =>
    change layout z (g::ds) (2*(ds.length+1))=_
    rwa [show 2*(ds.length+1)=2*ds.length+2 by omega]

theorem execute {z : Option Mark} (ds : List Node) (i : Nat) (ws : List Bool) (ts : List Tap)
    (H : ∀ p, p<2*ds.length → ∀ w v, readAt ts (2*i+p) w v = applySite (layout z ds p) w v) :
    runTappedFrom ts i (ds.map Node.g) ws = routed ds ws := by
  induction ds generalizing i ws with
  | nil => rfl
  | cons d ds IH =>
    have ha := H 0 (by simp <;> omega) d.g.a (ws.getD d.g.a false)
    have hb := H 1 (by simp <;> omega) d.g.b (ws.getD d.g.b false)
    have gate : d.g.evalTapped ts i ws = d.eval ws := by
      unfold Gate.evalTapped Node.eval
      simp only [Nat.add_zero,layout] at ha hb
      rw [ha,hb]
    change runTappedFrom ts (i+1) (List.map Node.g ds) (ws++[d.g.evalTapped ts i ws]) =
      routed ds (ws++[d.eval ws])
    rw [gate]
    apply IH
    intro p hp w v
    have h := H (p+2) (by simp <;> omega) w v
    simpa only [layout, show 2*(i+1)+p=2*i+(p+2) by omega] using h

def covered (a b : Mark) (z : Option Mark) : Prop := ∀ m, z=some m → m=a ∨ m=b

theorem layout_covered (a b : Mark) {z : Option Mark} (hz : covered a b z)
    (ds : List Node) (h : ∀ d ∈ ds, covered a b d.left ∧ covered a b d.right)
    (p : Nat) : covered a b (layout z ds p) := by
  induction ds generalizing p with
  | nil => cases p with
    | zero => exact hz
    | succ p => simp [covered,layout]
  | cons d ds ih =>
    cases p with
    | zero => exact (h d List.mem_cons_self).1
    | succ p =>
      cases p with
      | zero => exact (h d List.mem_cons_self).2
      | succ p => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) p

theorem realize {a b : Mark} {z : Option Mark} {w : Nat} (ds : List Node)
    (hz : covered a b z) (h : ∀ d ∈ ds, covered a b d.left ∧ covered a b d.right) :
    ∃ t1 t2 : Tap, ∀ xs, valueTapped [t1,t2] (ds.map Node.g) w xs =
      applySite z w ((routed ds xs).getD w false) := by
  obtain ⟨t1,t2,F⟩ := pair a b (layout z ds) (2*ds.length+1) (fun p _ => layout_covered a b hz ds h p)
  refine ⟨t1,t2,?_⟩
  intro xs
  have ex := execute (z:=z) ds 0 xs [t1,t2] (fun p hp w v => by simpa using F p (by omega) w v)
  simp only [valueTapped,List.length_map,ex]
  rw [F _ (by omega),layout_output]
#print axioms realize
end KardashevTwoTapRender

namespace KardashevTwoTapRender

def Unary.ofFun (f : Bool → Bool) : Unary := ⟨f false,f true⟩
@[simp] theorem ofFun_act (f : Bool → Bool) (z : Bool) : (Unary.ofFun f).act z = f z := by cases z <;> rfl

inductive Ref
  | bad (bit : Bool)
  | wire (idx : Nat) (phase : Bool) (tag : Option Mark)

def known (marks : List Mark) : Option Mark → Prop
  | none => True
  | some m => m ∈ marks

def fits (idx : Nat) : Option Mark → Prop
  | none => True
  | some m => m.wire=idx

abbrev Row := Nat → Bool
abbrev Signal := Row → Bool

def Good (near far : Row → List Bool) (bound : Nat) (marks : List Mark)
    (a b : Signal) : Ref → Prop
  | .bad e => ∀ x, a x=e
  | .wire j s m => j<bound ∧ fits j m ∧ known marks m ∧
    (∀ x, a x = ((near x).getD j false != s)) ∧
    (∀ x, b x = (applySite m j ((far x).getD j false) != s))

theorem known_mono {A B : List Mark} (H : ∀ m ∈ A, m ∈ B) {s : Option Mark} (h : known A s) : known B s := by
  cases s with
  | none => trivial
  | some m => exact H m h

theorem good_mono {near far near' far' : Row → List Bool} {n n' : Nat} {ms ms' : List Mark}
    {a b : Signal} {r : Ref} (h : Good near far n ms a b r) (le : n ≤ n')
    (kn : ∀ m ∈ ms, m ∈ ms') (hn : ∀ w, w<n → ∀ x, (near' x).getD w false=(near x).getD w false)
    (hf : ∀ w, w<n → ∀ x, (far' x).getD w false=(far x).getD w false) :
    Good near' far' n' ms' a b r := by
  cases r with
  | bad e => exact h
  | wire j s m =>
    obtain ⟨hj,fit,hk,na,fa⟩ := h
    exact ⟨by omega,fit,known_mono kn hk,fun x => by rw [hn j hj]; exact na x,
        fun x => by rw [hf j hj]; exact fa x⟩

/-- The possible new substitution is a property of the removed gate, shared by every future read of it. -/
theorem forward {near far : Row → List Bool} {n : Nat} {ms : List Mark}
    {a b : Signal} {r : Ref} (h : Good near far n ms a b r) (on off : Bool → Bool) :
    ∃ (extra : List Mark) (r' : Ref), extra.length ≤ 1 ∧
      Good near far n (extra++ms) (fun x => on (a x)) (fun x => off (b x)) r' := by
  cases r with
  | bad e => exact ⟨[],.bad (on e),by decide,fun x => congrArg on (h x)⟩
  | wire j s m =>
    obtain ⟨hj,fit,hk,na,fa⟩ := h
    let normal := fun x : Bool => on (x != s)
    by_cases flat : normal false = normal true
    · refine ⟨[],.bad (normal false),by decide,?_⟩
      intro x
      change on (a x) = _
      rw [na]
      change normal ((near x).getD j false)=_
      cases (near x).getD j false
      · rfl
      · exact flat.symm
    · let phase := normal false
      let chem := Unary.ofFun (fun x => (off (applySite m j x != s) != phase))
      let e : Mark := ⟨j,chem⟩
      refine ⟨[e],.wire j phase (some e),by simp,hj,rfl,List.mem_cons_self,?_,?_⟩
      · intro x
        change on (a x) = _
        rw [na]
        change normal ((near x).getD j false) = (_ != normal false)
        cases u : (near x).getD j false <;> cases h0 : normal false <;> cases h1 : normal true <;> simp_all
      · intro x
        change off (b x) = _
        rw [fa]
        simp [applySite,e,chem,ofFun_act]

#print axioms forward
end KardashevTwoTapRender

namespace KardashevTwoTapRender
def table (op : Nat) (a b : Bool) := op.testBit (2*a.toNat+b.toNat)

-- Truth-table construction as in Excelsior's Apache-2.0 proof of Sym.step.
def code (f : Bool → Bool → Bool) : Nat :=
  (f false false).toNat + 2*(f false true).toNat + 4*(f true false).toNat + 8*(f true true).toNat

theorem table_code (f : Bool → Bool → Bool) (a b : Bool) : table (code f) a b=f a b := by
  unfold table code
  cases a <;> cases b <;>
    (generalize f false false = a; generalize f false true = b
     generalize f true false = c; generalize f true true = d
     cases a <;> cases b <;> cases c <;> cases d <;> decide)

def inp (n : Nat) (x : Row) := (List.range n).map x
def insert (i : Nat) (c : Bool) (x : Row) (j : Nat) := if j<i then x j else if j=i then c else x (j-1)

def source (n i : Nat) (c : Bool) (pre : List Gate) (w : Nat) (x : Row) :=
  (run pre (inp (n+1) (insert i c x))).getD w false

def nearWs (n : Nat) (ds : List Node) (x : Row) := run (ds.map Node.g) (inp n x)
def farWs (n : Nat) (ds : List Node) (x : Row) := routed ds (inp n x)

theorem inpD (m : Nat) (x : Row) (i : Nat) : (inp m x).getD i false=(decide (i<m) && x i) := by
  simp [inp,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : i<m <;> simp [List.getElem?_range,h]

theorem run_length' (gs : List Gate) (x : List Bool) : (run gs x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp [run]
  | cons g gs ih =>
    change (run gs (x++[g.eval x])).length=_
    rw [ih]; simp; omega

theorem routed_length (ds : List Node) (x : List Bool) : (routed ds x).length = x.length+ds.length := by
  induction ds generalizing x with
  | nil => simp [routed]
  | cons g ds ih =>
    change (routed ds (x++[g.eval x])).length=_
    rw [ih]; simp; omega

theorem source_snoc (n i : Nat) (c : Bool) (pre : List Gate) (g : Gate) (w : Nat) (x : Row) :
    source n i c (pre++[g]) w x = if w=n+1+pre.length then
      table g.op (source n i c pre g.a x) (source n i c pre g.b x) else source n i c pre w x := by
  let l := run pre (inp (n+1) (insert i c x))
  have len : l.length=n+1+pre.length := by simp [l,run_length',inp]
  have e : run (pre++[g]) (inp (n+1) (insert i c x)) = l++[g.eval l] := by simp [l,run,List.foldl_append]
  unfold source; rw [e]
  change (l++[g.eval l]).getD w false = if w=_ then g.eval l else l.getD w false
  rw [←len]
  by_cases h : w=l.length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_append]
  · by_cases lt : w<l.length
    · simp [h,List.getD_eq_getElem?_getD,List.getElem?_append,lt]
    · have gt : l.length<w := by omega
      have f : w-l.length = (w-l.length-1)+1 := by omega
      simp only [if_neg h,List.getD_eq_getElem?_getD,List.getElem?_append,if_neg lt]
      have nil : l[w]? = none := List.getElem?_eq_none (by omega)
      rw [nil,f]
      simp

theorem lastInduction {α : Type} {P : List α → Prop} (s : List α) (nil : P [])
    (snoc : ∀ s e, P s → P (s++[e])) : P s := by
  have aux (t : List α) : P t.reverse := by
    induction t with
    | nil => exact nil
    | cons a t ih => simpa using snoc t.reverse a ih
  simpa using aux s.reverse

theorem source_selected (n i : Nat) (hi : i≤n) (c : Bool) (pre : List Gate) :
    ∀ x, source n i c pre i x = c := by
  induction pre using lastInduction with
  | nil => intro x; change (inp (n+1) (insert i c x)).getD i false=c; rw [inpD]; simp [insert,show i<n+1 by omega]
  | snoc pre g ih => intro x; rw [source_snoc]; simp [show i ≠ n+1+pre.length by omega,ih]

def Consistent (n i : Nat) (c : Bool) (pre : List Gate) (ds : List Node) (ms : List Mark) (refs : Nat → Ref) : Prop :=
  ∀ w, Good (nearWs n ds) (farWs n ds) (n+ds.length) ms (source n i c pre w) (source n i (!c) pre w) (refs w)

def baseRef (n i : Nat) (c : Bool) (w : Nat) : Ref :=
  if w ≥ n+1 then .bad false else if w=i then .bad c else .wire (if w<i then w else w-1) false none

theorem base_ok (n i : Nat) (hi : i≤n) (c : Bool) : Consistent n i c [] [] [] (baseRef n i c) := by
  intro w
  unfold baseRef
  split
  · rename_i h
    intro x; change (inp (n+1) (insert i c x)).getD w false=false; rw [inpD]; simp [show ¬w<n+1 by omega]
  split
  · rename_i e; subst w; exact source_selected n i hi c []
  rename_i ne
  have hw : w<n+1 := by omega
  have j : (if w<i then w else w-1)<n := by split <;> omega
  refine ⟨by simpa using j,trivial,trivial,?_,?_⟩
  all_goals
    intro x
    change (inp (n+1) (insert i _ x)).getD w false = _
    simp only [nearWs,farWs,routed,run,List.map_nil,List.foldl_nil,applySite,Bool.bne_false,inpD,
      decide_eq_true hw,decide_eq_true j,Bool.true_and]
    by_cases h : w<i <;> simp [insert,h,ne]
end KardashevTwoTapRender

namespace KardashevTwoTapRender

def Masked (ms : List Mark) (ds : List Node) : Prop :=
  ∀ d ∈ ds, fits d.g.a d.left ∧ fits d.g.b d.right ∧ known ms d.left ∧ known ms d.right

def Wired (n : Nat) (ds : List Node) : Prop :=
  ∀ k d, ds[k]?=some d → d.g.a<n+k ∧ d.g.b<n+k

theorem Wired.nil {n : Nat} : Wired n [] := by intro k d h; simp at h

theorem Wired.snoc {n : Nat} {ds : List Node} (d : Node) (old : Wired n ds)
    (ha : d.g.a<n+ds.length) (hb : d.g.b<n+ds.length) : Wired n (ds++[d]) := by
  intro k e h
  by_cases lt : k<ds.length
  · rw [List.getElem?_append_left lt] at h
    exact old _ _ h
  · rw [List.getElem?_append_right (by omega)] at h
    cases eq : k-ds.length with
    | zero =>
      simp [eq] at h
      subst e
      have e : k=ds.length := by omega
      simpa [e] using And.intro ha hb
    | succ j => simp [eq] at h

theorem Wired.prefix {n : Nat} {ds tail : List Node} (w : Wired n (ds++tail)) : Wired n ds := by
  intro k d h
  have lt : k<ds.length := by
    apply Classical.byContradiction; intro he
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  apply w k d
  rwa [List.getElem?_append_left lt]

theorem masked_more {ms ds} (H : Masked ms ds) (extra : List Mark) : Masked (extra++ms) ds := by
  intro d hd
  obtain ⟨a,b,l,r⟩ := H d hd
  exact ⟨a,b,known_mono (fun _ => List.mem_append_right _) l,known_mono (fun _ => List.mem_append_right _) r⟩

theorem masked_snoc {ms ds} (H : Masked ms ds) (d : Node) (ha : fits d.g.a d.left) (hb : fits d.g.b d.right)
    (hl : known ms d.left) (hr : known ms d.right) : Masked ms (ds++[d]) := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact H _ hv
  · have eq : v=d := List.mem_singleton.mp hv; subst v; exact ⟨ha,hb,hl,hr⟩

theorem good_eq {nw fw : Row → List Bool} {N ms a b r} {a' b' : Signal}
    (h : Good nw fw N ms a b r) (na : ∀ x,a' x=a x) (fa : ∀ x,b' x=b x) : Good nw fw N ms a' b' r := by
  rw [funext na,funext fa];exact h

def assign (w : Nat) (v : Ref) (refs : Nat → Ref) (j : Nat) := if j=w then v else refs j

theorem next_consistent {n i : Nat} {c : Bool} {pre : List Gate} {ds : List Node} {ms : List Mark} {refs : Nat → Ref}
    (g : Gate) (new : Ref) (old : Consistent n i c pre ds ms refs)
    (H : Good (nearWs n ds) (farWs n ds) (n+ds.length) ms
      (fun x => table g.op (source n i c pre g.a x) (source n i c pre g.b x))
      (fun x => table g.op (source n i (!c) pre g.a x) (source n i (!c) pre g.b x)) new) :
    Consistent n i c (pre++[g]) ds ms (assign (n+1+pre.length) new refs) := by
  intro w
  by_cases e : w=n+1+pre.length
  · subst w; simp only [assign,if_pos rfl]
    exact good_eq H (fun x => by rw [source_snoc,if_pos rfl]) (fun x => by rw [source_snoc,if_pos rfl])
  · simp only [assign,if_neg e]
    exact good_eq (old w) (fun x => by rw [source_snoc,if_neg e]) (fun x => by rw [source_snoc,if_neg e])

theorem omit_reader {n i : Nat} {c : Bool} {pre : List Gate} {ds : List Node} {ms refs}
    (g : Gate) (hi : i≤n) (old : Consistent n i c pre ds ms refs) (sel : g.a=i ∨ g.b=i) :
    ∃ (extra : List Mark) (newrefs : Nat → Ref), extra.length ≤ 1 ∧ Consistent n i c (pre++[g]) ds (extra++ms) newrefs := by
  have step (w : Nat) (on off : Bool → Bool)
      (onEq : ∀ x,table g.op (source n i c pre g.a x) (source n i c pre g.b x)=on (source n i c pre w x))
      (offEq : ∀ x,table g.op (source n i (!c) pre g.a x) (source n i (!c) pre g.b x)=off (source n i (!c) pre w x)) :
      ∃ (extra : List Mark) (newrefs : Nat → Ref), extra.length ≤ 1 ∧ Consistent n i c (pre++[g]) ds (extra++ms) newrefs := by
    obtain ⟨extra,r,le,ok⟩ := forward (old w) on off
    refine ⟨extra,assign (n+1+pre.length) r refs,le,next_consistent (refs:=refs) g r ?_ (good_eq ok onEq offEq)⟩
    intro j
    exact good_mono (old j) (Nat.le_refl _) (fun _ => List.mem_append_right _) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rcases sel with ha | hb
  · exact step g.b (table g.op c) (table g.op (!c)) (fun x => by rw [ha,source_selected _ _ hi])
      (fun x => by rw [ha,source_selected _ _ hi])
  · exact step g.a (fun x => table g.op x c) (fun x => table g.op x (!c)) (fun x => by rw [hb,source_selected _ _ hi])
      (fun x => by rw [hb,source_selected _ _ hi])

theorem nearWs_snoc (n : Nat) (ds : List Node) (d : Node) (x : Row) :
    nearWs n (ds++[d]) x = nearWs n ds x ++ [d.g.eval (nearWs n ds x)] := by
  simp [nearWs,run,List.foldl_append]
theorem farWs_snoc (n : Nat) (ds : List Node) (d : Node) (x : Row) :
    farWs n (ds++[d]) x = farWs n ds x ++ [d.eval (farWs n ds x)] := by
  simp [farWs,routed,List.foldl_append]

theorem nearWs_len (n : Nat) (ds : List Node) (x : Row) : (nearWs n ds x).length=n+ds.length := by
  simp [nearWs,run_length',inp]
theorem farWs_len (n : Nat) (ds : List Node) (x : Row) : (farWs n ds x).length=n+ds.length := by
  simp [farWs,routed_length,inp]

theorem read_before {w : Nat} {xs : List Bool} (b : Bool) (lt : w<xs.length) :
    (xs++[b]).getD w false=xs.getD w false := by simp [List.getD_eq_getElem?_getD,List.getElem?_append,lt]
theorem read_last (xs : List Bool) (b : Bool) : (xs++[b]).getD xs.length false=b := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append]

theorem keep_refs {n i c pre ds ms refs} (old : Consistent n i c pre ds ms refs) (d : Node) :
    Consistent n i c pre (ds++[d]) ms refs := by
  intro w
  apply good_mono (old w) (by simp) (fun _ z => z)
  · intro j hj x; rw [nearWs_snoc,read_before _ (by rwa [nearWs_len])]
  · intro j hj x; rw [farWs_snoc,read_before _ (by rwa [farWs_len])]

theorem as_wire {n i c pre ds ms refs w} (old : Consistent n i c pre ds ms refs)
    (regular : ¬ ∃ b, ∀ x, source n i c pre w x=b) :
    ∃ j s m, refs w=.wire j s m ∧ j<n+ds.length ∧ fits j m ∧ known ms m ∧
      (∀ x, source n i c pre w x=((nearWs n ds x).getD j false != s)) ∧
      (∀ x, source n i (!c) pre w x=(applySite m j ((farWs n ds x).getD j false) != s)) := by
  have H := old w
  cases hr : refs w with
  | bad e => rw [hr] at H;exact (regular ⟨e,H⟩).elim
  | wire j s m => rw [hr] at H; exact ⟨j,s,m,rfl,H⟩

#print axioms omit_reader
end KardashevTwoTapRender

namespace KardashevTwoTapRender
theorem keep_gate {n i c pre ds ms refs} (old : Consistent n i c pre ds ms refs) (g : Gate)
    (regA : ¬ ∃ b, ∀ x, source n i c pre g.a x=b) (regB : ¬ ∃ b, ∀ x, source n i c pre g.b x=b)
    (wired : Wired n ds) (masked : Masked ms ds) :
    ∃ (d : Node) (newrefs : Nat → Ref), Wired n (ds++[d]) ∧ Masked ms (ds++[d]) ∧
      Consistent n i c (pre++[g]) (ds++[d]) ms newrefs := by
  obtain ⟨a,sa,ma,_,ha,fa,ka,na,va⟩ := as_wire old regA
  obtain ⟨b,sb,mb,_,hb,fb,kb,nb,vb⟩ := as_wire old regB
  let f := fun u v : Bool => table g.op (u != sa) (v != sb)
  let d : Node := ⟨⟨code f,a,b⟩,ma,mb⟩
  let r : Ref := .wire (n+ds.length) false none
  refine ⟨d,assign (n+1+pre.length) r refs,Wired.snoc d wired ha hb,masked_snoc masked d fa fb ka kb,?_⟩
  apply next_consistent g r (keep_refs old d)
  refine ⟨by simp,trivial,trivial,?_,?_⟩
  · intro x
    change table g.op _ _ = ((nearWs n (ds++[d]) x).getD (n+ds.length) false != false)
    rw [na,nb,nearWs_snoc,← nearWs_len n ds x,read_last]
    simp only [Bool.bne_false]
    change _ = table (code f) _ _
    exact (table_code f _ _).symm
  · intro x
    change table g.op _ _ = ((farWs n (ds++[d]) x).getD (n+ds.length) false != false)
    rw [va,vb,farWs_snoc,← farWs_len n ds x,read_last]
    simp only [Bool.bne_false]
    change _ = table (code f) _ _
    exact (table_code f _ _).symm

def reader (i : Nat) (g : Gate) : Bool := g.a==i || g.b==i

def regularFrom (n i : Nat) (c : Bool) (C : List Gate) : Prop :=
  ∀ pre g post, C=pre++g::post → g.a≠i → g.b≠i →
    (¬ ∃ b, ∀ x, source n i c pre g.a x=b) ∧ (¬ ∃ b, ∀ x, source n i c pre g.b x=b)

theorem compileAll {n i : Nat} (hi : i≤n) (c : Bool) (C : List Gate) (reg : regularFrom n i c C) :
    ∃ ds ms refs, ds.length+C.countP (reader i)=C.length ∧ ms.length≤C.countP (reader i) ∧
      Wired n ds ∧ Masked ms ds ∧ Consistent n i c C ds ms refs := by
  have loop (pre tail : List Gate) (decomp : C=pre++tail) (ds : List Node) (ms : List Mark) (refs : Nat → Ref)
      (cnt : ds.length+pre.countP (reader i)=pre.length) (num : ms.length ≤ pre.countP (reader i))
      (wire : Wired n ds) (mask : Masked ms ds) (ok : Consistent n i c pre ds ms refs) :
      ∃ ds' ms' refs', ds'.length+C.countP (reader i)=C.length ∧ ms'.length≤C.countP (reader i) ∧
        Wired n ds' ∧ Masked ms' ds' ∧ Consistent n i c C ds' ms' refs' := by
    induction tail generalizing pre ds ms refs with
    | nil =>
      have e : C=pre := by simpa using decomp
      exact ⟨ds,ms,refs,e ▸ cnt,e ▸ num,wire,mask,e ▸ ok⟩
    | cons g tail ih =>
      have decomp' : C=(pre++[g])++tail := by simpa [List.append_assoc] using decomp
      by_cases R : g.a=i ∨ g.b=i
      · have bit : reader i g = true := by simpa [reader] using R
        obtain ⟨extra,rr,bound,H⟩ := omit_reader g hi ok R
        apply ih (pre++[g]) decomp' ds (extra++ms) rr _ _ wire (masked_more mask extra) H
        · simp [List.countP_append,bit]; omega
        · simp [List.countP_append,bit]; omega
      · have bit : reader i g = false := by simp [reader,show g.a≠i from fun e => R (Or.inl e),show g.b≠i from fun e => R (Or.inr e)]
        obtain ⟨ra,rb⟩ := reg pre g tail decomp (fun e => R (Or.inl e)) (fun e => R (Or.inr e))
        obtain ⟨d,rr,w,m,h⟩ := keep_gate ok g ra rb wire mask
        apply ih (pre++[g]) decomp' (ds++[d]) ms rr _ _ w m h
        · simp [List.countP_append,bit]; omega
        · simpa [List.countP_append,bit] using num
  exact loop [] C (by simp) [] [] _ rfl (by simp) Wired.nil (by intro d hd; cases hd) (base_ok n i hi c)

#print axioms compileAll
end KardashevTwoTapRender

namespace KardashevTwoTapRender

theorem before_tail (n : Nat) (pre tail : List Node) (w : Nat) (lt : w<n+pre.length) (x : Row) :
    (nearWs n (pre++tail) x).getD w false=(nearWs n pre x).getD w false ∧
    (farWs n (pre++tail) x).getD w false=(farWs n pre x).getD w false := by
  induction tail generalizing pre with
  | nil => simp
  | cons d rest ih =>
    have finer := ih (pre++[d]) (by simp; omega)
    rw [List.append_assoc,List.singleton_append] at finer
    rwa [nearWs_snoc,farWs_snoc,read_before _ (by rwa [nearWs_len]),read_before _ (by rwa [farWs_len])] at finer

theorem split_index {α : Type} (ds : List α) (k : Nat) (lt : k<ds.length) :
    ∃ pre d post, ds=pre++d::post ∧ pre.length=k := by
  induction ds generalizing k with
  | nil => simp at lt
  | cons a ds ih =>
    cases k with
    | zero => exact ⟨[],a,ds,rfl,rfl⟩
    | succ k =>
      obtain ⟨pre,d,post,eq,len⟩ := ih k (by simp at lt; omega)
      exact ⟨a::pre,d,post,by simp [eq],by simp [len]⟩

def turnMark (w : Nat) (s : Bool) (m : Mark) : Mark :=
  if m.wire=w then ⟨m.wire,Unary.ofFun (fun z => (m.action.act (z != s) != s))⟩ else m

theorem output_mark (w : Nat) (s x : Bool) (m : Option Mark) :
    applySite (m.map (turnMark w s)) w (x != s) = (applySite m w x != s) := by
  cases m with
  | none => rfl
  | some m =>
    by_cases e : m.wire=w <;> cases s <;> cases x <;> simp [turnMark,e,applySite]

theorem known_before {ms w j t} (lt : j<w) (s : Bool) (fit : fits j t) (ok : known ms t) :
    known (ms.map (turnMark w s)) t := by
  cases t with
  | none => trivial
  | some a =>
    have ne : a.wire≠w := by change a.wire=j at fit; omega
    exact List.mem_map.mpr ⟨a,ok,by simp [turnMark,ne]⟩

theorem two_cover (ms : List Mark) (le : ms.length≤2) : ∃ a b : Mark, ∀ e ∈ ms, e=a ∨ e=b := by
  let zero : Mark := ⟨0,identity⟩
  cases ms with
  | nil => exact ⟨zero,zero,by simp⟩
  | cons a tl =>
    cases tl with
    | nil => exact ⟨a,a,by simp⟩
    | cons b tl =>
      have et : tl=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at le; omega)
      subst tl
      exact ⟨a,b,by simp⟩

def flipNode (d : Node) (s : Bool) : Node :=
  {d with g := ⟨code (fun a b => table d.g.op a b != s),d.g.a,d.g.b⟩}

theorem flip_near (d : Node) (s : Bool) (ws : List Bool) : (flipNode d s).g.eval ws=(d.g.eval ws != s) :=
  table_code (fun a b => table d.g.op a b != s) _ _
theorem flip_far (d : Node) (s : Bool) (ws : List Bool) : (flipNode d s).eval ws=(d.eval ws != s) :=
  table_code (fun a b => table d.g.op a b != s) _ _

theorem narrow {n : Nat} {ds : List Node} {ms : List Mark} {w : Nat} (wn : n≤w) (lt : w<n+ds.length)
    (s : Bool) (tag : Option Mark) (useTag : known ms tag) (num : ms.length ≤ 2)
    (wire : Wired n ds) (mask : Masked ms ds) :
    ∃ (D : List Gate) (t1 t2 : Tap), D.length ≤ ds.length ∧ w=n+D.length-1 ∧
      (∀ x, (run D (inp n x)).getD w false = ((nearWs n ds x).getD w false != s)) ∧
      ∀ x, valueTapped [t1,t2] D w (inp n x) = (applySite tag w ((farWs n ds x).getD w false) != s) := by
  obtain ⟨pre,d,post,eq,hp⟩ := split_index ds (w-n) (by omega)
  have pos : w=n+pre.length := by omega
  let nodes := pre++[d]
  have dsEq : ds=nodes++post := by simpa [nodes,List.append_assoc] using eq
  let changed := pre++[flipNode d s]
  have wire0 : Wired n nodes := Wired.prefix (dsEq ▸ wire)
  have before (g : Node) (hg : g ∈ nodes) : g.g.a<w ∧ g.g.b<w := by
    obtain ⟨k,hk,eg⟩ := List.getElem_of_mem hg
    have bd := wire0 k g (by rw [List.getElem?_eq_getElem hk,eg])
    have len : nodes.length=pre.length+1 := by simp [nodes]
    omega
  have mask0 (e : Node) (he : e ∈ nodes) := mask e (dsEq ▸ List.mem_append_left post he)
  let ms' := ms.map (turnMark w s)
  obtain ⟨a,b,cover⟩ := two_cover ms' (by simpa [ms'] using num)
  have cov {k : Option Mark} (h : known ms' k) : covered a b k := by
    intro j ej; subst k; exact cover _ h
  have each (g : Node) (hg : g ∈ nodes) : covered a b g.left ∧ covered a b g.right := by
    obtain ⟨fa,fb,ka,kb⟩ := mask0 g hg
    exact ⟨cov (known_before (before g hg).1 s fa ka),cov (known_before (before g hg).2 s fb kb)⟩
  have cov' : ∀ g ∈ changed, covered a b g.left ∧ covered a b g.right := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact each _ (List.mem_append_left _ h)
    · have e := List.mem_singleton.mp h
      subst g; exact each d (List.mem_append_right _ List.mem_cons_self)
  have lastCov : covered a b (tag.map (turnMark w s)) := by
    apply cov
    cases tag with
    | none => trivial
    | some j => exact List.mem_map.mpr ⟨j,useTag,rfl⟩
  obtain ⟨t1,t2,real⟩ := realize (w:=w) changed lastCov cov'
  have wl : w < n+nodes.length := by simp [nodes];omega
  have eqs (x : Row) := before_tail n nodes post w wl x
  refine ⟨changed.map Node.g,t1,t2,by simp [changed,eq] <;> omega,by simp [changed] <;> omega,?_,?_⟩
  · intro x
    have old := (eqs x).1
    rw [← dsEq] at old
    change (nearWs n changed x).getD w false=_
    rw [old]
    simp only [nodes,changed,nearWs_snoc,pos,← nearWs_len n pre x,read_last,flip_near]
  · intro x
    have old := (eqs x).2
    rw [← dsEq] at old
    rw [real,old]
    change applySite _ w ((farWs n changed x).getD w false)=_
    simp only [nodes,changed,farWs_snoc,pos,← farWs_len n pre x,read_last,flip_far]
    exact output_mark _ _ _ tag

#print axioms narrow
end KardashevTwoTapRender

namespace KardashevTwoTapRender
-- Counting and finite input coding from Excelsior’s Apache-2.0 Sym.step proof.
def cnt (m : Nat) (x : Row) : Nat := ((List.range m).map x).count true

/-- The goal's function on `m` inputs, as a function of an assignment. -/
def F (m r : Nat) : Signal := fun x => sym r ((List.range m).map x)

theorem F_eq (m r : Nat) (x : Row) : F m r x = r.testBit (cnt m x) := rfl

theorem cnt_succ (m : Nat) (x : Row) : cnt (m + 1) x = cnt m x + (x m).toNat := by
  unfold cnt
  rw [List.range_succ, List.map_append, List.count_append]
  cases h : x m <;> simp [h]

theorem cnt_congr {m : Nat} {x y : Row} (h : ∀ j, j < m → x j = y j) : cnt m x = cnt m y := by
  unfold cnt
  congr 1
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

theorem cnt_ins : ∀ (n : Nat) {i : Nat} (c : Bool) (x : Row), i ≤ n →
    cnt (n + 1) (insert i c x) = cnt n x + c.toNat
  | 0, i, c, x, hi => by
    have : i = 0 := by omega
    subst this
    cases c <;> simp [cnt_succ, cnt, insert]
  | n + 1, i, c, x, hi => by
    rw [cnt_succ]
    by_cases h : i ≤ n
    · have h1 : ¬ n + 1 < i := by omega
      have h2 : ¬ n + 1 = i := by omega
      have e : insert i c x (n + 1) = x n := by simp [insert, h1, h2]
      rw [cnt_ins n c x h, cnt_succ, e]; omega
    · have hi' : i = n + 1 := by omega
      subst hi'
      have e1 : cnt (n + 1) (insert (n + 1) c x) = cnt (n + 1) x := cnt_congr (fun j hj => by simp [insert, hj])
      have e2 : insert (n + 1) c x (n + 1) = c := by simp [insert]
      rw [e1, e2]

def upd (x : Row) (i : Nat) (v : Bool) : Row := fun j => if j = i then v else x j

theorem cnt_upd : ∀ (m : Nat) (x : Row) {i : Nat} (v : Bool), i < m →
    cnt m (upd x i v) + (x i).toNat = cnt m x + v.toNat
  | 0, _, _, _, h => by omega
  | m + 1, x, i, v, h => by
    rw [cnt_succ, cnt_succ]
    by_cases h' : i < m
    · have ih := cnt_upd m x v h'
      have hne : ¬ m = i := by omega
      have e : upd x i v m = x m := by simp [upd, hne]
      rw [e]; omega
    · have hi : i = m := by omega
      subst hi
      have e1 : cnt i (upd x i v) = cnt i x := cnt_congr (fun j hj => by
        have hne : ¬ j = i := by omega
        simp [upd, hne])
      have e2 : upd x i v i = v := by simp [upd]
      rw [e1, e2]; omega

def zero : Row := fun _ => false

theorem cnt_zero (m : Nat) : cnt m zero = 0 := by
  unfold cnt
  rw [List.count_eq_zero]
  simp [zero]

def headOnes (k : Nat) : Row := fun i => decide (i < k)

theorem cnt_headOnes (m k : Nat) : cnt m (headOnes k) = min m k := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [cnt_succ, ih]
    by_cases h : m < k
    · simp [headOnes, h, Nat.min_eq_left (by omega : m ≤ k), Nat.min_eq_left (by omega : m + 1 ≤ k)]
    · simp [headOnes, h, Nat.min_eq_right (by omega : k ≤ m), Nat.min_eq_right (by omega : k ≤ m + 1)]

theorem exists_code : ∀ (m : Nat) (x : Row), ∃ k, k < 2 ^ m ∧ ∀ i, i < m → k.testBit i = x i
  | 0, _ => ⟨0, by simp, by intro i hi; omega⟩
  | m + 1, x => by
    obtain ⟨k, hk, hb⟩ := exists_code m x
    refine ⟨2 ^ m * (x m).toNat + k, ?_, ?_⟩
    · have h1 : (x m).toNat ≤ 1 := by cases x m <;> simp
      have h2 := Nat.mul_le_mul_left (2 ^ m) h1
      rw [Nat.pow_succ]
      omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ hk]
      by_cases h : i < m
      · simp [h, hb i h]
      · have e : i = m := by omega
        subst e
        cases x i <;> simp

theorem face_correct {n i v : Nat} (hi : i≤n) (c : Bool) (C : List Gate) (o : Nat)
    (H : Computes (n+1) C o (sym v)) (x : Row) :
    source n i c C o x = F n (if c then v/2 else v%2^(n+1)) x := by
  obtain ⟨k,hk,eq⟩ := exists_code (n+1) (insert i c x)
  have same : bits (n+1) k = inp (n+1) (insert i c x) := by
    apply List.map_congr_left
    intro j hj;exact eq j (List.mem_range.mp hj)
  have hc := H k hk
  rw [same] at hc
  change source n i c C o x = F (n+1) v (insert i c x) at hc
  rw [hc,F_eq,F_eq,cnt_ins n c x hi]
  have bound : cnt n x≤n := by simpa [cnt] using (List.count_le_length (a:=true) (l:=(List.range n).map x))
  cases c
  · simp [Nat.testBit_mod_two_pow,show cnt n x<n+1 by omega]
  · simp [Nat.testBit_div_two]

theorem nonconstant {n v : Nat} (h : ∃ k,k<n ∧ v.testBit k≠v.testBit (k+1)) :
    ¬ ∃ b, ∀ x, F n v x=b := by
  rintro ⟨b,hb⟩
  obtain ⟨k,hk,diff⟩ := h
  have a:=hb (headOnes k);have b':=hb (headOnes (k+1))
  simp only [F_eq,cnt_headOnes,Nat.min_eq_right (by omega : k≤n)] at a
  simp only [F_eq,cnt_headOnes,Nat.min_eq_right (by omega : k+1≤n)] at b'
  exact diff (a.trans b'.symm)

theorem nonliteral {n v j : Nat} (hn : 2≤n) (hj : j<n) (phase : Bool) :
    ¬ ∀ x, F n v x=(x j != phase) := by
  intro h
  obtain ⟨l,hl,neq⟩ : ∃ l, l<n ∧ l≠j := by
    by_cases z : j=0
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  have c1 : ∀ k, k<n → cnt n (upd zero k true)=1 := by
    intro k hk
    have hh:=cnt_upd n zero true hk
    simp [cnt_zero,zero] at hh;exact hh
  have h1:=h (upd zero j true);have h2:=h (upd zero l true)
  rw [F_eq,c1 j hj] at h1
  rw [F_eq,c1 l hl] at h2
  cases phase <;> simp_all [upd,zero,Ne.symm neq]

theorem primary_near {n : Nat} (ds : List Node) {j} (hj : j<n) (x : Row) :
    (nearWs n ds x).getD j false=x j := by
  have h := (before_tail n [] ds j (by simpa using hj) x).1
  change (nearWs n ([]++ds) x).getD j false=(inp n x).getD j false at h
  rw [List.nil_append,inpD] at h
  simpa [hj] using h

end KardashevTwoTapRender

open KardashevTwoTapRender in
theorem Tap.splice_two_readers : Tap.splice_two_readers.Statement := by
  intro n L v i c C out hn hL hi size output comp low readers first reg delta
  let near := if c then v/2 else v%2^(n+1)
  let far := if c then v%2^(n+1) else v/2
  have regular : regularFrom n i c C := by
    intro pre g post e ha hb
    exact ⟨reg pre g post e ha hb g.a (Or.inl rfl),reg pre g post e ha hb g.b (Or.inr rfl)⟩
  obtain ⟨ds,ms,refs,length,num,wired,masked,consistent⟩ := compileAll hi c C regular
  change C.countP (reader i)=2 at readers
  have dl : ds.length=L := by omega
  have on (x : Row) : source n i c C out x = F n near x := face_correct hi c C out comp x
  have off (x : Row) : source n i (!c) C out x = F n far x := by
    have H := face_correct hi (!c) C out comp x
    cases c <;> exact H
  have H := consistent out
  cases ref : refs out with
  | bad e =>
    rw [ref] at H
    exact (nonconstant delta ⟨e,fun x => (on x).symm.trans (H x)⟩).elim
  | wire j s m =>
    rw [ref] at H
    obtain ⟨lt,fit,hk,na,fa⟩ := H
    have lower : n≤j := by
      by_cases hj : j<n
      · exact (nonliteral (v:=near) hn hj s (fun x => by rw [← on x,na x,primary_near ds hj x])).elim
      · omega
    obtain ⟨D,t1,t2,le,outputD,normal,tapped⟩ := narrow lower lt s m hk (by omega) wired masked
    have computes : Computes n D j (sym near) := by
      intro k _
      let x : Row := fun j => k.testBit j
      exact (normal x).trans ((na x).symm.trans (on x))
    have exactLen : D.length=L := by
      apply Classical.byContradiction;intro neq
      exact low ⟨D,j,by omega,computes⟩
    have jL : j=n+L-1 := by simpa only [exactLen] using outputD
    refine ⟨D,exactLen,jL ▸ computes,t1,t2,?_⟩
    intro k _
    let x : Row := fun j => k.testBit j
    rw [←outputD]
    exact (tapped x).trans ((fa x).symm.trans (off x))

#print axioms Tap.splice_two_readers
