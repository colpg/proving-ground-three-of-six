import Tap.Statements
open Circuits

private theorem cutBits (op : Nat) (a b : Bool) :
    (op % 16).testBit (2*a.toNat + b.toNat) = op.testBit (2*a.toNat + b.toNat) := by
  change (op % 2^4).testBit _ = _
  rw [Nat.testBit_mod_two_pow]
  have low : 2*a.toNat + b.toNat < 4 := by cases a <;> cases b <;> decide
  simp [low]

private theorem trimSame (ts : List Circuits.Tap) (gs : List Gate)
    (f : Nat → Gate → Gate) (h : ∀ j g i w, (f j g).evalTapped ts i w = g.evalTapped ts i w)
    (i : Nat) (w : List Bool) :
    runTappedFrom ts i (gs.mapIdx f) w = runTappedFrom ts i gs w := by
  induction gs generalizing f i w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.mapIdx_cons,runTappedFrom,h]
    exact ih _ (fun j => h (j+1)) _ _

theorem Tap.move_table : Tap.move_table.Statement := by
  rintro n gs k w ⟨a,b,proof⟩
  refine ⟨a,b,?_⟩
  have eq (i : Nat) (xs : List Bool) :
      runTappedFrom [a,b] i (trimTable k gs) xs = runTappedFrom [a,b] i gs xs := by
    apply trimSame
    intro j g q vals
    by_cases h : j=k
    · simp only [h,ite_true,Gate.evalTapped]
      exact cutBits _ _ _
    · simp [h]
  intro x hx
  simpa only [valueTapped,show (trimTable k gs).length=gs.length by simp [trimTable],eq] using proof x hx
