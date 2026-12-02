import Tap.Statements
open Circuits
private theorem pass {α : Type} (v : Nat) (k : Nat → α) : withNat v k = k v := by cases v <;> rfl
theorem Tap.unpack_k : Tap.unpack_k.Statement := by
  intro α n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x k
    simp only [unpackK,pass,unpack]
    exact ih _ _
