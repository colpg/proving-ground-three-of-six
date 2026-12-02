import Tap.Statements
open Circuits

theorem Tap.two_of_five_by_four
    (reduce : Tap.tap_reduction.Statement) (move : Tap.reach_keeps_taps.Statement)
    (check : Tap.tap_free_sound.Statement) (low : Tap.four_threshold_low.Statement)
    (cover : Tap.four_threshold_cover.Statement) (allRows : Tap.four_threshold_checks.Statement) :
    Tap.two_of_five_low.Statement := by
  rintro ⟨C,o,sz,comp⟩
  obtain ⟨D,len,here,there⟩ :=
    reduce 4 7 60 false C o (by decide) (by decide) (by decide) (by decide) (by decide) sz comp low
  obtain ⟨x,hx,reach⟩ := cover D len (by exact here)
  obtain ⟨a,b,h⟩ := move 4 D (unpack 7 x) 30 reach there
  have safe : TapFourBase.safe x = true := List.all_eq_true.mp allRows x hx
  have pass {α : Type} (v : Nat) (k : Nat → α) : withNat v k=k v := by cases v <;> rfl
  have unfoldK {α : Type} (k w : Nat) (f : List Gate → α) : unpackK k w f = f (unpack k w) := by
    induction k generalizing w f with
    | zero => rfl
    | succ k ih => simpa only [unpackK,unpack,pass] using ih (w/4096) (fun tail => f (⟨w%16,(w/16)%16,(w/256)%16⟩::tail))
  have szUnpack (k x : Nat) : (unpack k x).length=k := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => simp [unpack,ih]
  unfold TapFourBase.safe at safe
  rw [unfoldK] at safe
  have hfree := check 4 (unpack 7 x) 10 (sym 30) TapFourBase.testRows safe (by
    intro p hp
    rcases List.mem_map.mp hp with ⟨j,_,rfl⟩
    rfl)
  apply hfree a b
  simpa only [szUnpack] using h
