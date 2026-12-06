import Tap.Statements

theorem Tap.small_and_nor : Tap.small_and_nor.Statement :=
  ⟨[⟨8, 0, 1⟩], by decide, by decide +kernel, ⟨⟨0, 1, 2⟩, ⟨1, 2, 2⟩, by decide +kernel⟩⟩
