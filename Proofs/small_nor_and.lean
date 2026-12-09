import Tap.Statements

theorem Tap.small_nor_and : Tap.small_nor_and.Statement :=
  ⟨[⟨1, 0, 1⟩], by decide, by decide +kernel, ⟨⟨0, 1, 2⟩, ⟨1, 2, 2⟩, by decide +kernel⟩⟩
