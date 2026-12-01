import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5809

def mkCube (a0 a1 a2 a3 a4 a5 : Fin 3) : Fin 6 → Fin 3
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

def cover : Finset (Fin 6 → Fin 3) :=
  { mkCube 0 2 0 0 0 0,
    mkCube 0 2 2 1 0 1,
    mkCube 0 2 0 0 1 1,
    mkCube 1 1 1 2 0 0,
    mkCube 2 0 1 1 0 2,
    mkCube 1 2 2 0 1 0,
    mkCube 0 1 1 0 1 2,
    mkCube 2 2 0 1 1 0,
    mkCube 0 0 2 1 1 0,
    mkCube 1 0 0 0 0 2,
    mkCube 0 2 1 2 0 1,
    mkCube 2 1 0 0 1 1,
    mkCube 1 0 1 0 2 1,
    mkCube 0 1 0 2 1 1 }

end PEqualNP.Outside.L_lib_5809

theorem PEqualNP.Outside.L_lib_5809 : let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((535474311 : Nat) + (74282354 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  refine ⟨PEqualNP.Outside.L_lib_5809.cover, ?_, ?_⟩
  · decide
  · decide +kernel
