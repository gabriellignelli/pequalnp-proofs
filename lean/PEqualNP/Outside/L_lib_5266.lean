import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5266_aux

def code (p : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0
def bit (v : Bool) : ZMod 4 := if v then 1 else 0
def rows : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => code p ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat))
def part (i j : Fin 6) (flag : Bool) : Finset (Fin 6 → Bool) :=
  rows.filter (fun p => (p i == p j) == flag)
def point (n : Nat) : Fin 6 → Bool := fun i => n.testBit i.val
def cert (i j : Fin 6) : Bool × Nat × List (Nat × Nat) :=
  match i.val, j.val with
  | 0, 1 => (false, 13, [(1, 3), (5, 1), (9, 1)])
  | 0, 2 => (false, 3, [(1, 1), (4, 3), (6, 1)])
  | 0, 3 => (false, 3, [(1, 1), (8, 3), (10, 1)])
  | 0, 4 => (false, 13, [(1, 3), (5, 1), (9, 1)])
  | 0, 5 => (false, 13, [(1, 3), (5, 1), (9, 1)])
  | 1, 2 => (false, 3, [(2, 1), (4, 3), (5, 1)])
  | 1, 3 => (false, 3, [(2, 1), (8, 3), (9, 1)])
  | 1, 4 => (false, 3, [(2, 1), (24, 3), (25, 1)])
  | 1, 5 => (false, 14, [(2, 3), (6, 1), (10, 1)])
  | 2, 3 => (false, 7, [(4, 3), (5, 1), (6, 1)])
  | 2, 4 => (false, 7, [(4, 3), (5, 1), (6, 1)])
  | 2, 5 => (false, 7, [(4, 3), (5, 1), (6, 1)])
  | 3, 4 => (false, 11, [(8, 3), (9, 1), (10, 1)])
  | 3, 5 => (false, 11, [(8, 3), (9, 1), (10, 1)])
  | 4, 5 => (true, 3, [(0, 3), (1, 1), (2, 1)])
  | _, _ => (false, 0, [])

def coeff (i j : Fin 6) (p : Fin 6 → Bool) : ZMod 4 :=
  (((cert i j).2.2.foldr (fun (a, b) c => if a = code p then b else c) 0 : Nat) : ZMod 4)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ (i j : Fin 6), i < j →
    let data := cert i j
    let S := part i j data.1
    let x := point data.2.1
    x ∉ S ∧ (∑ p ∈ S, coeff i j p) = 1 ∧
      ∀ k : Fin 6, (∑ p ∈ S, coeff i j p * bit (p k)) = bit (x k) := by
  decide +kernel

end PEqualNP.Outside.L_lib_5266_aux

open PEqualNP.Outside.L_lib_5266_aux

theorem PEqualNP.Outside.L_lib_5266 : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 24, 25, 38, 39, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  intro h
  change (∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, ∀ x : Fin 6 → Bool,
    x ∈ part i j flag ↔ ∃ c : (Fin 6 → Bool) → ZMod 4,
      (∑ p ∈ part i j flag, c p) = 1 ∧
      ∀ k : Fin 6, (∑ p ∈ part i j flag, c p * bit (p k)) = bit (x k)) at h
  obtain ⟨i, j, lt, good⟩ := h
  have check := certificate i j lt
  exact check.1 ((good (cert i j).1 (point (cert i j).2.1)).mpr ⟨coeff i j, check.2⟩)
