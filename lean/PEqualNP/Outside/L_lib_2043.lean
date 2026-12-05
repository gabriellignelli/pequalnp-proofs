import Mathlib

namespace PEqualNP.Outside.L_lib_2043

noncomputable def filterC {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) s

lemma mem_filterC {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ filterC s p ↔ x ∈ s ∧ p x :=
  @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x

lemma mem_filter_any {α : Type*} {p : α → Prop} (d : DecidablePred p) (s : Finset α) (a : α) :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p d s a

lemma mem_univ_any {α : Type*} (inst : Fintype α) (a : α) : a ∈ @Finset.univ α inst :=
  @Finset.mem_univ α inst a

lemma mem_inter_any {α : Type*} (d : DecidableEq α) (s t : Finset α) (a : α) :
    (letI := d; a ∈ s ∩ t) ↔ a ∈ s ∧ a ∈ t :=
  @Finset.mem_inter α d a s t

lemma card_eq_of_mem_iff {α : Type*} {s t : Finset α} (h : ∀ x, x ∈ s ↔ x ∈ t) :
    s.card = t.card := by
  congr 1
  ext x
  exact h x

def suffPaths : Nat → Nat → Finset (List Bool)
  | 0, 0 => {[]}
  | a + 1, 0 => (suffPaths a 0).image (List.cons true)
  | 0, c + 1 => (suffPaths 0 c).image (List.cons false)
  | a + 1, c + 1 =>
      (suffPaths a (c + 1)).image (List.cons true) ∪
      (suffPaths (a + 1) c).image (List.cons false)

lemma mem_suffPaths_nil {a c : Nat} : [] ∈ suffPaths a c ↔ a = 0 ∧ c = 0 := by
  cases a <;> cases c <;> simp [suffPaths]

lemma mem_suffPaths_cons_true {a c : Nat} {tl : List Bool} :
    (true :: tl) ∈ suffPaths a c ↔ 0 < a ∧ tl ∈ suffPaths (a - 1) c := by
  cases a <;> cases c <;> simp [suffPaths]

lemma mem_suffPaths_cons_false {a c : Nat} {tl : List Bool} :
    (false :: tl) ∈ suffPaths a c ↔ 0 < c ∧ tl ∈ suffPaths a (c - 1) := by
  cases a <;> cases c <;> simp [suffPaths]

lemma mem_suffPaths_zero_right {a : Nat} {w : List Bool} :
    w ∈ suffPaths a 0 ↔ w = List.replicate a true := by
  induction a generalizing w with
  | zero =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl => cases b <;> simp [suffPaths]
  | succ a ih =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl =>
          cases b with
          | true =>
              rw [mem_suffPaths_cons_true]
              simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, ih, List.replicate_succ,
                List.cons.injEq, true_and]
          | false =>
              rw [mem_suffPaths_cons_false]
              simp [List.replicate_succ]

lemma mem_suffPaths_zero_left {c : Nat} {w : List Bool} :
    w ∈ suffPaths 0 c ↔ w = List.replicate c false := by
  induction c generalizing w with
  | zero =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl => cases b <;> simp [suffPaths]
  | succ c ih =>
      cases w with
      | nil => simp [suffPaths]
      | cons b tl =>
          cases b with
          | true =>
              rw [mem_suffPaths_cons_true]
              simp [List.replicate_succ]
          | false =>
              rw [mem_suffPaths_cons_false]
              simp only [Nat.succ_pos, Nat.add_sub_cancel, true_and, ih, List.replicate_succ,
                List.cons.injEq, true_and]

def pathPairs (r s : Nat) : Nat → Nat → Nat → List Bool → List (Nat × Nat)
  | _, _, x, [] => [(x, 2 * r + 1)]
  | i, j, x, true :: tl =>
      (x, 2 * i + 1) :: pathPairs r s (i + 1) j (2 * (i + 1)) tl
  | i, j, x, false :: tl =>
      (x, 2 * (r + s + 1) - 2 * j - 1) ::
        pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl

def flatPairs : List (Nat × Nat) → List Nat
  | [] => []
  | (u, v) :: rest => u :: v :: flatPairs rest

def lookupPair : List (Nat × Nat) → Nat → Nat
  | [], z => z
  | (u, v) :: rest, z => if z = u then v else if z = v then u else lookupPair rest z

lemma mem_flatPairs_iff {L : List (Nat × Nat)} {z : Nat} :
    z ∈ flatPairs L ↔ ∃ e ∈ L, z = e.1 ∨ z = e.2 := by
  induction L with
  | nil => simp [flatPairs]
  | cons p rest ih =>
      rcases p with ⟨u, v⟩
      simp [flatPairs, ih, or_assoc]

lemma lookupPair_left {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : lookupPair L u = v := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, ha⟩, hb, hnd'⟩
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp [lookupPair]
      · have hu : u ∈ flatPairs rest := mem_flatPairs_iff.mpr ⟨(u, v), hMem, Or.inl rfl⟩
        have hua : u ≠ a := fun h' => ha (h' ▸ hu)
        have hub : u ≠ b := fun h' => hb (h' ▸ hu)
        simp [lookupPair, hua, hub, ih hnd' hMem]

lemma lookupPair_right {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : lookupPair L v = u := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hab, ha⟩, hb, hnd'⟩
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hba : v ≠ u := Ne.symm hab
        simp [lookupPair, hba]
      · have hv : v ∈ flatPairs rest := mem_flatPairs_iff.mpr ⟨(u, v), hMem, Or.inr rfl⟩
        have hva : v ≠ a := fun h' => ha (h' ▸ hv)
        have hvb : v ≠ b := fun h' => hb (h' ▸ hv)
        simp [lookupPair, hva, hvb, ih hnd' hMem]

lemma pair_ne_of_nodup {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {u v : Nat} (h : (u, v) ∈ L) : u ≠ v := by
  induction L with
  | nil => cases h
  | cons p rest ih =>
      rcases p with ⟨a, b⟩
      simp only [flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases List.mem_cons.mp h with hEq | hMem
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hnd.1.1
      · exact ih hnd.2.2 hMem

lemma lookupPair_props {L : List (Nat × Nat)} (hnd : (flatPairs L).Nodup)
    {z : Nat} (hz : z ∈ flatPairs L) :
    lookupPair L z ∈ flatPairs L ∧
    lookupPair L (lookupPair L z) = z ∧
    lookupPair L z ≠ z ∧
    ((z, lookupPair L z) ∈ L ∨ (lookupPair L z, z) ∈ L) := by
  rcases mem_flatPairs_iff.mp hz with ⟨⟨u, v⟩, huv, hzu | hzv⟩
  · subst hzu
    have h1 := lookupPair_left hnd huv
    have h2 := lookupPair_right hnd huv
    have hne := pair_ne_of_nodup hnd huv
    refine ⟨?_, ?_, ?_, Or.inl ?_⟩
    · rw [h1]; exact mem_flatPairs_iff.mpr ⟨(z, v), huv, Or.inr rfl⟩
    · rw [h1, h2]
    · rw [h1]; exact Ne.symm hne
    · rw [h1]; exact huv
  · subst hzv
    have h1 := lookupPair_right hnd huv
    have h2 := lookupPair_left hnd huv
    have hne := pair_ne_of_nodup hnd huv
    refine ⟨?_, ?_, ?_, Or.inr ?_⟩
    · rw [h1]; exact mem_flatPairs_iff.mpr ⟨(u, z), huv, Or.inl rfl⟩
    · rw [h1, h2]
    · rw [h1]; exact hne
    · rw [h1]; exact huv

lemma mem_flatPairs_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x z : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (z ∈ flatPairs (pathPairs r s i j x w) ↔
        z = x ∨ (2 * i + 1 ≤ z ∧ z ≤ 2 * (r + s + 1) - 2 * j - 1))
  | [], i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp [pathPairs, flatPairs]
      omega
  | true :: tl, i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl
      simp only [pathPairs, flatPairs, List.mem_cons]
      rw [ih]
      omega
  | false :: tl, i, j, x, z, hi, hj, hw => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := mem_flatPairs_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl
      simp only [pathPairs, flatPairs, List.mem_cons]
      rw [ih]
      omega

lemma nodup_flatPairs_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (flatPairs (pathPairs r s i j x w)).Nodup
  | [], i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp [pathPairs, flatPairs]
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have hnd := nodup_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (Or.inl le_rfl)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by omega, ?_⟩, ?_, hnd⟩
      · rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) x hi' hj htl]
        omega
      · rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i + 1) hi' hj htl]
        omega
  | false :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have hnd := nodup_flatPairs_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl (Or.inr le_rfl)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or]
      refine ⟨⟨by omega, ?_⟩, ?_, hnd⟩
      · rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) x hi hj' htl]
        omega
      · rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
          (2 * (r + s + 1) - 2 * j - 1) hi hj' htl]
        omega

lemma pathPairs_parity (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) → x % 2 = 0 →
      ∀ e ∈ pathPairs r s i j x w, e.1 % 2 = 0 ∧ e.2 % 2 = 1
  | [], i, j, x, hi, hj, hw, hx, e, he => by
      simp only [pathPairs, List.mem_singleton] at he
      rcases he with rfl
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx, e, he => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact pathPairs_parity r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (by omega) e he'
  | false :: tl, i, j, x, hi, hj, hw, hx, e, he => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · exact pathPairs_parity r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
          hi hj' htl (by omega) e he'

def NoCrossPairs (L : List (Nat × Nat)) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ a b c d : Nat,
    a < b → b < c → c < d →
    ((e1.1 = a ∧ e1.2 = c) ∨ (e1.1 = c ∧ e1.2 = a)) →
    ¬ ((e2.1 = b ∧ e2.2 = d) ∨ (e2.1 = d ∧ e2.2 = b))

lemma noCross_cons {x y : Nat} {rest : List (Nat × Nat)}
    (hrest : NoCrossPairs rest)
    (hsep :
      (∀ z ∈ flatPairs rest, max x y < z) ∨
      (∀ z ∈ flatPairs rest, z < min x y) ∨
      (∀ z ∈ flatPairs rest, min x y < z ∧ z < max x y)) :
    NoCrossPairs ((x, y) :: rest) := by
  intro e1 he1 e2 he2 a b c d hab hbc hcd h1 h2
  rcases List.mem_cons.mp he1 with rfl | he1' <;>
  rcases List.mem_cons.mp he2 with rfl | he2'
  · omega
  · have hb : b ∈ flatPairs rest := by
      rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inl rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inr rfl⟩
    have hd : d ∈ flatPairs rest := by
      rcases h2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inr rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e2, he2', Or.inl rfl⟩
    rcases hsep with h | h | h
    · have := h b hb; have := h d hd; omega
    · have := h b hb; have := h d hd; omega
    · have := h b hb; have := h d hd; omega
  · have ha : a ∈ flatPairs rest := by
      rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inl rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inr rfl⟩
    have hc : c ∈ flatPairs rest := by
      rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inr rfl⟩
      · exact mem_flatPairs_iff.mpr ⟨e1, he1', Or.inl rfl⟩
    rcases hsep with h | h | h
    · have := h a ha; have := h c hc; omega
    · have := h a ha; have := h c hc; omega
    · have := h a ha; have := h c hc; omega
  · exact hrest e1 he1' e2 he2' a b c d hab hbc hcd h1 h2

lemma noCross_pathPairs (r s : Nat) :
    ∀ (w : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      NoCrossPairs (pathPairs r s i j x w)
  | [], i, j, x, hi, hj, hw, hx => by
      intro e1 he1 e2 he2 a b c d hab hbc hcd h1 h2
      simp only [pathPairs, List.mem_singleton] at he1 he2
      subst he1; subst he2
      omega
  | true :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := noCross_pathPairs r s tl (i + 1) j (2 * (i + 1)) hi' hj htl (Or.inl le_rfl)
      apply noCross_cons ih
      rcases hx with hxl | hxr
      · left
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl] at hz
        omega
      · right; right
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) z hi' hj htl] at hz
        omega
  | false :: tl, i, j, x, hi, hj, hw, hx => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := noCross_pathPairs r s tl i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl (Or.inr le_rfl)
      apply noCross_cons ih
      rcases hx with hxl | hxr
      · right; right
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl] at hz
        omega
      · right; left
        intro z hz
        rw [mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl] at hz
        omega

lemma erasure_pathPairs (r s : Nat)
    (starts : Finset (Fin (2 * (r + s + 1))))
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (D : Finset (Fin (2 * (r + s + 1)))) :
    ∀ (w : List Bool) (i j x : Nat) (hxlt : x < 2 * (r + s + 1)),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ e ∈ pathPairs r s i j x w, ∀ u v : Fin (2 * (r + s + 1)),
        u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D)) →
      let cnt :=
        (if (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D then 1 else 0) +
        (filterC starts (fun u : Fin (2 * (r + s + 1)) =>
          2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ 2 * (r + s + 1) - 2 * j - 1 ∧
          ∃ y : Fin (2 * (r + s + 1)), y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))).card
      ((⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D → 1 ≤ cnt) ∧
      ((⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∉ D →
        (∃ z : Fin (2 * (r + s + 1)), z.val ∈ flatPairs (pathPairs r s i j x w) ∧ z ∈ D) →
        2 ≤ cnt) := by
  intro w
  induction w with
  | nil =>
      intro i j x hxlt hi hj hw hx hcl
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      have hxb : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D ↔
          (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D :=
        hcl (x, 2 * r + 1) (by simp [pathPairs]) ⟨x, hxlt⟩ ⟨2 * r + 1, by omega⟩ rfl rfl
      constructor
      · intro hxD
        have hbD : (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) ∈ D := hxb.mp hxD
        simp [hbD]
      · intro hxND ⟨z, hz, hzD⟩
        simp only [pathPairs, flatPairs, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hzx | hzb
        · have hEq : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) = z := Fin.ext hzx.symm
          exact False.elim (hxND (hEq ▸ hzD))
        · have hEq : (⟨2 * r + 1, by omega⟩ : Fin (2 * (r + s + 1))) = z := Fin.ext hzb.symm
          exact False.elim (hxND (hxb.mpr (hEq ▸ hzD)))
  | cons dir tl ih =>
      intro i j x hxlt hi hj hw hx hcl
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
          have hi' : i + 1 ≤ r := by omega
          have hsub : r - (i + 1) = r - i - 1 := by omega
          rw [← hsub] at htl
          have hx'lt : 2 * (i + 1) < 2 * (r + s + 1) := by omega
          have hylt : 2 * i + 1 < 2 * (r + s + 1) := by omega
          have hcl' : ∀ e ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl,
              ∀ u v : Fin (2 * (r + s + 1)), u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) :=
            fun e he => hcl e (List.mem_cons_of_mem _ he)
          have hIH := ih (i + 1) j (2 * (i + 1)) hx'lt hi' hj htl (Or.inl le_rfl) hcl'
          have hxy : (⟨x, hxlt⟩ : Fin (2 * (r + s + 1))) ∈ D ↔
              (⟨2 * i + 1, hylt⟩ : Fin (2 * (r + s + 1))) ∈ D :=
            hcl (x, 2 * i + 1) List.mem_cons_self _ _ rfl rfl
          let n := 2 * (r + s + 1)
          let S_big := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          let S_sub := filterC starts (fun u : Fin n =>
            2 * (i + 1) + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          have hsub_le : S_sub ⊆ S_big := by
            intro u hu
            simp only [S_sub, S_big, mem_filterC] at hu ⊢
            exact ⟨hu.1, by omega, hu.2.2.1, hu.2.2.2⟩
          have hcard_le : S_sub.card ≤ S_big.card := Finset.card_le_card hsub_le
          have hnot_in_sub : (⟨2 * i + 1, hylt⟩ : Fin n) ∉ S_sub := by
            simp only [S_sub, mem_filterC]
            intro h; omega
          have hin_big_of_split : ¬ ((⟨2 * i + 1, hylt⟩ : Fin n) ∈ D ↔
              (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D) → (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big := by
            intro hsp
            simp only [S_big, mem_filterC]
            refine ⟨(hstarts ⟨2 * i + 1, hylt⟩).mpr
                (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩),
              by omega, by omega, ⟨2 * (i + 1), hx'lt⟩,
              by dsimp only; omega, hsp⟩
          constructor
          · intro hxD
            have hyD : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ D := hxy.mp hxD
            show 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D
            · have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have hmem : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hx'D (h.mp hyD))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              omega
          · intro hxND ⟨z, hz, hzD⟩
            have hyND : (⟨2 * i + 1, hylt⟩ : Fin n) ∉ D := fun h => hxND (hxy.mpr h)
            have hz' : z.val ∈ flatPairs (pathPairs r s (i + 1) j (2 * (i + 1)) tl) := by
              simp only [pathPairs, flatPairs, List.mem_cons] at hz
              rcases hz with h1 | h2 | h3
              · have hEq : (⟨x, hxlt⟩ : Fin n) = z := Fin.ext h1.symm
                exact absurd (hEq ▸ hzD) hxND
              · have hEq : (⟨2 * i + 1, hylt⟩ : Fin n) = z := Fin.ext h2.symm
                exact absurd (hEq ▸ hzD) hyND
              · exact h3
            show 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨2 * (i + 1), hx'lt⟩ : Fin n) ∈ D
            · have hmem : (⟨2 * i + 1, hylt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hyND (h.mpr hx'D))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have h2 : 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.2 hx'D ⟨z, hz', hzD⟩
              omega
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
          have hj' : j + 1 ≤ s := by omega
          have hsub : s - (j + 1) = s - j - 1 := by omega
          rw [← hsub] at htl
          let n := 2 * (r + s + 1)
          have hx'lt : n - 2 * (j + 1) < n := by omega
          have hylt : n - 2 * j - 1 < n := by omega
          have hcl' : ∀ e ∈ pathPairs r s i (j + 1) (n - 2 * (j + 1)) tl,
              ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) :=
            fun e he => hcl e (List.mem_cons_of_mem _ he)
          have hIH := ih i (j + 1) (n - 2 * (j + 1)) hx'lt hi hj' htl (Or.inr le_rfl) hcl'
          have hxy : (⟨x, hxlt⟩ : Fin n) ∈ D ↔ (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D :=
            hcl (x, n - 2 * j - 1) List.mem_cons_self _ _ rfl rfl
          let S_big := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * j - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          let S_sub := filterC starts (fun u : Fin n =>
            2 * i + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * (j + 1) - 1 ∧
            ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
          have hsub_le : S_sub ⊆ S_big := by
            intro u hu
            simp only [S_sub, S_big, mem_filterC] at hu ⊢
            exact ⟨hu.1, hu.2.1, by omega, hu.2.2.2⟩
          have hcard_le : S_sub.card ≤ S_big.card := Finset.card_le_card hsub_le
          have hnot_in_sub : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∉ S_sub := by
            simp only [S_sub, mem_filterC]
            intro h; omega
          have hin_big_of_split : ¬ ((⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D ↔
              (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D) → (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big := by
            intro hsp
            simp only [S_big, mem_filterC]
            refine ⟨(hstarts ⟨n - 2 * (j + 1), hx'lt⟩).mpr
                (Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩),
              by omega, by omega, ⟨n - 2 * j - 1, hylt⟩,
              by dsimp only; omega, hsp⟩
          constructor
          · intro hxD
            have hyD : (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∈ D := hxy.mp hxD
            show 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D
            · have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have hmem : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hx'D (h.mpr hyD))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              omega
          · intro hxND ⟨z, hz, hzD⟩
            have hyND : (⟨n - 2 * j - 1, hylt⟩ : Fin n) ∉ D := fun h => hxND (hxy.mpr h)
            have hz' : z.val ∈ flatPairs (pathPairs r s i (j + 1) (n - 2 * (j + 1)) tl) := by
              simp only [pathPairs, flatPairs, List.mem_cons] at hz
              rcases hz with h1 | h2 | h3
              · have hEq : (⟨x, hxlt⟩ : Fin n) = z := Fin.ext h1.symm
                exact absurd (hEq ▸ hzD) hxND
              · have hEq : (⟨n - 2 * j - 1, hylt⟩ : Fin n) = z := Fin.ext h2.symm
                exact absurd (hEq ▸ hzD) hyND
              · exact h3
            show 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_big.card
            by_cases hx'D : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ D
            · have hmem : (⟨n - 2 * (j + 1), hx'lt⟩ : Fin n) ∈ S_big :=
                hin_big_of_split (fun h => hyND (h.mp hx'D))
              have hlt : S_sub.card < S_big.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_le, fun hEq =>
                  hnot_in_sub (hEq ▸ hmem)⟩)
              have h1 : 1 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.1 hx'D
              omega
            · have h2 : 2 ≤ (if (⟨2 * r + 1, by omega⟩ : Fin n) ∈ D then 1 else 0) + S_sub.card :=
                hIH.2 hx'D ⟨z, hz', hzD⟩
              omega

def pathMate (r s : Nat) (w : List Bool) (z : Fin (2 * (r + s + 1))) :
    Fin (2 * (r + s + 1)) :=
  let v := lookupPair (pathPairs r s 0 0 0 w) z.val
  if h : v < 2 * (r + s + 1) then ⟨v, h⟩ else z

lemma pathMate_val {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (z : Fin (2 * (r + s + 1))) :
    (pathMate r s w z).val = lookupPair (pathPairs r s 0 0 0 w) z.val := by
  have hmem : z.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 z.val (Nat.zero_le _) (Nat.zero_le _) (by simpa using hw)]
    omega
  have hnd : (flatPairs (pathPairs r s 0 0 0 w)).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _)
      (by simpa using hw) (Or.inl le_rfl)
  have hvmem := (lookupPair_props hnd hmem).1
  rw [mem_flatPairs_pathPairs r s w 0 0 0 _ (Nat.zero_le _) (Nat.zero_le _) (by simpa using hw)] at hvmem
  have hvlt : lookupPair (pathPairs r s 0 0 0 w) z.val < 2 * (r + s + 1) := by omega
  simp [pathMate, hvlt]

lemma pathMate_valid {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0)) :
    (∀ x, pathMate r s w (pathMate r s w x) = x ∧ pathMate r s w x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → pathMate r s w i = k → pathMate r s w j ≠ l) ∧
    ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ pathMate r s w x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
  let n := 2 * (r + s + 1)
  let L := pathPairs r s 0 0 0 w
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hflat : ∀ z : Nat, z ∈ flatPairs L ↔ z < n := by
    intro z
    rw [mem_flatPairs_pathPairs r s w 0 0 0 z (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hnd : (flatPairs L).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hnc : NoCrossPairs L :=
    noCross_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hp := lookupPair_props hnd ((hflat x.val).mpr x.isLt)
    constructor
    · apply Fin.ext
      rw [pathMate_val hw, pathMate_val hw]
      exact hp.2.1
    · intro hEq
      apply hp.2.2.1
      have := congrArg Fin.val hEq
      rwa [pathMate_val hw] at this
  · intro i j k l hij hjk hkl hik hjl
    have hpi := lookupPair_props hnd ((hflat i.val).mpr i.isLt)
    have hpj := lookupPair_props hnd ((hflat j.val).mpr j.isLt)
    have hki : lookupPair L i.val = k.val := by
      have := congrArg Fin.val hik; rwa [pathMate_val hw] at this
    have hlj : lookupPair L j.val = l.val := by
      have := congrArg Fin.val hjl; rwa [pathMate_val hw] at this
    have he1 : (i.val, k.val) ∈ L ∨ (k.val, i.val) ∈ L := by
      rw [← hki]; exact hpi.2.2.2
    have he2 : (j.val, l.val) ∈ L ∨ (l.val, j.val) ∈ L := by
      rw [← hlj]; exact hpj.2.2.2
    rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    · exact hnc _ h1 _ h2 i.val j.val k.val l.val hij hjk hkl (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
  · intro D hDne hDcl
    have hcl_pairs : ∀ e ∈ L, ∀ u v : Fin n, u.val = e.1 → v.val = e.2 → (u ∈ D ↔ v ∈ D) := by
      intro ⟨a, b⟩ hab u v hu hv
      have hlu : lookupPair L u.val = v.val := by rw [hu, hv]; exact lookupPair_left hnd hab
      have hm : pathMate r s w u = v := Fin.ext (by rw [pathMate_val hw, hlu])
      rw [← hm]
      exact hDcl u
    have her := erasure_pathPairs r s starts hstarts D w 0 0 0 (by omega)
      (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl) hcl_pairs
    let S_all := filterC starts (fun x : Fin n => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))
    let S_in := filterC starts (fun u : Fin n =>
      2 * 0 + 1 ≤ u.val ∧ u.val + 1 ≤ n - 2 * 0 - 1 ∧
      ∃ y : Fin n, y.val = u.val + 1 ∧ ¬ (u ∈ D ↔ y ∈ D))
    have hSin_le : S_in.card ≤ S_all.card := by
      apply Finset.card_le_card
      intro u hu
      simp only [S_in, S_all, mem_filterC] at hu ⊢
      exact ⟨hu.1, hu.2.2.2⟩
    let z0 : Fin n := ⟨0, by omega⟩
    let zb : Fin n := ⟨2 * r + 1, by omega⟩
    have h0b : z0 ≠ zb := by intro h; have := congrArg Fin.val h; dsimp [z0, zb] at this; omega
    have hz0s : z0 ∈ singles := (hsingles z0).mpr (Or.inl rfl)
    have hzbs : zb ∈ singles := (hsingles zb).mpr (Or.inr rfl)
    by_cases h0D : z0 ∈ D
    · have h1 := her.1 h0D
      by_cases hbD : zb ∈ D
      · have h2 : ({z0, zb} : Finset (Fin n)) ⊆ D ∩ singles := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨h0D, hz0s⟩
          · exact Finset.mem_inter.mpr ⟨hbD, hzbs⟩
        have hcard : 2 ≤ (D ∩ singles).card := by
          calc 2 = ({z0, zb} : Finset (Fin n)).card := by rw [Finset.card_pair h0b]
            _ ≤ (D ∩ singles).card := Finset.card_le_card h2
        omega
      · have h0mem : z0 ∈ D ∩ singles := Finset.mem_inter.mpr ⟨h0D, hz0s⟩
        have hsing1 : 1 ≤ (D ∩ singles).card := Finset.card_pos.mpr ⟨z0, h0mem⟩
        have h1' : 1 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h1
        simp only [hbD, ↓reduceIte, zero_add] at h1'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega
    · rcases hDne with ⟨z, hzD⟩
      have h2 := her.2 h0D ⟨z, (hflat z.val).mpr z.isLt, hzD⟩
      by_cases hbD : zb ∈ D
      · have hbmem : zb ∈ D ∩ singles := Finset.mem_inter.mpr ⟨hbD, hzbs⟩
        have hsing1 : 1 ≤ (D ∩ singles).card := Finset.card_pos.mpr ⟨zb, hbmem⟩
        have h2' : 2 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h2
        simp only [hbD, ↓reduceIte] at h2'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega
      · have h2' : 2 ≤ (if zb ∈ D then 1 else 0) + S_in.card := h2
        simp only [hbD, ↓reduceIte, zero_add] at h2'
        show 2 ≤ (D ∩ singles).card + S_all.card
        omega

lemma card_even_of_fpf_invol {n : Nat} (mate : Fin n → Fin n)
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (D : Finset (Fin n)) (hD : ∀ x, x ∈ D ↔ mate x ∈ D) :
    D.card % 2 = 0 := by
  let A := D.filter (fun x => x < mate x)
  let B := D.filter (fun x => mate x < x)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    simp only [A, B, Finset.mem_filter] at hA hB
    exact lt_asymm hA.2 hB.2
  have hunion : A ∪ B = D := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases lt_trichotomy x (mate x) with h1 | h2 | h3
      · exact Or.inl ⟨hx, h1⟩
      · exact absurd h2.symm (hinv x).2
      · exact Or.inr ⟨hx, h3⟩
  have hcard : A.card = B.card := by
    apply Finset.card_bij (fun x _ => mate x)
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      refine ⟨(hD x).mp hx.1, ?_⟩
      rw [(hinv x).1]
      exact hx.2
    · intro x1 _ x2 _ h
      have := congrArg mate h
      rwa [(hinv x1).1, (hinv x2).1] at this
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      refine ⟨mate y, ⟨(hD y).mp hy.1, ?_⟩, (hinv y).1⟩
      rw [(hinv y).1]
      exact hy.2
  have htot : D.card = A.card + B.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  omega

lemma card_fin_interval {n a b : Nat} (hbn : b ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun z : Fin n => a ≤ z.val ∧ z.val < b)).card = b - a := by
  have hbij :
      ((Finset.univ : Finset (Fin n)).filter (fun z : Fin n => a ≤ z.val ∧ z.val < b)).card =
      (Finset.Ico a b).card := by
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hz ⊢
      exact hz
    · intro z1 _ z2 _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbij, Nat.card_Ico]

lemma mate_decompose {r s : Nat}
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (mate : Fin (2 * (r + s + 1)) → Fin (2 * (r + s + 1)))
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (hnc : ∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l)
    (her : ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card) :
    ∀ d i j x (_hxlt : x < 2 * (r + s + 1)),
      i ≤ r → j ≤ s → (r - i) + (s - j) = d →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ z : Fin (2 * (r + s + 1)),
        (z.val = x ∨ (2 * i + 1 ≤ z.val ∧ z.val ≤ 2 * (r + s + 1) - 2 * j - 1)) ↔
        ((mate z).val = x ∨
          (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ 2 * (r + s + 1) - 2 * j - 1))) →
      ∃ w ∈ suffPaths (r - i) (s - j),
        ∀ e ∈ pathPairs r s i j x w, ∀ u v : Fin (2 * (r + s + 1)),
          u.val = e.1 → v.val = e.2 → mate u = v := by
  let n := 2 * (r + s + 1)
  intro d
  induction d with
  | zero =>
      intro i j x hxlt hi hj hd hx hcl
      have hir : i = r := by omega
      have hjs : j = s := by omega
      have hxU : (mate ⟨x, hxlt⟩).val = x ∨
          (2 * i + 1 ≤ (mate ⟨x, hxlt⟩).val ∧ (mate ⟨x, hxlt⟩).val ≤ n - 2 * j - 1) :=
        (hcl ⟨x, hxlt⟩).mp (Or.inl rfl)
      have hxne : (mate ⟨x, hxlt⟩).val ≠ x := fun h => (hinv ⟨x, hxlt⟩).2 (Fin.ext h)
      have hmb : (mate ⟨x, hxlt⟩).val = 2 * r + 1 := by omega
      refine ⟨[], ?_, ?_⟩
      · rw [mem_suffPaths_nil]; omega
      · intro e he u v hu hv
        simp only [pathPairs, List.mem_singleton] at he
        rcases he with rfl
        have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
        rw [hu']
        exact Fin.ext (hmb.trans hv.symm)
  | succ d ih =>
      intro i j x hxlt hi hj hd hx hcl
      let yFin := mate ⟨x, hxlt⟩
      let y := yFin.val
      have hyU : y = x ∨ (2 * i + 1 ≤ y ∧ y ≤ n - 2 * j - 1) :=
        (hcl ⟨x, hxlt⟩).mp (Or.inl rfl)
      have hyne : y ≠ x := fun h => (hinv ⟨x, hxlt⟩).2 (Fin.ext h)
      have hy_lo : 2 * i + 1 ≤ y := by omega
      have hy_hi : y ≤ n - 2 * j - 1 := by omega
      let U1 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
        (fun z => 2 * i + 1 ≤ z.val ∧ z.val < y)
      let U2 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter
        (fun z => y < z.val ∧ z.val ≤ n - 2 * j - 1)
      have hU1_cl : ∀ z : Fin n, z ∈ U1 ↔ mate z ∈ U1 := by
        have hdir : ∀ z : Fin n, z ∈ U1 → mate z ∈ U1 := by
          intro z hz
          simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hmz := (hcl z).mp (Or.inr ⟨hz.1, by omega⟩)
          have hmz_ne_x : (mate z).val ≠ x := by
            intro h
            have : z = yFin := by
              have h1 : mate z = ⟨x, hxlt⟩ := Fin.ext h
              have := congrArg mate h1
              rwa [(hinv z).1] at this
            have : z.val = y := congrArg Fin.val this
            omega
          have hmz_ne_y : (mate z).val ≠ y := by
            intro h
            have h1 : mate z = yFin := Fin.ext h
            have : z = ⟨x, hxlt⟩ := by
              have := congrArg mate h1
              rwa [(hinv z).1, (hinv ⟨x, hxlt⟩).1] at this
            have : z.val = x := congrArg Fin.val this
            omega
          have hmz_lo : 2 * i + 1 ≤ (mate z).val := by omega
          have hmz_hi : (mate z).val ≤ n - 2 * j - 1 := by omega
          refine ⟨hmz_lo, ?_⟩
          by_contra hge
          have hlt_y : y < (mate z).val := by omega
          rcases hx with hxl | hxr
          · exact hnc ⟨x, hxlt⟩ z yFin (mate z)
              (by show x < z.val; omega)
              (by show z.val < y; exact hz.2)
              (by show y < (mate z).val; exact hlt_y)
              rfl rfl
          · exact hnc z yFin (mate z) ⟨x, hxlt⟩
              (by show z.val < y; exact hz.2)
              (by show y < (mate z).val; exact hlt_y)
              (by show (mate z).val < x; omega)
              rfl (hinv ⟨x, hxlt⟩).1
        intro z
        exact ⟨hdir z, fun h => by have := hdir (mate z) h; rwa [(hinv z).1] at this⟩
      have hU2_cl : ∀ z : Fin n, z ∈ U2 ↔ mate z ∈ U2 := by
        have hdir : ∀ z : Fin n, z ∈ U2 → mate z ∈ U2 := by
          intro z hz
          simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          have hmz := (hcl z).mp (Or.inr ⟨by omega, hz.2⟩)
          have hmz_ne_x : (mate z).val ≠ x := by
            intro h
            have : z = yFin := by
              have h1 : mate z = ⟨x, hxlt⟩ := Fin.ext h
              have := congrArg mate h1
              rwa [(hinv z).1] at this
            have : z.val = y := congrArg Fin.val this
            omega
          have hmz_ne_y : (mate z).val ≠ y := by
            intro h
            have h1 : mate z = yFin := Fin.ext h
            have : z = ⟨x, hxlt⟩ := by
              have := congrArg mate h1
              rwa [(hinv z).1, (hinv ⟨x, hxlt⟩).1] at this
            have : z.val = x := congrArg Fin.val this
            omega
          have hmz_lo : 2 * i + 1 ≤ (mate z).val := by omega
          have hmz_hi : (mate z).val ≤ n - 2 * j - 1 := by omega
          refine ⟨?_, hmz_hi⟩
          by_contra hle
          have hlt_y : (mate z).val < y := by omega
          rcases hx with hxl | hxr
          · exact hnc ⟨x, hxlt⟩ (mate z) yFin z
              (by show x < (mate z).val; omega)
              (by show (mate z).val < y; exact hlt_y)
              (by show y < z.val; exact hz.1)
              rfl (hinv z).1
          · exact hnc (mate z) yFin z ⟨x, hxlt⟩
              (by show (mate z).val < y; exact hlt_y)
              (by show y < z.val; exact hz.1)
              (by show z.val < x; omega)
              (hinv z).1 (hinv ⟨x, hxlt⟩).1
        intro z
        exact ⟨hdir z, fun h => by have := hdir (mate z) h; rwa [(hinv z).1] at this⟩
      have hU1_even : U1.card % 2 = 0 := card_even_of_fpf_invol mate hinv U1 hU1_cl
      have hU1_card : U1.card = y - (2 * i + 1) := card_fin_interval (by omega)
      have hy_odd : y % 2 = 1 := by omega
      by_cases hyb : y ≤ 2 * r + 1
      · have hU1_empty : U1 = ∅ := by
          by_contra hne
          have h2 := her U1 (Finset.nonempty_iff_ne_empty.mpr hne) hU1_cl
          have hS0 : U1 ∩ singles = ∅ := by
            ext z
            simp only [U1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hz hs
            have := (hsingles z).mp hs
            omega
          have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U1 ↔ v ∈ U1)) = ∅ := by
            ext u
            simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
            intro hu v hv hdiff
            have hst := (hstarts u).mp hu
            apply hdiff
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hS0, hT0] at h2
          simp at h2
        have hy_eq : y = 2 * i + 1 := by
          have : U1.card = 0 := by rw [hU1_empty]; rfl
          omega
        have hi_lt : i < r := by
          by_contra hge
          have hir : i = r := by omega
          have hy_is_b : y = 2 * r + 1 := by omega
          have hU2_empty : U2 = ∅ := by
            by_contra hne
            have h2 := her U2 (Finset.nonempty_iff_ne_empty.mpr hne) hU2_cl
            have hS0 : U2 ∩ singles = ∅ := by
              ext z
              simp only [U2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false, not_and]
              intro hz hs
              have := (hsingles z).mp hs
              omega
            have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U2 ↔ v ∈ U2)) = ∅ := by
              ext u
              simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
              intro hu v hv hdiff
              have hst := (hstarts u).mp hu
              apply hdiff
              simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            rw [hS0, hT0] at h2
            simp at h2
          have hmem : (⟨2 * r + 2, by omega⟩ : Fin n) ∈ U2 := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hU2_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hcl_next : ∀ z : Fin n,
            (z.val = 2 * (i + 1) ∨ (2 * (i + 1) + 1 ≤ z.val ∧ z.val ≤ n - 2 * j - 1)) ↔
            ((mate z).val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * j - 1)) := by
          intro z
          have h1 : z ∈ U2 ↔ z.val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ z.val ∧ z.val ≤ n - 2 * j - 1) := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h2 : mate z ∈ U2 ↔ (mate z).val = 2 * (i + 1) ∨
              (2 * (i + 1) + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * j - 1) := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← h1, ← h2]
          exact hU2_cl z
        obtain ⟨tl, htl, htl_eq⟩ := ih (i + 1) j (2 * (i + 1)) (by omega)
          (by omega) hj (by omega) (Or.inl le_rfl) hcl_next
        refine ⟨true :: tl, ?_, ?_⟩
        · rw [mem_suffPaths_cons_true]
          exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
        · intro e he u v hu hv
          rcases List.mem_cons.mp he with rfl | he'
          · have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
            rw [hu']
            exact Fin.ext (hy_eq.trans hv.symm)
          · exact htl_eq e he' u v hu hv
      · have hU2_empty : U2 = ∅ := by
          by_contra hne
          have h2 := her U2 (Finset.nonempty_iff_ne_empty.mpr hne) hU2_cl
          have hS0 : U2 ∩ singles = ∅ := by
            ext z
            simp only [U2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            intro hz hs
            have := (hsingles z).mp hs
            omega
          have hT0 : filterC starts (fun u => ∃ v : Fin n, v.val = u.val + 1 ∧ ¬ (u ∈ U2 ↔ v ∈ U2)) = ∅ := by
            ext u
            simp only [mem_filterC, Finset.notMem_empty, iff_false, not_and, not_exists]
            intro hu v hv hdiff
            have hst := (hstarts u).mp hu
            apply hdiff
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hS0, hT0] at h2
          simp at h2
        have hy_eq : y = n - 2 * j - 1 := by
          by_contra hne
          have hmem : (⟨n - 2 * j - 1, by omega⟩ : Fin n) ∈ U2 := by
            simp only [U2, Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          rw [hU2_empty] at hmem
          exact Finset.notMem_empty _ hmem
        have hj_lt : j < s := by omega
        have hcl_next : ∀ z : Fin n,
            (z.val = n - 2 * (j + 1) ∨ (2 * i + 1 ≤ z.val ∧ z.val ≤ n - 2 * (j + 1) - 1)) ↔
            ((mate z).val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * (j + 1) - 1)) := by
          intro z
          have h1 : z ∈ U1 ↔ z.val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ z.val ∧ z.val ≤ n - 2 * (j + 1) - 1) := by
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have h2 : mate z ∈ U1 ↔ (mate z).val = n - 2 * (j + 1) ∨
              (2 * i + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * (j + 1) - 1) := by
            simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← h1, ← h2]
          exact hU1_cl z
        obtain ⟨tl, htl, htl_eq⟩ := ih i (j + 1) (n - 2 * (j + 1)) (by omega)
          hi (by omega) (by omega) (Or.inr le_rfl) hcl_next
        refine ⟨false :: tl, ?_, ?_⟩
        · rw [mem_suffPaths_cons_false]
          exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
        · intro e he u v hu hv
          rcases List.mem_cons.mp he with rfl | he'
          · have hu' : u = ⟨x, hxlt⟩ := Fin.ext hu
            rw [hu']
            exact Fin.ext (hy_eq.trans hv.symm)
          · exact htl_eq e he' u v hu hv

lemma mate_surj {r s : Nat}
    (singles starts : Finset (Fin (2 * (r + s + 1))))
    (hsingles : ∀ x : Fin (2 * (r + s + 1)), x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1)
    (hstarts : ∀ u : Fin (2 * (r + s + 1)), u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0))
    (mate : Fin (2 * (r + s + 1)) → Fin (2 * (r + s + 1)))
    (hinv : ∀ x, mate (mate x) = x ∧ mate x ≠ x)
    (hnc : ∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l)
    (her : ∀ D : Finset (Fin (2 * (r + s + 1))), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (filterC starts (fun x => ∃ y : Fin (2 * (r + s + 1)),
        y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card) :
    ∃ w ∈ suffPaths r s, pathMate r s w = mate := by
  let n := 2 * (r + s + 1)
  have hcl0 : ∀ z : Fin n,
      (z.val = 0 ∨ (2 * 0 + 1 ≤ z.val ∧ z.val ≤ n - 2 * 0 - 1)) ↔
      ((mate z).val = 0 ∨ (2 * 0 + 1 ≤ (mate z).val ∧ (mate z).val ≤ n - 2 * 0 - 1)) := by
    intro z; constructor <;> intro _ <;> omega
  obtain ⟨w, hw0, hweq⟩ := mate_decompose singles starts hsingles hstarts mate hinv hnc her
    ((r - 0) + (s - 0)) 0 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _) rfl (Or.inl le_rfl) hcl0
  have hw : w ∈ suffPaths r s := by simpa using hw0
  refine ⟨w, hw, ?_⟩
  funext z
  have hflat : ∀ t : Nat, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < n := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hnd : (flatPairs (pathPairs r s 0 0 0 w)).Nodup :=
    nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  rcases mem_flatPairs_iff.mp ((hflat z.val).mpr z.isLt) with ⟨⟨a, b⟩, hab, hza | hzb⟩
  · have halt : a < n := (hflat a).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inl rfl⟩)
    have hblt : b < n := (hflat b).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inr rfl⟩)
    have hmz : mate z = ⟨b, hblt⟩ := hweq (a, b) hab z ⟨b, hblt⟩ hza rfl
    apply Fin.ext
    rw [pathMate_val hw, hza, lookupPair_left hnd hab, hmz]
  · have halt : a < n := (hflat a).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inl rfl⟩)
    have hblt : b < n := (hflat b).mp (mem_flatPairs_iff.mpr ⟨(a, b), hab, Or.inr rfl⟩)
    have hma : mate ⟨a, halt⟩ = z := hweq (a, b) hab ⟨a, halt⟩ z rfl hzb
    have hmz : mate z = ⟨a, halt⟩ := by
      have := congrArg mate hma
      rw [(hinv ⟨a, halt⟩).1] at this
      exact this.symm
    apply Fin.ext
    rw [pathMate_val hw, hzb, lookupPair_right hnd hab, hmz]

def curX : Nat → Nat → Nat → Nat → Bool → Nat
  | _, _, i, _, true => i
  | r, s, _, j, false => r + s + 1 - j

def pathH_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat × Nat → Nat
  | i, j, isL, [], p => if p = (curX r s i j isL, r) then 1 else 0
  | i, j, isL, true :: tl, p =>
      (if p = (curX r s i j isL, i) then 1 else 0) + pathH_aux r s (i + 1) j true tl p
  | i, j, isL, false :: tl, p =>
      (if p = (curX r s i j isL, r + s - j) then 1 else 0) +
        pathH_aux r s i (j + 1) false tl p

def pathH (r s : Nat) (w : List Bool) (p : Nat × Nat) : Nat :=
  pathH_aux r s 0 0 true w p

def pathFL_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat → Nat → Nat
  | _, _, _, [], _, _ => 0
  | i, j, isL, true :: tl, k, j0 =>
      (if isL = true ∧ 0 < i ∧ i = k ∧ j = j0 then 1 else 0) +
        pathFL_aux r s (i + 1) j true tl k j0
  | i, j, _, false :: tl, k, j0 =>
      pathFL_aux r s i (j + 1) false tl k j0

def pathFL (r s : Nat) (w : List Bool) (k j0 : Nat) : Nat :=
  pathFL_aux r s 0 0 true w k j0

def pathFR_aux (r s : Nat) : Nat → Nat → Bool → List Bool → Nat → Nat → Nat
  | _, _, _, [], _, _ => 0
  | i, j, _, true :: tl, k, i0 =>
      pathFR_aux r s (i + 1) j true tl k i0
  | i, j, isL, false :: tl, k, i0 =>
      (if isL = false ∧ 0 < j ∧ j = k ∧ i = i0 then 1 else 0) +
        pathFR_aux r s i (j + 1) false tl k i0

def pathFR (r s : Nat) (w : List Bool) (k i0 : Nat) : Nat :=
  pathFR_aux r s 0 0 true w k i0

lemma ite_t {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : P) :
    @ite α P d a b = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

lemma ite_f {α : Sort*} {P : Prop} {d : Decidable P} {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by
  cases d with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

lemma pathH_aux_eq_mem (r s : Nat) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool) (x y : Nat),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = false → 0 < j) →
      pathH_aux r s i j isL w (x, y) =
        if (2 * x, 2 * y + 1) ∈ pathPairs r s i j (2 * curX r s i j isL) w then 1 else 0
  | [], i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp only [pathH_aux, pathPairs, List.mem_singleton, Prod.mk.injEq]
      split_ifs with hA hB
      · rfl
      · exfalso; apply hB; omega
      · exfalso; apply hA; omega
      · rfl
  | true :: tl, i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      have ih := pathH_aux_eq_mem r s tl (i + 1) j true x y hi' hj htl (by simp)
      have hcur : 2 * curX r s (i + 1) j true = 2 * (i + 1) := by simp [curX]
      rw [hcur] at ih
      simp only [pathH_aux, pathPairs, List.mem_cons, Prod.mk.injEq]
      rw [ih]
      have hnd := nodup_flatPairs_pathPairs r s (true :: tl) i j (2 * curX r s i j isL) hi hj hw
        (by cases isL with | true => simp [curX] | false => simp [curX]; omega)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      by_cases hhead : x = curX r s i j isL ∧ y = i
      · have hnot2 : ¬ (2 * x, 2 * y + 1) ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl := by
          intro hmem
          have h0 := mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩
          rw [show 2 * x = 2 * curX r s i j isL by omega] at h0
          exact hnd.1.2 h0
        have h1 : 2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * i + 1 := by omega
        rw [ite_t hhead, ite_f hnot2, ite_t (Or.inl h1)]
      · have h1 : ¬ (2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * i + 1) := by omega
        rw [ite_f hhead, zero_add]
        by_cases hm : (2 * x, 2 * y + 1) ∈ pathPairs r s (i + 1) j (2 * (i + 1)) tl
        · rw [ite_t hm, ite_t (Or.inr hm)]
        · rw [ite_f hm, ite_f (by tauto)]
  | false :: tl, i, j, isL, x, y, hi, hj, hw, hne => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      have ih := pathH_aux_eq_mem r s tl i (j + 1) false x y hi hj' htl (by omega)
      have hcur : 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) := by
        simp [curX]; omega
      rw [hcur] at ih
      simp only [pathH_aux, pathPairs, List.mem_cons, Prod.mk.injEq]
      rw [ih]
      have hnd := nodup_flatPairs_pathPairs r s (false :: tl) i j (2 * curX r s i j isL) hi hj hw
        (by cases isL with | true => simp [curX] | false => simp [curX]; omega)
      simp only [pathPairs, flatPairs, List.nodup_cons, List.mem_cons, not_or] at hnd
      by_cases hhead : x = curX r s i j isL ∧ y = r + s - j
      · have hnot2 : ¬ (2 * x, 2 * y + 1) ∈
            pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl := by
          intro hmem
          have h0 := mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩
          rw [show 2 * x = 2 * curX r s i j isL by omega] at h0
          exact hnd.1.2 h0
        have h1 : 2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * (r + s + 1) - 2 * j - 1 := by omega
        rw [ite_t hhead, ite_f hnot2, ite_t (Or.inl h1)]
      · have h1 : ¬ (2 * x = 2 * curX r s i j isL ∧ 2 * y + 1 = 2 * (r + s + 1) - 2 * j - 1) := by
          omega
        rw [ite_f hhead, zero_add]
        by_cases hm : (2 * x, 2 * y + 1) ∈
            pathPairs r s i (j + 1) (2 * (r + s + 1) - 2 * (j + 1)) tl
        · rw [ite_t hm, ite_t (Or.inr hm)]
        · rw [ite_f hm, ite_f (by tauto)]

lemma pathH_eq_mate_ind {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s) (x y : Nat) :
    pathH r s w (x, y) =
      @ite Nat (∃ z : Fin (2 * (r + s + 1)), z.val = 2 * x ∧ (pathMate r s w z).val = 2 * y + 1)
        (Classical.propDecidable _) 1 0 := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have h1 := pathH_aux_eq_mem r s w 0 0 true x y (Nat.zero_le _) (Nat.zero_le _) hw0 (by simp)
  have hcur0 : 2 * curX r s 0 0 true = 0 := by simp [curX]
  rw [hcur0] at h1
  change pathH_aux r s 0 0 true w (x, y) = _
  rw [h1]
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : ∀ t, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < 2 * (r + s + 1) := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hiff : (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w ↔
      ∃ z : Fin (2 * (r + s + 1)), z.val = 2 * x ∧ (pathMate r s w z).val = 2 * y + 1 := by
    constructor
    · intro hmem
      have hxlt : 2 * x < 2 * (r + s + 1) :=
        (hflat (2 * x)).mp (mem_flatPairs_iff.mpr ⟨(2 * x, 2 * y + 1), hmem, Or.inl rfl⟩)
      refine ⟨⟨2 * x, hxlt⟩, rfl, ?_⟩
      rw [pathMate_val hw]
      exact lookupPair_left hnd hmem
    · rintro ⟨z, hzx, hzy⟩
      rw [pathMate_val hw, hzx] at hzy
      have hp := lookupPair_props hnd ((hflat (2 * x)).mpr (hzx ▸ z.isLt))
      rw [hzy] at hp
      rcases hp.2.2.2 with hA | hB
      · exact hA
      · exfalso
        have := (hpar (2 * y + 1, 2 * x) hB).1
        omega
  by_cases h : (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w
  · rw [ite_t h, ite_t (hiff.mp h)]
  · rw [ite_f h, ite_f (fun h' => h (hiff.mpr h'))]

lemma pathH_zero_right (r : Nat) (x y : Nat) :
    pathH r 0 (List.replicate r true) (x, y) = if x < r + 1 ∧ y = x then 1 else 0 := by
  have hw : List.replicate r true ∈ suffPaths r 0 := mem_suffPaths_zero_right.mpr rfl
  have haux : ∀ k i : Nat, i + k = r →
      pathH_aux r 0 i 0 true (List.replicate k true) (x, y) =
        if i ≤ x ∧ x ≤ r ∧ y = x then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro i hi
        simp only [List.replicate_zero, pathH_aux, curX, Prod.mk.injEq]
        split_ifs <;> omega
    | succ k ih =>
        intro i hi
        simp only [List.replicate_succ, pathH_aux, curX, Prod.mk.injEq]
        rw [ih (i + 1) (by omega)]
        split_ifs <;> omega
  have h := haux r 0 (by omega)
  change pathH_aux r 0 0 0 true (List.replicate r true) (x, y) = _
  rw [h]
  split_ifs <;> omega

lemma pathH_zero_left (s : Nat) (x y : Nat) :
    pathH 0 s (List.replicate s false) (x, y) =
      if x < s + 1 ∧ y = (x + s) % (s + 1) then 1 else 0 := by
  have haux : ∀ k j : Nat, j + k = s → 0 < j →
      pathH_aux 0 s 0 j false (List.replicate k false) (x, y) =
        if 1 ≤ x ∧ x ≤ s + 1 - j ∧ y + 1 = x then 1 else 0 := by
    intro k
    induction k with
    | zero =>
        intro j hj hjpos
        simp only [List.replicate_zero, pathH_aux, curX, Prod.mk.injEq]
        split_ifs <;> omega
    | succ k ih =>
        intro j hj hjpos
        simp only [List.replicate_succ, pathH_aux, curX, Prod.mk.injEq]
        rw [ih (j + 1) (by omega) (by omega)]
        split_ifs <;> omega
  cases s with
  | zero =>
      simp only [List.replicate_zero, pathH, pathH_aux, curX, Prod.mk.injEq,
        Nat.zero_add, Nat.add_zero, Nat.mod_one]
      split_ifs <;> omega
  | succ s' =>
      change pathH_aux 0 (s' + 1) 0 0 true (false :: List.replicate s' false) (x, y) = _
      simp only [pathH_aux, curX, Prod.mk.injEq, Nat.zero_add, Nat.sub_zero]
      rw [haux s' 1 (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      by_cases h1 : x = 0 ∧ y = s' + 1
      · have h2 : ¬ (1 ≤ x ∧ x ≤ s' + 1 ∧ y + 1 = x) := by omega
        have h3 : x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1) := by
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨by omega, by simp [Nat.mod_eq_of_lt (show s' + 1 < s' + 1 + 1 by omega)]⟩
        rw [ite_t h1, ite_f h2, ite_t h3]
      · by_cases h2 : 1 ≤ x ∧ x ≤ s' + 1 ∧ y + 1 = x
        · have h3 : x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1) := by
            refine ⟨by omega, ?_⟩
            have : x + (s' + 1) = (x - 1) + (s' + 1 + 1) := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [ite_f h1, ite_t h2, ite_t h3]
        · have h3 : ¬ (x < s' + 1 + 1 ∧ y = (x + (s' + 1)) % (s' + 1 + 1)) := by
            rintro ⟨hxlt, hy⟩
            by_cases hx0 : x = 0
            · apply h1
              subst hx0
              simp only [Nat.zero_add, Nat.mod_eq_of_lt (show s' + 1 < s' + 1 + 1 by omega)] at hy
              exact ⟨rfl, hy⟩
            · apply h2
              have : x + (s' + 1) = (x - 1) + (s' + 1 + 1) := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hy
              omega
          rw [ite_f h1, ite_f h2, ite_f h3]

def allowed (r s x y : Nat) : Prop :=
  (x = 0 ∧ (y = 0 ∨ y = r + s + 1 - 1)) ∨
  (0 < x ∧ x ≤ r ∧ (y = x ∨ (r < y ∧ y < r + s + 1))) ∨
  (r < x ∧ x < r + s + 1 ∧ (y + 1 = x ∨ y < r))

def leftIn (r s : Nat) (H : Nat × Nat → Nat) (t j : Nat) : Nat :=
  if j = 0 then (if t = 0 then H (0, 0) else 0) else H (r + s + 1 - j, t)

def leftOut (r s : Nat) (H : Nat × Nat → Nat) (t j : Nat) : Nat :=
  if j = s then (if t + 1 = r then H (t + 1, r) else 0) else H (t + 1, r + s + 1 - j - 1)

def rightIn (r s : Nat) (H : Nat × Nat → Nat) (t i : Nat) : Nat :=
  if i = 0 then (if t = 0 then H (0, r + s + 1 - 1) else 0) else H (i, r + s + 1 - t - 1)

def rightOut (r s : Nat) (H : Nat × Nat → Nat) (t i : Nat) : Nat :=
  if i = r then (if t + 1 = s then H (r + s + 1 - t - 1, r) else 0) else H (r + s + 1 - t - 1, i)

def ValidFlow (r s N : Nat) (H : Nat × Nat → Nat) (fL fR : Nat → Nat → Nat) : Prop :=
  (∀ x y, H (x, y) ≠ 0 → allowed r s x y) ∧
  H (0, 0) + H (0, r + s + 1 - 1) = N ∧
  H (r, r) + H (r + 1, r) = N ∧
  (∀ j ≤ s, fL 0 j = 0 ∧ fL r j = 0) ∧
  (∀ i ≤ r, fR 0 i = 0 ∧ fR s i = 0) ∧
  (∀ t < r, ∀ j ≤ s, fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j) ∧
  (∀ t < s, ∀ i ≤ r, fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i) ∧
  (∀ k, 0 < k → k < r → (∑ j ∈ Finset.range (s + 1), fL k j) = H (k, k)) ∧
  (∀ k, 0 < k → k < s → (∑ i ∈ Finset.range (r + 1), fR k i) = H (r + s + 1 - k, r + s + 1 - k - 1))

lemma pathH_aux_allowed (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = true → i = 0 → j = 0) →
      (isL = false → 0 < j) →
      ∀ x y, pathH_aux r s i j isL w (x, y) ≠ 0 → allowed r s x y
  | [], i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      simp only [pathH_aux, Prod.mk.injEq] at hne
      split_ifs at hne with hEq
      · rcases hEq with ⟨rfl, rfl⟩
        cases isL <;> simp only [curX, allowed] <;> omega
      · exact absurd rfl hne
  | true :: tl, i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl
      simp only [pathH_aux, Prod.mk.injEq] at hne
      by_cases hEq : x = curX r s i j isL ∧ y = i
      · rcases hEq with ⟨hx, hy⟩
        rw [hx, hy]
        cases isL with
        | true =>
            simp only [curX]
            by_cases hi0 : i = 0
            · rw [hi0]; exact Or.inl ⟨rfl, Or.inl rfl⟩
            · exact Or.inr (Or.inl ⟨by omega, hi, Or.inl rfl⟩)
        | false =>
            have hj0 := hR0 rfl
            simp only [curX]
            exact Or.inr (Or.inr ⟨by omega, by omega, Or.inr (by omega)⟩)
      · simp only [hEq, ↓reduceIte, zero_add] at hne
        exact pathH_aux_allowed r s hr hs tl (i + 1) j true hi' hj htl
          (fun _ h => by omega) (by simp) x y hne
  | false :: tl, i, j, isL, hi, hj, hw, hL0, hR0, x, y, hne => by
      rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl
      simp only [pathH_aux, Prod.mk.injEq] at hne
      by_cases hEq : x = curX r s i j isL ∧ y = r + s - j
      · rcases hEq with ⟨rfl, rfl⟩
        cases isL with
        | true =>
            by_cases hi0 : i = 0
            · have hj0 := hL0 rfl hi0
              rw [hi0, hj0]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
            · simp only [curX, allowed]; omega
        | false =>
            have hj0 := hR0 rfl
            simp only [curX, allowed]; omega
      · simp only [hEq, ↓reduceIte, zero_add] at hne
        exact pathH_aux_allowed r s hr hs tl i (j + 1) false hi hj' htl
          (by simp) (fun _ => by omega) x y hne

lemma pathH_row_col_sums (r s : Nat) {w : List Bool} (hw : w ∈ suffPaths r s) :
    (∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), pathH r s w (x, y)) = 1) ∧
    (∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), pathH r s w (x, y)) = 1) := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : ∀ t, t ∈ flatPairs (pathPairs r s 0 0 0 w) ↔ t < 2 * (r + s + 1) := by
    intro t
    rw [mem_flatPairs_pathPairs r s w 0 0 0 t (Nat.zero_le _) (Nat.zero_le _) hw0]
    omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hcur0 : 2 * curX r s 0 0 true = 0 := by simp [curX]
  have hmem : ∀ x y, pathH r s w (x, y) =
      if (2 * x, 2 * y + 1) ∈ pathPairs r s 0 0 0 w then 1 else 0 := by
    intro x y
    have h := pathH_aux_eq_mem r s w 0 0 true x y (Nat.zero_le _) (Nat.zero_le _) hw0 (by simp)
    rw [hcur0] at h
    exact h
  constructor
  · intro x hx
    have h2x := (hflat (2 * x)).mpr (by omega)
    have hp := lookupPair_props hnd h2x
    rcases hp.2.2.2 with hA | hB
    · have hodd : (lookupPair (pathPairs r s 0 0 0 w) (2 * x)) % 2 = 1 := (hpar _ hA).2
      have hlt : lookupPair (pathPairs r s 0 0 0 w) (2 * x) < 2 * (r + s + 1) := (hflat _).mp hp.1
      let y0 := lookupPair (pathPairs r s 0 0 0 w) (2 * x) / 2
      have hy0lt : y0 < r + s + 1 := by omega
      have hy0eq : 2 * y0 + 1 = lookupPair (pathPairs r s 0 0 0 w) (2 * x) := by omega
      rw [Finset.sum_eq_single y0]
      · rw [hmem, hy0eq, ite_t hA]
      · intro y _ hyne
        rw [hmem]
        apply ite_f
        intro hmem'
        have hEq := lookupPair_left hnd hmem'
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr hy0lt) hnot
    · exfalso; have := (hpar _ hB).2; omega
  · intro y hy
    have h2y := (hflat (2 * y + 1)).mpr (by omega)
    have hp := lookupPair_props hnd h2y
    rcases hp.2.2.2 with hA | hB
    · exfalso; have := (hpar _ hA).1; omega
    · have heven : (lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1)) % 2 = 0 := (hpar _ hB).1
      have hlt : lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) < 2 * (r + s + 1) := (hflat _).mp hp.1
      let x0 := lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) / 2
      have hx0lt : x0 < r + s + 1 := by omega
      have hx0eq : 2 * x0 = lookupPair (pathPairs r s 0 0 0 w) (2 * y + 1) := by omega
      rw [Finset.sum_eq_single x0]
      · rw [hmem, hx0eq, ite_t hB]
      · intro x _ hxne
        rw [hmem]
        apply ite_f
        intro hmem'
        have hEq := lookupPair_right hnd hmem'
        omega
      · intro hnot; exact absurd (Finset.mem_range.mpr hx0lt) hnot

lemma leftIn_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t j : Nat) :
    leftIn r s (fun p => H1 p + H2 p) t j = leftIn r s H1 t j + leftIn r s H2 t j := by
  simp only [leftIn]; split_ifs <;> simp

lemma leftOut_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t j : Nat) :
    leftOut r s (fun p => H1 p + H2 p) t j = leftOut r s H1 t j + leftOut r s H2 t j := by
  simp only [leftOut]; split_ifs <;> simp

lemma rightIn_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t i : Nat) :
    rightIn r s (fun p => H1 p + H2 p) t i = rightIn r s H1 t i + rightIn r s H2 t i := by
  simp only [rightIn]; split_ifs <;> simp

lemma rightOut_add (r s : Nat) (H1 H2 : Nat × Nat → Nat) (t i : Nat) :
    rightOut r s (fun p => H1 p + H2 p) t i = rightOut r s H1 t i + rightOut r s H2 t i := by
  simp only [rightOut]; split_ifs <;> simp

lemma ite_one_zero_eq {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 1 else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma path_aux_flow_props (r s : Nat) (hr : 0 < r) (hs : 0 < s) :
    ∀ (w : List Bool) (i j : Nat) (isL : Bool),
      i ≤ r → j ≤ s → w ∈ suffPaths (r - i) (s - j) →
      (isL = true → 0 < i) → (isL = false → 0 < j) →
      let H := pathH_aux r s i j isL w
      let fL := pathFL_aux r s i j isL w
      let fR := pathFR_aux r s i j isL w
      H (0, 0) = 0 ∧ H (0, r + s) = 0 ∧
      H (r, r) + H (r + 1, r) = 1 ∧
      (∀ j0 ≤ s, fL 0 j0 = 0 ∧ fL r j0 = 0) ∧
      (∀ i0 ≤ r, fR 0 i0 = 0 ∧ fR s i0 = 0) ∧
      (∀ t < r, ∀ j0 ≤ s,
        fL (t + 1) j0 + leftOut r s H t j0 =
          fL t j0 + leftIn r s H t j0 + (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0)) ∧
      (∀ t < s, ∀ i0 ≤ r,
        fR (t + 1) i0 + rightOut r s H t i0 =
          fR t i0 + rightIn r s H t i0 + (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0)) ∧
      (∀ k, 0 < k → k < r → (∑ j0 ∈ Finset.range (s + 1), fL k j0) = H (k, k)) ∧
      (∀ k, 0 < k → k < s →
        (∑ i0 ∈ Finset.range (r + 1), fR k i0) = H (r + s + 1 - k, r + s - k)) := by
  intro w
  induction w with
  | nil =>
      intro i j isL hi hj hw hL0 hR0
      rcases mem_suffPaths_nil.mp hw with ⟨h1, h2⟩
      have hir : i = r := by omega
      have hjs : j = s := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases isL <;> simp only [pathH_aux, curX, Prod.mk.injEq, show ¬ (0 = i ∧ 0 = r) by omega,
          show ¬ (0 = r + s + 1 - j ∧ 0 = r) by omega, ↓reduceIte]
      · cases isL <;> simp only [pathH_aux, curX, Prod.mk.injEq, show ¬ (0 = i ∧ r + s = r) by omega,
          show ¬ (0 = r + s + 1 - j ∧ r + s = r) by omega, ↓reduceIte]
      · cases isL with
        | true =>
            simp only [pathH_aux, curX, Prod.mk.injEq, hir, show r + 1 ≠ r by omega,
              false_and, ↓reduceIte, add_zero]
        | false =>
            simp only [pathH_aux, curX, Prod.mk.injEq, hjs,
              show r + s + 1 - s = r + 1 by omega, show r ≠ r + 1 by omega,
              false_and, ↓reduceIte, zero_add]
      · intro j0 _; simp [pathFL_aux]
      · intro i0 _; simp [pathFR_aux]
      · intro t ht j0 hj0
        have hli : leftIn r s (pathH_aux r s i j isL []) t j0 = 0 := by
          simp only [leftIn, pathH_aux, Prod.mk.injEq]
          by_cases h0 : j0 = 0
          · simp only [h0, ↓reduceIte]
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
            · simp only [ht0, ↓reduceIte]
          · simp only [h0, ↓reduceIte]
            exact ite_f (by omega)
        simp only [pathFL_aux, zero_add, hli]
        simp only [leftOut, pathH_aux, Prod.mk.injEq]
        by_cases hjs0 : j0 = s
        · simp only [hjs0, ↓reduceIte]
          by_cases htr : t + 1 = r
          · simp only [htr, ↓reduceIte]
            cases isL with
            | true => simp [curX, hir, hjs]
            | false =>
                simp only [curX, hjs, show r + s + 1 - s = r + 1 by omega,
                  Bool.false_eq_true, false_and, ↓reduceIte]
                exact ite_f (by omega)
          · simp only [htr, ↓reduceIte]
            exact (ite_f (by omega)).symm
        · simp only [hjs0, ↓reduceIte]
          rw [ite_f (by omega), ite_f (by omega)]
      · intro t ht i0 hi0
        have hri : rightIn r s (pathH_aux r s i j isL []) t i0 = 0 := by
          simp only [rightIn, pathH_aux, Prod.mk.injEq]
          by_cases h0 : i0 = 0
          · simp only [h0, ↓reduceIte]
            by_cases ht0 : t = 0
            · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
            · simp only [ht0, ↓reduceIte]
          · simp only [h0, ↓reduceIte]
            exact ite_f (by omega)
        simp only [pathFR_aux, zero_add, hri]
        simp only [rightOut, pathH_aux, Prod.mk.injEq]
        by_cases hir0 : i0 = r
        · simp only [hir0, ↓reduceIte]
          by_cases hts : t + 1 = s
          · simp only [hts, ↓reduceIte]
            cases isL with
            | true =>
                simp only [curX, hir, Bool.true_eq_false, false_and, ↓reduceIte]
                exact ite_f (by omega)
            | false =>
                simp only [curX, hir, hjs,
                  show r + s + 1 - t - 1 = r + 1 by omega,
                  show r + s + 1 - s = r + 1 by omega, and_self, ↓reduceIte]
          · simp only [hts, ↓reduceIte]
            exact (ite_f (by omega)).symm
        · simp only [hir0, and_false, ↓reduceIte]
          exact (ite_f (by omega)).symm
      · intro k hk1 hk2
        simp only [pathFL_aux, Finset.sum_const_zero, pathH_aux, Prod.mk.injEq]
        exact (ite_eq_right_iff.mpr (fun h => by omega)).symm
      · intro k hk1 hk2
        simp only [pathFR_aux, Finset.sum_const_zero, pathH_aux, Prod.mk.injEq]
        exact (ite_eq_right_iff.mpr (fun h => by omega)).symm
  | cons dir tl ih =>
      intro i j isL hi hj hw hL0 hR0
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hpos, htl⟩
          have hi' : i + 1 ≤ r := by omega
          have hsub : r - (i + 1) = r - i - 1 := by omega
          rw [← hsub] at htl
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            ih (i + 1) j true hi' hj htl (fun _ => by omega) (by simp)
          let δ : Nat × Nat → Nat := fun p => if p = (curX r s i j isL, i) then 1 else 0
          have hStepH : pathH_aux r s i j isL (true :: tl) =
              fun p => δ p + pathH_aux r s (i + 1) j true tl p := rfl
          have hStepFL : ∀ k j0, pathFL_aux r s i j isL (true :: tl) k j0 =
              (if isL = true ∧ 0 < i ∧ i = k ∧ j = j0 then 1 else 0) +
                pathFL_aux r s (i + 1) j true tl k j0 := fun _ _ => rfl
          have hStepFR : ∀ k i0, pathFR_aux r s i j isL (true :: tl) k i0 =
              pathFR_aux r s (i + 1) j true tl k i0 := fun _ _ => rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change δ (0, 0) + pathH_aux r s (i + 1) j true tl (0, 0) = 0
            rw [hH00, add_zero]
            cases isL with
            | true =>
                have := hL0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
            | false =>
                have := hR0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
          · change δ (0, r + s) + pathH_aux r s (i + 1) j true tl (0, r + s) = 0
            rw [hH0m, add_zero]
            exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
          · change (δ (r, r) + pathH_aux r s (i + 1) j true tl (r, r)) +
              (δ (r + 1, r) + pathH_aux r s (i + 1) j true tl (r + 1, r)) = 1
            have h1 : δ (r, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0
            have h0 := hfL0 j0 hj0
            rw [hStepFL, hStepFL, h0.1, h0.2, add_zero, add_zero]
            exact ⟨ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega)⟩
          · intro i0 hi0
            exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hStepFL, hStepFL, hStepH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hd1 : (if isL = true ∧ 0 < i ∧ i = t + 1 ∧ j = j0 then 1 else 0) =
                (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0) :=
              ite_one_zero_eq ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hL0 h.1, h.2⟩⟩
            have hd2 : (if isL = true ∧ 0 < i ∧ i = t ∧ j = j0 then 1 else 0) + leftIn r s δ t j0 =
                (if true = true ∧ i + 1 = t + 1 ∧ j = j0 then 1 else 0) := by
              cases isL with
              | true =>
                  have hi0 := hL0 rfl
                  have hli : leftIn r s δ t j0 = 0 := by
                    simp only [leftIn, δ, curX, Prod.mk.injEq]
                    by_cases h0 : j0 = 0
                    · simp only [h0, ↓reduceIte]
                      by_cases ht0 : t = 0
                      · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                      · simp only [ht0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact ite_f (by omega)
                  rw [hli, add_zero]
                  exact ite_one_zero_eq ⟨fun h => ⟨rfl, by omega, h.2.2.2⟩,
                    fun h => ⟨rfl, hi0, by omega, h.2.2⟩⟩
              | false =>
                  have hj0' := hR0 rfl
                  simp only [Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
                  simp only [leftIn, δ, curX, Prod.mk.injEq, true_and]
                  by_cases h0 : j0 = 0
                  · simp only [h0, ↓reduceIte]
                    rw [ite_f (show ¬ (i + 1 = t + 1 ∧ j = 0) by omega)]
                    by_cases ht0 : t = 0
                    · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                    · simp only [ht0, ↓reduceIte]
                  · simp only [h0, ↓reduceIte]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hStepFR, hStepFR, hStepH, rightOut_add, rightIn_add]
            have hri : rightIn r s δ t i0 = 0 := by
              simp only [rightIn, δ, Prod.mk.injEq]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hro : rightOut r s δ t i0 =
                (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0) := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                rw [ite_f (show ¬ (isL = false ∧ j = t + 1 ∧ i = r) by omega)]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                cases isL with
                | true =>
                    simp only [curX, Bool.true_eq_false, false_and, ↓reduceIte]
                    exact ite_f (by omega)
                | false =>
                    have hj0' := hR0 rfl
                    simp only [curX, true_and]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
            have hzero_ih : (if true = false ∧ j = t + 1 ∧ i + 1 = i0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hStepFL, Finset.sum_add_distrib, hd, hStepH, δ, Prod.mk.injEq]
            cases isL with
            | true =>
                have hi0 := hL0 rfl
                simp only [curX, true_and]
                have hsum : (∑ j0 ∈ Finset.range (s + 1),
                    if 0 < i ∧ i = k ∧ j = j0 then 1 else 0) =
                    if k = i ∧ k = i then 1 else 0 := by
                  by_cases hik : k = i
                  · subst hik
                    rw [Finset.sum_eq_single j]
                    · simp [hi0]
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · rw [Finset.sum_eq_zero]
                    · simp [hik]
                    · intro b _; simp [Ne.symm hik]
                rw [hsum]
                congr 1
            | false =>
                have hj0 := hR0 rfl
                simp only [curX, Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero]
                simp only [show ¬ (k = r + s + 1 - j ∧ k = i) by omega, ↓reduceIte]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            simp only [hStepFR, hd, hStepH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hpos, htl⟩
          have hj' : j + 1 ≤ s := by omega
          have hsub : s - (j + 1) = s - j - 1 := by omega
          rw [← hsub] at htl
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            ih i (j + 1) false hi hj' htl (by simp) (fun _ => by omega)
          let δ : Nat × Nat → Nat := fun p => if p = (curX r s i j isL, r + s - j) then 1 else 0
          have hStepH : pathH_aux r s i j isL (false :: tl) =
              fun p => δ p + pathH_aux r s i (j + 1) false tl p := rfl
          have hStepFL : ∀ k j0, pathFL_aux r s i j isL (false :: tl) k j0 =
              pathFL_aux r s i (j + 1) false tl k j0 := fun _ _ => rfl
          have hStepFR : ∀ k i0, pathFR_aux r s i j isL (false :: tl) k i0 =
              (if isL = false ∧ 0 < j ∧ j = k ∧ i = i0 then 1 else 0) +
                pathFR_aux r s i (j + 1) false tl k i0 := fun _ _ => rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change δ (0, 0) + pathH_aux r s i (j + 1) false tl (0, 0) = 0
            rw [hH00, add_zero]
            exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
          · change δ (0, r + s) + pathH_aux r s i (j + 1) false tl (0, r + s) = 0
            rw [hH0m, add_zero]
            cases isL with
            | true =>
                have := hL0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
            | false =>
                have := hR0 rfl
                exact ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; simp only [curX] at this; omega)
          · change (δ (r, r) + pathH_aux r s i (j + 1) false tl (r, r)) +
              (δ (r + 1, r) + pathH_aux r s i (j + 1) false tl (r + 1, r)) = 1
            have h1 : δ (r, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_eq_right_iff.mpr (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0
            exact hfL0 j0 hj0
          · intro i0 hi0
            have h0 := hfR0 i0 hi0
            rw [hStepFR, hStepFR, h0.1, h0.2, add_zero, add_zero]
            exact ⟨ite_eq_right_iff.mpr (fun h => by omega),
              ite_eq_right_iff.mpr (fun h => by omega)⟩
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hStepFL, hStepFL, hStepH, leftOut_add, leftIn_add]
            have hli : leftIn r s δ t j0 = 0 := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hlo : leftOut r s δ t j0 =
                (if isL = true ∧ i = t + 1 ∧ j = j0 then 1 else 0) := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                rw [ite_f (show ¬ (isL = true ∧ i = t + 1 ∧ j = s) by omega)]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                cases isL with
                | true =>
                    have hi0 := hL0 rfl
                    simp only [curX, true_and]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
                | false =>
                    simp only [curX, Bool.false_eq_true, false_and, ↓reduceIte]
                    exact ite_f (by omega)
            have hzero_ih : (if false = true ∧ i = t + 1 ∧ j + 1 = j0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hStepFR, hStepFR, hStepH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hd1 : (if isL = false ∧ 0 < j ∧ j = t + 1 ∧ i = i0 then 1 else 0) =
                (if isL = false ∧ j = t + 1 ∧ i = i0 then 1 else 0) :=
              ite_one_zero_eq ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hR0 h.1, h.2⟩⟩
            have hd2 : (if isL = false ∧ 0 < j ∧ j = t ∧ i = i0 then 1 else 0) + rightIn r s δ t i0 =
                (if false = false ∧ j + 1 = t + 1 ∧ i = i0 then 1 else 0) := by
              cases isL with
              | true =>
                  have hi0 := hL0 rfl
                  simp only [Bool.true_eq_false, false_and, ↓reduceIte, zero_add]
                  simp only [rightIn, δ, curX, Prod.mk.injEq, true_and]
                  by_cases h0 : i0 = 0
                  · simp only [h0, ↓reduceIte]
                    rw [ite_f (show ¬ (j + 1 = t + 1 ∧ i = 0) by omega)]
                    by_cases ht0 : t = 0
                    · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                    · simp only [ht0, ↓reduceIte]
                  · simp only [h0, ↓reduceIte]
                    exact ite_one_zero_eq ⟨fun h => ⟨by omega, by omega⟩,
                      fun h => ⟨by omega, by omega⟩⟩
              | false =>
                  have hj0' := hR0 rfl
                  have hri : rightIn r s δ t i0 = 0 := by
                    simp only [rightIn, δ, curX, Prod.mk.injEq]
                    by_cases h0 : i0 = 0
                    · simp only [h0, ↓reduceIte]
                      by_cases ht0 : t = 0
                      · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                      · simp only [ht0, ↓reduceIte]
                    · simp only [h0, ↓reduceIte]
                      exact ite_f (by omega)
                  rw [hri, add_zero]
                  exact ite_one_zero_eq ⟨fun h => ⟨rfl, by omega, h.2.2.2⟩,
                    fun h => ⟨rfl, hj0', by omega, h.2.2⟩⟩
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hStepFL, hd, hStepH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            simp only [hStepFR, Finset.sum_add_distrib, hd, hStepH, δ, Prod.mk.injEq]
            cases isL with
            | true =>
                have hi0 := hL0 rfl
                simp only [curX, Bool.true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
                simp only [show ¬ (r + s + 1 - k = i ∧ r + s - k = r + s - j) by omega, ↓reduceIte]
            | false =>
                have hj0 := hR0 rfl
                simp only [curX, true_and]
                have hsum : (∑ i0 ∈ Finset.range (r + 1),
                    if 0 < j ∧ j = k ∧ i = i0 then 1 else 0) =
                    if r + s + 1 - k = r + s + 1 - j ∧ r + s - k = r + s - j then 1 else 0 := by
                  by_cases hjk : j = k
                  · subst hjk
                    rw [Finset.sum_eq_single i]
                    · simp [hj0]
                    · intro b _ hb; simp [Ne.symm hb]
                    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
                  · rw [Finset.sum_eq_zero]
                    · exact (ite_f (by omega)).symm
                    · intro b _; simp [hjk]
                rw [hsum]
                congr 1

lemma path_validFlow (r s : Nat) (hr : 0 < r) (hs : 0 < s)
    {w : List Bool} (hw : w ∈ suffPaths r s) :
    ValidFlow r s 1 (pathH r s w) (pathFL r s w) (pathFR r s w) := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hall := pathH_aux_allowed r s hr hs w 0 0 true (Nat.zero_le _) (Nat.zero_le _) hw0
    (fun _ _ => rfl) (by simp)
  cases w with
  | nil =>
      rcases mem_suffPaths_nil.mp hw with ⟨h1, _⟩; omega
  | cons dir tl =>
      cases dir with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨_, htl⟩
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            path_aux_flow_props r s hr hs tl 1 0 true (by omega) (Nat.zero_le _)
              (by simpa using htl) (fun _ => by omega) (by simp)
          let δ : Nat × Nat → Nat := fun p => if p = (0, 0) then 1 else 0
          have hH : pathH r s (true :: tl) = fun p => δ p + pathH_aux r s 1 0 true tl p := rfl
          have hFL : ∀ k j0, pathFL r s (true :: tl) k j0 = pathFL_aux r s 1 0 true tl k j0 := by
            intro k j0; simp [pathFL, pathFL_aux]
          have hFR : ∀ k i0, pathFR r s (true :: tl) k i0 = pathFR_aux r s 1 0 true tl k i0 :=
            fun _ _ => rfl
          refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show r + s + 1 - 1 = r + s by omega, hH]
            dsimp only
            rw [hH00, hH0m]
            simp only [δ, Prod.mk.injEq, show r + s ≠ 0 by omega,
              and_false, ↓reduceIte, add_zero]
          · rw [hH]; dsimp only
            have h1 : δ (r, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0; rw [hFL, hFL]; exact hfL0 j0 hj0
          · intro i0 hi0; rw [hFR, hFR]; exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hFL, hFL, hH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hli : leftIn r s δ t j0 = (if true = true ∧ 1 = t + 1 ∧ 0 = j0 then 1 else 0) := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp [ht0]
                · simp only [ht0, ↓reduceIte]
                  exact (ite_f (by omega)).symm
              · simp only [h0, ↓reduceIte]
                rw [ite_f (by omega), ite_f (by omega)]
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hFR, hFR, hH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hri : rightIn r s δ t i0 = 0 := by
              simp only [rightIn, δ, Prod.mk.injEq]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hzero_ih : (if true = false ∧ 0 = t + 1 ∧ 1 = i0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hFL, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            rw [show r + s + 1 - k - 1 = r + s - k by omega]
            simp only [hFR, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨_, htl⟩
          obtain ⟨hH00, hH0m, hEnd, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ :=
            path_aux_flow_props r s hr hs tl 0 1 false (Nat.zero_le _) (by omega)
              (by simpa using htl) (by simp) (fun _ => by omega)
          let δ : Nat × Nat → Nat := fun p => if p = (0, r + s) then 1 else 0
          have hH : pathH r s (false :: tl) = fun p => δ p + pathH_aux r s 0 1 false tl p := rfl
          have hFL : ∀ k j0, pathFL r s (false :: tl) k j0 = pathFL_aux r s 0 1 false tl k j0 :=
            fun _ _ => rfl
          have hFR : ∀ k i0, pathFR r s (false :: tl) k i0 = pathFR_aux r s 0 1 false tl k i0 := by
            intro k i0; simp [pathFR, pathFR_aux]
          refine ⟨hall, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [show r + s + 1 - 1 = r + s by omega, hH]
            dsimp only
            rw [hH00, hH0m]
            simp only [δ, Prod.mk.injEq, show 0 ≠ r + s by omega,
              and_false, ↓reduceIte, add_zero, zero_add]
          · rw [hH]; dsimp only
            have h1 : δ (r, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            have h2 : δ (r + 1, r) = 0 :=
              ite_f (fun h => by have := Prod.mk.inj h; omega)
            rw [h1, h2, zero_add, zero_add]
            exact hEnd
          · intro j0 hj0; rw [hFL, hFL]; exact hfL0 j0 hj0
          · intro i0 hi0; rw [hFR, hFR]; exact hfR0 i0 hi0
          · intro t ht j0 hj0
            have hc := hconsL t ht j0 hj0
            rw [hFL, hFL, hH, leftOut_add, leftIn_add]
            have hlo : leftOut r s δ t j0 = 0 := by
              simp only [leftOut, δ, Prod.mk.injEq]
              by_cases hjs0 : j0 = s
              · simp only [hjs0, ↓reduceIte]
                by_cases htr : t + 1 = r
                · simp only [htr, ↓reduceIte]; exact ite_f (by omega)
                · simp only [htr, ↓reduceIte]
              · simp only [hjs0, ↓reduceIte]
                exact ite_f (by omega)
            have hli : leftIn r s δ t j0 = 0 := by
              simp only [leftIn, δ, Prod.mk.injEq]
              by_cases h0 : j0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp only [ht0, ↓reduceIte]; exact ite_f (by omega)
                · simp only [ht0, ↓reduceIte]
              · simp only [h0, ↓reduceIte]
                exact ite_f (by omega)
            have hzero_ih : (if false = true ∧ 0 = t + 1 ∧ 1 = j0 then 1 else 0) = 0 := by simp
            rw [hzero_ih, add_zero] at hc
            omega
          · intro t ht i0 hi0
            have hc := hconsR t ht i0 hi0
            rw [hFR, hFR, hH, rightOut_add, rightIn_add]
            have hro : rightOut r s δ t i0 = 0 := by
              simp only [rightOut, δ, Prod.mk.injEq]
              by_cases hir0 : i0 = r
              · simp only [hir0, ↓reduceIte]
                by_cases hts : t + 1 = s
                · simp only [hts, ↓reduceIte]; exact ite_f (by omega)
                · simp only [hts, ↓reduceIte]
              · simp only [hir0, ↓reduceIte]
                exact ite_f (by omega)
            have hri : rightIn r s δ t i0 = (if false = false ∧ 1 = t + 1 ∧ 0 = i0 then 1 else 0) := by
              simp only [rightIn, δ, Prod.mk.injEq, true_and]
              by_cases h0 : i0 = 0
              · simp only [h0, ↓reduceIte]
                by_cases ht0 : t = 0
                · simp [ht0]
                · simp only [ht0, ↓reduceIte]
                  exact (ite_f (by omega)).symm
              · simp only [h0, false_and, ↓reduceIte]
                exact (ite_f (by omega)).symm
            omega
          · intro k hk1 hk2
            have hd := hdiagL k hk1 hk2
            simp only [hFL, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]
          · intro k hk1 hk2
            have hd := hdiagR k hk1 hk2
            rw [show r + s + 1 - k - 1 = r + s - k by omega]
            simp only [hFR, hd, hH, δ, Prod.mk.injEq]
            rw [ite_f (by omega), zero_add]

lemma sum_leftIn_prefix_le {r s : Nat} {H : Nat × Nat → Nat} {fL : Nat → Nat → Nat}
    (hf0 : ∀ j ≤ s, fL 0 j = 0)
    (hcons : ∀ t < r, ∀ j ≤ s, fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j) :
    ∀ k j, k ≤ r → j ≤ s →
      fL k j + ∑ t ∈ Finset.range k, leftOut r s H t j =
        ∑ t ∈ Finset.range k, leftIn r s H t j := by
  intro k j hk hj
  induction k with
  | zero => simp [hf0 j hj]
  | succ k ih =>
      have hk' : k < r := by omega
      have h1 := ih (by omega)
      have h2 := hcons k hk' j hj
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega

lemma sum_rightIn_prefix_le {r s : Nat} {H : Nat × Nat → Nat} {fR : Nat → Nat → Nat}
    (hf0 : ∀ i ≤ r, fR 0 i = 0)
    (hcons : ∀ t < s, ∀ i ≤ r, fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i) :
    ∀ k i, k ≤ s → i ≤ r →
      fR k i + ∑ t ∈ Finset.range k, rightOut r s H t i =
        ∑ t ∈ Finset.range k, rightIn r s H t i := by
  intro k i hk hi
  induction k with
  | zero => simp [hf0 i hi]
  | succ k ih =>
      have hk' : k < s := by omega
      have h1 := ih (by omega)
      have h2 := hcons k hk' i hi
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega

lemma sum_range_split_allowed {m : Nat} (f : Nat → Nat) (p : Nat → Prop) [DecidablePred p]
    (hz : ∀ y < m, ¬ p y → f y = 0) :
    (∑ y ∈ Finset.range m, f y) = ∑ y ∈ (Finset.range m).filter p, f y := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) p f]
  have h0 : ∑ y ∈ (Finset.range m).filter (fun y => ¬ p y), f y = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    exact hz y hy.1 hy.2
  rw [h0, add_zero]

lemma rhs_to_validFlow {r s N : Nat} (hr : 0 < r) (hs : 0 < s) (H : Nat × Nat → Nat)
    (hall : ∀ x y, H (x, y) ≠ 0 → allowed r s x y)
    (hrow : ∀ x < r + s + 1, (∑ y ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hcol : ∀ y < r + s + 1, (∑ x ∈ Finset.range (r + s + 1), H (x, y)) = N)
    (hprefL : ∀ k j, k ≤ r → j ≤ s →
      (∑ t ∈ Finset.range k, leftOut r s H t j) ≤ ∑ t ∈ Finset.range k, leftIn r s H t j)
    (hprefR : ∀ k i, k ≤ s → i ≤ r →
      (∑ t ∈ Finset.range k, rightOut r s H t i) ≤ ∑ t ∈ Finset.range k, rightIn r s H t i) :
    let fL := fun k j => (∑ t ∈ Finset.range k, leftIn r s H t j) -
      (∑ t ∈ Finset.range k, leftOut r s H t j)
    let fR := fun k i => (∑ t ∈ Finset.range k, rightIn r s H t i) -
      (∑ t ∈ Finset.range k, rightOut r s H t i)
    ValidFlow r s N H fL fR := by
  let m := r + s + 1
  let fL := fun k j => (∑ t ∈ Finset.range k, leftIn r s H t j) -
    (∑ t ∈ Finset.range k, leftOut r s H t j)
  let fR := fun k i => (∑ t ∈ Finset.range k, rightIn r s H t i) -
    (∑ t ∈ Finset.range k, rightOut r s H t i)
  have hrow0 : H (0, 0) + H (0, m - 1) = N := by
    have h := hrow 0 (by omega)
    rw [sum_range_split_allowed (fun y => H (0, y)) (fun y => y = 0 ∨ y = m - 1)] at h
    · have hflt : (Finset.range m).filter (fun y => y = 0 ∨ y = m - 1) = {0, m - 1} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_pair (by omega)] at h
      exact h
    · intro y hy hnot
      by_contra hne
      have := hall 0 y hne
      simp only [allowed] at this
      omega
  have hcolr : H (r, r) + H (r + 1, r) = N := by
    have h := hcol r (by omega)
    rw [sum_range_split_allowed (fun x => H (x, r)) (fun x => x = r ∨ x = r + 1)] at h
    · have hflt : (Finset.range m).filter (fun x => x = r ∨ x = r + 1) = {r, r + 1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [hflt, Finset.sum_pair (by omega)] at h
      exact h
    · intro x hx hnot
      by_contra hne
      have := hall x r hne
      simp only [allowed] at this
      omega
  have hrow_mid : ∀ x, 0 < x → x ≤ r →
      H (x, x) + ∑ j ∈ Finset.range s, H (x, m - j - 1) = N := by
    intro x hx1 hx2
    have h := hrow x (by omega)
    rw [sum_range_split_allowed (fun y => H (x, y)) (fun y => y = x ∨ (r < y ∧ y < m))] at h
    · have hbij : (∑ y ∈ (Finset.range m).filter (fun y => y = x ∨ (r < y ∧ y < m)), H (x, y)) =
          H (x, x) + ∑ j ∈ Finset.range s, H (x, m - j - 1) := by
        have hflt : (Finset.range m).filter (fun y => y = x ∨ (r < y ∧ y < m)) =
            insert x ((Finset.range s).image (fun j => m - j - 1)) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨hy, rfl | ⟨h1, h2⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨m - 1 - y, by omega, by omega⟩
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨by omega, Or.inl rfl⟩
            · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        rw [hflt, Finset.sum_insert, Finset.sum_image]
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · simp only [Finset.mem_image, Finset.mem_range]
          rintro ⟨j, hj, hEq⟩; omega
      rw [hbij] at h; exact h
    · intro y hy hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hrow_high : ∀ x, r < x → x < m →
      H (x, x - 1) + ∑ t ∈ Finset.range r, H (x, t) = N := by
    intro x hx1 hx2
    have h := hrow x (by omega)
    rw [sum_range_split_allowed (fun y => H (x, y)) (fun y => y = x - 1 ∨ y < r)] at h
    · have hflt : (Finset.range m).filter (fun y => y = x - 1 ∨ y < r) =
          insert (x - 1) (Finset.range r) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      rw [hflt, Finset.sum_insert (by simp only [Finset.mem_range]; omega)] at h
      exact h
    · intro y hy hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hcol_low : ∀ y, y < r →
      H (y, y) + ∑ j ∈ Finset.range s, H (m - j - 1, y) = N := by
    intro y hy
    have h := hcol y (by omega)
    rw [sum_range_split_allowed (fun x => H (x, y)) (fun x => x = y ∨ (r < x ∧ x < m))] at h
    · have hflt : (Finset.range m).filter (fun x => x = y ∨ (r < x ∧ x < m)) =
          insert y ((Finset.range s).image (fun j => m - j - 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hx, rfl | ⟨h1, h2⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨m - 1 - x, by omega, by omega⟩
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨by omega, Or.inl rfl⟩
          · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      rw [hflt, Finset.sum_insert, Finset.sum_image] at h
      · exact h
      · intro a ha b hb hab; simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
      · simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨j, hj, hEq⟩; omega
    · intro x hx hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this; omega
  have hcol_high : ∀ y, r < y → y < m →
      (if y = m - 1 then H (0, m - 1) else H (y + 1, y)) +
        ∑ t ∈ Finset.range r, H (t + 1, y) = N := by
    intro y hy1 hy2
    have h := hcol y (by omega)
    let extX := if y = m - 1 then 0 else y + 1
    rw [sum_range_split_allowed (fun x => H (x, y)) (fun x => x = extX ∨ (0 < x ∧ x ≤ r))] at h
    · have hflt : (Finset.range m).filter (fun x => x = extX ∨ (0 < x ∧ x ≤ r)) =
          insert extX ((Finset.range r).image (fun t => t + 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hx, rfl | ⟨h1, h2⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨x - 1, by omega, by omega⟩
        · rintro (rfl | ⟨t, ht, rfl⟩)
          · refine ⟨?_, Or.inl rfl⟩; dsimp [extX]; split_ifs <;> omega
          · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      rw [hflt, Finset.sum_insert, Finset.sum_image] at h
      · convert h using 2
        dsimp [extX]; split_ifs with hEq <;> simp [hEq]
      · intro a _ b _ hab; dsimp only at hab; omega
      · simp only [Finset.mem_image, Finset.mem_range]
        rintro ⟨t, ht, hEq⟩; dsimp [extX] at hEq; split_ifs at hEq; omega
    · intro x hx hnot
      by_contra hne
      have := hall x y hne
      simp only [allowed] at this
      dsimp [extX] at hnot
      split_ifs at hnot <;> omega
  have hfL_end : ∀ j ≤ s, fL r j = 0 := by
    intro j hj
    dsimp only [fL]
    have hEq : (∑ t ∈ Finset.range r, leftIn r s H t j) =
        ∑ t ∈ Finset.range r, leftOut r s H t j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hin : (∑ t ∈ Finset.range r, leftIn r s H t 0) = H (0, 0) := by
          rw [Finset.sum_eq_single 0]
          · simp [leftIn]
          · intro t _ ht; simp [leftIn, ht]
          · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
        have hout : (∑ t ∈ Finset.range r, leftOut r s H t 0) =
            ∑ t ∈ Finset.range r, H (t + 1, m - 1) := by
          apply Finset.sum_congr rfl
          intro t _; simp [leftOut, show 0 ≠ s by omega, m]
        have hch := hcol_high (m - 1) (by omega) (by omega)
        simp only [↓reduceIte] at hch
        omega
      · by_cases hjs : j = s
        · subst j
          have hin : (∑ t ∈ Finset.range r, leftIn r s H t s) =
              ∑ t ∈ Finset.range r, H (r + 1, t) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftIn, show s ≠ 0 by omega, show r + s + 1 - s = r + 1 by omega]
          have hout : (∑ t ∈ Finset.range r, leftOut r s H t s) = H (r, r) := by
            rw [Finset.sum_eq_single (r - 1)]
            · simp [leftOut, show r - 1 + 1 = r by omega]
            · intro t ht hne; simp only [Finset.mem_range] at ht
              simp [leftOut, show t + 1 ≠ r by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have hrh := hrow_high (r + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hrh
          omega
        · have hin : (∑ t ∈ Finset.range r, leftIn r s H t j) =
              ∑ t ∈ Finset.range r, H (m - j, t) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftIn, hj0, m]
          have hout : (∑ t ∈ Finset.range r, leftOut r s H t j) =
              ∑ t ∈ Finset.range r, H (t + 1, m - j - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [leftOut, hjs, m]
          have hrh := hrow_high (m - j) (by omega) (by omega)
          have hch := hcol_high (m - j - 1) (by omega) (by omega)
          have hne : m - j - 1 ≠ m - 1 := by omega
          rw [ite_f hne, show m - j - 1 + 1 = m - j by omega] at hch
          omega
    omega
  have hfR_end : ∀ i ≤ r, fR s i = 0 := by
    intro i hi
    dsimp only [fR]
    have hEq : (∑ t ∈ Finset.range s, rightIn r s H t i) =
        ∑ t ∈ Finset.range s, rightOut r s H t i := by
      by_cases hi0 : i = 0
      · subst hi0
        have hin : (∑ t ∈ Finset.range s, rightIn r s H t 0) = H (0, m - 1) := by
          rw [Finset.sum_eq_single 0]
          · simp [rightIn, m]
          · intro t _ ht; simp [rightIn, ht]
          · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
        have hout : (∑ t ∈ Finset.range s, rightOut r s H t 0) =
            ∑ t ∈ Finset.range s, H (m - t - 1, 0) := by
          apply Finset.sum_congr rfl
          intro t _; simp [rightOut, show 0 ≠ r by omega, m]
        have hcl := hcol_low 0 hr
        omega
      · by_cases hir : i = r
        · subst i
          have hin : (∑ t ∈ Finset.range s, rightIn r s H t r) =
              ∑ t ∈ Finset.range s, H (r, m - t - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightIn, show r ≠ 0 by omega, m]
          have hout : (∑ t ∈ Finset.range s, rightOut r s H t r) = H (r + 1, r) := by
            rw [Finset.sum_eq_single (s - 1)]
            · simp [rightOut, show s - 1 + 1 = s by omega, show r + s + 1 - (s - 1) - 1 = r + 1 by omega]
            · intro t ht hne; simp only [Finset.mem_range] at ht
              simp [rightOut, show t + 1 ≠ s by omega]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          have hrm := hrow_mid r hr le_rfl
          omega
        · have hin : (∑ t ∈ Finset.range s, rightIn r s H t i) =
              ∑ t ∈ Finset.range s, H (i, m - t - 1) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightIn, hi0, m]
          have hout : (∑ t ∈ Finset.range s, rightOut r s H t i) =
              ∑ t ∈ Finset.range s, H (m - t - 1, i) := by
            apply Finset.sum_congr rfl
            intro t _; simp [rightOut, hir, m]
          have hrm := hrow_mid i (by omega) hi
          have hcl := hcol_low i (by omega)
          omega
    omega
  have hconsL : ∀ t < r, ∀ j ≤ s,
      fL (t + 1) j + leftOut r s H t j = fL t j + leftIn r s H t j := by
    intro t ht j hj
    dsimp only [fL]
    have h1 := hprefL t j (by omega) hj
    have h2 := hprefL (t + 1) j (by omega) hj
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2 ⊢
    omega
  have hconsR : ∀ t < s, ∀ i ≤ r,
      fR (t + 1) i + rightOut r s H t i = fR t i + rightIn r s H t i := by
    intro t ht i hi
    dsimp only [fR]
    have h1 := hprefR t i (by omega) hi
    have h2 := hprefR (t + 1) i (by omega) hi
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2 ⊢
    omega
  have hdiagL : ∀ k, k < r →
      (∑ j ∈ Finset.range (s + 1), fL k j) = if k = 0 then 0 else H (k, k) := by
    intro k
    induction k with
    | zero => intro _; simp [fL]
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hsum_cons : (∑ j ∈ Finset.range (s + 1), fL (k + 1) j) +
            (∑ j ∈ Finset.range (s + 1), leftOut r s H k j) =
            (∑ j ∈ Finset.range (s + 1), fL k j) +
            (∑ j ∈ Finset.range (s + 1), leftIn r s H k j) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          exact hconsL k (by omega) j (by simp only [Finset.mem_range] at hj; omega)
        have hout_sum : (∑ j ∈ Finset.range (s + 1), leftOut r s H k j) =
            ∑ j ∈ Finset.range s, H (k + 1, m - j - 1) := by
          rw [Finset.sum_range_succ]
          have hlast : leftOut r s H k s = 0 := by simp [leftOut, show k + 1 ≠ r by omega]
          rw [hlast, add_zero]
          apply Finset.sum_congr rfl
          intro j hj; simp only [Finset.mem_range] at hj
          simp [leftOut, show j ≠ s by omega, m]
        have hin_sum : (∑ j ∈ Finset.range (s + 1), leftIn r s H k j) =
            (if k = 0 then H (0, 0) else 0) + ∑ j ∈ Finset.range s, H (m - j - 1, k) := by
          rw [Finset.sum_range_succ', add_comm]
          have h0 : leftIn r s H k 0 = if k = 0 then H (0, 0) else 0 := by simp [leftIn]
          rw [h0]
          congr 1
        have hrm := hrow_mid (k + 1) (by omega) (by omega)
        have hcl := hcol_low k (by omega)
        rw [hih, hout_sum, hin_sum] at hsum_cons
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, zero_add, Nat.one_ne_zero] at hsum_cons hcl hrm ⊢
          omega
        · simp only [hk0, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
            and_false] at hsum_cons ⊢
          omega
  have hdiagR : ∀ k, k < s →
      (∑ i ∈ Finset.range (r + 1), fR k i) = if k = 0 then 0 else H (m - k, m - k - 1) := by
    intro k
    induction k with
    | zero => intro _; simp [fR]
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hsum_cons : (∑ i ∈ Finset.range (r + 1), fR (k + 1) i) +
            (∑ i ∈ Finset.range (r + 1), rightOut r s H k i) =
            (∑ i ∈ Finset.range (r + 1), fR k i) +
            (∑ i ∈ Finset.range (r + 1), rightIn r s H k i) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          exact hconsR k (by omega) i (by simp only [Finset.mem_range] at hi; omega)
        have hout_sum : (∑ i ∈ Finset.range (r + 1), rightOut r s H k i) =
            ∑ i ∈ Finset.range r, H (m - k - 1, i) := by
          rw [Finset.sum_range_succ]
          have hlast : rightOut r s H k r = 0 := by simp [rightOut, show k + 1 ≠ s by omega]
          rw [hlast, add_zero]
          apply Finset.sum_congr rfl
          intro i hi; simp only [Finset.mem_range] at hi
          simp [rightOut, show i ≠ r by omega, m]
        have hin_sum : (∑ i ∈ Finset.range (r + 1), rightIn r s H k i) =
            (if k = 0 then H (0, m - 1) else 0) + ∑ t ∈ Finset.range r, H (t + 1, m - k - 1) := by
          rw [Finset.sum_range_succ', add_comm]
          have h0 : rightIn r s H k 0 = if k = 0 then H (0, m - 1) else 0 := by simp [rightIn, m]
          rw [h0]
          congr 1
        have hrh := hrow_high (m - (k + 1)) (by omega) (by omega)
        have hch := hcol_high (m - k - 1) (by omega) (by omega)
        rw [hih, hout_sum, hin_sum] at hsum_cons
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.sub_zero, ↓reduceIte, zero_add, Nat.one_ne_zero] at hsum_cons hch hrh ⊢
          omega
        · have hne : m - k - 1 ≠ m - 1 := by omega
          rw [ite_f hne, show m - k - 1 + 1 = m - k by omega] at hch
          simp only [hk0, ↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
            and_false] at hsum_cons ⊢
          have h1 : m - (k + 1) = m - k - 1 := by omega
          rw [h1] at hrh ⊢
          omega
  refine ⟨hall, hrow0, hcolr, fun j hj => ⟨by simp, hfL_end j hj⟩,
    fun i hi => ⟨by simp, hfR_end i hi⟩, hconsL, hconsR, ?_, ?_⟩
  · intro k hk1 hk2; have := hdiagL k hk2; simp [show k ≠ 0 by omega] at this; exact this
  · intro k hk1 hk2; have := hdiagR k hk2; simp [show k ≠ 0 by omega] at this; exact this

lemma validFlow_zero_eq_zero {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s 0 H fL fR) : ∀ x y, H (x, y) = 0 := by
  obtain ⟨hall, hstart, hend, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  have h00 : H (0, 0) = 0 := by omega
  have h0m : H (0, r + s + 1 - 1) = 0 := by omega
  have hstep : ∀ d,
      (∀ i j, 0 < i → i ≤ r → j ≤ s → i + j = d →
        fL i j = 0 ∧ leftOut r s H (i - 1) j = 0) ∧
      (∀ i j, i ≤ r → 0 < j → j ≤ s → i + j = d →
        fR j i = 0 ∧ rightOut r s H (j - 1) i = 0) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        constructor
        · intro i j hi1 hi2 hj hd
          have hc := hconsL (i - 1) (by omega) j hj
          rw [show i - 1 + 1 = i by omega] at hc
          have hprevL : fL (i - 1) j = 0 := by
            by_cases hi' : i - 1 = 0
            · rw [hi']; exact (hfL0 j hj).1
            · exact ((ih (d - 1) (by omega)).1 (i - 1) j (by omega) (by omega) hj (by omega)).1
          have hin : leftIn r s H (i - 1) j = 0 := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [leftIn, ↓reduceIte]; split_ifs <;> omega
            · have hro := ((ih (d - 1) (by omega)).2 (i - 1) j (by omega) (by omega) hj (by omega)).2
              have hEq : leftIn r s H (i - 1) j = rightOut r s H (j - 1) (i - 1) := by
                simp only [leftIn, rightOut, hj0, show i - 1 ≠ r by omega, ↓reduceIte]
                have : r + s + 1 - (j - 1) - 1 = r + s + 1 - j := by omega
                rw [this]
              rw [hEq, hro]
          omega
        · intro i j hi hj1 hj2 hd
          have hc := hconsR (j - 1) (by omega) i hi
          rw [show j - 1 + 1 = j by omega] at hc
          have hprevR : fR (j - 1) i = 0 := by
            by_cases hj' : j - 1 = 0
            · rw [hj']; exact (hfR0 i hi).1
            · exact ((ih (d - 1) (by omega)).2 i (j - 1) hi (by omega) (by omega) (by omega)).1
          have hin : rightIn r s H (j - 1) i = 0 := by
            by_cases hi0 : i = 0
            · subst hi0; simp only [rightIn, ↓reduceIte]; split_ifs <;> omega
            · have hlo := ((ih (d - 1) (by omega)).1 i (j - 1) (by omega) hi (by omega) (by omega)).2
              have hEq : rightIn r s H (j - 1) i = leftOut r s H (i - 1) (j - 1) := by
                simp only [rightIn, leftOut, hi0, show j - 1 ≠ s by omega, ↓reduceIte]
                have : i - 1 + 1 = i := by omega
                rw [this]
              rw [hEq, hlo]
          omega
  intro x y
  by_contra hne
  have ha := hall x y hne
  rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨hx1, hx2, hxy | ⟨hy1, hy2⟩⟩ | ⟨hx1, hx2, hy1 | hy2⟩
  · exact hne h00
  · exact hne h0m
  · subst y
    by_cases hxr : x = r
    · subst x; omega
    · have hd := hdiagL x hx1 (by omega)
      have h0 : (∑ j ∈ Finset.range (s + 1), fL x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj; simp only [Finset.mem_range] at hj
        exact ((hstep (x + j)).1 x j hx1 hx2 (by omega) rfl).1
      omega
  · have hlo := ((hstep (x + (r + s + 1 - 1 - y))).1 x (r + s + 1 - 1 - y) hx1 hx2 (by omega) rfl).2
    simp only [leftOut, show r + s + 1 - 1 - y ≠ s by omega, ↓reduceIte,
      show x - 1 + 1 = x by omega, show r + s + 1 - (r + s + 1 - 1 - y) - 1 = y by omega] at hlo
    exact hne hlo
  · by_cases hxr : y = r
    · rw [hxr] at hne hy1
      have hx : x = r + 1 := by omega
      rw [hx] at hne
      omega
    · have hd := hdiagR (r + s + 1 - x) (by omega) (by omega)
      have h0 : (∑ i ∈ Finset.range (r + 1), fR (r + s + 1 - x) i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; simp only [Finset.mem_range] at hi
        exact ((hstep (i + (r + s + 1 - x))).2 i (r + s + 1 - x) (by omega) (by omega) (by omega) rfl).1
      rw [h0, show r + s + 1 - (r + s + 1 - x) = x by omega, show x - 1 = y by omega] at hd
      exact hne hd.symm
  · have hro := ((hstep (y + (r + s + 1 - x))).2 y (r + s + 1 - x) (by omega) (by omega) (by omega) rfl).2
    simp only [rightOut, show y ≠ r by omega, ↓reduceIte,
      show r + s + 1 - (r + s + 1 - x - 1) - 1 = x by omega] at hro
    exact hne hro

lemma peel_suffix {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ d i j (isL : Bool),
      i ≤ r → j ≤ s → (r - i) + (s - j) = d →
      (isL = true → 0 < i ∧ 0 < fL i j + leftOut r s H (i - 1) j) →
      (isL = false → 0 < j ∧ 0 < fR j i + rightOut r s H (j - 1) i) →
      ∃ w ∈ suffPaths (r - i) (s - j),
        (∀ x y, pathH_aux r s i j isL w (x, y) ≤ H (x, y)) ∧
        (∀ k j0, pathFL_aux r s i j isL w k j0 ≤ fL k j0) ∧
        (∀ k i0, pathFR_aux r s i j isL w k i0 ≤ fR k i0) := by
  obtain ⟨_, _, _, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  intro d
  induction d with
  | zero =>
      intro i j isL hi hj hd hL hR
      have hir : i = r := by omega
      have hjs : j = s := by omega
      refine ⟨[], by rw [mem_suffPaths_nil]; omega, ?_, ?_, ?_⟩
      · intro x y
        cases isL with
        | true =>
            have hpos := (hL rfl).2
            rw [hir, hjs, (hfL0 s le_rfl).2, zero_add] at hpos
            simp only [leftOut, ↓reduceIte, show r - 1 + 1 = r by omega] at hpos
            simp only [pathH_aux, curX, hir, Prod.mk.injEq]
            split_ifs with hEq
            · rcases hEq with ⟨rfl, rfl⟩; omega
            · omega
        | false =>
            have hpos := (hR rfl).2
            rw [hir, hjs, (hfR0 r le_rfl).2, zero_add] at hpos
            simp only [rightOut, ↓reduceIte, show s - 1 + 1 = s by omega,
              show r + s + 1 - (s - 1) - 1 = r + 1 by omega] at hpos
            simp only [pathH_aux, curX, hjs,
              show r + s + 1 - s = r + 1 by omega, Prod.mk.injEq]
            split_ifs with hEq
            · rcases hEq with ⟨rfl, rfl⟩; omega
            · omega
      · intro k j0; simp [pathFL_aux]
      · intro k i0; simp [pathFR_aux]
  | succ d ih =>
      intro i j isL hi hj hd hL hR
      cases isL with
      | true =>
          obtain ⟨hi1, hpos⟩ := hL rfl
          by_cases hgoL : i < r ∧ 0 < fL i j
          · have hnext_out : 0 < fL (i + 1) j + leftOut r s H i j := by
              have := hconsL i hgoL.1 j hj; omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih (i + 1) j true (by omega) hj (by omega)
                (fun _ => ⟨by omega, hnext_out⟩) (by simp)
            refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_true]
              exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = i ∧ y = i
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s (i + 1) j true tl (i, i) = 0 := by
                  rw [pathH_aux_eq_mem r s tl (i + 1) j true i i (by omega) hj htl (by simp)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * i, 2 * i + 1), hmem, Or.inl rfl⟩
                  rw [show 2 * curX r s (i + 1) j true = 2 * (i + 1) by simp [curX],
                    mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i) (by omega) hj htl] at this
                  omega
                have hHii : fL i j ≤ H (i, i) := by
                  rw [← hdiagL i hi1 hgoL.1]
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0
              simp only [pathFL_aux, true_and]
              by_cases hEq : 0 < i ∧ i = k ∧ j = j0
              · rcases hEq with ⟨_, rfl, rfl⟩
                have hzero : pathFL_aux r s (i + 1) j true tl i j = 0 := by
                  have hge : ∀ (w' : List Bool) (a b : Nat) (bL : Bool), i < a →
                      pathFL_aux r s a b bL w' i j = 0 := by
                    intro w'; induction w' with
                    | nil => intro _ _ _ _; rfl
                    | cons d' t' ih' =>
                        intro a b bL ha
                        cases d' with
                        | true =>
                            simp only [pathFL_aux]
                            rw [ite_f (by omega), zero_add]
                            exact ih' (a + 1) b true (by omega)
                        | false =>
                            simp only [pathFL_aux]
                            exact ih' a (b + 1) false ha
                  exact hge tl (i + 1) j true (by omega)
                simp only [hi1, and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hFLle k j0
            · intro k i0; exact hFRle k i0
          · have hfLzero : fL i j = 0 := by
              by_cases hir : i < r
              · omega
              · have : i = r := by omega
                rw [this]; exact (hfL0 j hj).2
            have hlo_pos : 0 < leftOut r s H (i - 1) j := by omega
            have hj_lt : j < s := by
              by_contra hge
              have hjs : j = s := by omega
              rw [hjs] at hlo_pos
              simp only [leftOut, ↓reduceIte] at hlo_pos
              split_ifs at hlo_pos <;> omega
            have hHpos : 0 < H (i, r + s - j) := by
              simp only [leftOut, show j ≠ s by omega, ↓reduceIte,
                show i - 1 + 1 = i by omega, show r + s + 1 - j - 1 = r + s - j by omega] at hlo_pos
              exact hlo_pos
            have hnext_out : 0 < fR (j + 1) i + rightOut r s H j i := by
              have hc := hconsR j hj_lt i hi
              have hri : rightIn r s H j i = H (i, r + s - j) := by
                simp [rightIn, show i ≠ 0 by omega, show r + s + 1 - j - 1 = r + s - j by omega]
              omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih i (j + 1) false hi (by omega) (by omega)
                (by simp) (fun _ => ⟨by omega, hnext_out⟩)
            refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_false]
              exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = i ∧ y = r + s - j
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s i (j + 1) false tl (i, r + s - j) = 0 := by
                  rw [pathH_aux_eq_mem r s tl i (j + 1) false i (r + s - j) hi (by omega) htl (fun _ => by omega)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * i, 2 * (r + s - j) + 1), hmem, Or.inr rfl⟩
                  rw [show 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) by simp [curX]; omega,
                    mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
                      (2 * (r + s - j) + 1) hi (by omega) htl] at this
                  omega
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0; exact hFLle k j0
            · intro k i0; simp only [pathFR_aux, Bool.true_eq_false, false_and, ↓reduceIte, zero_add]
              exact hFRle k i0
      | false =>
          obtain ⟨hj1, hpos⟩ := hR rfl
          by_cases hgoR : j < s ∧ 0 < fR j i
          · have hnext_out : 0 < fR (j + 1) i + rightOut r s H j i := by
              have := hconsR j hgoR.1 i hi; omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih i (j + 1) false hi (by omega) (by omega)
                (by simp) (fun _ => ⟨by omega, hnext_out⟩)
            refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_false]
              exact ⟨by omega, by rw [show s - j - 1 = s - (j + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = r + s + 1 - j ∧ y = r + s - j
              · rcases hEq with ⟨rfl, rfl⟩
                have hzero : pathH_aux r s i (j + 1) false tl (r + s + 1 - j, r + s - j) = 0 := by
                  rw [pathH_aux_eq_mem r s tl i (j + 1) false (r + s + 1 - j) (r + s - j) hi (by omega) htl (fun _ => by omega)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * (r + s + 1 - j), 2 * (r + s - j) + 1), hmem, Or.inl rfl⟩
                  rw [show 2 * curX r s i (j + 1) false = 2 * (r + s + 1) - 2 * (j + 1) by simp [curX]; omega,
                    mem_flatPairs_pathPairs r s tl i (j + 1) (2 * (r + s + 1) - 2 * (j + 1))
                      (2 * (r + s + 1 - j)) hi (by omega) htl] at this
                  omega
                have hHjj : fR j i ≤ H (r + s + 1 - j, r + s - j) := by
                  have hd' := hdiagR j hj1 hgoR.1
                  rw [show r + s + 1 - j - 1 = r + s - j by omega] at hd'
                  rw [← hd']
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0; exact hFLle k j0
            · intro k i0
              simp only [pathFR_aux, true_and]
              by_cases hEq : 0 < j ∧ j = k ∧ i = i0
              · rcases hEq with ⟨_, rfl, rfl⟩
                have hzero : pathFR_aux r s i (j + 1) false tl j i = 0 := by
                  have hge : ∀ (w' : List Bool) (a b : Nat) (bL : Bool), j < b →
                      pathFR_aux r s a b bL w' j i = 0 := by
                    intro w'; induction w' with
                    | nil => intro _ _ _ _; rfl
                    | cons d' t' ih' =>
                        intro a b bL hb
                        cases d' with
                        | true =>
                            simp only [pathFR_aux]
                            exact ih' (a + 1) b true hb
                        | false =>
                            simp only [pathFR_aux]
                            rw [ite_f (by omega), zero_add]
                            exact ih' a (b + 1) false (by omega)
                  exact hge tl i (j + 1) false (by omega)
                simp only [hj1, and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hFRle k i0
          · have hfRzero : fR j i = 0 := by
              by_cases hjs : j < s
              · omega
              · have : j = s := by omega
                rw [this]; exact (hfR0 i hi).2
            have hro_pos : 0 < rightOut r s H (j - 1) i := by omega
            have hi_lt : i < r := by
              by_contra hge
              have hir : i = r := by omega
              rw [hir] at hro_pos
              simp only [rightOut, ↓reduceIte] at hro_pos
              split_ifs at hro_pos <;> omega
            have hHpos : 0 < H (r + s + 1 - j, i) := by
              simp only [rightOut, show i ≠ r by omega, ↓reduceIte,
                show r + s + 1 - (j - 1) - 1 = r + s + 1 - j by omega] at hro_pos
              exact hro_pos
            have hnext_out : 0 < fL (i + 1) j + leftOut r s H i j := by
              have hc := hconsL i hi_lt j hj
              have hli : leftIn r s H i j = H (r + s + 1 - j, i) := by
                simp [leftIn, show j ≠ 0 by omega]
              omega
            obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
              ih (i + 1) j true (by omega) hj (by omega)
                (fun _ => ⟨by omega, hnext_out⟩) (by simp)
            refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
            · rw [mem_suffPaths_cons_true]
              exact ⟨by omega, by rw [show r - i - 1 = r - (i + 1) by omega]; exact htl⟩
            · intro x y
              simp only [pathH_aux, curX, Prod.mk.injEq]
              by_cases hEq : x = r + s + 1 - j ∧ y = i
              · rcases hEq with ⟨hx, hy⟩
                rw [hx, hy]
                have hzero : pathH_aux r s (i + 1) j true tl (r + s + 1 - j, i) = 0 := by
                  rw [pathH_aux_eq_mem r s tl (i + 1) j true (r + s + 1 - j) i (by omega) hj htl (by simp)]
                  apply ite_f
                  intro hmem
                  have := mem_flatPairs_iff.mpr ⟨(2 * (r + s + 1 - j), 2 * i + 1), hmem, Or.inr rfl⟩
                  rw [show 2 * curX r s (i + 1) j true = 2 * (i + 1) by simp [curX],
                    mem_flatPairs_pathPairs r s tl (i + 1) j (2 * (i + 1)) (2 * i + 1) (by omega) hj htl] at this
                  omega
                simp only [and_self, ↓reduceIte, hzero, add_zero]
                omega
              · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
            · intro k j0
              simp only [pathFL_aux, Bool.false_eq_true, false_and, ↓reduceIte, zero_add]
              exact hFLle k j0
            · intro k i0; exact hFRle k i0

lemma validFlow_peel_one {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s (N + 1) H fL fR) :
    ∃ w ∈ suffPaths r s,
      (∀ x y, pathH r s w (x, y) ≤ H (x, y)) ∧
      (∀ k j0, pathFL r s w k j0 ≤ fL k j0) ∧
      (∀ k i0, pathFR r s w k i0 ≤ fR k i0) := by
  have hstart := hv.2.1
  rw [show r + s + 1 - 1 = r + s by omega] at hstart
  have hconsL := hv.2.2.2.2.2.1
  have hconsR := hv.2.2.2.2.2.2.1
  by_cases h00 : 0 < H (0, 0)
  · have hout : 0 < fL 1 0 + leftOut r s H 0 0 := by
      have := hconsL 0 hr 0 (Nat.zero_le _)
      simp only [leftIn, Nat.zero_add, ↓reduceIte] at this
      omega
    obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
      peel_suffix hr hs hv ((r - 1) + (s - 0)) 1 0 true (by omega) (Nat.zero_le _) rfl
        (fun _ => ⟨by omega, hout⟩) (by simp)
    refine ⟨true :: tl, ?_, ?_, ?_, ?_⟩
    · rw [mem_suffPaths_cons_true]; exact ⟨hr, by simpa using htl⟩
    · intro x y
      change (if (x, y) = (0, 0) then 1 else 0) + pathH_aux r s 1 0 true tl (x, y) ≤ H (x, y)
      by_cases hEq : (x, y) = (0, 0)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hzero : pathH_aux r s 1 0 true tl (0, 0) = 0 :=
          (path_aux_flow_props r s hr hs tl 1 0 true (by omega) (Nat.zero_le _)
            (by simpa using htl) (fun _ => by omega) (by simp)).1
        simp only [↓reduceIte, hzero, add_zero]
        omega
      · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
    · intro k j0; simp only [pathFL, pathFL_aux, lt_self_iff_false, false_and, and_false,
        ↓reduceIte, zero_add]; exact hFLle k j0
    · intro k i0; exact hFRle k i0
  · have h0m : 0 < H (0, r + s) := by omega
    have hout : 0 < fR 1 0 + rightOut r s H 0 0 := by
      have := hconsR 0 hs 0 (Nat.zero_le _)
      simp only [rightIn, Nat.zero_add, ↓reduceIte, show r + s + 1 - 1 = r + s by omega] at this
      omega
    obtain ⟨tl, htl, hHle, hFLle, hFRle⟩ :=
      peel_suffix hr hs hv ((r - 0) + (s - 1)) 0 1 false (Nat.zero_le _) (by omega) rfl
        (by simp) (fun _ => ⟨by omega, hout⟩)
    refine ⟨false :: tl, ?_, ?_, ?_, ?_⟩
    · rw [mem_suffPaths_cons_false]; exact ⟨hs, by simpa using htl⟩
    · intro x y
      change (if (x, y) = (0, r + s) then 1 else 0) + pathH_aux r s 0 1 false tl (x, y) ≤ H (x, y)
      by_cases hEq : (x, y) = (0, r + s)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hzero : pathH_aux r s 0 1 false tl (0, r + s) = 0 :=
          (path_aux_flow_props r s hr hs tl 0 1 false (Nat.zero_le _) (by omega)
            (by simpa using htl) (by simp) (fun _ => by omega)).2.1
        simp only [↓reduceIte, hzero, add_zero]
        omega
      · simp only [hEq, ↓reduceIte, zero_add]; exact hHle x y
    · intro k j0; exact hFLle k j0
    · intro k i0; simp only [pathFR, pathFR_aux, Bool.true_eq_false, false_and,
        ↓reduceIte, zero_add]; exact hFRle k i0

lemma sum_sub_eq {α : Type*} (s : Finset α) (f g : α → Nat) (hle : ∀ a ∈ s, g a ≤ f a) :
    (∑ a ∈ s, (f a - g a)) = (∑ a ∈ s, f a) - (∑ a ∈ s, g a) := by
  have h1 : (∑ a ∈ s, (f a - g a)) + (∑ a ∈ s, g a) = ∑ a ∈ s, f a := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    exact Nat.sub_add_cancel (hle a ha)
  omega

lemma validFlow_sub {r s N : Nat}
    {H1 H2 : Nat × Nat → Nat} {fL1 fL2 fR1 fR2 : Nat → Nat → Nat}
    (hv1 : ValidFlow r s (N + 1) H1 fL1 fR1)
    (hv2 : ValidFlow r s 1 H2 fL2 fR2)
    (hHle : ∀ x y, H2 (x, y) ≤ H1 (x, y))
    (hFLle : ∀ k j, fL2 k j ≤ fL1 k j)
    (hFRle : ∀ k i, fR2 k i ≤ fR1 k i) :
    ValidFlow r s N (fun p => H1 p - H2 p) (fun k j => fL1 k j - fL2 k j)
      (fun k i => fR1 k i - fR2 k i) := by
  obtain ⟨hall1, hs1, he1, hfL01, hfR01, hcL1, hcR1, hdL1, hdR1⟩ := hv1
  obtain ⟨_, hs2, he2, hfL02, hfR02, hcL2, hcR2, hdL2, hdR2⟩ := hv2
  have hLI_sub : ∀ t j, leftIn r s (fun p => H1 p - H2 p) t j =
      leftIn r s H1 t j - leftIn r s H2 t j ∧ leftIn r s H2 t j ≤ leftIn r s H1 t j := by
    intro t j; simp only [leftIn]; split_ifs <;> simp [hHle]
  have hLO_sub : ∀ t j, leftOut r s (fun p => H1 p - H2 p) t j =
      leftOut r s H1 t j - leftOut r s H2 t j ∧ leftOut r s H2 t j ≤ leftOut r s H1 t j := by
    intro t j; simp only [leftOut]; split_ifs <;> simp [hHle]
  have hRI_sub : ∀ t i, rightIn r s (fun p => H1 p - H2 p) t i =
      rightIn r s H1 t i - rightIn r s H2 t i ∧ rightIn r s H2 t i ≤ rightIn r s H1 t i := by
    intro t i; simp only [rightIn]; split_ifs <;> simp [hHle]
  have hRO_sub : ∀ t i, rightOut r s (fun p => H1 p - H2 p) t i =
      rightOut r s H1 t i - rightOut r s H2 t i ∧ rightOut r s H2 t i ≤ rightOut r s H1 t i := by
    intro t i; simp only [rightOut]; split_ifs <;> simp [hHle]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne
    dsimp only at hne
    apply hall1 x y
    omega
  · dsimp only; have := hHle 0 0; have := hHle 0 (r + s + 1 - 1); omega
  · dsimp only; have := hHle r r; have := hHle (r + 1) r; omega
  · intro j hj
    dsimp only; have := hfL01 j hj; have := hfL02 j hj; omega
  · intro i hi
    dsimp only; have := hfR01 i hi; have := hfR02 i hi; omega
  · intro t ht j hj
    dsimp only
    have h1 := hcL1 t ht j hj
    have h2 := hcL2 t ht j hj
    have hli := hLI_sub t j
    have hlo := hLO_sub t j
    have := hFLle t j
    have := hFLle (t + 1) j
    omega
  · intro t ht i hi
    dsimp only
    have h1 := hcR1 t ht i hi
    have h2 := hcR2 t ht i hi
    have hri := hRI_sub t i
    have hro := hRO_sub t i
    have := hFRle t i
    have := hFRle (t + 1) i
    omega
  · intro k hk1 hk2
    rw [sum_sub_eq _ _ _ (fun j _ => hFLle k j), hdL1 k hk1 hk2, hdL2 k hk1 hk2]
  · intro k hk1 hk2
    rw [sum_sub_eq _ _ _ (fun i _ => hFRle k i), hdR1 k hk1 hk2, hdR2 k hk1 hk2]

lemma validFlow_decompose {r s : Nat} (hr : 0 < r) (hs : 0 < s) :
    ∀ N H fL fR, ValidFlow r s N H fL fR →
      ∃ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths r s) ∧
        ∀ x y, H (x, y) = ∑ t : Fin N, pathH r s (W t) (x, y) := by
  intro N
  induction N with
  | zero =>
      intro H fL fR hv
      refine ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t, ?_⟩
      intro x y
      simp [validFlow_zero_eq_zero hr hs hv x y]
  | succ N ih =>
      intro H fL fR hv
      obtain ⟨w, hw, hHle, hFLle, hFRle⟩ := validFlow_peel_one hr hs hv
      have hvw := path_validFlow r s hr hs hw
      have hv' := validFlow_sub hv hvw hHle hFLle hFRle
      obtain ⟨W', hW'mem, hW'eq⟩ := ih _ _ _ hv'
      refine ⟨Fin.cons w W', ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ ?_ t
        · simpa using hw
        · intro i; simpa using hW'mem i
      · intro x y
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 := hW'eq x y
        have h2 := hHle x y
        omega

end PEqualNP.Outside.L_lib_2043

theorem PEqualNP.Outside.L_lib_2043 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ r s : Nat,
  let m := r+s+1
  let n := 2*m
  let b := 2*r+1
  let sites := (Finset.univ : Finset (Fin n))
  let singles := sites.filter (fun x => x.val = 0 ∨ x.val = b)
  let starts := sites.filter (fun x =>
    (0 < x.val ∧ x.val < b ∧ x.val % 2 = 1) ∨ (b < x.val ∧ x.val % 2 = 0))
  let layouts := (Finset.univ : Finset (Fin n → Fin n)).filter (fun mate =>
    (∀ x, mate (mate x) = x ∧ mate x ≠ x) ∧
    (∀ i j k l, i < j → j < k → k < l → mate i = k → mate j ≠ l) ∧
    ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
      2 ≤ (D ∩ singles).card + (starts.filter (fun x => ∃ y : Fin n,
        y.val = x.val+1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card)
  let pool := fun (N : Nat) (H : Nat × Nat → Nat) =>
    ∃ F : Fin N → (Fin n → Fin n), (∀ t, F t ∈ layouts) ∧
      ∀ x y : Nat, H (x,y) = (Finset.univ.filter (fun t : Fin N =>
        ∃ z : Fin n, z.val = 2*x ∧ (F t z).val = 2*y+1)).card
  ∀ (N : Nat) (H : Nat × Nat → Nat),
    pool N H ↔
    if r = 0 ∨ s = 0 then
      ∀ x y, H (x,y) = if x < m ∧ y = (if s = 0 then x else (x+m-1) % m) then N else 0
    else
      let allowed := fun x y : Nat =>
        (x = 0 ∧ (y = 0 ∨ y = m-1)) ∨
        (0 < x ∧ x ≤ r ∧ (y = x ∨ (r < y ∧ y < m))) ∨
        (r < x ∧ x < m ∧ (y+1 = x ∨ y < r))
      let leftIn := fun t j : Nat =>
        if j = 0 then (if t = 0 then H (0,0) else 0) else H (m-j,t)
      let leftOut := fun t j : Nat =>
        if j = s then (if t+1 = r then H (t+1,r) else 0) else H (t+1,m-j-1)
      let rightIn := fun t i : Nat =>
        if i = 0 then (if t = 0 then H (0,m-1) else 0) else H (i,m-t-1)
      let rightOut := fun t i : Nat =>
        if i = r then (if t+1 = s then H (m-t-1,r) else 0) else H (m-t-1,i)
      let prefixes := fun (size levels : Nat) (enter leave : Nat → Nat → Nat) =>
        ∀ k h, k ≤ size → h ≤ levels →
          (∑ t ∈ Finset.range k, leave t h) ≤ ∑ t ∈ Finset.range k, enter t h
      (∀ x y, H (x,y) ≠ 0 → allowed x y) ∧
      (∀ x < m, (∑ y ∈ Finset.range m, H (x,y)) = N) ∧
      (∀ y < m, (∑ x ∈ Finset.range m, H (x,y)) = N) ∧
      prefixes r s leftIn leftOut ∧ prefixes s r rightIn rightOut := by
  intro r s m n b sites singles starts layouts pool N H
  have hsingles : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1 := by
    intro x
    simp only [singles, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstarts : ∀ u : Fin n, u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0) := by
    intro u
    simp only [starts, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpool_iff : pool N H ↔
      ∃ W : Fin N → List Bool, (∀ t, W t ∈ PEqualNP.Outside.L_lib_2043.suffPaths r s) ∧
        ∀ x y, H (x, y) = ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.pathH r s (W t) (x, y) := by
    constructor
    · rintro ⟨F, hFlay, hFH⟩
      have hex : ∀ t : Fin N, ∃ w ∈ PEqualNP.Outside.L_lib_2043.suffPaths r s,
          PEqualNP.Outside.L_lib_2043.pathMate r s w = F t := by
        intro t
        have hm := hFlay t
        rw [PEqualNP.Outside.L_lib_2043.mem_filter_any] at hm
        rcases hm.2 with ⟨hinv, hnc, her⟩
        have her' : ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ F t x ∈ D) →
            2 ≤ (D ∩ singles).card + (PEqualNP.Outside.L_lib_2043.filterC starts
              (fun x => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
          intro D hDne hDcl
          have h2 := her D hDne hDcl
          refine le_trans h2 (Nat.add_le_add ?_ ?_)
          · exact le_of_eq (PEqualNP.Outside.L_lib_2043.card_eq_of_mem_iff fun x =>
              (PEqualNP.Outside.L_lib_2043.mem_inter_any _ D singles x).trans
                (PEqualNP.Outside.L_lib_2043.mem_inter_any _ D singles x).symm)
          · exact le_of_eq (PEqualNP.Outside.L_lib_2043.card_eq_of_mem_iff fun x => by
              rw [PEqualNP.Outside.L_lib_2043.mem_filter_any _ starts,
                PEqualNP.Outside.L_lib_2043.mem_filterC])
        exact PEqualNP.Outside.L_lib_2043.mate_surj singles starts hsingles hstarts (F t) hinv hnc her'
      refine ⟨fun t => Classical.choose (hex t), fun t => (Classical.choose_spec (hex t)).1, ?_⟩
      intro x y
      rw [hFH x y]
      have hcard :
          (@Finset.filter (Fin N) (fun t => ∃ z : Fin n, z.val = 2 * x ∧ (F t z).val = 2 * y + 1)
            (fun t => Classical.propDecidable _) Finset.univ).card =
          ∑ t : Fin N, @ite Nat (∃ z : Fin n, z.val = 2 * x ∧ (F t z).val = 2 * y + 1)
            (Classical.propDecidable _) 1 0 := by
        rw [Finset.card_filter]
      rw [hcard]
      apply Finset.sum_congr rfl
      intro t _
      have hspec := Classical.choose_spec (hex t)
      rw [PEqualNP.Outside.L_lib_2043.pathH_eq_mate_ind hspec.1 x y, hspec.2]
    · rintro ⟨W, hWmem, hWH⟩
      refine ⟨fun t => PEqualNP.Outside.L_lib_2043.pathMate r s (W t), ?_, ?_⟩
      · intro t
        rw [PEqualNP.Outside.L_lib_2043.mem_filter_any]
        refine ⟨PEqualNP.Outside.L_lib_2043.mem_univ_any _ _, ?_⟩
        have hv := PEqualNP.Outside.L_lib_2043.pathMate_valid (hWmem t) singles starts hsingles hstarts
        refine ⟨hv.1, hv.2.1, ?_⟩
        intro D hDne hDcl
        have h2 := hv.2.2 D hDne hDcl
        refine le_trans h2 (Nat.add_le_add ?_ ?_)
        · exact le_of_eq (PEqualNP.Outside.L_lib_2043.card_eq_of_mem_iff fun x =>
            (PEqualNP.Outside.L_lib_2043.mem_inter_any _ D singles x).trans
              (PEqualNP.Outside.L_lib_2043.mem_inter_any _ D singles x).symm)
        · exact le_of_eq (PEqualNP.Outside.L_lib_2043.card_eq_of_mem_iff fun x => by
            rw [PEqualNP.Outside.L_lib_2043.mem_filterC,
              PEqualNP.Outside.L_lib_2043.mem_filter_any _ starts])
      · intro x y
        rw [hWH x y]
        have hcard :
            (@Finset.filter (Fin N) (fun t => ∃ z : Fin n,
              z.val = 2 * x ∧ (PEqualNP.Outside.L_lib_2043.pathMate r s (W t) z).val = 2 * y + 1)
              (fun t => Classical.propDecidable _) Finset.univ).card =
            ∑ t : Fin N, @ite Nat (∃ z : Fin n,
              z.val = 2 * x ∧ (PEqualNP.Outside.L_lib_2043.pathMate r s (W t) z).val = 2 * y + 1)
              (Classical.propDecidable _) 1 0 := by
          rw [Finset.card_filter]
        rw [hcard]
        apply Finset.sum_congr rfl
        intro t _
        exact PEqualNP.Outside.L_lib_2043.pathH_eq_mate_ind (hWmem t) x y
  rw [hpool_iff]
  by_cases hdeg : r = 0 ∨ s = 0
  · rw [PEqualNP.Outside.L_lib_2043.ite_t hdeg]
    rcases hdeg with rfl | rfl
    · constructor
      · rintro ⟨W, hWmem, hWH⟩ x y
        rw [hWH x y]
        have hsum : (∑ t : Fin N, PEqualNP.Outside.L_lib_2043.pathH 0 s (W t) (x, y)) =
            ∑ _t : Fin N, if x < s + 1 ∧ y = (x + s) % (s + 1) then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [PEqualNP.Outside.L_lib_2043.mem_suffPaths_zero_left.mp (hWmem t),
            PEqualNP.Outside.L_lib_2043.pathH_zero_left]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hs0 : s = 0
        · subst hs0
          by_cases hc : x < 1 ∧ y = 0
          · rcases hc with ⟨hx, rfl⟩
            rw [Nat.lt_one_iff.mp hx]; simp [m]
          · simp only [m, Nat.zero_add, Nat.add_zero, Nat.mod_one, ↓reduceIte]
            by_cases hcond : x < 1 ∧ y = x
            · exfalso; exact hc ⟨hcond.1, hcond.2.trans (Nat.lt_one_iff.mp hcond.1)⟩
            · rw [PEqualNP.Outside.L_lib_2043.ite_f hc, PEqualNP.Outside.L_lib_2043.ite_f hcond, mul_zero]
        · by_cases hc : x < s + 1 ∧ y = (x + s) % (s + 1)
          · simp [m, hs0, hc]
          · simp only [m, Nat.zero_add, hs0, ↓reduceIte]
            rw [← Nat.add_assoc, Nat.add_sub_cancel, PEqualNP.Outside.L_lib_2043.ite_f hc,
              PEqualNP.Outside.L_lib_2043.ite_f hc, mul_zero]
      · intro hH
        refine ⟨fun _ => List.replicate s false,
          fun _ => PEqualNP.Outside.L_lib_2043.mem_suffPaths_zero_left.mpr rfl, ?_⟩
        intro x y
        rw [hH x y]
        simp only [PEqualNP.Outside.L_lib_2043.pathH_zero_left, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        by_cases hs0 : s = 0
        · subst hs0
          by_cases hc : x < 1 ∧ y = x
          · rcases hc with ⟨hx, rfl⟩
            rw [Nat.lt_one_iff.mp hx]; simp [m]
          · simp only [m, Nat.zero_add, Nat.add_zero, Nat.mod_one, ↓reduceIte]
            have hc0 : ¬ (x < 1 ∧ y = 0) := fun h => hc ⟨h.1, h.2.trans (Nat.lt_one_iff.mp h.1).symm⟩
            rw [PEqualNP.Outside.L_lib_2043.ite_f hc, PEqualNP.Outside.L_lib_2043.ite_f hc0, mul_zero]
        · by_cases hc : x < s + 1 ∧ y = (x + s) % (s + 1)
          · simp [m, hs0, hc]
          · simp only [m, Nat.zero_add, hs0, ↓reduceIte]
            rw [← Nat.add_assoc, Nat.add_sub_cancel, PEqualNP.Outside.L_lib_2043.ite_f hc,
              PEqualNP.Outside.L_lib_2043.ite_f hc, mul_zero]
    · constructor
      · rintro ⟨W, hWmem, hWH⟩ x y
        rw [hWH x y]
        have hsum : (∑ t : Fin N, PEqualNP.Outside.L_lib_2043.pathH r 0 (W t) (x, y)) =
            ∑ _t : Fin N, if x < r + 1 ∧ y = x then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t _
          rw [PEqualNP.Outside.L_lib_2043.mem_suffPaths_zero_right.mp (hWmem t),
            PEqualNP.Outside.L_lib_2043.pathH_zero_right]
        rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        by_cases hc : x < r + 1 ∧ y = x
        · simp [m, hc]
        · simp only [m, Nat.add_zero, ↓reduceIte]
          rw [PEqualNP.Outside.L_lib_2043.ite_f hc, PEqualNP.Outside.L_lib_2043.ite_f hc, mul_zero]
      · intro hH
        refine ⟨fun _ => List.replicate r true,
          fun _ => PEqualNP.Outside.L_lib_2043.mem_suffPaths_zero_right.mpr rfl, ?_⟩
        intro x y
        rw [hH x y]
        simp only [PEqualNP.Outside.L_lib_2043.pathH_zero_right, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        by_cases hc : x < r + 1 ∧ y = x
        · simp [m, hc]
        · simp only [m, Nat.add_zero, ↓reduceIte]
          rw [PEqualNP.Outside.L_lib_2043.ite_f hc, PEqualNP.Outside.L_lib_2043.ite_f hc, mul_zero]
  · rw [PEqualNP.Outside.L_lib_2043.ite_f hdeg]
    have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hdeg (Or.inl h))
    have hs : 0 < s := Nat.pos_of_ne_zero (fun h => hdeg (Or.inr h))
    constructor
    · rintro ⟨W, hWmem, hWH⟩
      have hvf : ∀ t : Fin N, PEqualNP.Outside.L_lib_2043.ValidFlow r s 1
          (PEqualNP.Outside.L_lib_2043.pathH r s (W t))
          (PEqualNP.Outside.L_lib_2043.pathFL r s (W t))
          (PEqualNP.Outside.L_lib_2043.pathFR r s (W t)) :=
        fun t => PEqualNP.Outside.L_lib_2043.path_validFlow r s hr hs (hWmem t)
      let fL := fun k j => ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.pathFL r s (W t) k j
      let fR := fun k i => ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.pathFR r s (W t) k i
      have hLI : ∀ a j, PEqualNP.Outside.L_lib_2043.leftIn r s H a j =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.leftIn r s
            (PEqualNP.Outside.L_lib_2043.pathH r s (W t)) a j := by
        intro a j
        simp only [PEqualNP.Outside.L_lib_2043.leftIn]
        split_ifs
        · exact hWH 0 0
        · simp
        · exact hWH (r + s + 1 - j) a
      have hLO : ∀ a j, PEqualNP.Outside.L_lib_2043.leftOut r s H a j =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.leftOut r s
            (PEqualNP.Outside.L_lib_2043.pathH r s (W t)) a j := by
        intro a j
        simp only [PEqualNP.Outside.L_lib_2043.leftOut]
        split_ifs
        · exact hWH (a + 1) r
        · simp
        · exact hWH (a + 1) (r + s + 1 - j - 1)
      have hRI : ∀ a i, PEqualNP.Outside.L_lib_2043.rightIn r s H a i =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.rightIn r s
            (PEqualNP.Outside.L_lib_2043.pathH r s (W t)) a i := by
        intro a i
        simp only [PEqualNP.Outside.L_lib_2043.rightIn]
        split_ifs
        · exact hWH 0 (r + s + 1 - 1)
        · simp
        · exact hWH i (r + s + 1 - a - 1)
      have hRO : ∀ a i, PEqualNP.Outside.L_lib_2043.rightOut r s H a i =
          ∑ t : Fin N, PEqualNP.Outside.L_lib_2043.rightOut r s
            (PEqualNP.Outside.L_lib_2043.pathH r s (W t)) a i := by
        intro a i
        simp only [PEqualNP.Outside.L_lib_2043.rightOut]
        split_ifs
        · exact hWH (r + s + 1 - a - 1) r
        · simp
        · exact hWH (r + s + 1 - a - 1) i
      have hconsL : ∀ a < r, ∀ j ≤ s,
          fL (a + 1) j + PEqualNP.Outside.L_lib_2043.leftOut r s H a j =
          fL a j + PEqualNP.Outside.L_lib_2043.leftIn r s H a j := by
        intro a ha j hj
        dsimp only [fL]
        rw [hLO, hLI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _; exact (hvf t).2.2.2.2.2.1 a ha j hj
      have hconsR : ∀ a < s, ∀ i ≤ r,
          fR (a + 1) i + PEqualNP.Outside.L_lib_2043.rightOut r s H a i =
          fR a i + PEqualNP.Outside.L_lib_2043.rightIn r s H a i := by
        intro a ha i hi
        dsimp only [fR]
        rw [hRO, hRI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _; exact (hvf t).2.2.2.2.2.2.1 a ha i hi
      have hfL0 : ∀ j ≤ s, fL 0 j = 0 := fun j hj => by
        dsimp only [fL]
        apply Finset.sum_eq_zero; intro t _; exact ((hvf t).2.2.2.1 j hj).1
      have hfR0 : ∀ i ≤ r, fR 0 i = 0 := fun i hi => by
        dsimp only [fR]
        apply Finset.sum_eq_zero; intro t _; exact ((hvf t).2.2.2.2.1 i hi).1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x y hne
        rw [hWH x y] at hne
        have ⟨t, _, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact (hvf t).1 x y htne
      · intro x hx
        simp only [hWH]
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin N,
            (∑ y ∈ Finset.range m, PEqualNP.Outside.L_lib_2043.pathH r s (W t) (x, y)) = 1 :=
          fun t => (PEqualNP.Outside.L_lib_2043.pathH_row_col_sums r s (hWmem t)).1 x hx
        simp [h1]
      · intro y hy
        simp only [hWH]
        rw [Finset.sum_comm]
        have h1 : ∀ t : Fin N,
            (∑ x ∈ Finset.range m, PEqualNP.Outside.L_lib_2043.pathH r s (W t) (x, y)) = 1 :=
          fun t => (PEqualNP.Outside.L_lib_2043.pathH_row_col_sums r s (hWmem t)).2 y hy
        simp [h1]
      · intro k h hk hh
        have hsum := PEqualNP.Outside.L_lib_2043.sum_leftIn_prefix_le hfL0 hconsL k h hk hh
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (h = s) (Classical.propDecidable _)
              (@ite Nat (t + 1 = r) (Classical.propDecidable _) (H (t + 1, r)) 0)
              (H (t + 1, m - h - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftOut r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.leftOut, m]
          by_cases h1 : h = s <;> by_cases h2 : t + 1 = r <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (h = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, 0)) 0)
              (H (m - h, t))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftIn r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.leftIn, m]
          by_cases h1 : h = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only
        rw [hEqL, hEqR]
        exact hsum ▸ Nat.le_add_left _ _
      · intro k h hk hh
        have hsum := PEqualNP.Outside.L_lib_2043.sum_rightIn_prefix_le hfR0 hconsR k h hk hh
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (h = r) (Classical.propDecidable _)
              (@ite Nat (t + 1 = s) (Classical.propDecidable _) (H (m - t - 1, r)) 0)
              (H (m - t - 1, h))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightOut r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.rightOut, m]
          by_cases h1 : h = r <;> by_cases h2 : t + 1 = s <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (h = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, m - 1)) 0)
              (H (h, m - t - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightIn r s H t h := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.rightIn, m]
          by_cases h1 : h = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only
        rw [hEqL, hEqR]
        exact hsum ▸ Nat.le_add_left _ _
    · rintro ⟨hall, hrow, hcol, hprefL, hprefR⟩
      have hprefL' : ∀ k j, k ≤ r → j ≤ s →
          (∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftOut r s H t j) ≤
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftIn r s H t j := by
        intro k j hk hj
        have h := hprefL k j hk hj
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (j = s) (Classical.propDecidable _)
              (@ite Nat (t + 1 = r) (Classical.propDecidable _) (H (t + 1, r)) 0)
              (H (t + 1, m - j - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftOut r s H t j := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.leftOut, m]
          by_cases h1 : j = s <;> by_cases h2 : t + 1 = r <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (j = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, 0)) 0)
              (H (m - j, t))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.leftIn r s H t j := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.leftIn, m]
          by_cases h1 : j = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only at h
        rwa [hEqL, hEqR] at h
      have hprefR' : ∀ k i, k ≤ s → i ≤ r →
          (∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightOut r s H t i) ≤
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightIn r s H t i := by
        intro k i hk hi
        have h := hprefR k i hk hi
        have hEqL : (∑ t ∈ Finset.range k,
            @ite Nat (i = r) (Classical.propDecidable _)
              (@ite Nat (t + 1 = s) (Classical.propDecidable _) (H (m - t - 1, r)) 0)
              (H (m - t - 1, i))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightOut r s H t i := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.rightOut, m]
          by_cases h1 : i = r <;> by_cases h2 : t + 1 = s <;> simp [h1, h2]
        have hEqR : (∑ t ∈ Finset.range k,
            @ite Nat (i = 0) (Classical.propDecidable _)
              (@ite Nat (t = 0) (Classical.propDecidable _) (H (0, m - 1)) 0)
              (H (i, m - t - 1))) =
            ∑ t ∈ Finset.range k, PEqualNP.Outside.L_lib_2043.rightIn r s H t i := by
          apply Finset.sum_congr rfl
          intro t _; dsimp only [PEqualNP.Outside.L_lib_2043.rightIn, m]
          by_cases h1 : i = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]
        dsimp only at h
        rwa [hEqL, hEqR] at h
      have hv := PEqualNP.Outside.L_lib_2043.rhs_to_validFlow hr hs H hall hrow hcol hprefL' hprefR'
      exact PEqualNP.Outside.L_lib_2043.validFlow_decompose hr hs N H _ _ hv
