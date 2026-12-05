import Mathlib

namespace PEqualNP.Outside.L_lib_2049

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

lemma pathPairs_injective (r s : Nat) :
    ∀ (w1 w2 : List Bool) (i j x : Nat),
      i ≤ r → j ≤ s →
      w1 ∈ suffPaths (r - i) (s - j) →
      w2 ∈ suffPaths (r - i) (s - j) →
      (x ≤ 2 * i ∨ 2 * (r + s + 1) - 2 * j ≤ x) →
      (∀ z, z ∈ flatPairs (pathPairs r s i j x w1) →
        lookupPair (pathPairs r s i j x w1) z = lookupPair (pathPairs r s i j x w2) z) →
      w1 = w2
  | [], [], _, _, _, _, _, _, _, _, _ => rfl
  | [], true :: _, i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_nil.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, _⟩
      omega
  | [], false :: _, i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_nil.mp hw1 with ⟨_, h1⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, _⟩
      omega
  | true :: _, [], i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_nil.mp hw2 with ⟨h2, _⟩
      omega
  | false :: _, [], i, j, _, hi, hj, hw1, hw2, _, _ => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_nil.mp hw2 with ⟨h2, _⟩
      omega
  | true :: tl1, false :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, _⟩
      have hxmem : x ∈ flatPairs (pathPairs r s i j x (true :: tl1)) := by
        simp [pathPairs, flatPairs]
      have hEqx := heq x hxmem
      simp only [pathPairs, lookupPair, ↓reduceIte] at hEqx
      omega
  | false :: tl1, true :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, _⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, _⟩
      have hxmem : x ∈ flatPairs (pathPairs r s i j x (false :: tl1)) := by
        simp [pathPairs, flatPairs]
      have hEqx := heq x hxmem
      simp only [pathPairs, lookupPair, ↓reduceIte] at hEqx
      omega
  | true :: tl1, true :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_true.mp hw1 with ⟨h1, htl1⟩
      rcases mem_suffPaths_cons_true.mp hw2 with ⟨h2, htl2⟩
      have hi' : i + 1 ≤ r := by omega
      have hsub : r - (i + 1) = r - i - 1 := by omega
      rw [← hsub] at htl1 htl2
      congr 1
      apply pathPairs_injective r s tl1 tl2 (i + 1) j (2 * (i + 1)) hi' hj htl1 htl2 (Or.inl le_rfl)
      intro z hz
      have hz1 : z ∈ flatPairs (pathPairs r s i j x (true :: tl1)) := by
        simp [pathPairs, flatPairs, hz]
      have hEqz := heq z hz1
      rw [mem_flatPairs_pathPairs r s tl1 (i + 1) j (2 * (i + 1)) z hi' hj htl1] at hz
      have hzx : z ≠ x := by omega
      have hzy : z ≠ 2 * i + 1 := by omega
      simp only [pathPairs, lookupPair, hzx, hzy, ↓reduceIte] at hEqz
      exact hEqz
  | false :: tl1, false :: tl2, i, j, x, hi, hj, hw1, hw2, hx, heq => by
      rcases mem_suffPaths_cons_false.mp hw1 with ⟨h1, htl1⟩
      rcases mem_suffPaths_cons_false.mp hw2 with ⟨h2, htl2⟩
      have hj' : j + 1 ≤ s := by omega
      have hsub : s - (j + 1) = s - j - 1 := by omega
      rw [← hsub] at htl1 htl2
      congr 1
      apply pathPairs_injective r s tl1 tl2 i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) hi hj' htl1 htl2 (Or.inr le_rfl)
      intro z hz
      have hz1 : z ∈ flatPairs (pathPairs r s i j x (false :: tl1)) := by
        simp [pathPairs, flatPairs, hz]
      have hEqz := heq z hz1
      rw [mem_flatPairs_pathPairs r s tl1 i (j + 1)
        (2 * (r + s + 1) - 2 * (j + 1)) z hi hj' htl1] at hz
      have hzx : z ≠ x := by omega
      have hzy : z ≠ 2 * (r + s + 1) - 2 * j - 1 := by omega
      simp only [pathPairs, lookupPair, hzx, hzy, ↓reduceIte] at hEqz
      exact hEqz

lemma pathMate_inj {r s : Nat} {w1 w2 : List Bool}
    (hw1 : w1 ∈ suffPaths r s) (hw2 : w2 ∈ suffPaths r s)
    (heq : pathMate r s w1 = pathMate r s w2) : w1 = w2 := by
  have hw1' : w1 ∈ suffPaths (r - 0) (s - 0) := by simpa using hw1
  have hw2' : w2 ∈ suffPaths (r - 0) (s - 0) := by simpa using hw2
  apply pathPairs_injective r s w1 w2 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw1' hw2' (Or.inl le_rfl)
  intro z hz
  rw [mem_flatPairs_pathPairs r s w1 0 0 0 z (Nat.zero_le _) (Nat.zero_le _) hw1'] at hz
  have hzlt : z < 2 * (r + s + 1) := by omega
  have h := congrArg (fun f => (f ⟨z, hzlt⟩).val) heq
  rwa [pathMate_val hw1, pathMate_val hw2] at h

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


def initFn {d : Nat} (f : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun k => f ⟨k.val, by omega⟩

def snocFn {d : Nat} (f : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  fun k => if h : k.val < d then f ⟨k.val, h⟩ else b

lemma initFn_snocFn {d : Nat} (f : Fin d → Bool) (b : Bool) :
    initFn (snocFn f b) = f := by
  funext k
  simp [initFn, snocFn, k.isLt]

lemma snocFn_last {d : Nat} (f : Fin d → Bool) (b : Bool) :
    snocFn f b ⟨d, by omega⟩ = b := by
  simp [snocFn]

lemma snocFn_initFn {d : Nat} (g : Fin (d + 1) → Bool) :
    snocFn (initFn g) (g ⟨d, by omega⟩) = g := by
  funext k
  dsimp only [snocFn, initFn]
  split_ifs with h
  · rfl
  · congr 1; apply Fin.ext; dsimp only; omega

def pref (L k : Nat) (hk : k ≤ L) (f : Fin L → Bool) : Fin k → Bool :=
  fun a => f ⟨a.val, by omega⟩

def prefState : ∀ d, (Fin d → Bool) → Nat × Nat × Bool
  | 0, _ => (0, 0, true)
  | d + 1, f =>
      let st := prefState d (initFn f)
      if f ⟨d, by omega⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false)

lemma prefState_pref_congr {L k1 k2 : Nat} (hk1 : k1 ≤ L) (hk2 : k2 ≤ L) (hEq : k1 = k2)
    (f : Fin L → Bool) :
    prefState k1 (pref L k1 hk1 f) = prefState k2 (pref L k2 hk2 f) := by
  subst hEq; rfl

lemma prefState_sum : ∀ d (f : Fin d → Bool),
    (prefState d f).1 + (prefState d f).2.1 = d
  | 0, _ => rfl
  | d + 1, f => by
      have ih := prefState_sum d (initFn f)
      simp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp <;> omega

lemma prefState_pos {d : Nat} (hd : 0 < d) (f : Fin d → Bool) :
    ((prefState d f).2.2 = true → 0 < (prefState d f).1) ∧
    ((prefState d f).2.2 = false → 0 < (prefState d f).2.1) := by
  cases d with
  | zero => omega
  | succ d =>
      simp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp

lemma prefState_mono {L : Nat} : ∀ (k : Nat) (hk : k ≤ L) (f : Fin L → Bool),
    (prefState k (pref L k hk f)).1 ≤ (prefState L f).1 ∧
    (prefState k (pref L k hk f)).2.1 ≤ (prefState L f).2.1 := by
  intro k hk f
  have hgen : ∀ n (hkn : k + n ≤ L),
      (prefState k (pref L k hk f)).1 ≤ (prefState (k + n) (pref L (k + n) hkn f)).1 ∧
      (prefState k (pref L k hk f)).2.1 ≤ (prefState (k + n) (pref L (k + n) hkn f)).2.1 := by
    intro n
    induction n with
    | zero => intro _; exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
        intro hkn
        have h1 := ih (by omega)
        have hcongr := prefState_pref_congr (L := L) hkn (show k + n + 1 ≤ L by omega) (by omega) f
        rw [hcongr]
        have hstep : prefState (k + n + 1) (pref L (k + n + 1) (by omega) f) =
            let st := prefState (k + n) (pref L (k + n) (by omega) f)
            if f ⟨k + n, by omega⟩ then (st.1 + 1, st.2.1, true)
            else (st.1, st.2.1 + 1, false) := rfl
        rw [hstep]
        cases f ⟨k + n, by omega⟩ <;> simp <;> omega
  have h := hgen (L - k) (by omega)
  have hEq : k + (L - k) = L := by omega
  have hst : prefState (k + (L - k)) (pref L (k + (L - k)) (by omega) f) = prefState L f :=
    prefState_pref_congr (by omega) le_rfl hEq f
  rw [hst] at h
  exact h

def toListTail (L : Nat) (f : Fin L → Bool) : ∀ n, n ≤ L → List Bool
  | 0, _ => []
  | n + 1, hn => f ⟨L - (n + 1), by omega⟩ :: toListTail L f n (by omega)

def toList {L : Nat} (f : Fin L → Bool) : List Bool :=
  toListTail L f L le_rfl

lemma toListTail_length (L : Nat) (f : Fin L → Bool) : ∀ n (hn : n ≤ L),
    (toListTail L f n hn).length = n
  | 0, _ => rfl
  | n + 1, hn => by simp [toListTail, toListTail_length L f n (by omega)]

lemma toListTail_get (L : Nat) (f : Fin L → Bool) : ∀ n (hn : n ≤ L) (a : Nat) (ha : a < n),
    (toListTail L f n hn)[a]'(by rw [toListTail_length]; exact ha) = f ⟨L - n + a, by omega⟩
  | 0, _, _, ha => by omega
  | n + 1, hn, 0, _ => by
      simp only [toListTail, List.getElem_cons_zero]
      rfl
  | n + 1, hn, a + 1, ha => by
      simp only [toListTail, List.getElem_cons_succ]
      rw [toListTail_get L f n (by omega) a (by omega)]
      congr 1; apply Fin.ext; dsimp only; omega

lemma toList_inj {L : Nat} {f1 f2 : Fin L → Bool} (h : toList f1 = toList f2) : f1 = f2 := by
  funext k
  have h1 := toListTail_get L f1 L le_rfl k.val k.isLt
  have h2 := toListTail_get L f2 L le_rfl k.val k.isLt
  have heq : (toList f1)[k.val]'(by rw [toList, toListTail_length]; exact k.isLt) =
      (toList f2)[k.val]'(by rw [toList, toListTail_length]; exact k.isLt) := by
    simp [h]
  change (toListTail L f1 L le_rfl)[k.val]'(by rw [toListTail_length]; exact k.isLt) =
      (toListTail L f2 L le_rfl)[k.val]'(by rw [toListTail_length]; exact k.isLt) at heq
  rw [h1, h2] at heq
  have h1' : f1 ⟨L - L + k.val, by omega⟩ = f1 k := by
    congr 1; apply Fin.ext; dsimp only; omega
  have h2' : f2 ⟨L - L + k.val, by omega⟩ = f2 k := by
    congr 1; apply Fin.ext; dsimp only; omega
  rw [h1', h2'] at heq
  exact heq

lemma toList_surj {L : Nat} (w : List Bool) (hw : w.length = L) :
    ∃ f : Fin L → Bool, toList f = w := by
  refine ⟨fun k => w[k.val]'(by omega), ?_⟩
  apply List.ext_getElem
  · rw [toList, toListTail_length, hw]
  · intro a h1 h2
    have hlt : a < L := by rw [← hw]; exact h2
    have hg := toListTail_get L (fun k : Fin L => w[k.val]'(by omega)) L le_rfl a hlt
    change (toListTail L (fun k : Fin L => w[k.val]'(by omega)) L le_rfl)[a]'(by
      rw [toListTail_length]; exact hlt) = _
    rw [hg]
    dsimp only; congr 1; omega

lemma suffPaths_length {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s) :
    w.length = r + s := by
  induction w generalizing r s with
  | nil => rcases mem_suffPaths_nil.mp hw with ⟨rfl, rfl⟩; rfl
  | cons b tl ih =>
      cases b with
      | true =>
          rcases mem_suffPaths_cons_true.mp hw with ⟨hr, htl⟩
          have := ih htl; simp; omega
      | false =>
          rcases mem_suffPaths_cons_false.mp hw with ⟨hs, htl⟩
          have := ih htl; simp; omega

lemma toListTail_mem_suffPaths_iff {r s : Nat} (f : Fin (r + s) → Bool) :
    ∀ n (hn : n ≤ r + s) (a b : Nat),
      toListTail (r + s) f n hn ∈ suffPaths a b ↔
        (prefState (r + s) f).1 = (prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f)).1 + a ∧
        (prefState (r + s) f).2.1 = (prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f)).2.1 + b := by
  intro n
  induction n with
  | zero =>
      intro hn a b
      simp only [toListTail, mem_suffPaths_nil, Nat.sub_zero]
      have hpf : pref (r + s) (r + s) (by omega) f = f := rfl
      rw [hpf]
      omega
  | succ n ih =>
      intro hn a b
      have hidx : r + s - n = (r + s - (n + 1)) + 1 := by omega
      have hst_step : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
          let st := prefState (r + s - (n + 1)) (pref (r + s) (r + s - (n + 1)) (by omega) f)
          if f ⟨r + s - (n + 1), by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := by
        have h1 : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
            prefState ((r + s - (n + 1)) + 1) (pref (r + s) ((r + s - (n + 1)) + 1) (by omega) f) :=
          prefState_pref_congr (by omega) (by omega) hidx f
        rw [h1]
        rfl
      have hmono := prefState_mono (r + s - n) (by omega) f
      simp only [toListTail]
      cases hb : f ⟨r + s - (n + 1), by omega⟩ with
      | true =>
          rw [mem_suffPaths_cons_true, ih (by omega) (a - 1) b]
          rw [hst_step, hb] at hmono ⊢
          simp only [↓reduceIte] at hmono ⊢
          omega
      | false =>
          rw [mem_suffPaths_cons_false, ih (by omega) a (b - 1)]
          rw [hst_step, hb] at hmono ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hmono ⊢
          omega

lemma toList_mem_suffPaths_iff {r s : Nat} (f : Fin (r + s) → Bool) :
    toList f ∈ suffPaths r s ↔ (prefState (r + s) f).1 = r := by
  have h := toListTail_mem_suffPaths_iff f (r + s) le_rfl r s
  have h0 : prefState (r + s - (r + s)) (pref (r + s) (r + s - (r + s)) (by omega) f) = (0, 0, true) :=
    prefState_pref_congr (by omega) (Nat.zero_le _) (Nat.sub_self _) f
  rw [h0] at h
  have hsum := prefState_sum (r + s) f
  change toListTail (r + s) f (r + s) le_rfl ∈ suffPaths r s ↔ _
  rw [h]
  simp only [Nat.zero_add]
  omega

def stepPair (r s d : Nat) (f : Fin (d + 1) → Bool) : Nat × Nat :=
  let st := prefState d (initFn f)
  if f ⟨d, by omega⟩ then (curX r s st.1 st.2.1 st.2.2, st.1)
  else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1)

def endPair (r s : Nat) (f : Fin (r + s) → Bool) : Nat × Nat :=
  let st := prefState (r + s) f
  (curX r s st.1 st.2.1 st.2.2, r)

lemma stepPair_pref (r s : Nat) (f : Fin (r + s) → Bool) (k : Nat) (hk : k < r + s) :
    stepPair r s k (pref (r + s) (k + 1) (by omega) f) =
      let st := prefState k (pref (r + s) k (by omega) f)
      if f ⟨k, hk⟩ then (curX r s st.1 st.2.1 st.2.2, st.1)
      else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1) := rfl

lemma stepPair_pref_fin (r s : Nat) (f : Fin (r + s) → Bool) (k : Fin (r + s)) :
    stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) =
      let st := prefState k.val (pref (r + s) k.val (by omega) f)
      if f k then (curX r s st.1 st.2.1 st.2.2, st.1)
      else (curX r s st.1 st.2.1 st.2.2, r + s - st.2.1) := rfl

lemma pathH_aux_toListTail (r s : Nat) (f : Fin (r + s) → Bool) (p : Nat × Nat) :
    ∀ n (hn : n ≤ r + s),
      let k := r + s - n
      let st := prefState k (pref (r + s) k (by omega) f)
      pathH_aux r s st.1 st.2.1 st.2.2 (toListTail (r + s) f n hn) p =
        (∑ j ∈ Finset.Ico k (r + s),
          if hj : j < r + s then
            (if p = stepPair r s j (pref (r + s) (j + 1) (by omega) f) then 1 else 0)
          else 0) +
        (if p = endPair r s f then 1 else 0) := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, zero_add, toListTail, pathH_aux]
      have hpf : pref (r + s) (r + s) (by omega) f = f := rfl
      rw [hpf]
      rfl
  | succ n ih =>
      intro hn
      have hih := ih (by omega)
      have hidx : r + s - n = (r + s - (n + 1)) + 1 := by omega
      have hst_next : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
          let st := prefState (r + s - (n + 1)) (pref (r + s) (r + s - (n + 1)) (by omega) f)
          if f ⟨r + s - (n + 1), by omega⟩ then (st.1 + 1, st.2.1, true)
          else (st.1, st.2.1 + 1, false) := by
        have h1 : prefState (r + s - n) (pref (r + s) (r + s - n) (by omega) f) =
            prefState ((r + s - (n + 1)) + 1) (pref (r + s) ((r + s - (n + 1)) + 1) (by omega) f) :=
          prefState_pref_congr (by omega) (by omega) hidx f
        rw [h1]; rfl
      dsimp only at hih ⊢
      rw [Finset.sum_eq_sum_Ico_succ_bot (show r + s - (n + 1) < r + s by omega)]
      simp only [show r + s - (n + 1) < r + s by omega, ↓reduceDIte]
      have hIco : Finset.Ico (r + s - (n + 1) + 1) (r + s) = Finset.Ico (r + s - n) (r + s) := by
        congr 1; omega
      rw [hIco]
      simp only [toListTail]
      rw [stepPair_pref r s f (r + s - (n + 1)) (by omega)]
      dsimp only
      cases hb : f ⟨r + s - (n + 1), by omega⟩ with
      | true =>
          simp only [pathH_aux, ↓reduceIte]
          rw [hst_next, hb] at hih
          simp only [↓reduceIte] at hih
          rw [hih, add_assoc]
      | false =>
          simp only [pathH_aux, Bool.false_eq_true, ↓reduceIte]
          rw [hst_next, hb] at hih
          simp only [Bool.false_eq_true, ↓reduceIte] at hih
          rw [hih, add_assoc]

lemma pathH_toList_eq_sum (r s : Nat) (f : Fin (r + s) → Bool) (p : Nat × Nat) :
    pathH r s (toList f) p =
      (∑ k : Fin (r + s),
        if p = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) +
      (if p = endPair r s f then 1 else 0) := by
  have h := pathH_aux_toListTail r s f p (r + s) le_rfl
  dsimp only at h
  have h0 : prefState (r + s - (r + s)) (pref (r + s) (r + s - (r + s)) (by omega) f) = (0, 0, true) :=
    prefState_pref_congr (by omega) (Nat.zero_le _) (Nat.sub_self _) f
  rw [h0, Nat.sub_self] at h
  change pathH_aux r s 0 0 true (toListTail (r + s) f (r + s) le_rfl) p = _
  rw [h]
  congr 1
  symm
  apply Finset.sum_bij (fun (k : Fin (r + s)) _ => k.val)
  · intro k _; simp [k.isLt]
  · intro k1 _ k2 _ hEq; exact Fin.ext hEq
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨⟨j, hj.2⟩, Finset.mem_univ _, rfl⟩
  · intro k _; simp [k.isLt]

lemma stepPair_bounds {r s : Nat} (_hr : 0 < r) (_hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) (k : Fin (r + s)) :
    let st := prefState k.val (pref (r + s) k.val (by omega) f)
    st.1 ≤ r ∧ st.2.1 ≤ s ∧
    (f k = true → st.1 < r) ∧ (f k = false → st.2.1 < s) := by
  have hsum := prefState_sum (r + s) f
  have hmono := prefState_mono k.val (by omega) f
  have hmono1 := prefState_mono (k.val + 1) (by omega) f
  have hstep : prefState (k.val + 1) (pref (r + s) (k.val + 1) (by omega) f) =
      let st := prefState k.val (pref (r + s) k.val (by omega) f)
      if f k then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  rw [hstep] at hmono1
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro ht; rw [ht] at hmono1; simp only [↓reduceIte] at hmono1; omega
  · intro hfl; rw [hfl] at hmono1; simp only [Bool.false_eq_true, ↓reduceIte] at hmono1; omega

lemma pathH_toList_zero_zero {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (0, 0) = if f ⟨0, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (0, 0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + s))]
  · rw [stepPair_pref r s f 0 (by omega)]
    dsimp only [prefState]
    cases f ⟨0, by omega⟩
    · simp [curX, show 0 ≠ r + s by omega]
    · simp [curX]
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
    have hpos := prefState_pos hkpos (pref (r + s) k.val (by omega) f)
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_zero_end {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (0, r + s) = if f ⟨0, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (0, r + s) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (r + s))]
  · rw [stepPair_pref r s f 0 (by omega)]
    dsimp only [prefState]
    cases f ⟨0, by omega⟩
    · simp [curX]
    · simp [curX]; omega
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
    have hpos := prefState_pos hkpos (pref (r + s) k.val (by omega) f)
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
    · have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
      · have := hpos.2 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
      · have := hpos.1 hisL; rw [hisL] at hp; simp only [curX] at hp; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_end_L {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (r, r) = if (prefState (r + s) f).2.2 = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hzero : (∑ k : Fin (r + s),
      if (r, r) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have := Prod.mk.inj hEq; have := hbd.2.2.2 hfk; omega
    · have := Prod.mk.inj hEq; have := hbd.2.2.1 hfk; omega
  rw [hzero, zero_add]
  have hsum := prefState_sum (r + s) f
  simp only [endPair, Prod.mk.injEq]
  cases hisL : (prefState (r + s) f).2.2
  · simp [curX, show r ≠ r + s + 1 - (prefState (r + s) f).2.1 by omega]
  · simp [curX, hf]

lemma pathH_toList_end_R {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r) :
    pathH r s (toList f) (r + 1, r) = if (prefState (r + s) f).2.2 = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hzero : (∑ k : Fin (r + s),
      if (r + 1, r) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have := Prod.mk.inj hEq; have := hbd.2.2.2 hfk; omega
    · have := Prod.mk.inj hEq; have := hbd.2.2.1 hfk; omega
  rw [hzero, zero_add]
  have hsum := prefState_sum (r + s) f
  simp only [endPair, Prod.mk.injEq]
  cases hisL : (prefState (r + s) f).2.2
  · simp [curX, show r + 1 = r + s + 1 - (prefState (r + s) f).2.1 by omega]
  · simp [curX, hf]

lemma pathH_toList_leftOut {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {t j : Nat} (ht : t < r) (hj : j < s) :
    pathH r s (toList f) (t + 1, r + s - j) =
      if prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f) = (t + 1, j, true) ∧
          f ⟨t + 1 + j, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (t + 1, r + s - j) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨t + 1 + j, by omega⟩ : Fin (r + s))]
  · have hbd := stepPair_bounds hr hs hf ⟨t + 1 + j, by omega⟩
    dsimp only at hbd
    have hsumk := prefState_sum (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref r s f (t + 1 + j) (by omega)]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f ⟨t + 1 + j, by omega⟩
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp; omega
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.1.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k
    · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2 <;>
        rw [hisL] at hp <;> simp only [curX] at hp
      · omega
      · apply hkne; apply Fin.ext; dsimp only; omega
    · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq; omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_rightOut {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {t i : Nat} (ht : t < s) (hi : i < r) :
    pathH r s (toList f) (r + s - t, i) =
      if prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f) = (i, t + 1, false) ∧
          f ⟨i + t + 1, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (r + s - t, i) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  rw [Finset.sum_eq_single (⟨i + t + 1, by omega⟩ : Fin (r + s))]
  · have hbd := stepPair_bounds hr hs hf ⟨i + t + 1, by omega⟩
    dsimp only at hbd
    have hsumk := prefState_sum (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref r s f (i + t + 1) (by omega)]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f ⟨i + t + 1, by omega⟩
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.2.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
        · rw [hisL] at hp; simp only [curX] at hp; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp only [curX, ↓reduceIte, Prod.mk.injEq, and_true]; omega
  · intro k _ hkne
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k
    · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq; omega
    · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
      have hp := Prod.mk.inj hEq
      cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2 <;>
        rw [hisL] at hp <;> simp only [curX] at hp
      · apply hkne; apply Fin.ext; dsimp only; omega
      · omega
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pathH_toList_diagL {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {k0 : Nat} (hk1 : 0 < k0) (hk2 : k0 < r) :
    pathH r s (toList f) (k0, k0) =
      ∑ j : Fin (s + 1),
        if prefState (k0 + j.val) (pref (r + s) (k0 + j.val) (by omega) f) = (k0, j.val, true) ∧
            f ⟨k0 + j.val, by omega⟩ = true then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (k0, k0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  have hsub :
      (∑ k : Fin (r + s),
        if (k0, k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin (r + s))).filter (fun k => k0 ≤ k.val ∧ k.val ≤ k0 + s),
        if (k0, k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f) then 1 else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq; omega
    · have hp := Prod.mk.inj hEq; omega
  rw [hsub]
  apply Finset.sum_bij (fun k hk => ⟨k.val - k0, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro k1 hk1' k2 hk2' hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1' hk2'
    have := congrArg Fin.val hEq
    dsimp only at this
    apply Fin.ext; omega
  · intro j _
    refine ⟨⟨k0 + j.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkEq : k0 + (k.val - k0) = k.val := by omega
    have hstEq : prefState (k0 + (k.val - k0)) (pref (r + s) (k0 + (k.val - k0)) (by omega) f) =
        prefState k.val (pref (r + s) k.val (by omega) f) :=
      prefState_pref_congr (by omega) (by omega) hkEq f
    have hfEq : f ⟨k0 + (k.val - k0), by omega⟩ = f k := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hstEq, hfEq]
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref_fin]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f k
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp; omega
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext hp.2.symm (Prod.ext (by dsimp only; omega) hisL), rfl⟩
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]

lemma pathH_toList_diagR {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f : Fin (r + s) → Bool} (hf : (prefState (r + s) f).1 = r)
    {k0 : Nat} (_hk1 : 0 < k0) (hk2 : k0 < s) :
    pathH r s (toList f) (r + s + 1 - k0, r + s - k0) =
      ∑ i : Fin (r + 1),
        if prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) f) = (i.val, k0, false) ∧
            f ⟨i.val + k0, by omega⟩ = false then 1 else 0 := by
  rw [pathH_toList_eq_sum]
  have hend : (r + s + 1 - k0, r + s - k0) ≠ endPair r s f := by
    intro h; have := Prod.mk.inj h; omega
  rw [ite_f hend, add_zero]
  have hsub :
      (∑ k : Fin (r + s),
        if (r + s + 1 - k0, r + s - k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f)
        then 1 else 0) =
      ∑ k ∈ (Finset.univ : Finset (Fin (r + s))).filter (fun k => k0 ≤ k.val ∧ k.val ≤ r + k0),
        if (r + s + 1 - k0, r + s - k0) = stepPair r s k.val (pref (r + s) (k.val + 1) (by omega) f)
        then 1 else 0 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    apply ite_f
    intro hEq
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    rw [stepPair_pref_fin] at hEq
    dsimp only at hEq
    cases hfk : f k <;> rw [hfk] at hEq <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq
    · have hp := Prod.mk.inj hEq; omega
    · have hp := Prod.mk.inj hEq; omega
  rw [hsub]
  apply Finset.sum_bij (fun k hk => ⟨k.val - k0, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
  · intro _ _; exact Finset.mem_univ _
  · intro k1 hk1' k2 hk2' hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1' hk2'
    have := congrArg Fin.val hEq
    dsimp only at this
    apply Fin.ext; omega
  · intro i _
    refine ⟨⟨i.val + k0, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkEq : (k.val - k0) + k0 = k.val := by omega
    have hstEq : prefState ((k.val - k0) + k0) (pref (r + s) ((k.val - k0) + k0) (by omega) f) =
        prefState k.val (pref (r + s) k.val (by omega) f) :=
      prefState_pref_congr (by omega) (by omega) hkEq f
    have hfEq : f ⟨(k.val - k0) + k0, by omega⟩ = f k := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hstEq, hfEq]
    have hbd := stepPair_bounds hr hs hf k
    dsimp only at hbd
    have hsumk := prefState_sum k.val (pref (r + s) k.val (by omega) f)
    apply ite_one_zero_eq
    rw [stepPair_pref_fin]
    dsimp only
    constructor
    · intro hEq
      cases hfk : f k
      · rw [hfk] at hEq; simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq
        cases hisL : (prefState k.val (pref (r + s) k.val (by omega) f)).2.2
        · rw [hisL] at hp; simp only [curX] at hp
          refine ⟨Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) hisL), rfl⟩
        · rw [hisL] at hp; simp only [curX] at hp; omega
      · rw [hfk] at hEq; simp only [↓reduceIte] at hEq
        have hp := Prod.mk.inj hEq; omega
    · rintro ⟨hst, hfk⟩
      rw [hfk, hst]; simp [curX]

lemma sum_validFlow_of_pool {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    (H : Nat × Nat → Nat) (W : Fin N → List Bool)
    (hWmem : ∀ u, W u ∈ suffPaths r s)
    (hWH : ∀ x y, H (x, y) = ∑ u : Fin N, pathH r s (W u) (x, y)) :
    ValidFlow r s N H
      (fun k j => ∑ u : Fin N, pathFL r s (W u) k j)
      (fun k i => ∑ u : Fin N, pathFR r s (W u) k i) := by
  have hvf : ∀ u : Fin N, ValidFlow r s 1 (pathH r s (W u)) (pathFL r s (W u)) (pathFR r s (W u)) :=
    fun u => path_validFlow r s hr hs (hWmem u)
  have hLI : ∀ t j, leftIn r s H t j = ∑ u : Fin N, leftIn r s (pathH r s (W u)) t j := by
    intro t j; simp only [leftIn]; split_ifs
    · exact hWH 0 0
    · simp
    · exact hWH (r + s + 1 - j) t
  have hLO : ∀ t j, leftOut r s H t j = ∑ u : Fin N, leftOut r s (pathH r s (W u)) t j := by
    intro t j; simp only [leftOut]; split_ifs
    · exact hWH (t + 1) r
    · simp
    · exact hWH (t + 1) (r + s + 1 - j - 1)
  have hRI : ∀ t i, rightIn r s H t i = ∑ u : Fin N, rightIn r s (pathH r s (W u)) t i := by
    intro t i; simp only [rightIn]; split_ifs
    · exact hWH 0 (r + s + 1 - 1)
    · simp
    · exact hWH i (r + s + 1 - t - 1)
  have hRO : ∀ t i, rightOut r s H t i = ∑ u : Fin N, rightOut r s (pathH r s (W u)) t i := by
    intro t i; simp only [rightOut]; split_ifs
    · exact hWH (r + s + 1 - t - 1) r
    · simp
    · exact hWH (r + s + 1 - t - 1) i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hne
    rw [hWH x y] at hne
    obtain ⟨u, _, hune⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact (hvf u).1 x y hune
  · rw [hWH 0 0, hWH 0 (r + s + 1 - 1), ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => (hvf u).2.1)]
    simp
  · rw [hWH r r, hWH (r + 1) r, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u _ => (hvf u).2.2.1)]
    simp
  · intro j hj
    exact ⟨Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.1 j hj).1),
      Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.1 j hj).2)⟩
  · intro i hi
    exact ⟨Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.2.1 i hi).1),
      Finset.sum_eq_zero (fun u _ => ((hvf u).2.2.2.2.1 i hi).2)⟩
  · intro t ht j hj
    rw [hLO, hLI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.1 t ht j hj
  · intro t ht i hi
    rw [hRO, hRI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.1 t ht i hi
  · intro k hk1 hk2
    rw [Finset.sum_comm, hWH k k]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.2.1 k hk1 hk2
  · intro k hk1 hk2
    rw [Finset.sum_comm, hWH (r + s + 1 - k) (r + s + 1 - k - 1)]
    apply Finset.sum_congr rfl
    intro u _; exact (hvf u).2.2.2.2.2.2.2.2 k hk1 hk2

lemma card_filter_fiber_counts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (cls : α → β) (want : β → Bool) (target : β → Nat) :
    (Finset.univ.filter (fun g : α → Bool =>
      ∀ b : β, (Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b)).card = target b)).card =
    ∏ b : β, ((Finset.univ.filter (fun u : α => cls u = b)).card).choose (target b) := by
  let S := Fintype.piFinset (fun b : β =>
    (Finset.univ.filter (fun u : α => cls u = b)).powersetCard (target b))
  have hbij :
      (Finset.univ.filter (fun g : α → Bool =>
        ∀ b : β, (Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b)).card = target b)).card =
      S.card := by
    apply Finset.card_bij
      (fun g _ b => Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [S, Fintype.mem_piFinset, Finset.mem_powersetCard]
      intro b
      refine ⟨?_, hg b⟩
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.1
    · intro g1 _ g2 _ hEq
      funext u
      have hmem : u ∈ Finset.univ.filter (fun v : α => cls v = cls u ∧ g1 v = want (cls u)) ↔
          u ∈ Finset.univ.filter (fun v : α => cls v = cls u ∧ g2 v = want (cls u)) := by
        rw [congrFun hEq (cls u)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : g1 u <;> cases h2 : g2 u <;> cases hw : want (cls u) <;>
        simp [h1, h2, hw] at hmem ⊢
    · intro F hF
      simp only [S, Fintype.mem_piFinset, Finset.mem_powersetCard] at hF
      let g : α → Bool := fun u => if u ∈ F (cls u) then want (cls u) else !(want (cls u))
      have hF_eq : ∀ b : β,
          Finset.univ.filter (fun u : α => cls u = b ∧ g u = want b) = F b := by
        intro b
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl, hgu⟩
          dsimp only [g] at hgu
          by_cases hu : u ∈ F (cls u)
          · exact hu
          · rw [ite_f hu] at hgu
            cases hw : want (cls u) <;> simp [hw] at hgu
        · intro hu
          have hcls : cls u = b := by
            have := (hF b).1 hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
            exact this
          refine ⟨hcls, ?_⟩
          dsimp only [g]
          rw [hcls, ite_t hu]
      refine ⟨g, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro b
        rw [hF_eq b]
        exact (hF b).2
      · funext b
        exact hF_eq b
  rw [hbij, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro b _
  exact Finset.card_powersetCard _ _

def GoodPrefix (r s N : Nat) (H : Nat × Nat → Nat) : ∀ d, (Fin N → Fin d → Bool) → Prop
  | 0, _ => True
  | 1, P => (Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true)).card = H (0, 0)
  | d + 2, P =>
      GoodPrefix r s N H (d + 1) (fun u => initFn (P u)) ∧
      (∀ t < r, ∀ j ≤ s, t + 1 + j = d + 1 →
        (Finset.univ.filter (fun u : Fin N =>
          prefState (d + 1) (initFn (P u)) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = false)).card =
          leftOut r s H t j) ∧
      (∀ t < s, ∀ i ≤ r, i + t + 1 = d + 1 →
        (Finset.univ.filter (fun u : Fin N =>
          prefState (d + 1) (initFn (P u)) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = true)).card =
          rightOut r s H t i)

noncomputable def goodPrefixes (r s N : Nat) (H : Nat × Nat → Nat) (d : Nat) :
    Finset (Fin N → Fin d → Bool) :=
  filterC Finset.univ (GoodPrefix r s N H d)

lemma mem_goodPrefixes {r s N d : Nat} {H : Nat × Nat → Nat} {P : Fin N → Fin d → Bool} :
    P ∈ goodPrefixes r s N H d ↔ GoodPrefix r s N H d P := by
  simp [goodPrefixes, mem_filterC]

lemma goodPrefix_pref {r s N : Nat} {H : Nat × Nat → Nat} :
    ∀ {L k : Nat} (hk : k ≤ L) {W : Fin N → Fin L → Bool},
      GoodPrefix r s N H L W → GoodPrefix r s N H k (fun u => pref L k hk (W u)) := by
  intro L
  induction L with
  | zero =>
      intro k hk W _
      have hk0 : k = 0 := by omega
      subst hk0; trivial
  | succ L ih =>
      intro k hk W hW
      by_cases hEq : k = L + 1
      · subst hEq; exact hW
      · have hle : k ≤ L := by omega
        cases L with
        | zero =>
            have hk0 : k = 0 := by omega
            subst hk0; trivial
        | succ d =>
            exact ih hle hW.1

lemma goodPrefix_leftOut_eq {r s N : Nat} {H : Nat × Nat → Nat}
    {W : Fin N → Fin (r + s) → Bool} (hW : GoodPrefix r s N H (r + s) W)
    {t j k : Nat} (ht : t < r) (hj : j ≤ s) (hk : t + 1 + j = k) (hlt : k < r + s) :
    (Finset.univ.filter (fun u : Fin N =>
      prefState k (pref (r + s) k (by omega) (W u)) = (t + 1, j, true) ∧
        W u ⟨k, hlt⟩ = false)).card = leftOut r s H t j := by
  have hPd := goodPrefix_pref (show t + j + 2 ≤ r + s by omega) hW
  have hex := hPd.2.1 t ht j hj (by omega)
  rw [← hex]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : prefState k (pref (r + s) k (by omega) (W u)) =
      prefState (t + j + 1) (initFn (pref (r + s) (t + j + 2) (by omega) (W u))) :=
    prefState_pref_congr (by omega) (by omega) (by omega) (W u)
  have hf : W u ⟨k, hlt⟩ = pref (r + s) (t + j + 2) (by omega) (W u) ⟨t + j + 1, by omega⟩ := by
    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
  rw [hst, hf]

lemma goodPrefix_rightOut_eq {r s N : Nat} {H : Nat × Nat → Nat}
    {W : Fin N → Fin (r + s) → Bool} (hW : GoodPrefix r s N H (r + s) W)
    {t i k : Nat} (ht : t < s) (hi : i ≤ r) (hk : i + t + 1 = k) (hlt : k < r + s) :
    (Finset.univ.filter (fun u : Fin N =>
      prefState k (pref (r + s) k (by omega) (W u)) = (i, t + 1, false) ∧
        W u ⟨k, hlt⟩ = true)).card = rightOut r s H t i := by
  have hPd := goodPrefix_pref (show i + t + 2 ≤ r + s by omega) hW
  have hex := hPd.2.2 t ht i hi (by omega)
  rw [← hex]
  congr 1; ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hst : prefState k (pref (r + s) k (by omega) (W u)) =
      prefState (i + t + 1) (initFn (pref (r + s) (i + t + 2) (by omega) (W u))) :=
    prefState_pref_congr (by omega) (by omega) (by omega) (W u)
  have hf : W u ⟨k, hlt⟩ = pref (r + s) (i + t + 2) (by omega) (W u) ⟨i + t + 1, by omega⟩ := by
    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
  rw [hst, hf]

lemma goodPrefix_state_counts {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ k, 1 ≤ k → k ≤ r + s → ∀ P : Fin N → Fin k → Bool,
      GoodPrefix r s N H k P →
      (∀ u : Fin N, (prefState k (P u)).1 ≤ r ∧ (prefState k (P u)).2.1 ≤ s) ∧
      (∀ t < r, ∀ j ≤ s, t + 1 + j = k →
        (Finset.univ.filter (fun u : Fin N => prefState k (P u) = (t + 1, j, true))).card =
          fL t j + leftIn r s H t j) ∧
      (∀ t < s, ∀ i ≤ r, i + t + 1 = k →
        (Finset.univ.filter (fun u : Fin N => prefState k (P u) = (i, t + 1, false))).card =
          fR t i + rightIn r s H t i) := by
  obtain ⟨_, hstart, _, hfL0, hfR0, hconsL, hconsR, _, _⟩ := hv
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      cases k with
      | zero =>
          intro _ _ P hP
          have hP1 : (Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true)).card = H (0, 0) := hP
          refine ⟨?_, ?_, ?_⟩
          · intro u
            simp only [prefState]
            cases P u ⟨0, by omega⟩ <;> simp <;> omega
          · intro t ht j hj hsum
            have ht0 : t = 0 := by omega
            have hj0 : j = 0 := by omega
            subst ht0; subst hj0
            have hEq : Finset.univ.filter (fun u : Fin N => prefState 1 (P u) = (1, 0, true)) =
                Finset.univ.filter (fun u : Fin N => P u ⟨0, by omega⟩ = true) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [prefState]
              cases P u ⟨0, by omega⟩ <;> simp
            rw [hEq, hP1, (hfL0 0 (Nat.zero_le _)).1, zero_add]
            simp [leftIn]
          · intro t ht i hi hsum
            have ht0 : t = 0 := by omega
            have hi0 : i = 0 := by omega
            subst ht0; subst hi0
            have hEq : Finset.univ.filter (fun u : Fin N => prefState 1 (P u) = (0, 1, false)) =
                Finset.univ.filter (fun u : Fin N => ¬ (P u ⟨0, by omega⟩ = true)) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [prefState]
              cases P u ⟨0, by omega⟩ <;> simp
            have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
              (p := fun u : Fin N => P u ⟨0, by omega⟩ = true)
            rw [Finset.card_univ, Fintype.card_fin, hP1] at htot
            rw [hEq, (hfR0 0 (Nat.zero_le _)).1]
            simp only [rightIn, ↓reduceIte]
            omega
      | succ d =>
          intro _ hle P hP
          rcases hP with ⟨hP0, hL_exit, hR_exit⟩
          let P0 : Fin N → Fin (d + 1) → Bool := fun u => initFn (P u)
          obtain ⟨hbd0, hcntL0, hcntR0⟩ := ih (by omega) (by omega) P0 hP0
          have hL_stay : ∀ t < r, ∀ j ≤ s, t + 1 + j = d + 1 →
              (Finset.univ.filter (fun u : Fin N =>
                prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = true)).card =
                fL (t + 1) j := by
            intro t ht j hj hsum
            let A := Finset.univ.filter (fun u : Fin N => prefState (d + 1) (P0 u) = (t + 1, j, true))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => P u ⟨d + 1, by omega⟩ = true)
            have hA : A.card = fL t j + leftIn r s H t j := hcntL0 t ht j hj hsum
            have h1 : A.filter (fun u => P u ⟨d + 1, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have h2 : A.filter (fun u => ¬ (P u ⟨d + 1, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (t + 1, j, true) ∧ P u ⟨d + 1, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases P u ⟨d + 1, by omega⟩ <;> simp
            rw [h1, h2, hA, hL_exit t ht j hj hsum] at htot
            have hc := hconsL t ht j hj
            omega
          have hR_stay : ∀ t < s, ∀ i ≤ r, i + t + 1 = d + 1 →
              (Finset.univ.filter (fun u : Fin N =>
                prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = false)).card =
                fR (t + 1) i := by
            intro t ht i hi hsum
            let A := Finset.univ.filter (fun u : Fin N => prefState (d + 1) (P0 u) = (i, t + 1, false))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => P u ⟨d + 1, by omega⟩ = true)
            have hA : A.card = fR t i + rightIn r s H t i := hcntR0 t ht i hi hsum
            have h1 : A.filter (fun u => P u ⟨d + 1, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have h2 : A.filter (fun u => ¬ (P u ⟨d + 1, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (d + 1) (P0 u) = (i, t + 1, false) ∧ P u ⟨d + 1, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases P u ⟨d + 1, by omega⟩ <;> simp
            rw [h1, h2, hA, hR_exit t ht i hi hsum] at htot
            have hc := hconsR t ht i hi
            omega
          refine ⟨?_, ?_, ?_⟩
          · intro u
            have hbu := hbd0 u
            have hsumu := prefState_sum (d + 1) (P0 u)
            have hposu := prefState_pos (Nat.succ_pos d) (P0 u)
            simp only [prefState]
            change (if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
              else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false)).1 ≤ r ∧
              (if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
              else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false)).2.1 ≤ s
            cases hst_isL : (prefState (d + 1) (P0 u)).2.2 with
            | true =>
                have hi1 : 0 < (prefState (d + 1) (P0 u)).1 := hposu.1 hst_isL
                have hstEq : prefState (d + 1) (P0 u) =
                    ((prefState (d + 1) (P0 u)).1 - 1 + 1, (prefState (d + 1) (P0 u)).2.1, true) :=
                  Prod.ext (by dsimp only; omega) (Prod.ext rfl hst_isL)
                cases hbu' : P u ⟨d + 1, by omega⟩ with
                | true =>
                    simp only [↓reduceIte]
                    have hpos : 0 < fL ((prefState (d + 1) (P0 u)).1 - 1 + 1) (prefState (d + 1) (P0 u)).2.1 := by
                      rw [← hL_stay ((prefState (d + 1) (P0 u)).1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).2.1 hbu.2 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).1 ≠ r := by
                      intro hrEq
                      have := (hfL0 (prefState (d + 1) (P0 u)).2.1 hbu.2).2
                      rw [show (prefState (d + 1) (P0 u)).1 - 1 + 1 = r by omega] at hpos
                      omega
                    omega
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hpos : 0 < leftOut r s H ((prefState (d + 1) (P0 u)).1 - 1) (prefState (d + 1) (P0 u)).2.1 := by
                      rw [← hL_exit ((prefState (d + 1) (P0 u)).1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).2.1 hbu.2 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).2.1 ≠ s := by
                      intro hsEq
                      rw [hsEq] at hpos
                      simp only [leftOut, ↓reduceIte] at hpos
                      rw [ite_f (show (prefState (d + 1) (P0 u)).1 - 1 + 1 ≠ r by omega)] at hpos
                      omega
                    omega
            | false =>
                have hj1 : 0 < (prefState (d + 1) (P0 u)).2.1 := hposu.2 hst_isL
                have hstEq : prefState (d + 1) (P0 u) =
                    ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 - 1 + 1, false) :=
                  Prod.ext rfl (Prod.ext (by dsimp only; omega) hst_isL)
                cases hbu' : P u ⟨d + 1, by omega⟩ with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hpos : 0 < fR ((prefState (d + 1) (P0 u)).2.1 - 1 + 1) (prefState (d + 1) (P0 u)).1 := by
                      rw [← hR_stay ((prefState (d + 1) (P0 u)).2.1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).1 hbu.1 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).2.1 ≠ s := by
                      intro hsEq
                      have := (hfR0 (prefState (d + 1) (P0 u)).1 hbu.1).2
                      rw [show (prefState (d + 1) (P0 u)).2.1 - 1 + 1 = s by omega] at hpos
                      omega
                    omega
                | true =>
                    simp only [↓reduceIte]
                    have hpos : 0 < rightOut r s H ((prefState (d + 1) (P0 u)).2.1 - 1) (prefState (d + 1) (P0 u)).1 := by
                      rw [← hR_exit ((prefState (d + 1) (P0 u)).2.1 - 1) (by omega)
                        (prefState (d + 1) (P0 u)).1 hbu.1 (by omega)]
                      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hstEq, hbu'⟩⟩
                    have hne : (prefState (d + 1) (P0 u)).1 ≠ r := by
                      intro hrEq
                      rw [hrEq] at hpos
                      simp only [rightOut, ↓reduceIte] at hpos
                      rw [ite_f (show (prefState (d + 1) (P0 u)).2.1 - 1 + 1 ≠ s by omega)] at hpos
                      omega
                    omega
          · intro t ht j hj hsum
            let S1 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (t, j, true) ∧ P u ⟨d + 1, by omega⟩ = true)
            let S2 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (t, j, false) ∧ P u ⟨d + 1, by omega⟩ = true)
            have hunion :
                Finset.univ.filter (fun u : Fin N => prefState (d + 2) (P u) = (t + 1, j, true)) =
                S1 ∪ S2 := by
              ext u
              simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              have hstep : prefState (d + 2) (P u) =
                  if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
                  else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false) := rfl
              rw [hstep]
              cases P u ⟨d + 1, by omega⟩
              · simp
              · simp only [↓reduceIte, Prod.mk.injEq, Nat.add_right_cancel_iff, and_true]
                cases hisL : (prefState (d + 1) (P0 u)).2.2 <;>
                  simp [Prod.ext_iff, hisL]
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              simp only [S1, S2, Finset.mem_filter] at h1 h2
              rw [h1.2.1] at h2
              simp at h2
            have hS1 : S1.card = fL t j := by
              by_cases ht0 : t = 0
              · subst ht0
                rw [(hfL0 j hj).1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro u hu
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).1
                rw [hu.1] at hpos
                have := hpos rfl
                dsimp only at this; omega
              · have h := hL_stay (t - 1) (by omega) j hj (by omega)
                rw [show t - 1 + 1 = t by omega] at h
                exact h
            have hS2 : S2.card = leftIn r s H t j := by
              by_cases hj0 : j = 0
              · subst hj0
                have h0 : S2.card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).2
                  rw [hu.1] at hpos
                  have := hpos rfl
                  dsimp only at this; omega
                rw [h0]; simp [leftIn, show t ≠ 0 by omega]
              · have h := hR_exit (j - 1) (by omega) t (by omega) (by omega)
                rw [show j - 1 + 1 = j by omega] at h
                rw [h]
                simp only [rightOut, leftIn, hj0, show t ≠ r by omega, ↓reduceIte,
                  show r + s + 1 - (j - 1) - 1 = r + s + 1 - j by omega]
            rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]
          · intro t ht i hi hsum
            let S1 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (i, t, false) ∧ P u ⟨d + 1, by omega⟩ = false)
            let S2 := Finset.univ.filter (fun u : Fin N =>
              prefState (d + 1) (P0 u) = (i, t, true) ∧ P u ⟨d + 1, by omega⟩ = false)
            have hunion :
                Finset.univ.filter (fun u : Fin N => prefState (d + 2) (P u) = (i, t + 1, false)) =
                S1 ∪ S2 := by
              ext u
              simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              have hstep : prefState (d + 2) (P u) =
                  if P u ⟨d + 1, by omega⟩ then ((prefState (d + 1) (P0 u)).1 + 1, (prefState (d + 1) (P0 u)).2.1, true)
                  else ((prefState (d + 1) (P0 u)).1, (prefState (d + 1) (P0 u)).2.1 + 1, false) := rfl
              rw [hstep]
              cases P u ⟨d + 1, by omega⟩
              · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, Nat.add_right_cancel_iff, and_true]
                cases hisL : (prefState (d + 1) (P0 u)).2.2 <;>
                  simp [Prod.ext_iff, hisL]
              · simp
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]
              intro u h1 h2
              simp only [S1, S2, Finset.mem_filter] at h1 h2
              rw [h1.2.1] at h2
              simp at h2
            have hS1 : S1.card = fR t i := by
              by_cases ht0 : t = 0
              · subst ht0
                rw [(hfR0 i hi).1, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro u hu
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).2
                rw [hu.1] at hpos
                have := hpos rfl
                dsimp only at this; omega
              · have h := hR_stay (t - 1) (by omega) i hi (by omega)
                rw [show t - 1 + 1 = t by omega] at h
                exact h
            have hS2 : S2.card = rightIn r s H t i := by
              by_cases hi0 : i = 0
              · subst hi0
                have h0 : S2.card = 0 := by
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hpos := (prefState_pos (Nat.succ_pos d) (P0 u)).1
                  rw [hu.1] at hpos
                  have := hpos rfl
                  dsimp only at this; omega
                rw [h0]; simp [rightIn, show t ≠ 0 by omega]
              · have h := hL_exit (i - 1) (by omega) t (by omega) (by omega)
                rw [show i - 1 + 1 = i by omega] at h
                rw [h]
                simp only [leftOut, rightIn, hi0, show t ≠ s by omega, ↓reduceIte,
                  show i - 1 + 1 = i by omega]
            rw [hunion, Finset.card_union_of_disjoint hdisj, hS1, hS2]

lemma goodPrefix_iff_realizes {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) (W : Fin N → Fin (r + s) → Bool) :
    GoodPrefix r s N H (r + s) W ↔
      (∀ u, toList (W u) ∈ suffPaths r s) ∧
      (∀ x y, H (x, y) = ∑ u : Fin N, pathH r s (toList (W u)) (x, y)) := by
  have ⟨hall, hstart, hend, hfL0, hfR0, hconsL, hconsR, hdiagL, hdiagR⟩ := hv
  constructor
  · intro hW
    obtain ⟨hbd, hcntL, hcntR⟩ := goodPrefix_state_counts hr hs hv (r + s) (by omega) le_rfl W hW
    have hW1 : ∀ u, (prefState (r + s) (W u)).1 = r := by
      intro u
      have h1 := hbd u
      have h2 := prefState_sum (r + s) (W u)
      omega
    have hmem : ∀ u, toList (W u) ∈ suffPaths r s :=
      fun u => (toList_mem_suffPaths_iff (W u)).mpr (hW1 u)
    refine ⟨hmem, ?_⟩
    intro x y
    by_cases ha : allowed r s x y
    · rcases ha with ⟨rfl, rfl | rfl⟩ | ⟨hx1, hx2, hxy | ⟨hy1, hy2⟩⟩ | ⟨hx1, hx2, hy1 | hy2⟩
      · have hP1 := goodPrefix_pref (show 1 ≤ r + s by omega) hW
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (0, 0)) =
            (Finset.univ.filter (fun u : Fin N => W u ⟨0, by omega⟩ = true)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _; exact pathH_toList_zero_zero hr hs (hW1 u)
        rw [hsum]
        exact hP1.symm
      · have hP1 := goodPrefix_pref (show 1 ≤ r + s by omega) hW
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (0, r + s + 1 - 1)) =
            (Finset.univ.filter (fun u : Fin N => ¬ (W u ⟨0, by omega⟩ = true))).card := by
          rw [show r + s + 1 - 1 = r + s by omega, Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          rw [pathH_toList_zero_end hr hs (hW1 u)]
          cases W u ⟨0, by omega⟩ <;> simp
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun u : Fin N => W u ⟨0, by omega⟩ = true)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        have hP1' : (Finset.univ.filter (fun u : Fin N => W u ⟨0, by omega⟩ = true)).card = H (0, 0) := hP1
        rw [hsum]
        omega
      · subst y
        by_cases hxr : x = r
        · subst x
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (r, r)) =
              (Finset.univ.filter (fun u : Fin N => prefState (r + s) (W u) = (r, s, true))).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro u _
            rw [pathH_toList_end_L hr hs (hW1 u)]
            have hsu := prefState_sum (r + s) (W u)
            have h1u := hW1 u
            apply ite_one_zero_eq
            constructor
            · intro h; exact Prod.ext h1u (Prod.ext (by dsimp only; omega) h)
            · intro h; rw [h]
          have hc := hcntL (r - 1) (by omega) s le_rfl (by omega)
          rw [show r - 1 + 1 = r by omega] at hc
          have hcons := hconsL (r - 1) (by omega) s le_rfl
          have hr1 : r - 1 + 1 = r := by omega
          rw [hr1, (hfL0 s le_rfl).2, zero_add] at hcons
          dsimp only [leftOut] at hcons
          rw [ite_t rfl, ite_t hr1, hr1] at hcons
          rw [hsum, hc, ← hcons]
        · have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, x)) =
              ∑ j : Fin (s + 1),
                (Finset.univ.filter (fun u : Fin N =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = true)).card := by
            have h1 : (∑ u : Fin N, pathH r s (toList (W u)) (x, x)) =
                ∑ u : Fin N, ∑ j : Fin (s + 1),
                  if prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                      W u ⟨x + j.val, by omega⟩ = true then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro u _; exact pathH_toList_diagL hr hs (hW1 u) hx1 (by omega)
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _; rw [Finset.card_filter]
          rw [hsum, ← hdiagL x hx1 (by omega)]
          symm
          apply Finset.sum_bij (fun (j : Fin (s + 1)) _ => j.val)
          · intro j _; exact Finset.mem_range.mpr j.isLt
          · intro j1 _ j2 _ hEq; exact Fin.ext hEq
          · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
          · intro j _
            have hcnt := (goodPrefix_state_counts hr hs hv (x + j.val) (by omega) (by omega)
              (fun u => pref (r + s) (x + j.val) (by omega) (W u))
              (goodPrefix_pref (by omega) hW)).2.1 (x - 1) (by omega) j.val (by omega) (by omega)
            have hex' := goodPrefix_leftOut_eq hW (t := x - 1) (j := j.val) (k := x + j.val)
              (by omega) (by omega) (by omega) (by omega)
            rw [show x - 1 + 1 = x by omega] at hcnt hex'
            let A := Finset.univ.filter (fun u : Fin N =>
              prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => W u ⟨x + j.val, by omega⟩ = true)
            have hf1 : A.filter (fun u => W u ⟨x + j.val, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have hf2 : A.filter (fun u => ¬ (W u ⟨x + j.val, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (x + j.val) (pref (r + s) (x + j.val) (by omega) (W u)) = (x, j.val, true) ∧
                    W u ⟨x + j.val, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases W u ⟨x + j.val, by omega⟩ <;> simp
            rw [hf1, hf2, hcnt, hex'] at htot
            have hcons := hconsL (x - 1) (by omega) j.val (by omega)
            rw [show x - 1 + 1 = x by omega] at hcons
            omega
      · let t := x - 1
        let j := r + s - y
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
            (Finset.univ.filter (fun u : Fin N =>
              prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (W u)) = (t + 1, j, true) ∧
                W u ⟨t + 1 + j, by omega⟩ = false)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          have hxy : (x, y) = (t + 1, r + s - j) := Prod.ext (by omega) (by omega)
          rw [hxy]
          exact pathH_toList_leftOut hr hs (hW1 u) (by omega) (by omega)
        have hex' := goodPrefix_leftOut_eq hW (t := t) (j := j) (k := t + 1 + j)
          (by omega) (by omega) rfl (by omega)
        rw [hsum, hex']
        simp only [leftOut, show j ≠ s by omega, ↓reduceIte,
          show t + 1 = x by omega, show r + s + 1 - j - 1 = y by omega]
      · by_cases hyr : y = r
        · have hx : x = r + 1 := by omega
          rw [hx, hyr]
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (r + 1, r)) =
              (Finset.univ.filter (fun u : Fin N => prefState (r + s) (W u) = (r, s, false))).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl
            intro u _
            rw [pathH_toList_end_R hr hs (hW1 u)]
            have hsu := prefState_sum (r + s) (W u)
            have h1u := hW1 u
            apply ite_one_zero_eq
            constructor
            · intro h; exact Prod.ext h1u (Prod.ext (by dsimp only; omega) h)
            · intro h; rw [h]
          have hc := hcntR (s - 1) (by omega) r le_rfl (by omega)
          rw [show s - 1 + 1 = s by omega] at hc
          have hcons := hconsR (s - 1) (by omega) r le_rfl
          have hs1 : s - 1 + 1 = s := by omega
          have hrs1 : r + s + 1 - (s - 1) - 1 = r + 1 := by omega
          rw [hs1, (hfR0 r le_rfl).2, zero_add] at hcons
          dsimp only [rightOut] at hcons
          rw [ite_t rfl, ite_t hs1, hrs1] at hcons
          rw [hsum, hc, ← hcons]
        · let k0 := r + s + 1 - x
          have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
              ∑ i : Fin (r + 1),
                (Finset.univ.filter (fun u : Fin N =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = false)).card := by
            have h1 : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
                ∑ u : Fin N, ∑ i : Fin (r + 1),
                  if prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                      W u ⟨i.val + k0, by omega⟩ = false then 1 else 0 := by
              apply Finset.sum_congr rfl
              intro u _
              have hxy : (x, y) = (r + s + 1 - k0, r + s - k0) := Prod.ext (by omega) (by omega)
              rw [hxy]
              exact pathH_toList_diagR hr hs (hW1 u) (by omega) (by omega)
            rw [h1, Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _; rw [Finset.card_filter]
          have hd := hdiagR k0 (by omega) (by omega)
          rw [show r + s + 1 - k0 = x by omega, show x - 1 = y by omega] at hd
          rw [hsum, ← hd]
          symm
          apply Finset.sum_bij (fun (i : Fin (r + 1)) _ => i.val)
          · intro i _; exact Finset.mem_range.mpr i.isLt
          · intro i1 _ i2 _ hEq; exact Fin.ext hEq
          · intro i hi; exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩
          · intro i _
            have hcnt := (goodPrefix_state_counts hr hs hv (i.val + k0) (by omega) (by omega)
              (fun u => pref (r + s) (i.val + k0) (by omega) (W u))
              (goodPrefix_pref (by omega) hW)).2.2 (k0 - 1) (by omega) i.val (by omega) (by omega)
            have hex' := goodPrefix_rightOut_eq hW (t := k0 - 1) (i := i.val) (k := i.val + k0)
              (by omega) (by omega) (by omega) (by omega)
            rw [show k0 - 1 + 1 = k0 by omega] at hcnt hex'
            let A := Finset.univ.filter (fun u : Fin N =>
              prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false))
            have htot := Finset.card_filter_add_card_filter_not (s := A)
              (p := fun u : Fin N => W u ⟨i.val + k0, by omega⟩ = true)
            have hf1 : A.filter (fun u => W u ⟨i.val + k0, by omega⟩ = true) =
                Finset.univ.filter (fun u =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = true) := by
              ext u; simp [A, Finset.mem_filter]
            have hf2 : A.filter (fun u => ¬ (W u ⟨i.val + k0, by omega⟩ = true)) =
                Finset.univ.filter (fun u =>
                  prefState (i.val + k0) (pref (r + s) (i.val + k0) (by omega) (W u)) = (i.val, k0, false) ∧
                    W u ⟨i.val + k0, by omega⟩ = false) := by
              ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
              cases W u ⟨i.val + k0, by omega⟩ <;> simp
            rw [hf1, hf2, hcnt, hex'] at htot
            have hcons := hconsR (k0 - 1) (by omega) i.val (by omega)
            rw [show k0 - 1 + 1 = k0 by omega] at hcons
            omega
      · let t := r + s - x
        let i := y
        have hsum : (∑ u : Fin N, pathH r s (toList (W u)) (x, y)) =
            (Finset.univ.filter (fun u : Fin N =>
              prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) (W u)) = (i, t + 1, false) ∧
                W u ⟨i + t + 1, by omega⟩ = true)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro u _
          have hxy : (x, y) = (r + s - t, i) := Prod.ext (by omega) rfl
          rw [hxy]
          exact pathH_toList_rightOut hr hs (hW1 u) (by omega) (by omega)
        have hex' := goodPrefix_rightOut_eq hW (t := t) (i := i) (k := i + t + 1)
          (by omega) (by omega) rfl (by omega)
        rw [hsum, hex']
        simp only [rightOut, show i ≠ r by omega, ↓reduceIte,
          show r + s + 1 - t - 1 = x by omega]
        rfl
    · have hH0 : H (x, y) = 0 := by
        by_contra hne; exact ha (hall x y hne)
      rw [hH0]
      symm
      apply Finset.sum_eq_zero
      intro u _
      by_contra hne
      have hw0 : toList (W u) ∈ suffPaths (r - 0) (s - 0) := by simpa using hmem u
      exact ha (pathH_aux_allowed r s hr hs (toList (W u)) 0 0 true
        (Nat.zero_le _) (Nat.zero_le _) hw0 (fun _ _ => rfl) (by simp) x y hne)
  · rintro ⟨hWmem, hWH⟩
    have hW1 : ∀ u, (prefState (r + s) (W u)).1 = r :=
      fun u => (toList_mem_suffPaths_iff (W u)).mp (hWmem u)
    have hgen : ∀ k (hk : k ≤ r + s),
        GoodPrefix r s N H k (fun u => pref (r + s) k hk (W u)) := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ k ih =>
          cases k with
          | zero =>
              intro hk1
              change (Finset.univ.filter (fun u : Fin N =>
                pref (r + s) 1 hk1 (W u) ⟨0, by omega⟩ = true)).card = H (0, 0)
              rw [hWH 0 0, Finset.card_filter]
              apply Finset.sum_congr rfl
              intro u _
              exact (pathH_toList_zero_zero hr hs (hW1 u)).symm
          | succ d =>
              intro hle
              refine ⟨ih (by omega), ?_, ?_⟩
              · intro t ht j hj hsum
                by_cases hjs : j = s
                · subst j
                  simp only [leftOut, ↓reduceIte]
                  rw [ite_f (show t + 1 ≠ r by omega)]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hbd := stepPair_bounds hr hs (hW1 u) ⟨d + 1, by omega⟩
                  dsimp only at hbd
                  have hinit : initFn (pref (r + s) (d + 2) hle (W u)) =
                      pref (r + s) (d + 1) (by omega) (W u) := rfl
                  rw [hinit] at hu
                  have hlt := hbd.2.2.2 hu.2
                  rw [hu.1] at hlt
                  dsimp only at hlt; omega
                · simp only [leftOut, hjs, ↓reduceIte]
                  rw [show r + s + 1 - j - 1 = r + s - j by omega, hWH (t + 1) (r + s - j),
                    Finset.card_filter]
                  apply Finset.sum_congr rfl
                  intro u _
                  have hEq : t + 1 + j = d + 1 := hsum
                  have h1 := pathH_toList_leftOut hr hs (hW1 u) ht (by omega : j < s)
                  rw [h1]
                  have hst : prefState (d + 1) (initFn (pref (r + s) (d + 2) hle (W u))) =
                      prefState (t + 1 + j) (pref (r + s) (t + 1 + j) (by omega) (W u)) :=
                    prefState_pref_congr (by omega) (by omega) hEq.symm (W u)
                  have hf : pref (r + s) (d + 2) hle (W u) ⟨d + 1, by omega⟩ =
                      W u ⟨t + 1 + j, by omega⟩ := by
                    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
                  rw [hst, hf]
              · intro t ht i hi hsum
                by_cases hir : i = r
                · subst i
                  simp only [rightOut, ↓reduceIte]
                  rw [ite_f (show t + 1 ≠ s by omega)]
                  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                  intro u hu
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
                  have hbd := stepPair_bounds hr hs (hW1 u) ⟨d + 1, by omega⟩
                  dsimp only at hbd
                  have hinit : initFn (pref (r + s) (d + 2) hle (W u)) =
                      pref (r + s) (d + 1) (by omega) (W u) := rfl
                  rw [hinit] at hu
                  have hlt := hbd.2.2.1 hu.2
                  rw [hu.1] at hlt
                  dsimp only at hlt; omega
                · simp only [rightOut, hir, ↓reduceIte]
                  rw [show r + s + 1 - t - 1 = r + s - t by omega, hWH (r + s - t) i,
                    Finset.card_filter]
                  apply Finset.sum_congr rfl
                  intro u _
                  have hEq : i + t + 1 = d + 1 := hsum
                  have h1 := pathH_toList_rightOut hr hs (hW1 u) ht (by omega : i < r)
                  rw [h1]
                  have hst : prefState (d + 1) (initFn (pref (r + s) (d + 2) hle (W u))) =
                      prefState (i + t + 1) (pref (r + s) (i + t + 1) (by omega) (W u)) :=
                    prefState_pref_congr (by omega) (by omega) hEq.symm (W u)
                  have hf : pref (r + s) (d + 2) hle (W u) ⟨d + 1, by omega⟩ =
                      W u ⟨i + t + 1, by omega⟩ := by
                    dsimp only [pref]; congr 1; apply Fin.ext; dsimp only; omega
                  rw [hst, hf]
    exact hgen (r + s) le_rfl

def layerFactor (r s : Nat) (H : Nat × Nat → Nat) (fL fR : Nat → Nat → Nat) (d : Nat) : Nat :=
  (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
    (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2)) *
  (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
    (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2))

lemma card_goodPrefixes_one (r s N : Nat) (H : Nat × Nat → Nat) :
    (goodPrefixes r s N H 1).card = N.choose (H (0, 0)) := by
  have hbij :
      (goodPrefixes r s N H 1).card =
      (Finset.univ.filter (fun g : Fin N → Bool =>
        ∀ _b : Unit, (Finset.univ.filter (fun u : Fin N => () = () ∧ g u = true)).card = H (0, 0))).card := by
    apply Finset.card_bij (fun P _ u => P u ⟨0, by omega⟩)
    · intro P hP
      rw [mem_goodPrefixes] at hP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro _
      exact hP
    · intro P1 _ P2 _ hEq
      funext u k
      have hk : k = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hk]
      exact congrFun hEq u
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun u _ => g u, ?_, rfl⟩
      rw [mem_goodPrefixes]
      exact hg ()
  rw [hbij, card_filter_fiber_counts (fun _ : Fin N => ()) (fun _ => true) (fun _ => H (0, 0))]
  simp

lemma card_goodPrefixes_step {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) {d : Nat} (hd : d + 2 ≤ r + s) :
    (goodPrefixes r s N H (d + 2)).card =
      (goodPrefixes r s N H (d + 1)).card * layerFactor r s H fL fR (d + 1) := by
  have hmaps : ∀ P ∈ goodPrefixes r s N H (d + 2),
      (fun u => initFn (P u)) ∈ goodPrefixes r s N H (d + 1) := by
    intro P hP
    rw [mem_goodPrefixes] at hP ⊢
    exact hP.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P0 ∈ goodPrefixes r s N H (d + 1),
      ((goodPrefixes r s N H (d + 2)).filter (fun P => (fun u => initFn (P u)) = P0)).card =
        layerFactor r s H fL fR (d + 1) := by
    intro P0 hP0
    rw [mem_goodPrefixes] at hP0
    obtain ⟨hbd0, hcntL0, hcntR0⟩ := goodPrefix_state_counts hr hs hv (d + 1) (by omega) (by omega) P0 hP0
    let β := Fin (r + 1) × Fin (s + 1) × Bool
    let cls : Fin N → β := fun u =>
      (⟨(prefState (d + 1) (P0 u)).1, by have := (hbd0 u).1; omega⟩,
       ⟨(prefState (d + 1) (P0 u)).2.1, by have := (hbd0 u).2; omega⟩,
       (prefState (d + 1) (P0 u)).2.2)
    let want : β → Bool := fun b => !b.2.2
    let target : β → Nat := fun b =>
      if b.2.2 = true then
        (if 0 < b.1.val ∧ b.1.val + b.2.1.val = d + 1 then leftOut r s H (b.1.val - 1) b.2.1.val else 0)
      else
        (if 0 < b.2.1.val ∧ b.1.val + b.2.1.val = d + 1 then rightOut r s H (b.2.1.val - 1) b.1.val else 0)
    have hcls_iff : ∀ u (b : β),
        cls u = b ↔ prefState (d + 1) (P0 u) = (b.1.val, b.2.1.val, b.2.2) := by
      intro u ⟨i, j, isL⟩
      dsimp only [cls]
      rw [Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    have hfiber_empty : ∀ (b : β),
        (b.2.2 = true → ¬ (0 < b.1.val ∧ b.1.val + b.2.1.val = d + 1)) →
        (b.2.2 = false → ¬ (0 < b.2.1.val ∧ b.1.val + b.2.1.val = d + 1)) →
        Finset.univ.filter (fun u : Fin N => cls u = b) = ∅ := by
      intro ⟨i, j, isL⟩ hT hF
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff] at hu
      have hsumu := prefState_sum (d + 1) (P0 u)
      have hposu := prefState_pos (Nat.succ_pos d) (P0 u)
      rw [hu] at hsumu hposu
      cases isL
      · exact hF rfl ⟨hposu.2 rfl, hsumu⟩
      · exact hT rfl ⟨hposu.1 rfl, hsumu⟩
    have hbij :
        ((goodPrefixes r s N H (d + 2)).filter (fun P => (fun u => initFn (P u)) = P0)).card =
        (Finset.univ.filter (fun g : Fin N → Bool =>
          ∀ b : β, (Finset.univ.filter (fun u : Fin N => cls u = b ∧ g u = want b)).card = target b)).card := by
      apply Finset.card_bij (fun P _ u => P u ⟨d + 1, by omega⟩)
      · intro P hP
        simp only [Finset.mem_filter, mem_goodPrefixes, Finset.mem_univ, true_and] at hP ⊢
        rcases hP with ⟨⟨_, hL, hR⟩, hinit⟩
        intro ⟨i, j, isL⟩
        cases isL with
        | true =>
            dsimp only [target, want]
            simp only [↓reduceIte, Bool.not_true]
            by_cases hc : 0 < i.val ∧ i.val + j.val = d + 1
            · rw [ite_t hc]
              have hEq : Finset.univ.filter (fun u : Fin N => cls u = (i, j, true) ∧ P u ⟨d + 1, by omega⟩ = false) =
                  Finset.univ.filter (fun u : Fin N =>
                    prefState (d + 1) (initFn (P u)) = (i.val - 1 + 1, j.val, true) ∧
                      P u ⟨d + 1, by omega⟩ = false) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
                  show i.val - 1 + 1 = i.val by omega]
                rw [show initFn (P u) = P0 u from congrFun hinit u]
              rw [hEq]
              exact hL (i.val - 1) (by omega) j.val (by omega) (by omega)
            · rw [ite_f hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hmem : u ∈ Finset.univ.filter (fun u : Fin N => cls u = (i, j, true)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
              rw [hfiber_empty (i, j, true) (fun _ => hc) (by simp)] at hmem
              exact Finset.notMem_empty _ hmem
        | false =>
            dsimp only [target, want]
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
            by_cases hc : 0 < j.val ∧ i.val + j.val = d + 1
            · rw [ite_t hc]
              have hEq : Finset.univ.filter (fun u : Fin N => cls u = (i, j, false) ∧ P u ⟨d + 1, by omega⟩ = true) =
                  Finset.univ.filter (fun u : Fin N =>
                    prefState (d + 1) (initFn (P u)) = (i.val, j.val - 1 + 1, false) ∧
                      P u ⟨d + 1, by omega⟩ = true) := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
                  show j.val - 1 + 1 = j.val by omega]
                rw [show initFn (P u) = P0 u from congrFun hinit u]
              rw [hEq]
              exact hR (j.val - 1) (by omega) i.val (by omega) (by omega)
            · rw [ite_f hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
              intro u hu
              have hmem : u ∈ Finset.univ.filter (fun u : Fin N => cls u = (i, j, false)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
              rw [hfiber_empty (i, j, false) (by simp) (fun _ => hc)] at hmem
              exact Finset.notMem_empty _ hmem
      · intro P1 hP1 P2 hP2 hEq
        simp only [Finset.mem_filter] at hP1 hP2
        funext u
        rw [← snocFn_initFn (P1 u), ← snocFn_initFn (P2 u)]
        rw [congrFun hP1.2 u, congrFun hP2.2 u, congrFun hEq u]
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let P : Fin N → Fin (d + 2) → Bool := fun u => snocFn (P0 u) (g u)
        have hPinit : (fun u => initFn (P u)) = P0 := by
          funext u; exact initFn_snocFn (P0 u) (g u)
        have hPlast : ∀ u, P u ⟨d + 1, by omega⟩ = g u :=
          fun u => snocFn_last (P0 u) (g u)
        refine ⟨P, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_goodPrefixes]
          refine ⟨⟨?_, ?_, ?_⟩, hPinit⟩
          · rw [hPinit]; exact hP0
          · intro t ht j hj hsum
            have hgb := hg (⟨t + 1, by omega⟩, ⟨j, by omega⟩, true)
            dsimp only [target, want] at hgb
            simp only [↓reduceIte, Bool.not_true, Nat.add_sub_cancel] at hgb
            rw [ite_t (show 0 < t + 1 ∧ t + 1 + j = d + 1 by omega)] at hgb
            rw [← hgb]
            congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff, hPlast]
            rw [show initFn (P u) = P0 u from congrFun hPinit u]
          · intro t ht i hi hsum
            have hgb := hg (⟨i, by omega⟩, ⟨t + 1, by omega⟩, false)
            dsimp only [target, want] at hgb
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.add_sub_cancel] at hgb
            rw [ite_t (show 0 < t + 1 ∧ i + (t + 1) = d + 1 by omega)] at hgb
            rw [← hgb]
            congr 1; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff, hPlast]
            rw [show initFn (P u) = P0 u from congrFun hPinit u]
        · funext u; exact hPlast u
    rw [hbij, card_filter_fiber_counts cls want target]
    have hsplit :
        (∏ b : β, ((Finset.univ.filter (fun u : Fin N => cls u = b)).card).choose (target b)) =
        (∏ p : Fin (r + 1) × Fin (s + 1),
          ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
            (target (p.1, p.2, true))) *
        (∏ p : Fin (r + 1) × Fin (s + 1),
          ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
            (target (p.1, p.2, false))) := by
      simp only [β, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
    rw [hsplit]
    dsimp only [layerFactor]
    congr 1
    · have hsub :
          (∏ p : Fin (r + 1) × Fin (s + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
              (target (p.1, p.2, true))) =
          ∏ p ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (s + 1))).filter
              (fun p => 0 < p.1.val ∧ p.1.val + p.2.val = d + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card).choose
              (target (p.1, p.2, true)) := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hfiber_empty (p.1, p.2, true) (fun _ => hnot) (by simp)]
        dsimp only [target]
        rw [ite_t rfl, ite_f hnot]
        simp
      rw [hsub]
      apply Finset.prod_bij (fun p _ => (p.1.val - 1, p.2.val))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h := Prod.mk.inj hEq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(⟨q.1 + 1, by omega⟩, ⟨q.2, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hcard : (Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, true))).card =
            fL (p.1.val - 1) p.2.val + leftIn r s H (p.1.val - 1) p.2.val := by
          have h := hcntL0 (p.1.val - 1) (by omega) p.2.val (by omega) (by omega)
          rw [← h]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
            show p.1.val - 1 + 1 = p.1.val by omega]
        rw [hcard]
        dsimp only [target]
        simp [hp]
    · have hsub :
          (∏ p : Fin (r + 1) × Fin (s + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
              (target (p.1, p.2, false))) =
          ∏ p ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (s + 1))).filter
              (fun p => 0 < p.2.val ∧ p.1.val + p.2.val = d + 1),
            ((Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card).choose
              (target (p.1, p.2, false)) := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro p _ hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [hfiber_empty (p.1, p.2, false) (by simp) (fun _ => hnot)]
        dsimp only [target]
        rw [ite_f Bool.false_ne_true, ite_f hnot]
        simp
      rw [hsub]
      apply Finset.prod_bij (fun p _ => (p.2.val - 1, p.1.val))
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        have h := Prod.mk.inj hEq
        ext <;> omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        refine ⟨(⟨q.2, by omega⟩, ⟨q.1 + 1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · ext <;> simp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hcard : (Finset.univ.filter (fun u : Fin N => cls u = (p.1, p.2, false))).card =
            fR (p.2.val - 1) p.1.val + rightIn r s H (p.2.val - 1) p.1.val := by
          have h := hcntR0 (p.2.val - 1) (by omega) p.1.val (by omega) (by omega)
          rw [← h]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcls_iff,
            show p.2.val - 1 + 1 = p.2.val by omega]
        rw [hcard]
        dsimp only [target]
        simp [hp]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

lemma card_goodPrefixes_eq {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    ∀ k, 1 ≤ k → k ≤ r + s →
      (goodPrefixes r s N H k).card =
        N.choose (H (0, 0)) * ∏ d ∈ Finset.Ico 1 k, layerFactor r s H fL fR d := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      cases k with
      | zero =>
          intro _ _
          simp [card_goodPrefixes_one]
      | succ d =>
          intro _ hle
          rw [card_goodPrefixes_step hr hs hv hle, ih (by omega) (by omega),
            Finset.prod_Ico_succ_top (show 1 ≤ d + 1 by omega), mul_assoc]

lemma prod_layerFactor_eq {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    (∏ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d) =
      (∏ j ∈ Finset.range (s + 1), ∏ t ∈ Finset.range r,
        ((∑ a ∈ Finset.range (t + 1), leftIn r s H a j) -
          (∑ a ∈ Finset.range t, leftOut r s H a j)).choose (leftOut r s H t j)) *
      (∏ i ∈ Finset.range (r + 1), ∏ t ∈ Finset.range s,
        ((∑ a ∈ Finset.range (t + 1), rightIn r s H a i) -
          (∑ a ∈ Finset.range t, rightOut r s H a i)).choose (rightOut r s H t i)) := by
  obtain ⟨_, _, _, hfL0, hfR0, hconsL, hconsR, _, _⟩ := hv
  have hlast : layerFactor r s H fL fR (r + s) = 1 := by
    dsimp only [layerFactor]
    have hL : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = r + s),
        (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hp1 : p.1 = r - 1 := by omega
      have hp2 : p.2 = s := by omega
      have hc := hconsL p.1 hp.1.1 p.2 (by omega)
      rw [show p.1 + 1 = r by omega, (hfL0 p.2 (by omega)).2, zero_add] at hc
      rw [← hc, Nat.choose_self]
    have hR : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = r + s),
        (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2)) = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have hc := hconsR p.1 hp.1.1 p.2 (by omega)
      rw [show p.1 + 1 = s by omega, (hfR0 p.2 (by omega)).2, zero_add] at hc
      rw [← hc, Nat.choose_self]
    rw [hL, hR, mul_one]
  have htop : (∏ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d) =
      ∏ d ∈ Finset.Ico 1 (r + s + 1), layerFactor r s H fL fR d := by
    rw [Finset.prod_Ico_succ_top (show 1 ≤ r + s by omega), hlast, mul_one]
  rw [htop]
  dsimp only [layerFactor]
  rw [Finset.prod_mul_distrib]
  congr 1
  · have hfib := Finset.prod_fiberwise_of_maps_to
      (s := Finset.range r ×ˢ Finset.range (s + 1))
      (t := Finset.Ico 1 (r + s + 1))
      (g := fun p : Nat × Nat => p.1 + 1 + p.2)
      (f := fun p : Nat × Nat => (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2))
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ico]; omega)
    rw [hfib, Finset.prod_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro j hj
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_range] at hj ht
    have hpref := sum_leftIn_prefix_le (fun j' hj' => (hfL0 j' hj').1) hconsL t j (by omega) (by omega)
    rw [Finset.sum_range_succ]
    congr 1
    dsimp only
    omega
  · have hfib := Finset.prod_fiberwise_of_maps_to
      (s := Finset.range s ×ˢ Finset.range (r + 1))
      (t := Finset.Ico 1 (r + s + 1))
      (g := fun p : Nat × Nat => p.2 + p.1 + 1)
      (f := fun p : Nat × Nat => (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2))
      (fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_Ico]; omega)
    rw [hfib, Finset.prod_product, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i hi
    apply Finset.prod_congr rfl
    intro t ht
    simp only [Finset.mem_range] at hi ht
    have hpref := sum_rightIn_prefix_le (fun i' hi' => (hfR0 i' hi').1) hconsR t i (by omega) (by omega)
    rw [Finset.sum_range_succ]
    congr 1
    dsimp only
    omega

lemma card_goodPrefixes_full {r s N : Nat} (hr : 0 < r) (hs : 0 < s)
    {H : Nat × Nat → Nat} {fL fR : Nat → Nat → Nat}
    (hv : ValidFlow r s N H fL fR) :
    (goodPrefixes r s N H (r + s)).card =
      N.choose (H (0, 0)) *
      (∏ j ∈ Finset.range (s + 1), ∏ t ∈ Finset.range r,
        ((∑ a ∈ Finset.range (t + 1), leftIn r s H a j) -
          (∑ a ∈ Finset.range t, leftOut r s H a j)).choose (leftOut r s H t j)) *
      (∏ i ∈ Finset.range (r + 1), ∏ t ∈ Finset.range s,
        ((∑ a ∈ Finset.range (t + 1), rightIn r s H a i) -
          (∑ a ∈ Finset.range t, rightOut r s H a i)).choose (rightOut r s H t i)) := by
  rw [card_goodPrefixes_eq hr hs hv (r + s) (by omega) le_rfl, prod_layerFactor_eq hr hs hv, mul_assoc]


-- ============================================================
-- L-lib-2049: Sharp ambiguity for N=2 and rigidity for all N
-- ============================================================

lemma ite_eq_of_iff_any {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (a b : α) (h : P ↔ Q) :
    @ite α P dP a b = @ite α Q dQ a b := by
  by_cases hp : P
  · rw [ite_t hp, ite_t (h.mp hp)]
  · rw [ite_f hp, ite_f (fun hq => hp (h.mpr hq))]

lemma ite_eq_ite_any {α : Type*} {P : Prop} (d1 d2 : Decidable P) (a b : α) :
    @ite α P d1 a b = @ite α P d2 a b :=
  ite_eq_of_iff_any a b Iff.rfl

lemma add_ite_eq_add_ite_any {P1 P2 : Prop} (d1 d1' : Decidable P1) (d2 d2' : Decidable P2) :
    (@ite Nat P1 d1 1 0) + (@ite Nat P2 d2 1 0) =
    (@ite Nat P1 d1' 1 0) + (@ite Nat P2 d2' 1 0) := by
  rw [ite_eq_ite_any d1 d1', ite_eq_ite_any d2 d2']

lemma dite_t {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : P) :
    @dite α P d t e = t h := by
  cases d with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

lemma dite_f {α : Type*} {P : Prop} {d : Decidable P} {t : P → α} {e : ¬P → α} (h : ¬P) :
    @dite α P d t e = e h := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

lemma filter_eq_filter_any {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    @Finset.filter α p d1 s = @Finset.filter α p d2 s := by
  ext x; rw [mem_filter_any, mem_filter_any]

lemma card_filter_eq_any {α : Type*} (s : Finset α) (p : α → Prop) (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card :=
  congrArg Finset.card (filter_eq_filter_any s p d1 d2)

lemma card_image_eq_any {α β : Type*} (d1 d2 : DecidableEq β) (s : Finset α) (f : α → β) :
    (@Finset.image α β d1 f s).card = (@Finset.image α β d2 f s).card :=
  card_eq_of_mem_iff fun _ => by simp only [Finset.mem_image]

lemma pair_finset_eq_any {α : Type*} (d1 d2 : DecidableEq α) (a b : α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α d1) a {b} =
    @Insert.insert α (Finset α) (@Finset.instInsert α d2) a {b} := by
  ext x
  rw [@Finset.mem_insert α d1, @Finset.mem_insert α d2]

lemma card_image_filter_eq_any {α β : Type*} (d1 d2 : DecidableEq β)
    (s : Finset α) (p : α → Prop) (dp1 dp2 : DecidablePred p) (f1 f2 : α → β)
    (hf : ∀ a, f1 a = f2 a) :
    (@Finset.image α β d1 f1 (@Finset.filter α p dp1 s)).card =
    (@Finset.image α β d2 f2 (@Finset.filter α p dp2 s)).card := by
  apply card_eq_of_mem_iff
  intro y
  simp only [Finset.mem_image, mem_filter_any, hf]

lemma card_image_singleton_any {α β : Type*} (d : DecidableEq β) (a : α) (f : α → β) :
    (@Finset.image α β d f {a}).card = 1 := by
  rw [@Finset.image_singleton α β d, Finset.card_singleton]

lemma mem_product_finset {α β : Type*} {s : Finset α} {t : Finset β} {p : α × β} :
    p ∈ s.product t ↔ p.1 ∈ s ∧ p.2 ∈ t :=
  Finset.mem_product

lemma replicate_append_mem_suffPaths (r s : Nat) :
    List.replicate r true ++ List.replicate s false ∈ suffPaths r s := by
  induction r with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      exact mem_suffPaths_zero_left.mpr rfl
  | succ r ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact mem_suffPaths_cons_true.mpr ⟨Nat.succ_pos r, by simpa using ih⟩

lemma pathMate_invol {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u : Fin (2 * (r + s + 1))) :
    pathMate r s w (pathMate r s w u) = u := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : u.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 u.val (Nat.zero_le _) (Nat.zero_le _) hw0]; omega
  have hp := lookupPair_props hnd hflat
  apply Fin.ext
  rw [pathMate_val hw, pathMate_val hw]
  exact hp.2.1

lemma pathMate_parity {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u : Fin (2 * (r + s + 1))) :
    (pathMate r s w u).val % 2 ≠ u.val % 2 := by
  have hw0 : w ∈ suffPaths (r - 0) (s - 0) := by simpa using hw
  have hnd := nodup_flatPairs_pathPairs r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 (Or.inl le_rfl)
  have hflat : u.val ∈ flatPairs (pathPairs r s 0 0 0 w) := by
    rw [mem_flatPairs_pathPairs r s w 0 0 0 u.val (Nat.zero_le _) (Nat.zero_le _) hw0]; omega
  have hpar := pathPairs_parity r s w 0 0 0 (Nat.zero_le _) (Nat.zero_le _) hw0 rfl
  have hp := lookupPair_props hnd hflat
  rw [pathMate_val hw]
  rcases hp.2.2.2 with hA | hB
  · have := hpar _ hA; omega
  · have := hpar _ hB; omega

lemma pathMate_ind_eq_pathH {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (u v : Fin (2 * (r + s + 1))) :
    (if pathMate r s w u = v then 1 else 0) =
      if u.val % 2 = 0 ∧ v.val % 2 = 1 then pathH r s w (u.val / 2, v.val / 2)
      else if u.val % 2 = 1 ∧ v.val % 2 = 0 then pathH r s w (v.val / 2, u.val / 2)
      else 0 := by
  by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
  · rw [ite_t h01, pathH_eq_mate_ind hw]
    apply ite_eq_of_iff_any
    constructor
    · intro hEq
      exact ⟨u, by omega, by rw [hEq]; omega⟩
    · rintro ⟨z, hzu, hzv⟩
      have hzeq : z = u := Fin.ext (by omega)
      subst z
      exact Fin.ext (by omega)
  · rw [ite_f h01]
    by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
    · rw [ite_t h10, pathH_eq_mate_ind hw]
      apply ite_eq_of_iff_any
      constructor
      · intro hEq
        have hEq' : pathMate r s w v = u := by rw [← hEq, pathMate_invol hw]
        exact ⟨v, by omega, by rw [hEq']; omega⟩
      · rintro ⟨z, hzv, hzu⟩
        have hzeq : z = v := Fin.ext (by omega)
        subst z
        have hEq' : pathMate r s w v = u := Fin.ext (by omega)
        rw [← hEq', pathMate_invol hw]
    · rw [ite_f h10]
      apply ite_f
      intro hEq
      have hpar := pathMate_parity hw u
      rw [hEq] at hpar
      omega

lemma pathH_eq_pathMate_ind_of_lt {r s : Nat} {w : List Bool} (hw : w ∈ suffPaths r s)
    (x y : Nat) :
    pathH r s w (x, y) =
      if hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1) then
        if pathMate r s w ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩ then 1 else 0
      else 0 := by
  by_cases hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1)
  · rw [dite_t hx]
    have h := pathMate_ind_eq_pathH hw ⟨2 * x, hx.1⟩ ⟨2 * y + 1, hx.2⟩
    have h01 : (⟨2 * x, hx.1⟩ : Fin (2 * (r + s + 1))).val % 2 = 0 ∧
        (⟨2 * y + 1, hx.2⟩ : Fin (2 * (r + s + 1))).val % 2 = 1 := by
      dsimp only; omega
    rw [ite_t h01] at h
    dsimp only at h
    rw [show 2 * x / 2 = x by omega, show (2 * y + 1) / 2 = y by omega] at h
    exact h.symm
  · rw [dite_f hx, pathH_eq_mate_ind hw]
    apply ite_f
    rintro ⟨z, hzx, hzy⟩
    have h1 := z.isLt
    have h2 := (pathMate r s w z).isLt
    omega

lemma pool_hits_iff_pathH {r s N : Nat}
    {W1 W2 : Fin N → List Bool}
    (hW1 : ∀ t, W1 t ∈ suffPaths r s) (hW2 : ∀ t, W2 t ∈ suffPaths r s) :
    (∀ u v : Fin (2 * (r + s + 1)),
      (Finset.univ.filter (fun t : Fin N => pathMate r s (W1 t) u = v)).card =
      (Finset.univ.filter (fun t : Fin N => pathMate r s (W2 t) u = v)).card) ↔
    (∀ x y : Nat,
      ∑ t : Fin N, pathH r s (W1 t) (x, y) = ∑ t : Fin N, pathH r s (W2 t) (x, y)) := by
  constructor
  · intro hhits x y
    by_cases hx : 2 * x < 2 * (r + s + 1) ∧ 2 * y + 1 < 2 * (r + s + 1)
    · have h1 : (∑ t : Fin N, pathH r s (W1 t) (x, y)) =
          (Finset.univ.filter (fun t : Fin N =>
            pathMate r s (W1 t) ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW1 t), dite_t hx]
      have h2 : (∑ t : Fin N, pathH r s (W2 t) (x, y)) =
          (Finset.univ.filter (fun t : Fin N =>
            pathMate r s (W2 t) ⟨2 * x, hx.1⟩ = ⟨2 * y + 1, hx.2⟩)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW2 t), dite_t hx]
      rw [h1, h2]
      exact hhits ⟨2 * x, hx.1⟩ ⟨2 * y + 1, hx.2⟩
    · have h1 : (∑ t : Fin N, pathH r s (W1 t) (x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW1 t), dite_f hx]
      have h2 : (∑ t : Fin N, pathH r s (W2 t) (x, y)) = 0 := by
        apply Finset.sum_eq_zero; intro t _
        rw [pathH_eq_pathMate_ind_of_lt (hW2 t), dite_f hx]
      rw [h1, h2]
  · intro hH u v
    rw [Finset.card_filter, Finset.card_filter]
    have h1 : (∑ t : Fin N, if pathMate r s (W1 t) u = v then 1 else 0) =
        if u.val % 2 = 0 ∧ v.val % 2 = 1 then ∑ t : Fin N, pathH r s (W1 t) (u.val / 2, v.val / 2)
        else if u.val % 2 = 1 ∧ v.val % 2 = 0 then ∑ t : Fin N, pathH r s (W1 t) (v.val / 2, u.val / 2)
        else 0 := by
      by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
      · rw [ite_t h01]; apply Finset.sum_congr rfl; intro t _
        rw [pathMate_ind_eq_pathH (hW1 t), ite_t h01]
      · rw [ite_f h01]
        by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
        · rw [ite_t h10]; apply Finset.sum_congr rfl; intro t _
          rw [pathMate_ind_eq_pathH (hW1 t), ite_f h01, ite_t h10]
        · rw [ite_f h10]; apply Finset.sum_eq_zero; intro t _
          rw [pathMate_ind_eq_pathH (hW1 t), ite_f h01, ite_f h10]
    have h2 : (∑ t : Fin N, if pathMate r s (W2 t) u = v then 1 else 0) =
        if u.val % 2 = 0 ∧ v.val % 2 = 1 then ∑ t : Fin N, pathH r s (W2 t) (u.val / 2, v.val / 2)
        else if u.val % 2 = 1 ∧ v.val % 2 = 0 then ∑ t : Fin N, pathH r s (W2 t) (v.val / 2, u.val / 2)
        else 0 := by
      by_cases h01 : u.val % 2 = 0 ∧ v.val % 2 = 1
      · rw [ite_t h01]; apply Finset.sum_congr rfl; intro t _
        rw [pathMate_ind_eq_pathH (hW2 t), ite_t h01]
      · rw [ite_f h01]
        by_cases h10 : u.val % 2 = 1 ∧ v.val % 2 = 0
        · rw [ite_t h10]; apply Finset.sum_congr rfl; intro t _
          rw [pathMate_ind_eq_pathH (hW2 t), ite_f h01, ite_t h10]
        · rw [ite_f h10]; apply Finset.sum_eq_zero; intro t _
          rw [pathMate_ind_eq_pathH (hW2 t), ite_f h01, ite_f h10]
    rw [h1, h2, hH (u.val / 2) (v.val / 2), hH (v.val / 2) (u.val / 2)]

lemma prefState_mono_le {L k1 k2 : Nat} (h12 : k1 ≤ k2) (h2 : k2 ≤ L) (f : Fin L → Bool) :
    (prefState k1 (pref L k1 (by omega) f)).1 ≤ (prefState k2 (pref L k2 h2 f)).1 ∧
    (prefState k1 (pref L k1 (by omega) f)).2.1 ≤ (prefState k2 (pref L k2 h2 f)).2.1 :=
  prefState_mono k1 h12 (pref L k2 h2 f)

lemma prefState_true_count : ∀ d (f : Fin d → Bool),
    (prefState d f).1 = (Finset.univ.filter (fun i : Fin d => f i = true)).card
  | 0, _ => by simp [prefState]
  | d + 1, f => by
      have ih := prefState_true_count d (initFn f)
      have hsplit : (Finset.univ.filter (fun i : Fin (d + 1) => f i = true)).card =
          (Finset.univ.filter (fun i : Fin d => initFn f i = true)).card +
            (if f ⟨d, by omega⟩ = true then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      rw [hsplit, ← ih]
      dsimp only [prefState]
      cases f ⟨d, by omega⟩ <;> simp

lemma prefState_false_count : ∀ d (f : Fin d → Bool),
    (prefState d f).2.1 = (Finset.univ.filter (fun i : Fin d => f i = false)).card := by
  intro d f
  have hsum := prefState_sum d f
  have ht := prefState_true_count d f
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
    (p := fun i : Fin d => f i = true)
  rw [Finset.card_univ, Fintype.card_fin] at htot
  have hnot : (Finset.univ.filter (fun i : Fin d => ¬ (f i = true))) =
      Finset.univ.filter (fun i : Fin d => f i = false) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases f i <;> simp
  rw [hnot] at htot
  omega

-- ============================================================
-- Section B: Exact 2^splits formula for N = 2
-- ============================================================

def isSplit {L : Nat} (f0 f1 : Fin L → Bool) (d : Nat) : Prop :=
  ∃ hd : d < L,
    prefState d (pref L d (by omega) f0) = prefState d (pref L d (by omega) f1) ∧
    f0 ⟨d, hd⟩ ≠ f1 ⟨d, hd⟩

noncomputable def splits {L : Nat} (f0 f1 : Fin L → Bool) : Finset Nat :=
  filterC (Finset.range L) (isSplit f0 f1)

lemma mem_splits_iff {L : Nat} {f0 f1 : Fin L → Bool} {d : Nat} :
    d ∈ splits f0 f1 ↔ isSplit f0 f1 d := by
  simp only [splits, mem_filterC, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma choose_fin2_card (P Q : Fin 2 → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ u, Q u → P u) :
    (Finset.univ.filter P).card.choose (Finset.univ.filter Q).card =
      if P 0 ∧ P 1 ∧ ¬ (Q 0 ↔ Q 1) then 2 else 1 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two]
  by_cases hp0 : P 0 <;> by_cases hp1 : P 1 <;> by_cases hq0 : Q 0 <;> by_cases hq1 : Q 1
  all_goals first
    | exact absurd (hPQ 0 hq0) hp0
    | exact absurd (hPQ 1 hq1) hp1
    | simp [hp0, hp1, hq0, hq1]

lemma card_goodPrefixes_two {r s : Nat} (hr : 0 < r) (hs : 0 < s)
    {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r) :
    let H := fun p => pathH r s (toList f0) p + pathH r s (toList f1) p
    (goodPrefixes r s 2 H (r + s)).card = 2 ^ (splits f0 f1).card := by
  intro H
  let W0 : Fin 2 → Fin (r + s) → Bool := fun u => if u = 0 then f0 else f1
  have hW0_0 : W0 0 = f0 := rfl
  have hW0_1 : W0 1 = f1 := rfl
  have hW0mem : ∀ u : Fin 2, toList (W0 u) ∈ suffPaths r s := by
    intro u
    rw [toList_mem_suffPaths_iff]
    fin_cases u
    · exact hf0
    · exact hf1
  have hW0H : ∀ x y, H (x, y) = ∑ u : Fin 2, pathH r s (toList (W0 u)) (x, y) := by
    intro x y
    rw [Fin.sum_univ_two]
    rfl
  let fL : Nat → Nat → Nat := fun k j => ∑ u : Fin 2, pathFL r s (toList (W0 u)) k j
  let fR : Nat → Nat → Nat := fun k i => ∑ u : Fin 2, pathFR r s (toList (W0 u)) k i
  have hv : ValidFlow r s 2 H fL fR := sum_validFlow_of_pool hr hs H (fun u => toList (W0 u)) hW0mem hW0H
  have hGP0 : GoodPrefix r s 2 H (r + s) W0 :=
    (goodPrefix_iff_realizes hr hs hv W0).mpr ⟨hW0mem, hW0H⟩
  rw [card_goodPrefixes_eq hr hs hv (r + s) (by omega) le_rfl]
  let g : Nat → Nat := fun d => @ite Nat (isSplit f0 f1 d) (Classical.propDecidable _) 2 1
  have h0 : (2).choose (H (0, 0)) = g 0 := by
    dsimp only [g]
    have hH0 : H (0, 0) = (if f0 ⟨0, by omega⟩ = true then 1 else 0) +
        (if f1 ⟨0, by omega⟩ = true then 1 else 0) := by
      dsimp only [H]
      rw [pathH_toList_zero_zero hr hs hf0, pathH_toList_zero_zero hr hs hf1]
    have his0 : isSplit f0 f1 0 ↔ f0 ⟨0, by omega⟩ ≠ f1 ⟨0, by omega⟩ := by
      constructor
      · rintro ⟨_, _, hne⟩; exact hne
      · intro hne; exact ⟨by omega, rfl, hne⟩
    rw [hH0]
    cases hb0 : f0 ⟨0, by omega⟩ <;> cases hb1 : f1 ⟨0, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_f (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_t (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ite_t (by rw [his0, hb0, hb1]; simp)]; rfl
    · simp only [↓reduceIte]
      rw [ite_f (by rw [his0, hb0, hb1]; simp)]; rfl
  have hstep : ∀ d ∈ Finset.Ico 1 (r + s), layerFactor r s H fL fR d = g d := by
    intro d hd
    dsimp only [g]
    simp only [Finset.mem_Ico] at hd
    obtain ⟨hbd_d, hcntL_d, hcntR_d⟩ := goodPrefix_state_counts hr hs hv d (by omega) (by omega)
      (fun u => pref (r + s) d (by omega) (W0 u)) (goodPrefix_pref (by omega) hGP0)
    let st0 := prefState d (pref (r + s) d (by omega) f0)
    let st1 := prefState d (pref (r + s) d (by omega) f1)
    have hLterm : ∀ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
        (fL p.1 p.2 + leftIn r s H p.1 p.2).choose (leftOut r s H p.1 p.2) =
          if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧
              f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩ then 2 else 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [← hcntL_d p.1 hp.1.1 p.2 (by omega) hp.2,
          ← goodPrefix_leftOut_eq hGP0 hp.1.1 (by omega) hp.2 hd.2]
      rw [choose_fin2_card _ _ (fun _ h => h.1)]
      apply ite_eq_of_iff_any
      rw [hW0_0, hW0_1]
      dsimp only [st0, st1]
      simp only [and_congr_right_iff]
      intro h0eq h1eq
      simp only [h0eq, h1eq, true_and]
      cases f0 ⟨d, hd.2⟩ <;> cases f1 ⟨d, hd.2⟩ <;> simp
    have hRterm : ∀ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
        (fR p.1 p.2 + rightIn r s H p.1 p.2).choose (rightOut r s H p.1 p.2) =
          if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧
              f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩ then 2 else 1 := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [← hcntR_d p.1 hp.1.1 p.2 (by omega) hp.2,
          ← goodPrefix_rightOut_eq hGP0 hp.1.1 (by omega) hp.2 hd.2]
      rw [choose_fin2_card _ _ (fun _ h => h.1)]
      apply ite_eq_of_iff_any
      rw [hW0_0, hW0_1]
      dsimp only [st0, st1]
      simp only [and_congr_right_iff]
      intro h0eq h1eq
      simp only [h0eq, h1eq, true_and]
      cases f0 ⟨d, hd.2⟩ <;> cases f1 ⟨d, hd.2⟩ <;> simp
    dsimp only [layerFactor]
    rw [Finset.prod_congr rfl hLterm, Finset.prod_congr rfl hRterm]
    by_cases hsp : isSplit f0 f1 d
    · rw [ite_t hsp]
      rcases hsp with ⟨_, hstEq, hbitNe⟩
      have hstEq' : st0 = st1 := hstEq
      have hsum0 : st0.1 + st0.2.1 = d := prefState_sum d (pref (r + s) d (by omega) f0)
      have hpos0 := prefState_pos hd.1 (pref (r + s) d (by omega) f0)
      have hbd0 := stepPair_bounds hr hs hf0 ⟨d, hd.2⟩
      have hbd1 := stepPair_bounds hr hs hf1 ⟨d, hd.2⟩
      dsimp only at hbd0 hbd1
      have hlt_r : st0.1 < r := by
        cases hb0 : f0 ⟨d, hd.2⟩
        · have hb1 : f1 ⟨d, hd.2⟩ = true := by cases hb1 : f1 ⟨d, hd.2⟩ <;> simp_all
          have h1 := hbd1.2.2.1 hb1
          rw [← hstEq] at h1
          exact h1
        · exact hbd0.2.2.1 hb0
      have hlt_s : st0.2.1 < s := by
        cases hb0 : f0 ⟨d, hd.2⟩
        · exact hbd0.2.2.2 hb0
        · have hb1 : f1 ⟨d, hd.2⟩ = false := by cases hb1 : f1 ⟨d, hd.2⟩ <;> simp_all
          have h1 := hbd1.2.2.2 hb1
          rw [← hstEq] at h1
          exact h1
      cases hisL : st0.2.2 with
      | true =>
          have hi0 : 0 < st0.1 := hpos0.1 hisL
          have hLprod : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
              if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 2 := by
            rw [Finset.prod_eq_single (st0.1 - 1, st0.2.1)]
            · apply ite_t
              have hst_eq : st0 = (st0.1 - 1 + 1, st0.2.1, true) :=
                Prod.ext (by dsimp only; omega) (Prod.ext rfl hisL)
              exact ⟨hst_eq, hstEq'.symm.trans hst_eq, hbitNe⟩
            · intro p _ hpne
              apply ite_f
              rintro ⟨h1, _, _⟩
              apply hpne
              exact Prod.ext (by rw [h1]; dsimp only; omega) (by rw [h1])
            · intro hnot
              exfalso; apply hnot
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          have hRprod : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
              if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 1 := by
            apply Finset.prod_eq_one
            intro p _
            apply ite_f
            rintro ⟨h1, _, _⟩
            have := congrArg (fun x => x.2.2) h1
            rw [hisL] at this; exact Bool.noConfusion this
          rw [hLprod, hRprod, mul_one]
      | false =>
          have hj0 : 0 < st0.2.1 := hpos0.2 hisL
          have hLprod : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
              if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 1 := by
            apply Finset.prod_eq_one
            intro p _
            apply ite_f
            rintro ⟨h1, _, _⟩
            have := congrArg (fun x => x.2.2) h1
            rw [hisL] at this; exact Bool.noConfusion this
          have hRprod : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
              if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
              then 2 else 1) = 2 := by
            rw [Finset.prod_eq_single (st0.2.1 - 1, st0.1)]
            · apply ite_t
              have hst_eq : st0 = (st0.1, st0.2.1 - 1 + 1, false) :=
                Prod.ext rfl (Prod.ext (by dsimp only; omega) hisL)
              exact ⟨hst_eq, hstEq'.symm.trans hst_eq, hbitNe⟩
            · intro p _ hpne
              apply ite_f
              rintro ⟨h1, _, _⟩
              apply hpne
              exact Prod.ext (by rw [h1]; dsimp only; omega) (by rw [h1])
            · intro hnot
              exfalso; apply hnot
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
          rw [hLprod, hRprod, one_mul]
    · rw [ite_f hsp]
      have hL1 : (∏ p ∈ (Finset.range r ×ˢ Finset.range (s + 1)).filter (fun p => p.1 + 1 + p.2 = d),
          if st0 = (p.1 + 1, p.2, true) ∧ st1 = (p.1 + 1, p.2, true) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
          then 2 else 1) = 1 := by
        apply Finset.prod_eq_one; intro p _; apply ite_f
        rintro ⟨h1, h2, hne⟩; exact hsp ⟨hd.2, h1.trans h2.symm, hne⟩
      have hR1 : (∏ p ∈ (Finset.range s ×ˢ Finset.range (r + 1)).filter (fun p => p.2 + p.1 + 1 = d),
          if st0 = (p.2, p.1 + 1, false) ∧ st1 = (p.2, p.1 + 1, false) ∧ f0 ⟨d, hd.2⟩ ≠ f1 ⟨d, hd.2⟩
          then 2 else 1) = 1 := by
        apply Finset.prod_eq_one; intro p _; apply ite_f
        rintro ⟨h1, h2, hne⟩; exact hsp ⟨hd.2, h1.trans h2.symm, hne⟩
      rw [hL1, hR1, mul_one]
  rw [h0, Finset.prod_congr rfl hstep]
  have hrange : Finset.range (r + s) = insert 0 (Finset.Ico 1 (r + s)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0not : 0 ∉ Finset.Ico 1 (r + s) := by simp
  rw [← Finset.prod_insert h0not, ← hrange]
  have hprod_eq : (∏ d ∈ splits f0 f1, g d) = ∏ _d ∈ splits f0 f1, 2 := by
    apply Finset.prod_congr rfl
    intro d hd; rw [mem_splits_iff] at hd; exact ite_t hd
  rw [← Finset.prod_const, ← hprod_eq]
  symm
  apply Finset.prod_subset
  · intro d hd; simp only [splits, mem_filterC] at hd; exact hd.1
  · intro d _ hnot
    rw [mem_splits_iff] at hnot
    exact ite_f hnot

-- ============================================================
-- Section C: Upper bound on splits
-- ============================================================

lemma split_gap {L : Nat} {f0 f1 : Fin L → Bool} {d1 d2 : Nat}
    (h12 : d1 < d2) (h1 : isSplit f0 f1 d1) (h2 : isSplit f0 f1 d2) :
    (prefState d1 (pref L d1 (Nat.le_of_lt h1.1) f0)).1 + 1 ≤
      (prefState d2 (pref L d2 (Nat.le_of_lt h2.1) f0)).1 ∧
    (prefState d1 (pref L d1 (Nat.le_of_lt h1.1) f0)).2.1 + 1 ≤
      (prefState d2 (pref L d2 (Nat.le_of_lt h2.1) f0)).2.1 ∧
    d1 + 3 ≤ d2 := by
  rcases h1 with ⟨hd1, hst1, hne1⟩
  rcases h2 with ⟨hd2, hst2, _⟩
  have hstep0 : prefState (d1 + 1) (pref L (d1 + 1) (by omega) f0) =
      let st := prefState d1 (pref L d1 (by omega) f0)
      if f0 ⟨d1, hd1⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  have hstep1 : prefState (d1 + 1) (pref L (d1 + 1) (by omega) f1) =
      let st := prefState d1 (pref L d1 (by omega) f1)
      if f1 ⟨d1, hd1⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  have hm0 := prefState_mono_le (show d1 + 1 ≤ d2 by omega) (by omega) f0
  have hm1 := prefState_mono_le (show d1 + 1 ≤ d2 by omega) (by omega) f1
  rw [hstep0] at hm0
  rw [hstep1, ← hst1, ← hst2] at hm1
  have hsum1 := prefState_sum d1 (pref L d1 (by omega) f0)
  have hsum2 := prefState_sum d2 (pref L d2 (by omega) f0)
  have h2bounds :
      (prefState d1 (pref L d1 (by omega) f0)).1 + 1 ≤ (prefState d2 (pref L d2 (by omega) f0)).1 ∧
      (prefState d1 (pref L d1 (by omega) f0)).2.1 + 1 ≤ (prefState d2 (pref L d2 (by omega) f0)).2.1 := by
    cases hb0 : f0 ⟨d1, hd1⟩ <;> cases hb1 : f1 ⟨d1, hd1⟩
    · exact absurd (hb0.trans hb1.symm) hne1
    · rw [hb0] at hm0; rw [hb1] at hm1; simp only [↓reduceIte, Bool.false_eq_true] at hm0 hm1
      exact ⟨hm1.1, hm0.2⟩
    · rw [hb0] at hm0; rw [hb1] at hm1; simp only [↓reduceIte, Bool.false_eq_true] at hm0 hm1
      exact ⟨hm0.1, hm1.2⟩
    · exact absurd (hb0.trans hb1.symm) hne1
  refine ⟨h2bounds.1, h2bounds.2, ?_⟩
  by_contra hlt3
  have hd2_eq : d2 = d1 + 2 := by omega
  have hst2_eq : prefState (d1 + 2) (pref L (d1 + 2) (by omega) f0) =
      prefState (d1 + 2) (pref L (d1 + 2) (by omega) f1) := by
    rw [prefState_pref_congr (by omega) (by omega) hd2_eq.symm f0,
        prefState_pref_congr (by omega) (by omega) hd2_eq.symm f1]
    exact hst2
  have hstep2_0 : prefState (d1 + 2) (pref L (d1 + 2) (by omega) f0) =
      let st := prefState (d1 + 1) (pref L (d1 + 1) (by omega) f0)
      if f0 ⟨d1 + 1, by omega⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  have hstep2_1 : prefState (d1 + 2) (pref L (d1 + 2) (by omega) f1) =
      let st := prefState (d1 + 1) (pref L (d1 + 1) (by omega) f1)
      if f1 ⟨d1 + 1, by omega⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  rw [hstep2_0, hstep2_1, hstep0, hstep1, ← hst1] at hst2_eq
  cases hb0 : f0 ⟨d1, hd1⟩ <;> cases hb1 : f1 ⟨d1, hd1⟩
  · exact absurd (hb0.trans hb1.symm) hne1
  · cases hc0 : f0 ⟨d1 + 1, by omega⟩ <;> cases hc1 : f1 ⟨d1 + 1, by omega⟩ <;>
      (rw [hb0, hb1, hc0, hc1] at hst2_eq;
       simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq] at hst2_eq;
       first | omega | exact hst2_eq.2.2)
  · cases hc0 : f0 ⟨d1 + 1, by omega⟩ <;> cases hc1 : f1 ⟨d1 + 1, by omega⟩ <;>
      (rw [hb0, hb1, hc0, hc1] at hst2_eq;
       simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq] at hst2_eq;
       first | omega | exact hst2_eq.2.2)
  · exact absurd (hb0.trans hb1.symm) hne1

lemma split_end {r s : Nat} {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r)
    {d : Nat} (hd : isSplit f0 f1 d) :
    (prefState d (pref (r + s) d (Nat.le_of_lt hd.1) f0)).1 + 1 ≤ r ∧
    (prefState d (pref (r + s) d (Nat.le_of_lt hd.1) f0)).2.1 + 1 ≤ s ∧
    d + 2 ≤ r + s := by
  rcases hd with ⟨hlt, hst, hne⟩
  have hsum0 := prefState_sum (r + s) f0
  have hsum1 := prefState_sum (r + s) f1
  have hsumd := prefState_sum d (pref (r + s) d (by omega) f0)
  have hm0 := prefState_mono (d + 1) (by omega) f0
  have hm1 := prefState_mono (d + 1) (by omega) f1
  have hstep0 : prefState (d + 1) (pref (r + s) (d + 1) (by omega) f0) =
      let st := prefState d (pref (r + s) d (by omega) f0)
      if f0 ⟨d, hlt⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  have hstep1 : prefState (d + 1) (pref (r + s) (d + 1) (by omega) f1) =
      let st := prefState d (pref (r + s) d (by omega) f1)
      if f1 ⟨d, hlt⟩ then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
  rw [hstep0] at hm0
  rw [hstep1, ← hst] at hm1
  by_cases hb0 : f0 ⟨d, hlt⟩ = true
  · have hb1 : f1 ⟨d, hlt⟩ = false := by cases h : f1 ⟨d, hlt⟩ <;> simp_all
    rw [hb0] at hm0; rw [hb1] at hm1; simp only [↓reduceIte, Bool.false_eq_true] at hm0 hm1; omega
  · have hb0' : f0 ⟨d, hlt⟩ = false := Bool.eq_false_iff.mpr hb0
    have hb1 : f1 ⟨d, hlt⟩ = true := by cases h : f1 ⟨d, hlt⟩ <;> simp_all
    rw [hb0'] at hm0; rw [hb1] at hm1; simp only [↓reduceIte, Bool.false_eq_true] at hm0 hm1; omega

lemma splits_subset_bound {r s : Nat} {f0 f1 : Fin (r + s) → Bool} :
    ∀ n (S : Finset Nat), S.card = n → (hS : ∀ d ∈ S, isSplit f0 f1 d) → (hne : S.Nonempty) →
      S.card - 1 ≤ (prefState (S.max' hne) (pref (r + s) (S.max' hne)
        (Nat.le_of_lt (hS (S.max' hne) (Finset.max'_mem S hne)).1) f0)).1 ∧
      S.card - 1 ≤ (prefState (S.max' hne) (pref (r + s) (S.max' hne)
        (Nat.le_of_lt (hS (S.max' hne) (Finset.max'_mem S hne)).1) f0)).2.1 ∧
      3 * (S.card - 1) ≤ S.max' hne := by
  intro n
  induction n with
  | zero =>
      intro S hcard _ hne
      have := Finset.card_pos.mpr hne
      omega
  | succ n ih =>
      intro S hcard hS hne
      cases n with
      | zero =>
          rw [hcard]; simp
      | succ m =>
          let dmax := S.max' hne
          let S' := S.erase dmax
          have hmem_max : dmax ∈ S := Finset.max'_mem S hne
          have hcard' : S'.card = m + 1 := by
            rw [Finset.card_erase_of_mem hmem_max, hcard]; omega
          have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
          have hS' : ∀ d ∈ S', isSplit f0 f1 d := fun d hd => hS d (Finset.mem_of_mem_erase hd)
          have hih := ih S' hcard' hS' hne'
          let d' := S'.max' hne'
          have hd'_mem : d' ∈ S' := Finset.max'_mem S' hne'
          have hd'_lt : d' < dmax := by
            have hle : d' ≤ dmax := Finset.le_max' S d' (Finset.mem_of_mem_erase hd'_mem)
            have hne_d : d' ≠ dmax := (Finset.mem_erase.mp hd'_mem).1
            omega
          have hgap := split_gap hd'_lt (hS' d' hd'_mem) (hS dmax hmem_max)
          dsimp only [dmax, d'] at hgap
          omega

lemma splits_card_le {r s : Nat} {f0 f1 : Fin (r + s) → Bool}
    (hf0 : (prefState (r + s) f0).1 = r) (hf1 : (prefState (r + s) f1).1 = r) :
    (splits f0 f1).card ≤ min (min r s) ((r + s + 1) / 3) := by
  by_cases hne : (splits f0 f1).Nonempty
  · have hS : ∀ d ∈ splits f0 f1, isSplit f0 f1 d := fun _ hd => mem_splits_iff.mp hd
    have hb := splits_subset_bound (splits f0 f1).card (splits f0 f1) rfl hS hne
    have hend := split_end hf0 hf1 (hS _ (Finset.max'_mem _ hne))
    have hpos : 0 < (splits f0 f1).card := Finset.card_pos.mpr hne
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma splits_pos_of_ne {L : Nat} {f0 f1 : Fin L → Bool} (hne : f0 ≠ f1) :
    0 < (splits f0 f1).card := by
  have hex : ∃ d : Nat, ∃ hd : d < L, f0 ⟨d, hd⟩ ≠ f1 ⟨d, hd⟩ := by
    by_contra h
    push Not at h
    apply hne
    funext k
    exact h k.val k.isLt
  classical
  let d := Nat.find hex
  have hd_spec : ∃ hd : d < L, f0 ⟨d, hd⟩ ≠ f1 ⟨d, hd⟩ := Nat.find_spec hex
  rcases hd_spec with ⟨hdlt, hdne⟩
  have hprefEq : pref L d (by omega) f0 = pref L d (by omega) f1 := by
    funext k
    have hlt : k.val < d := k.isLt
    have hmin := Nat.find_min hex hlt
    push Not at hmin
    exact hmin (by omega)
  have hmem : d ∈ splits f0 f1 := mem_splits_iff.mpr ⟨hdlt, by rw [hprefEq], hdne⟩
  exact Finset.card_pos.mpr ⟨d, hmem⟩

-- ============================================================
-- Section D: Tight witness construction for h ≥ 2
-- ============================================================

def wBit0 (h a eT off k : Nat) : Bool :=
  if k < eT then true
  else if k < off then false
  else
    let q := (k - off) / 3
    let rem := (k - off) % 3
    if q < h - 1 then
      if rem = 0 then true
      else if rem = 1 then false
      else decide (q < a)
    else
      if rem = 0 then true else false

def wBit1 (h a eT off k : Nat) : Bool :=
  if k < eT then true
  else if k < off then false
  else
    let q := (k - off) / 3
    let rem := (k - off) % 3
    if q < h - 1 then
      if rem = 0 then false
      else if rem = 1 then true
      else decide (q < a)
    else
      if rem = 0 then false else true

lemma witness_exists {r s : Nat} (hh : 2 ≤ min (min r s) ((r + s + 1) / 3)) :
    ∃ f0 f1 : Fin (r + s) → Bool,
      (prefState (r + s) f0).1 = r ∧
      (prefState (r + s) f1).1 = r ∧
      f0 ≠ f1 ∧
      (splits f0 f1).card = min (min r s) ((r + s + 1) / 3) := by
  generalize hhDef : min (min r s) ((r + s + 1) / 3) = h at hh ⊢
  generalize haDef : min (r - h) (h - 1) = a
  generalize hbDef : (h - 1) - a = b
  generalize heTDef : r - h - a = eT
  generalize heFDef : s - h - b = eF
  generalize hoffDef : eT + eF = off
  have hhr : h ≤ r := by omega
  have hhs : h ≤ s := by omega
  have hh3 : 3 * h ≤ r + s + 1 := by omega
  have hab : a + b = h - 1 := by omega
  have hr_eq : eT + h + a = r := by omega
  have hs_eq : eF + h + b = s := by omega
  have hoff_eq : off + 3 * (h - 1) + 2 = r + s := by omega
  let f0 : Fin (r + s) → Bool := fun k => wBit0 h a eT off k.val
  let f1 : Fin (r + s) → Bool := fun k => wBit1 h a eT off k.val
  have hbit0_eT : ∀ k < eT, wBit0 h a eT off k = true := by
    intro k hk; dsimp only [wBit0]; rw [ite_t hk]
  have hbit1_eT : ∀ k < eT, wBit1 h a eT off k = true := by
    intro k hk; dsimp only [wBit1]; rw [ite_t hk]
  have hbit0_eF : ∀ k, eT ≤ k → k < off → wBit0 h a eT off k = false := by
    intro k h1 h2; dsimp only [wBit0]; rw [ite_f (by omega), ite_t h2]
  have hbit1_eF : ∀ k, eT ≤ k → k < off → wBit1 h a eT off k = false := by
    intro k h1 h2; dsimp only [wBit1]; rw [ite_f (by omega), ite_t h2]
  have hbit0_blk0 : ∀ q < h, wBit0 h a eT off (off + 3 * q) = true := by
    intro q hq; dsimp only [wBit0]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q - off) / 3 = q by omega,
        show (off + 3 * q - off) % 3 = 0 by omega]
    by_cases hql : q < h - 1 <;> simp [hql]
  have hbit1_blk0 : ∀ q < h, wBit1 h a eT off (off + 3 * q) = false := by
    intro q hq; dsimp only [wBit1]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q - off) / 3 = q by omega,
        show (off + 3 * q - off) % 3 = 0 by omega]
    by_cases hql : q < h - 1 <;> simp [hql]
  have hbit0_blk1 : ∀ q < h, wBit0 h a eT off (off + 3 * q + 1) = false := by
    intro q hq; dsimp only [wBit0]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q + 1 - off) / 3 = q by omega,
        show (off + 3 * q + 1 - off) % 3 = 1 by omega]
    by_cases hql : q < h - 1 <;> simp [hql]
  have hbit1_blk1 : ∀ q < h, wBit1 h a eT off (off + 3 * q + 1) = true := by
    intro q hq; dsimp only [wBit1]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q + 1 - off) / 3 = q by omega,
        show (off + 3 * q + 1 - off) % 3 = 1 by omega]
    by_cases hql : q < h - 1 <;> simp [hql]
  have hbit0_blk2 : ∀ q < h - 1, wBit0 h a eT off (off + 3 * q + 2) = decide (q < a) := by
    intro q hq; dsimp only [wBit0]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q + 2 - off) / 3 = q by omega,
        show (off + 3 * q + 2 - off) % 3 = 2 by omega]
    simp [hq]
  have hbit1_blk2 : ∀ q < h - 1, wBit1 h a eT off (off + 3 * q + 2) = decide (q < a) := by
    intro q hq; dsimp only [wBit1]
    rw [ite_f (by omega), ite_f (by omega),
        show (off + 3 * q + 2 - off) / 3 = q by omega,
        show (off + 3 * q + 2 - off) % 3 = 2 by omega]
    simp [hq]
  have hpref_eT : ∀ k (hk : k ≤ eT),
      prefState k (pref (r + s) k (by omega) f0) = prefState k (pref (r + s) k (by omega) f1) ∧
      (prefState k (pref (r + s) k (by omega) f0)).1 = k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ k ih =>
        intro hk
        obtain ⟨heq, hc⟩ := ih (by omega)
        have hs0 : prefState (k + 1) (pref (r + s) (k + 1) (by omega) f0) =
            let st := prefState k (pref (r + s) k (by omega) f0)
            if wBit0 h a eT off k then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs1 : prefState (k + 1) (pref (r + s) (k + 1) (by omega) f1) =
            let st := prefState k (pref (r + s) k (by omega) f1)
            if wBit1 h a eT off k then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        rw [hs0, hs1, hbit0_eT k (by omega), hbit1_eT k (by omega), heq]
        constructor
        · rfl
        · simp only [↓reduceIte]; rw [← heq, hc]
  have hpref_off : ∀ j (hj : j ≤ eF),
      prefState (eT + j) (pref (r + s) (eT + j) (by omega) f0) =
        prefState (eT + j) (pref (r + s) (eT + j) (by omega) f1) ∧
      (prefState (eT + j) (pref (r + s) (eT + j) (by omega) f0)).1 = eT := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using hpref_eT eT le_rfl
    | succ j ih =>
        intro hj
        obtain ⟨heq, hc⟩ := ih (by omega)
        have hs0 : prefState (eT + j + 1) (pref (r + s) (eT + j + 1) (by omega) f0) =
            let st := prefState (eT + j) (pref (r + s) (eT + j) (by omega) f0)
            if wBit0 h a eT off (eT + j) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs1 : prefState (eT + j + 1) (pref (r + s) (eT + j + 1) (by omega) f1) =
            let st := prefState (eT + j) (pref (r + s) (eT + j) (by omega) f1)
            if wBit1 h a eT off (eT + j) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        rw [prefState_pref_congr (by omega) (by omega) (show eT + (j + 1) = eT + j + 1 by omega) f0,
            prefState_pref_congr (by omega) (by omega) (show eT + (j + 1) = eT + j + 1 by omega) f1]
        rw [hs0, hs1, hbit0_eF (eT + j) (by omega) (by omega),
            hbit1_eF (eT + j) (by omega) (by omega), heq]
        constructor
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [← heq, hc]
  have hpref_blk : ∀ q (hq : q ≤ h - 1),
      prefState (off + 3 * q) (pref (r + s) (off + 3 * q) (by omega) f0) =
        prefState (off + 3 * q) (pref (r + s) (off + 3 * q) (by omega) f1) ∧
      (prefState (off + 3 * q) (pref (r + s) (off + 3 * q) (by omega) f0)).1 =
        eT + q + min q a := by
    intro q
    induction q with
    | zero =>
        intro _
        have h0 := hpref_off eF le_rfl
        rw [prefState_pref_congr (by omega) (by omega) (show off + 3 * 0 = eT + eF by omega) f0,
            prefState_pref_congr (by omega) (by omega) (show off + 3 * 0 = eT + eF by omega) f1]
        simpa only [Nat.add_zero, Nat.zero_min] using h0
    | succ q ih =>
        intro hq
        obtain ⟨heq, hc⟩ := ih (by omega)
        have hEq3 : off + 3 * (q + 1) = off + 3 * q + 1 + 1 + 1 := by omega
        rw [prefState_pref_congr (by omega) (by omega) hEq3 f0,
            prefState_pref_congr (by omega) (by omega) hEq3 f1]
        have hs0_1 : prefState (off + 3 * q + 1) (pref (r + s) (off + 3 * q + 1) (by omega) f0) =
            let st := prefState (off + 3 * q) (pref (r + s) (off + 3 * q) (by omega) f0)
            if wBit0 h a eT off (off + 3 * q) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs1_1 : prefState (off + 3 * q + 1) (pref (r + s) (off + 3 * q + 1) (by omega) f1) =
            let st := prefState (off + 3 * q) (pref (r + s) (off + 3 * q) (by omega) f1)
            if wBit1 h a eT off (off + 3 * q) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs0_2 : prefState (off + 3 * q + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1) (by omega) f0) =
            let st := prefState (off + 3 * q + 1) (pref (r + s) (off + 3 * q + 1) (by omega) f0)
            if wBit0 h a eT off (off + 3 * q + 1) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs1_2 : prefState (off + 3 * q + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1) (by omega) f1) =
            let st := prefState (off + 3 * q + 1) (pref (r + s) (off + 3 * q + 1) (by omega) f1)
            if wBit1 h a eT off (off + 3 * q + 1) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs0_3 : prefState (off + 3 * q + 1 + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1 + 1) (by omega) f0) =
            let st := prefState (off + 3 * q + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1) (by omega) f0)
            if wBit0 h a eT off (off + 3 * q + 2) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        have hs1_3 : prefState (off + 3 * q + 1 + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1 + 1) (by omega) f1) =
            let st := prefState (off + 3 * q + 1 + 1) (pref (r + s) (off + 3 * q + 1 + 1) (by omega) f1)
            if wBit1 h a eT off (off + 3 * q + 2) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
        rw [hs0_3, hs1_3, hs0_2, hs1_2, hs0_1, hs1_1,
            hbit0_blk0 q (by omega), hbit1_blk0 q (by omega),
            hbit0_blk1 q (by omega), hbit1_blk1 q (by omega),
            hbit0_blk2 q (by omega), hbit1_blk2 q (by omega), heq]
        by_cases hqa : q < a
        · simp only [hqa, decide_true, ↓reduceIte, Bool.false_eq_true]
          exact ⟨trivial, by rw [← heq, hc]; omega⟩
        · simp only [hqa, decide_false, ↓reduceIte, Bool.false_eq_true]
          exact ⟨trivial, by rw [← heq, hc]; omega⟩
  obtain ⟨heq_last, hc_last⟩ := hpref_blk (h - 1) le_rfl
  have hfin0 : (prefState (r + s) f0).1 = r := by
    have hEqEnd : r + s = off + 3 * (h - 1) + 1 + 1 := by omega
    have hcongr := prefState_pref_congr (L := r + s) le_rfl (by omega) hEqEnd f0
    change prefState (r + s) f0 = _ at hcongr
    rw [hcongr]
    have hs1 : prefState (off + 3 * (h - 1) + 1) (pref (r + s) (off + 3 * (h - 1) + 1) (by omega) f0) =
        let st := prefState (off + 3 * (h - 1)) (pref (r + s) (off + 3 * (h - 1)) (by omega) f0)
        if wBit0 h a eT off (off + 3 * (h - 1)) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
    have hs2 : prefState (off + 3 * (h - 1) + 1 + 1) (pref (r + s) (off + 3 * (h - 1) + 1 + 1) (by omega) f0) =
        let st := prefState (off + 3 * (h - 1) + 1) (pref (r + s) (off + 3 * (h - 1) + 1) (by omega) f0)
        if wBit0 h a eT off (off + 3 * (h - 1) + 1) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
    rw [hs2, hs1, hbit0_blk0 (h - 1) (by omega), hbit0_blk1 (h - 1) (by omega)]
    simp only [↓reduceIte, Bool.false_eq_true]
    omega
  have hfin1 : (prefState (r + s) f1).1 = r := by
    have hEqEnd : r + s = off + 3 * (h - 1) + 1 + 1 := by omega
    have hcongr := prefState_pref_congr (L := r + s) le_rfl (by omega) hEqEnd f1
    change prefState (r + s) f1 = _ at hcongr
    rw [hcongr]
    have hs1 : prefState (off + 3 * (h - 1) + 1) (pref (r + s) (off + 3 * (h - 1) + 1) (by omega) f1) =
        let st := prefState (off + 3 * (h - 1)) (pref (r + s) (off + 3 * (h - 1)) (by omega) f1)
        if wBit1 h a eT off (off + 3 * (h - 1)) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
    have hs2 : prefState (off + 3 * (h - 1) + 1 + 1) (pref (r + s) (off + 3 * (h - 1) + 1 + 1) (by omega) f1) =
        let st := prefState (off + 3 * (h - 1) + 1) (pref (r + s) (off + 3 * (h - 1) + 1) (by omega) f1)
        if wBit1 h a eT off (off + 3 * (h - 1) + 1) then (st.1 + 1, st.2.1, true) else (st.1, st.2.1 + 1, false) := rfl
    rw [hs2, hs1, hbit1_blk0 (h - 1) (by omega), hbit1_blk1 (h - 1) (by omega), ← heq_last]
    simp only [↓reduceIte, Bool.false_eq_true]
    omega
  have hne : f0 ≠ f1 := by
    intro hEq
    have h0 := congrFun hEq ⟨off, by omega⟩
    dsimp only [f0, f1] at h0
    have hb0 := hbit0_blk0 0 (by omega)
    have hb1 := hbit1_blk0 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hb0 hb1
    rw [hb0, hb1] at h0
    exact Bool.noConfusion h0
  have hge : h ≤ (splits f0 f1).card := by
    have hsub : (Finset.range h).image (fun q => off + 3 * q) ⊆ splits f0 f1 := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
      simp only [Finset.mem_range] at hq
      rw [mem_splits_iff]
      refine ⟨by omega, (hpref_blk q (by omega)).1, ?_⟩
      dsimp only [f0, f1]
      rw [hbit0_blk0 q hq, hbit1_blk0 q hq]
      decide
    have hcard_img : ((Finset.range h).image (fun q => off + 3 * q)).card = h := by
      rw [Finset.card_image_of_injective _ (fun q1 q2 hEq => by omega), Finset.card_range]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hle : (splits f0 f1).card ≤ h := by
    rw [← hhDef]; exact splits_card_le hfin0 hfin1
  exact ⟨f0, f1, hfin0, hfin1, hne, le_antisymm hle hge⟩

-- ============================================================
-- Section E: Rigidity helpers (N ≤ 1, min r s ≤ 1, (2, 2)) and pair-image counting
-- ============================================================

lemma card_image_pair_two_to_one {α : Type*} [DecidableEq α] [DecidableEq (Finset α)]
    (Q : Finset (α × α))
    (hne : ∀ q ∈ Q, q.1 ≠ q.2)
    (hsym : ∀ q ∈ Q, (q.2, q.1) ∈ Q) :
    Q.card = 2 * (Q.image (fun q => ({q.1, q.2} : Finset α))).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun q : α × α => ({q.1, q.2} : Finset α))
    (t := Q.image (fun q => ({q.1, q.2} : Finset α))) (fun q hq => Finset.mem_image_of_mem _ hq)]
  have hfib : ∀ s ∈ Q.image (fun q => ({q.1, q.2} : Finset α)),
      (Q.filter (fun q => ({q.1, q.2} : Finset α) = s)).card = 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    have heq : Q.filter (fun q => ({q.1, q.2} : Finset α) = ({p.1, p.2} : Finset α)) =
        {p, (p.2, p.1)} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hset⟩
        have h1 : q.1 ∈ ({p.1, p.2} : Finset α) := hset ▸ Finset.mem_insert_self q.1 {q.2}
        have h2 : q.2 ∈ ({p.1, p.2} : Finset α) :=
          hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q.2)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hqne := hne q hq
        rcases q with ⟨a, b⟩
        rcases p with ⟨c, d⟩
        dsimp only at h1 h2 hqne ⊢
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hqne
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hqne
      · rintro (rfl | rfl)
        · exact ⟨hp, rfl⟩
        · exact ⟨hsym p hp, by rw [Finset.pair_comm]⟩
    rw [heq, Finset.card_pair]
    intro hswap
    exact hne p hp (congrArg Prod.fst hswap)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma path_unique_true {L : Nat} {f : Fin L → Bool} (h1 : (prefState L f).1 = 1)
    {k : Fin L} (hk : f k = true) :
    f = fun i => decide (i = k) := by
  have hcard : (Finset.univ.filter (fun i : Fin L => f i = true)).card = 1 := by
    rw [← prefState_true_count, h1]
  have hmem : k ∈ Finset.univ.filter (fun i : Fin L => f i = true) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hset : Finset.univ.filter (fun i : Fin L => f i = true) = {k} := by
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    rw [ha] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  funext i
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp only [hik, decide_false]
    cases hfi : f i
    · rfl
    · exfalso
      have hi : i ∈ Finset.univ.filter (fun j : Fin L => f j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
      rw [hset, Finset.mem_singleton] at hi
      exact hik hi

lemma path_unique_false {L : Nat} {f : Fin L → Bool} (h1 : (prefState L f).2.1 = 1)
    {k : Fin L} (hk : f k = false) :
    f = fun i => decide (i ≠ k) := by
  have hcard : (Finset.univ.filter (fun i : Fin L => f i = false)).card = 1 := by
    rw [← prefState_false_count, h1]
  have hmem : k ∈ Finset.univ.filter (fun i : Fin L => f i = false) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  have hset : Finset.univ.filter (fun i : Fin L => f i = false) = {k} := by
    rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
    rw [ha] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  funext i
  by_cases hik : i = k
  · subst hik; simp [hk]
  · simp only [hik, ne_eq, not_false_eq_true, decide_true]
    cases hfi : f i
    · exfalso
      have hi : i ∈ Finset.univ.filter (fun j : Fin L => f j = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hfi⟩
      rw [hset, Finset.mem_singleton] at hi
      exact hik hi
    · rfl

lemma prefState_all_false : ∀ d (_hd : 0 < d) (f : Fin d → Bool),
    (∀ i, f i = false) → prefState d f = (0, d, false)
  | 0, hd, _, _ => by omega
  | 1, _, f, hall => by
      dsimp only [prefState]
      rw [hall ⟨0, by omega⟩]; rfl
  | d + 2, _, f, hall => by
      have ih := prefState_all_false (d + 1) (by omega) (initFn f) (fun i => hall ⟨i.val, by omega⟩)
      dsimp only [prefState]
      change (if f ⟨d + 1, by omega⟩ = true then
        ((prefState (d + 1) (initFn f)).1 + 1, (prefState (d + 1) (initFn f)).2.1, true)
        else ((prefState (d + 1) (initFn f)).1, (prefState (d + 1) (initFn f)).2.1 + 1, false)) =
        (0, d + 2, false)
      rw [ih, hall ⟨d + 1, by omega⟩]
      rfl

lemma prefState_all_true : ∀ d (_hd : 0 < d) (f : Fin d → Bool),
    (∀ i, f i = true) → prefState d f = (d, 0, true)
  | 0, hd, _, _ => by omega
  | 1, _, f, hall => by
      dsimp only [prefState]
      rw [hall ⟨0, by omega⟩]; rfl
  | d + 2, _, f, hall => by
      have ih := prefState_all_true (d + 1) (by omega) (initFn f) (fun i => hall ⟨i.val, by omega⟩)
      dsimp only [prefState]
      change (if f ⟨d + 1, by omega⟩ = true then
        ((prefState (d + 1) (initFn f)).1 + 1, (prefState (d + 1) (initFn f)).2.1, true)
        else ((prefState (d + 1) (initFn f)).1, (prefState (d + 1) (initFn f)).2.1 + 1, false)) =
        (d + 2, 0, true)
      rw [ih, hall ⟨d + 1, by omega⟩]
      rfl

lemma rigid_paths_r_one {s N : Nat} (hs : 0 < s)
    {W1 W2 : Fin N → List Bool}
    (hW1 : ∀ t, W1 t ∈ suffPaths 1 s) (hW2 : ∀ t, W2 t ∈ suffPaths 1 s)
    (hH : ∀ x y, ∑ t : Fin N, pathH 1 s (W1 t) (x, y) = ∑ t : Fin N, pathH 1 s (W2 t) (x, y)) :
    ∀ w : List Bool,
      (Finset.univ.filter (fun t : Fin N => W1 t = w)).card =
      (Finset.univ.filter (fun t : Fin N => W2 t = w)).card := by
  have hex1 : ∀ t, ∃ f : Fin (1 + s) → Bool, toList f = W1 t :=
    fun t => toList_surj (W1 t) (suffPaths_length (hW1 t))
  have hex2 : ∀ t, ∃ f : Fin (1 + s) → Bool, toList f = W2 t :=
    fun t => toList_surj (W2 t) (suffPaths_length (hW2 t))
  let F1 : Fin N → Fin (1 + s) → Bool := fun t => Classical.choose (hex1 t)
  let F2 : Fin N → Fin (1 + s) → Bool := fun t => Classical.choose (hex2 t)
  have hF1 : ∀ t, toList (F1 t) = W1 t := fun t => Classical.choose_spec (hex1 t)
  have hF2 : ∀ t, toList (F2 t) = W2 t := fun t => Classical.choose_spec (hex2 t)
  have hF1_1 : ∀ t, (prefState (1 + s) (F1 t)).1 = 1 :=
    fun t => (toList_mem_suffPaths_iff (F1 t)).mp (hF1 t ▸ hW1 t)
  have hF2_1 : ∀ t, (prefState (1 + s) (F2 t)).1 = 1 :=
    fun t => (toList_mem_suffPaths_iff (F2 t)).mp (hF2 t ▸ hW2 t)
  have hkey : ∀ k : Fin (1 + s),
      (Finset.univ.filter (fun t : Fin N => F1 t = fun i => decide (i = k))).card =
      (Finset.univ.filter (fun t : Fin N => F2 t = fun i => decide (i = k))).card := by
    intro k
    by_cases hk0 : k.val = 0
    · have h0lt : 0 < 1 + s := by omega
      have hkEq : k = ⟨0, h0lt⟩ := Fin.ext hk0
      subst hkEq
      have hcnt : ∀ (F : Fin N → Fin (1 + s) → Bool), (∀ t, (prefState (1 + s) (F t)).1 = 1) →
          (Finset.univ.filter (fun t : Fin N => F t = fun i => decide (i = ⟨0, h0lt⟩))).card =
          ∑ t : Fin N, pathH 1 s (toList (F t)) (0, 0) := by
        intro F hF
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_toList_zero_zero Nat.one_pos hs (hF t)]
        apply ite_one_zero_eq
        constructor
        · intro hEq; change F t ⟨0, h0lt⟩ = true; rw [hEq]; simp
        · intro ht; exact path_unique_true (hF t) ht
      rw [hcnt F1 hF1_1, hcnt F2 hF2_1]
      simpa only [hF1, hF2] using hH 0 0
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hcnt : ∀ (F : Fin N → Fin (1 + s) → Bool), (∀ t, (prefState (1 + s) (F t)).1 = 1) →
          (Finset.univ.filter (fun t : Fin N => F t = fun i => decide (i = k))).card =
          ∑ t : Fin N, pathH 1 s (toList (F t)) (1 + s - (k.val - 1), 0) := by
        intro F hF
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_toList_rightOut Nat.one_pos hs (hF t) (show k.val - 1 < s by omega) Nat.one_pos]
        apply ite_one_zero_eq
        have hkEq : 0 + (k.val - 1) + 1 = k.val := by omega
        constructor
        · intro hEq
          refine ⟨?_, ?_⟩
          · rw [show k.val - 1 + 1 = k.val by omega,
                prefState_pref_congr (by omega) (by omega) hkEq (F t)]
            apply prefState_all_false k.val hkpos
            intro i
            dsimp only [pref]
            rw [hEq]
            have hne : (⟨i.val, by omega⟩ : Fin (1 + s)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]
          · have hke : (⟨0 + (k.val - 1) + 1, by omega⟩ : Fin (1 + s)) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hke, hEq]; simp
        · rintro ⟨_, htrue⟩
          have hke : (⟨0 + (k.val - 1) + 1, by omega⟩ : Fin (1 + s)) = k :=
            Fin.ext (by dsimp only; omega)
          rw [hke] at htrue
          exact path_unique_true (hF t) htrue
      rw [hcnt F1 hF1_1, hcnt F2 hF2_1]
      simpa only [hF1, hF2] using hH (1 + s - (k.val - 1)) 0
  intro w
  by_cases hw : w ∈ suffPaths 1 s
  · obtain ⟨f, rfl⟩ := toList_surj w (suffPaths_length hw)
    have hf1 : (prefState (1 + s) f).1 = 1 := (toList_mem_suffPaths_iff f).mp hw
    have hcard : (Finset.univ.filter (fun i : Fin (1 + s) => f i = true)).card = 1 := by
      rw [← prefState_true_count, hf1]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter (fun i : Fin (1 + s) => f i = true)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hfeq : f = fun i => decide (i = k) := path_unique_true hf1 hk
    have h1 : Finset.univ.filter (fun t : Fin N => W1 t = toList f) =
        Finset.univ.filter (fun t : Fin N => F1 t = fun i => decide (i = k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hF1 t, hfeq]
      exact ⟨fun h => toList_inj h, fun h => by rw [h]⟩
    have h2 : Finset.univ.filter (fun t : Fin N => W2 t = toList f) =
        Finset.univ.filter (fun t : Fin N => F2 t = fun i => decide (i = k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hF2 t, hfeq]
      exact ⟨fun h => toList_inj h, fun h => by rw [h]⟩
    rw [h1, h2]
    exact hkey k
  · have h1 : Finset.univ.filter (fun t : Fin N => W1 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW1 t)
    have h2 : Finset.univ.filter (fun t : Fin N => W2 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW2 t)
    rw [h1, h2]

lemma rigid_paths_s_one {r N : Nat} (hr : 0 < r)
    {W1 W2 : Fin N → List Bool}
    (hW1 : ∀ t, W1 t ∈ suffPaths r 1) (hW2 : ∀ t, W2 t ∈ suffPaths r 1)
    (hH : ∀ x y, ∑ t : Fin N, pathH r 1 (W1 t) (x, y) = ∑ t : Fin N, pathH r 1 (W2 t) (x, y)) :
    ∀ w : List Bool,
      (Finset.univ.filter (fun t : Fin N => W1 t = w)).card =
      (Finset.univ.filter (fun t : Fin N => W2 t = w)).card := by
  have hex1 : ∀ t, ∃ f : Fin (r + 1) → Bool, toList f = W1 t :=
    fun t => toList_surj (W1 t) (suffPaths_length (hW1 t))
  have hex2 : ∀ t, ∃ f : Fin (r + 1) → Bool, toList f = W2 t :=
    fun t => toList_surj (W2 t) (suffPaths_length (hW2 t))
  let F1 : Fin N → Fin (r + 1) → Bool := fun t => Classical.choose (hex1 t)
  let F2 : Fin N → Fin (r + 1) → Bool := fun t => Classical.choose (hex2 t)
  have hF1 : ∀ t, toList (F1 t) = W1 t := fun t => Classical.choose_spec (hex1 t)
  have hF2 : ∀ t, toList (F2 t) = W2 t := fun t => Classical.choose_spec (hex2 t)
  have hF1_1 : ∀ t, (prefState (r + 1) (F1 t)).1 = r :=
    fun t => (toList_mem_suffPaths_iff (F1 t)).mp (hF1 t ▸ hW1 t)
  have hF2_1 : ∀ t, (prefState (r + 1) (F2 t)).1 = r :=
    fun t => (toList_mem_suffPaths_iff (F2 t)).mp (hF2 t ▸ hW2 t)
  have hkey : ∀ k : Fin (r + 1),
      (Finset.univ.filter (fun t : Fin N => F1 t = fun i => decide (i ≠ k))).card =
      (Finset.univ.filter (fun t : Fin N => F2 t = fun i => decide (i ≠ k))).card := by
    intro k
    by_cases hk0 : k.val = 0
    · have h0lt : 0 < r + 1 := Nat.succ_pos r
      have hkEq : k = ⟨0, h0lt⟩ := Fin.ext hk0
      subst hkEq
      have hcnt : ∀ (F : Fin N → Fin (r + 1) → Bool), (∀ t, (prefState (r + 1) (F t)).1 = r) →
          (Finset.univ.filter (fun t : Fin N => F t = fun i => decide (i ≠ ⟨0, h0lt⟩))).card =
          ∑ t : Fin N, pathH r 1 (toList (F t)) (0, r + 1) := by
        intro F hF
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        rw [pathH_toList_zero_end hr Nat.one_pos (hF t)]
        apply ite_one_zero_eq
        have hsumt := prefState_sum (r + 1) (F t)
        have hf2 : (prefState (r + 1) (F t)).2.1 = 1 := by have := hF t; omega
        constructor
        · intro hEq; change F t ⟨0, h0lt⟩ = false; rw [hEq]; simp
        · intro hfl; exact path_unique_false hf2 hfl
      rw [hcnt F1 hF1_1, hcnt F2 hF2_1]
      simpa only [hF1, hF2] using hH 0 (r + 1)
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hcnt : ∀ (F : Fin N → Fin (r + 1) → Bool), (∀ t, (prefState (r + 1) (F t)).1 = r) →
          (Finset.univ.filter (fun t : Fin N => F t = fun i => decide (i ≠ k))).card =
          ∑ t : Fin N, pathH r 1 (toList (F t)) (k.val, r + 1) := by
        intro F hF
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro t _
        have hxy : (k.val, r + 1) = (k.val - 1 + 1, r + 1 - 0) := Prod.ext (by omega) (by omega)
        rw [hxy, pathH_toList_leftOut hr Nat.one_pos (hF t) (show k.val - 1 < r by omega) Nat.one_pos]
        apply ite_one_zero_eq
        have hsumt := prefState_sum (r + 1) (F t)
        have hf2 : (prefState (r + 1) (F t)).2.1 = 1 := by have := hF t; omega
        have hkEq : k.val - 1 + 1 + 0 = k.val := by omega
        constructor
        · intro hEq
          refine ⟨?_, ?_⟩
          · rw [prefState_pref_congr (by omega) (by omega) hkEq (F t),
                show k.val - 1 + 1 = k.val by omega]
            apply prefState_all_true k.val hkpos
            intro i
            dsimp only [pref]
            rw [hEq]
            have hne : (⟨i.val, by omega⟩ : Fin (r + 1)) ≠ k := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hne]
          · have hke : (⟨k.val - 1 + 1 + 0, by omega⟩ : Fin (r + 1)) = k :=
              Fin.ext (by dsimp only; omega)
            rw [hke, hEq]; simp
        · rintro ⟨_, hfl⟩
          have hke : (⟨k.val - 1 + 1 + 0, by omega⟩ : Fin (r + 1)) = k :=
            Fin.ext (by dsimp only; omega)
          rw [hke] at hfl
          exact path_unique_false hf2 hfl
      rw [hcnt F1 hF1_1, hcnt F2 hF2_1]
      simpa only [hF1, hF2] using hH k.val (r + 1)
  intro w
  by_cases hw : w ∈ suffPaths r 1
  · obtain ⟨f, rfl⟩ := toList_surj w (suffPaths_length hw)
    have hf1 : (prefState (r + 1) f).1 = r := (toList_mem_suffPaths_iff f).mp hw
    have hsumf := prefState_sum (r + 1) f
    have hf2 : (prefState (r + 1) f).2.1 = 1 := by omega
    have hcard : (Finset.univ.filter (fun i : Fin (r + 1) => f i = false)).card = 1 := by
      rw [← prefState_false_count, hf2]
    obtain ⟨k, hk⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter (fun i : Fin (r + 1) => f i = false)).card)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hfeq : f = fun i => decide (i ≠ k) := path_unique_false hf2 hk
    have h1 : Finset.univ.filter (fun t : Fin N => W1 t = toList f) =
        Finset.univ.filter (fun t : Fin N => F1 t = fun i => decide (i ≠ k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hF1 t, hfeq]
      exact ⟨fun h => toList_inj h, fun h => by rw [h]⟩
    have h2 : Finset.univ.filter (fun t : Fin N => W2 t = toList f) =
        Finset.univ.filter (fun t : Fin N => F2 t = fun i => decide (i ≠ k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hF2 t, hfeq]
      exact ⟨fun h => toList_inj h, fun h => by rw [h]⟩
    rw [h1, h2]
    exact hkey k
  · have h1 : Finset.univ.filter (fun t : Fin N => W1 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW1 t)
    have h2 : Finset.univ.filter (fun t : Fin N => W2 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW2 t)
    rw [h1, h2]

lemma mem_suffPaths_two_two (w : List Bool) :
    w ∈ suffPaths 2 2 ↔
      w = [true, true, false, false] ∨ w = [true, false, true, false] ∨
      w = [true, false, false, true] ∨ w = [false, true, true, false] ∨
      w = [false, true, false, true] ∨ w = [false, false, true, true] := by
  constructor
  · intro hw
    have hl : w.length = 4 := suffPaths_length hw
    rcases w with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hl
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      | (simp [mem_suffPaths_cons_true, mem_suffPaths_cons_false, mem_suffPaths_nil] at hw)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [mem_suffPaths_cons_true, mem_suffPaths_cons_false, mem_suffPaths_nil]

lemma rigid_paths_two_two {N : Nat}
    {W1 W2 : Fin N → List Bool}
    (hW1 : ∀ t, W1 t ∈ suffPaths 2 2) (hW2 : ∀ t, W2 t ∈ suffPaths 2 2)
    (hH : ∀ x y, ∑ t : Fin N, pathH 2 2 (W1 t) (x, y) = ∑ t : Fin N, pathH 2 2 (W2 t) (x, y)) :
    ∀ w : List Bool,
      (Finset.univ.filter (fun t : Fin N => W1 t = w)).card =
      (Finset.univ.filter (fun t : Fin N => W2 t = w)).card := by
  let c : (Fin N → List Bool) → List Bool → Nat :=
    fun W w => (Finset.univ.filter (fun t : Fin N => W t = w)).card
  have heq_TTFF : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (2, 4) = c W [true, true, false, false] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter]; apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have heq_TFTF : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (4, 1) = c W [true, false, true, false] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter]; apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have heq_FTFT : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (1, 3) = c W [false, true, false, true] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter]; apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have heq_FFTT : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (3, 0) = c W [false, false, true, true] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter]; apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have heq_14 : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (1, 4) =
        c W [true, false, true, false] + c W [true, false, false, true] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have heq_23 : ∀ W : Fin N → List Bool, (∀ t, W t ∈ suffPaths 2 2) →
      ∑ t : Fin N, pathH 2 2 (W t) (2, 3) =
        c W [true, false, true, false] + c W [false, true, true, false] := by
    intro W hW; dsimp only [c]; rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; rcases (mem_suffPaths_two_two _).mp (hW t) with h | h | h | h | h | h <;> rw [h] <;> decide
  have h1 : c W1 [true, true, false, false] = c W2 [true, true, false, false] := by
    rw [← heq_TTFF W1 hW1, ← heq_TTFF W2 hW2, hH 2 4]
  have h2 : c W1 [true, false, true, false] = c W2 [true, false, true, false] := by
    rw [← heq_TFTF W1 hW1, ← heq_TFTF W2 hW2, hH 4 1]
  have h5 : c W1 [false, true, false, true] = c W2 [false, true, false, true] := by
    rw [← heq_FTFT W1 hW1, ← heq_FTFT W2 hW2, hH 1 3]
  have h6 : c W1 [false, false, true, true] = c W2 [false, false, true, true] := by
    rw [← heq_FFTT W1 hW1, ← heq_FFTT W2 hW2, hH 3 0]
  have h3 : c W1 [true, false, false, true] = c W2 [true, false, false, true] := by
    have hsum := hH 1 4; rw [heq_14 W1 hW1, heq_14 W2 hW2] at hsum; omega
  have h4 : c W1 [false, true, true, false] = c W2 [false, true, true, false] := by
    have hsum := hH 2 3; rw [heq_23 W1 hW1, heq_23 W2 hW2] at hsum; omega
  intro w
  by_cases hw : w ∈ suffPaths 2 2
  · rcases (mem_suffPaths_two_two w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  · have ha : Finset.univ.filter (fun t : Fin N => W1 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW1 t)
    have hb : Finset.univ.filter (fun t : Fin N => W2 t = w) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hw (ht ▸ hW2 t)
    rw [ha, hb]

-- Arithmetic helpers (outside letI)
lemma arith_cap_pos (h : Nat) : 1 ≤ 2 ^ (h - 1) :=
  Nat.one_le_two_pow

lemma arith_cap_eq_one_of_le_one {h : Nat} (hh : h ≤ 1) : 2 ^ (h - 1) = 1 := by
  have : h - 1 = 0 := by omega
  rw [this]; rfl

lemma arith_pow_le_of_mul_two {a k h : Nat} (hk : 0 < k) (hkh : k ≤ h) (heq : 2 ^ k = 2 * a) :
    a ≤ 2 ^ (h - 1) := by
  have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => rw [Nat.pow_succ, mul_comm]; simp
  have ha : a = 2 ^ (k - 1) := by omega
  rw [ha]
  exact Nat.pow_le_pow_right (by omega) (by omega)

lemma arith_pow_eq_of_mul_two {a h : Nat} (hh : 2 ≤ h) (heq : 2 ^ h = 2 * a) :
    a = 2 ^ (h - 1) := by
  have h1 : 2 ^ h = 2 * 2 ^ (h - 1) := by
    cases h with
    | zero => omega
    | succ m => rw [Nat.pow_succ, mul_comm]; simp
  omega

lemma arith_not_rigid_cond {r s N : Nat}
    (h : ¬ (N ≤ 1 ∨ min r s ≤ 1 ∨ (r = 2 ∧ s = 2))) :
    2 ≤ N ∧ 2 ≤ min (min r s) ((r + s + 1) / 3) ∧ 2 ≤ 2 ^ (min (min r s) ((r + s + 1) / 3) - 1) := by
  have hN : 2 ≤ N := by omega
  have hh : 2 ≤ min (min r s) ((r + s + 1) / 3) := by omega
  have hcap : 2 ≤ 2 ^ (min (min r s) ((r + s + 1) / 3) - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (min (min r s) ((r + s + 1) / 3) - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact ⟨hN, hh, hcap⟩

lemma arith_min_le_one_cases {r s : Nat} (h : min r s ≤ 1) :
    (r = 0 ∨ s = 0) ∨ (r = 1 ∧ 0 < s) ∨ (s = 1 ∧ 0 < r) := by
  omega

lemma arith_h_ge_two_pos {r s : Nat} (hh : 2 ≤ min (min r s) ((r + s + 1) / 3)) :
    0 < r ∧ 0 < s := by
  omega

lemma arith_eq_one_or_zero_of_le_one {N : Nat} (hN : N ≤ 1) : N = 0 ∨ N = 1 := by
  omega

end PEqualNP.Outside.L_lib_2049

theorem PEqualNP.Outside.L_lib_2049 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
  let Layout := Fin n → Fin n
  let pairs := layouts.product layouts
  let hits := fun (p : Layout × Layout) (x y : Fin n) =>
    (if p.1 x = y then 1 else 0 : Nat) + (if p.2 x = y then 1 else 0)
  let alts := fun p : Layout × Layout =>
    ((pairs.filter (fun q => ∀ x y, hits p x y = hits q x y)).image
      (fun q => ({q.1,q.2} : Finset Layout))).card
  let h := min (min r s) ((r+s+1)/3)
  let cap : Nat := 2^(h-1)
  let rigid := fun N : Nat => ∀ F G : Fin N → Layout,
    (∀ t, F t ∈ layouts) → (∀ t, G t ∈ layouts) →
    (∀ x y : Fin n, (Finset.univ.filter (fun t => F t x = y)).card =
      (Finset.univ.filter (fun t => G t x = y)).card) →
    ∀ w : Layout, (Finset.univ.filter (fun t => F t = w)).card =
      (Finset.univ.filter (fun t => G t = w)).card
  (∀ p ∈ pairs, alts p ≤ cap) ∧ (∃ p ∈ pairs, alts p = cap) ∧
    ∀ N, rigid N ↔ N ≤ 1 ∨ min r s ≤ 1 ∨ (r = 2 ∧ s = 2) := by
  intro r s m n b sites singles starts layouts Layout pairs hits alts h cap rigid
  have hsingles : ∀ x : Fin n, x ∈ singles ↔ x.val = 0 ∨ x.val = 2 * r + 1 := by
    intro x
    simp only [singles, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hstarts : ∀ u : Fin n, u ∈ starts ↔
      (0 < u.val ∧ u.val < 2 * r + 1 ∧ u.val % 2 = 1) ∨
      (2 * r + 1 < u.val ∧ u.val % 2 = 0) := by
    intro u
    simp only [starts, sites, b, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlay_surj : ∀ mate, mate ∈ layouts →
      ∃ w ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s,
        PEqualNP.Outside.L_lib_2049.pathMate r s w = mate := by
    intro mate hm
    rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at hm
    rcases hm.2 with ⟨hinv, hnc, her⟩
    have her' : ∀ D : Finset (Fin n), D.Nonempty → (∀ x, x ∈ D ↔ mate x ∈ D) →
        2 ≤ (D ∩ singles).card + (PEqualNP.Outside.L_lib_2049.filterC starts
          (fun x => ∃ y : Fin n, y.val = x.val + 1 ∧ ¬ (x ∈ D ↔ y ∈ D))).card := by
      intro D hDne hDcl
      have h2 := her D hDne hDcl
      refine le_trans h2 (Nat.add_le_add ?_ ?_)
      · exact le_of_eq (PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun x =>
          (PEqualNP.Outside.L_lib_2049.mem_inter_any _ D singles x).trans
            (PEqualNP.Outside.L_lib_2049.mem_inter_any _ D singles x).symm)
      · exact le_of_eq (PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun x => by
          rw [PEqualNP.Outside.L_lib_2049.mem_filter_any _ starts,
            PEqualNP.Outside.L_lib_2049.mem_filterC])
    exact PEqualNP.Outside.L_lib_2049.mate_surj singles starts hsingles hstarts mate hinv hnc her'
  have hlay_valid : ∀ w ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s,
      PEqualNP.Outside.L_lib_2049.pathMate r s w ∈ layouts := by
    intro w hw
    rw [PEqualNP.Outside.L_lib_2049.mem_filter_any]
    refine ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _, ?_⟩
    have hv := PEqualNP.Outside.L_lib_2049.pathMate_valid hw singles starts hsingles hstarts
    refine ⟨hv.1, hv.2.1, ?_⟩
    intro D hDne hDcl
    have h2 := hv.2.2 D hDne hDcl
    refine le_trans h2 (Nat.add_le_add ?_ ?_)
    · exact le_of_eq (PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun x =>
        (PEqualNP.Outside.L_lib_2049.mem_inter_any _ D singles x).trans
          (PEqualNP.Outside.L_lib_2049.mem_inter_any _ D singles x).symm)
    · exact le_of_eq (PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun x => by
        rw [PEqualNP.Outside.L_lib_2049.mem_filterC,
          PEqualNP.Outside.L_lib_2049.mem_filter_any _ starts])
  have hhits_diag : ∀ p q : Layout × Layout, p.1 = p.2 → (∀ x y, hits p x y = hits q x y) →
      q = p := by
    intro p q hp hEq
    have h1 : q.1 = p.1 := by
      funext x
      have hx := hEq x (p.1 x)
      dsimp only [hits] at hx
      rw [← hp, PEqualNP.Outside.L_lib_2049.ite_t rfl] at hx
      by_contra hne
      rw [PEqualNP.Outside.L_lib_2049.ite_f hne] at hx
      by_cases h2 : q.2 x = p.1 x
      · rw [PEqualNP.Outside.L_lib_2049.ite_t h2] at hx; exact Nat.noConfusion (Nat.succ.inj hx)
      · rw [PEqualNP.Outside.L_lib_2049.ite_f h2] at hx; exact Nat.noConfusion hx
    have h2 : q.2 = p.2 := by
      funext x
      have hx := hEq x (p.2 x)
      dsimp only [hits] at hx
      rw [hp, PEqualNP.Outside.L_lib_2049.ite_t rfl] at hx
      by_contra hne
      rw [PEqualNP.Outside.L_lib_2049.ite_f hne] at hx
      by_cases h1' : q.1 x = p.2 x
      · rw [PEqualNP.Outside.L_lib_2049.ite_t h1'] at hx; exact Nat.noConfusion (Nat.succ.inj hx)
      · rw [PEqualNP.Outside.L_lib_2049.ite_f h1'] at hx; exact Nat.noConfusion hx
    exact Prod.ext h1 h2
  have halt_diag : ∀ p ∈ pairs, p.1 = p.2 → alts p = 1 := by
    intro p hp hdiag
    dsimp only [alts]
    have hQ : @Finset.filter (Layout × Layout) (fun q => ∀ x y, hits p x y = hits q x y)
        (fun q => Classical.propDecidable _) pairs = {p} := by
      ext q
      rw [PEqualNP.Outside.L_lib_2049.mem_filter_any, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hEq⟩; exact hhits_diag p q hdiag hEq
      · rintro rfl; exact ⟨hp, fun _ _ => rfl⟩
    rw [PEqualNP.Outside.L_lib_2049.filter_eq_filter_any pairs _ _ (fun _ => Classical.propDecidable _),
        hQ, PEqualNP.Outside.L_lib_2049.card_image_singleton_any]
  have hhits_iff_pathH2 : ∀ (w1 w2 v1 v2 : List Bool),
      w1 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s →
      w2 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s →
      v1 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s →
      v2 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s →
      ((∀ x y, hits (PEqualNP.Outside.L_lib_2049.pathMate r s w1,
                     PEqualNP.Outside.L_lib_2049.pathMate r s w2) x y =
               hits (PEqualNP.Outside.L_lib_2049.pathMate r s v1,
                     PEqualNP.Outside.L_lib_2049.pathMate r s v2) x y) ↔
       ∀ a b, PEqualNP.Outside.L_lib_2049.pathH r s w1 (a, b) +
              PEqualNP.Outside.L_lib_2049.pathH r s w2 (a, b) =
              PEqualNP.Outside.L_lib_2049.pathH r s v1 (a, b) +
              PEqualNP.Outside.L_lib_2049.pathH r s v2 (a, b)) := by
    intro w1 w2 v1 v2 hw1 hw2 hv1 hv2
    let W1 : Fin 2 → List Bool := fun t => if t = 0 then w1 else w2
    let W2 : Fin 2 → List Bool := fun t => if t = 0 then v1 else v2
    have hW1_0 : W1 0 = w1 := rfl
    have hW1_1 : W1 1 = w2 := rfl
    have hW2_0 : W2 0 = v1 := rfl
    have hW2_1 : W2 1 = v2 := rfl
    have hW1 : ∀ t, W1 t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s := by
      intro t; fin_cases t; exact hw1; exact hw2
    have hW2 : ∀ t, W2 t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s := by
      intro t; fin_cases t; exact hv1; exact hv2
    have hiff := PEqualNP.Outside.L_lib_2049.pool_hits_iff_pathH hW1 hW2
    have hlhs : (∀ x y, hits (PEqualNP.Outside.L_lib_2049.pathMate r s w1,
                              PEqualNP.Outside.L_lib_2049.pathMate r s w2) x y =
                        hits (PEqualNP.Outside.L_lib_2049.pathMate r s v1,
                              PEqualNP.Outside.L_lib_2049.pathMate r s v2) x y) ↔
        (∀ u v : Fin n,
          (Finset.univ.filter (fun t : Fin 2 => PEqualNP.Outside.L_lib_2049.pathMate r s (W1 t) u = v)).card =
          (Finset.univ.filter (fun t : Fin 2 => PEqualNP.Outside.L_lib_2049.pathMate r s (W2 t) u = v)).card) := by
      constructor <;> intro hA u v
      · have hu := hA u v
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two,
            hW1_0, hW1_1, hW2_0, hW2_1]
        dsimp only [hits] at hu
        exact (PEqualNP.Outside.L_lib_2049.add_ite_eq_add_ite_any _ _ _ _).trans
          (hu.trans (PEqualNP.Outside.L_lib_2049.add_ite_eq_add_ite_any _ _ _ _))
      · have hu := hA u v
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_two, Fin.sum_univ_two,
            hW1_0, hW1_1, hW2_0, hW2_1] at hu
        dsimp only [hits]
        exact (PEqualNP.Outside.L_lib_2049.add_ite_eq_add_ite_any _ _ _ _).trans
          (hu.trans (PEqualNP.Outside.L_lib_2049.add_ite_eq_add_ite_any _ _ _ _))
    have hrhs : (∀ a b, ∑ t : Fin 2, PEqualNP.Outside.L_lib_2049.pathH r s (W1 t) (a, b) =
                        ∑ t : Fin 2, PEqualNP.Outside.L_lib_2049.pathH r s (W2 t) (a, b)) ↔
        (∀ a b, PEqualNP.Outside.L_lib_2049.pathH r s w1 (a, b) +
                PEqualNP.Outside.L_lib_2049.pathH r s w2 (a, b) =
                PEqualNP.Outside.L_lib_2049.pathH r s v1 (a, b) +
                PEqualNP.Outside.L_lib_2049.pathH r s v2 (a, b)) := by
      constructor <;> intro hA a b
      · have hab := hA a b; rw [Fin.sum_univ_two, Fin.sum_univ_two] at hab; exact hab
      · rw [Fin.sum_univ_two, Fin.sum_univ_two]; exact hA a b
    exact hlhs.trans (hiff.trans hrhs)
  have halt_two_pow : ∀ (hr : 0 < r) (hs : 0 < s) (f0 f1 : Fin (r + s) → Bool),
      (PEqualNP.Outside.L_lib_2049.prefState (r + s) f0).1 = r →
      (PEqualNP.Outside.L_lib_2049.prefState (r + s) f1).1 = r →
      f0 ≠ f1 →
      2 * alts (PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f0),
                PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f1)) =
        2 ^ (PEqualNP.Outside.L_lib_2049.splits f0 f1).card := by
    intro hr hs f0 f1 hf0 hf1 hne_f
    let p : Layout × Layout :=
      (PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f0),
       PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f1))
    let H : Nat × Nat → Nat := fun xy =>
      PEqualNP.Outside.L_lib_2049.pathH r s (PEqualNP.Outside.L_lib_2049.toList f0) xy +
      PEqualNP.Outside.L_lib_2049.pathH r s (PEqualNP.Outside.L_lib_2049.toList f1) xy
    have hw0 : PEqualNP.Outside.L_lib_2049.toList f0 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s :=
      (PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff f0).mpr hf0
    have hw1 : PEqualNP.Outside.L_lib_2049.toList f1 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s :=
      (PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff f1).mpr hf1
    have hpne : p.1 ≠ p.2 := fun hEq =>
      hne_f (PEqualNP.Outside.L_lib_2049.toList_inj (PEqualNP.Outside.L_lib_2049.pathMate_inj hw0 hw1 hEq))
    let Q := @Finset.filter (Layout × Layout) (fun q => ∀ x y, hits p x y = hits q x y)
      (fun _ => Classical.propDecidable _) pairs
    have hQ_ne : ∀ q ∈ Q, q.1 ≠ q.2 := by
      intro q hq hqeq
      rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at hq
      have hpeq := hhits_diag q p hqeq (fun x y => (hq.2 x y).symm)
      exact hpne (by rw [hpeq]; exact hqeq)
    have hQ_sym : ∀ q ∈ Q, (q.2, q.1) ∈ Q := by
      intro q hq
      rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at hq ⊢
      rcases hq with ⟨hqpair, hqhits⟩
      dsimp only [pairs] at hqpair ⊢
      rw [PEqualNP.Outside.L_lib_2049.mem_product_finset] at hqpair ⊢
      refine ⟨⟨hqpair.2, hqpair.1⟩, fun x y => ?_⟩
      rw [hqhits x y]
      dsimp only [hits]
      exact Nat.add_comm _ _
    have h2alt : Q.card = 2 * alts p :=
      @PEqualNP.Outside.L_lib_2049.card_image_pair_two_to_one Layout
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) Q hQ_ne hQ_sym
    let W0 : Fin 2 → List Bool := fun u =>
      if u = 0 then PEqualNP.Outside.L_lib_2049.toList f0 else PEqualNP.Outside.L_lib_2049.toList f1
    have hW0mem : ∀ u, W0 u ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s := by
      intro u; fin_cases u; exact hw0; exact hw1
    have hW0H : ∀ x y, H (x, y) = ∑ u : Fin 2, PEqualNP.Outside.L_lib_2049.pathH r s (W0 u) (x, y) := by
      intro x y; rw [Fin.sum_univ_two]; rfl
    have hv := PEqualNP.Outside.L_lib_2049.sum_validFlow_of_pool hr hs H W0 hW0mem hW0H
    have hbij : Q.card = (PEqualNP.Outside.L_lib_2049.goodPrefixes r s 2 H (r + s)).card := by
      symm
      apply Finset.card_bij
        (fun (W : Fin 2 → Fin (r + s) → Bool) _ =>
          (PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList (W 0)),
           PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList (W 1))))
      · intro W hW
        rw [PEqualNP.Outside.L_lib_2049.mem_goodPrefixes] at hW
        obtain ⟨hWmem, hWH⟩ := (PEqualNP.Outside.L_lib_2049.goodPrefix_iff_realizes hr hs hv W).mp hW
        rw [PEqualNP.Outside.L_lib_2049.mem_filter_any]
        refine ⟨?_, ?_⟩
        · dsimp only [pairs]
          rw [PEqualNP.Outside.L_lib_2049.mem_product_finset]
          exact ⟨hlay_valid _ (hWmem 0), hlay_valid _ (hWmem 1)⟩
        · rw [hhits_iff_pathH2 _ _ _ _ hw0 hw1 (hWmem 0) (hWmem 1)]
          intro a b
          have hab := hWH a b
          rw [Fin.sum_univ_two] at hab
          exact hab
      · intro W1 hW1 W2 hW2 hEq
        rw [PEqualNP.Outside.L_lib_2049.mem_goodPrefixes] at hW1 hW2
        have h1 := ((PEqualNP.Outside.L_lib_2049.goodPrefix_iff_realizes hr hs hv W1).mp hW1).1
        have h2 := ((PEqualNP.Outside.L_lib_2049.goodPrefix_iff_realizes hr hs hv W2).mp hW2).1
        have hpEq := Prod.mk.inj hEq
        funext u
        fin_cases u
        · exact PEqualNP.Outside.L_lib_2049.toList_inj
            (PEqualNP.Outside.L_lib_2049.pathMate_inj (h1 0) (h2 0) hpEq.1)
        · exact PEqualNP.Outside.L_lib_2049.toList_inj
            (PEqualNP.Outside.L_lib_2049.pathMate_inj (h1 1) (h2 1) hpEq.2)
      · intro q hq
        rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at hq
        rcases hq with ⟨hqpair, hqhits⟩
        dsimp only [pairs] at hqpair
        rw [PEqualNP.Outside.L_lib_2049.mem_product_finset] at hqpair
        obtain ⟨v0, hv0, hmv0⟩ := hlay_surj q.1 hqpair.1
        obtain ⟨v1, hv1, hmv1⟩ := hlay_surj q.2 hqpair.2
        obtain ⟨g0, hg0⟩ := PEqualNP.Outside.L_lib_2049.toList_surj v0
          (PEqualNP.Outside.L_lib_2049.suffPaths_length hv0)
        obtain ⟨g1, hg1⟩ := PEqualNP.Outside.L_lib_2049.toList_surj v1
          (PEqualNP.Outside.L_lib_2049.suffPaths_length hv1)
        let W : Fin 2 → Fin (r + s) → Bool := fun u => if u = 0 then g0 else g1
        have hW_0 : W 0 = g0 := rfl
        have hW_1 : W 1 = g1 := rfl
        refine ⟨W, ?_, ?_⟩
        · rw [PEqualNP.Outside.L_lib_2049.mem_goodPrefixes,
              PEqualNP.Outside.L_lib_2049.goodPrefix_iff_realizes hr hs hv W]
          refine ⟨by intro u; fin_cases u; exact hg0.symm ▸ hv0; exact hg1.symm ▸ hv1, ?_⟩
          intro a b
          rw [Fin.sum_univ_two, hW_0, hW_1, hg0, hg1]
          have hqhits' : ∀ x y, hits p x y =
              hits (PEqualNP.Outside.L_lib_2049.pathMate r s v0,
                    PEqualNP.Outside.L_lib_2049.pathMate r s v1) x y := by
            rw [hmv0, hmv1]; exact hqhits
          exact (hhits_iff_pathH2 _ _ _ _ hw0 hw1 hv0 hv1).mp hqhits' a b
        · rw [hW_0, hW_1, hg0, hg1, hmv0, hmv1]
    rw [← h2alt, hbij, PEqualNP.Outside.L_lib_2049.card_goodPrefixes_two hr hs hf0 hf1]
  -- Conjunct 1: upper bound
  have hConj1 : ∀ p ∈ pairs, alts p ≤ cap := by
    intro p hp
    by_cases hdiag : p.1 = p.2
    · rw [halt_diag p hp hdiag]
      exact PEqualNP.Outside.L_lib_2049.arith_cap_pos h
    · by_cases hdeg : r = 0 ∨ s = 0
      · exfalso
        dsimp only [pairs] at hp
        rw [PEqualNP.Outside.L_lib_2049.mem_product_finset] at hp
        obtain ⟨w1, hw1, heq1⟩ := hlay_surj p.1 hp.1
        obtain ⟨w2, hw2, heq2⟩ := hlay_surj p.2 hp.2
        apply hdiag
        rw [← heq1, ← heq2]
        congr 1
        rcases hdeg with rfl | rfl
        · rw [PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_left.mp hw1,
              PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_left.mp hw2]
        · rw [PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_right.mp hw1,
              PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_right.mp hw2]
      · have hr : 0 < r := Nat.pos_of_ne_zero (fun h0 => hdeg (Or.inl h0))
        have hs : 0 < s := Nat.pos_of_ne_zero (fun h0 => hdeg (Or.inr h0))
        dsimp only [pairs] at hp
        rw [PEqualNP.Outside.L_lib_2049.mem_product_finset] at hp
        obtain ⟨w1, hw1, heq1⟩ := hlay_surj p.1 hp.1
        obtain ⟨w2, hw2, heq2⟩ := hlay_surj p.2 hp.2
        obtain ⟨f0, hf0_list⟩ := PEqualNP.Outside.L_lib_2049.toList_surj w1
          (PEqualNP.Outside.L_lib_2049.suffPaths_length hw1)
        obtain ⟨f1, hf1_list⟩ := PEqualNP.Outside.L_lib_2049.toList_surj w2
          (PEqualNP.Outside.L_lib_2049.suffPaths_length hw2)
        have hf0 : (PEqualNP.Outside.L_lib_2049.prefState (r + s) f0).1 = r :=
          (PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff f0).mp (hf0_list.symm ▸ hw1)
        have hf1 : (PEqualNP.Outside.L_lib_2049.prefState (r + s) f1).1 = r :=
          (PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff f1).mp (hf1_list.symm ▸ hw2)
        have hne_f : f0 ≠ f1 := fun hEq => hdiag (by rw [← heq1, ← heq2, ← hf0_list, ← hf1_list, hEq])
        have h2pow := halt_two_pow hr hs f0 f1 hf0 hf1 hne_f
        rw [hf0_list, hf1_list, heq1, heq2] at h2pow
        exact PEqualNP.Outside.L_lib_2049.arith_pow_le_of_mul_two
          (PEqualNP.Outside.L_lib_2049.splits_pos_of_ne hne_f)
          (PEqualNP.Outside.L_lib_2049.splits_card_le hf0 hf1)
          h2pow.symm
  -- Conjunct 2: tightness
  have hConj2 : ∃ p ∈ pairs, alts p = cap := by
    by_cases hh2 : 2 ≤ h
    · obtain ⟨hr, hs⟩ := PEqualNP.Outside.L_lib_2049.arith_h_ge_two_pos hh2
      obtain ⟨f0, f1, hf0, hf1, hne, hcard⟩ := PEqualNP.Outside.L_lib_2049.witness_exists hh2
      let p : Layout × Layout :=
        (PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f0),
         PEqualNP.Outside.L_lib_2049.pathMate r s (PEqualNP.Outside.L_lib_2049.toList f1))
      refine ⟨p, ?_, ?_⟩
      · dsimp only [pairs]
        rw [PEqualNP.Outside.L_lib_2049.mem_product_finset]
        exact ⟨hlay_valid _ ((PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff _).mpr hf0),
               hlay_valid _ ((PEqualNP.Outside.L_lib_2049.toList_mem_suffPaths_iff _).mpr hf1)⟩
      · have h2pow := halt_two_pow hr hs f0 f1 hf0 hf1 hne
        rw [hcard] at h2pow
        exact PEqualNP.Outside.L_lib_2049.arith_pow_eq_of_mul_two hh2 h2pow.symm
    · have hh1 : h ≤ 1 := Nat.le_of_not_lt (fun hlt => hh2 hlt)
      let w0 := List.replicate r true ++ List.replicate s false
      have hw0 : w0 ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s :=
        PEqualNP.Outside.L_lib_2049.replicate_append_mem_suffPaths r s
      let m0 := PEqualNP.Outside.L_lib_2049.pathMate r s w0
      have hm0 : m0 ∈ layouts := hlay_valid w0 hw0
      have hp0 : (m0, m0) ∈ pairs := by
        dsimp only [pairs]
        rw [PEqualNP.Outside.L_lib_2049.mem_product_finset]
        exact ⟨hm0, hm0⟩
      refine ⟨(m0, m0), hp0, ?_⟩
      rw [halt_diag (m0, m0) hp0 rfl]
      dsimp only [cap]
      exact (PEqualNP.Outside.L_lib_2049.arith_cap_eq_one_of_le_one hh1).symm
  -- Conjunct 3: rigidity characterization
  have hConj3 : ∀ N, rigid N ↔ N ≤ 1 ∨ min r s ≤ 1 ∨ (r = 2 ∧ s = 2) := by
    intro N
    constructor
    · intro hrig
      by_contra hnot
      obtain ⟨hN2, hh2, hcap2⟩ := PEqualNP.Outside.L_lib_2049.arith_not_rigid_cond hnot
      rcases hConj2 with ⟨p, hp, halt_p⟩
      have hcard2 : 2 ≤ alts p := halt_p.symm ▸ hcap2
      have hpne : p.1 ≠ p.2 := by
        intro hEq
        have := halt_diag p hp hEq
        rw [this] at hcard2
        exact Nat.not_succ_le_self 1 hcard2
      let Q := @Finset.filter (Layout × Layout) (fun q => ∀ x y, hits p x y = hits q x y)
        (fun _ => Classical.propDecidable _) pairs
      have halts_eq : alts p = (Q.image (fun q => ({q.1, q.2} : Finset Layout))).card := by
        dsimp only [alts, Q]
        exact PEqualNP.Outside.L_lib_2049.card_image_filter_eq_any _ _ pairs _ _ _ _ _
          (fun q => PEqualNP.Outside.L_lib_2049.pair_finset_eq_any _ _ q.1 q.2)
      have hpQ : p ∈ Q := by
        rw [PEqualNP.Outside.L_lib_2049.mem_filter_any]
        exact ⟨hp, fun _ _ => rfl⟩
      have hex_other : ∃ s' ∈ Q.image (fun q => ({q.1, q.2} : Finset Layout)),
          s' ≠ ({p.1, p.2} : Finset Layout) := by
        by_contra hall_eq
        push Not at hall_eq
        have hsub : Q.image (fun q => ({q.1, q.2} : Finset Layout)) ⊆ {({p.1, p.2} : Finset Layout)} := by
          intro s' hs'; rw [Finset.mem_singleton]; exact hall_eq s' hs'
        have hle1 : alts p ≤ 1 := by
          rw [halts_eq]
          have := Finset.card_le_card hsub
          rwa [Finset.card_singleton] at this
        exact Nat.not_succ_le_self 1 (le_trans hcard2 hle1)
      rcases hex_other with ⟨s', hs'_mem, hs'_ne⟩
      rcases Finset.mem_image.mp hs'_mem with ⟨q, hqQ, rfl⟩
      have hqQ' := hqQ
      rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at hqQ'
      rcases hqQ' with ⟨hqpair, hqhits⟩
      have hqne : q.1 ≠ q.2 := by
        intro hqeq
        have hpeq := hhits_diag q p hqeq (fun x y => (hqhits x y).symm)
        exact hpne (by rw [hpeq]; exact hqeq)
      have hex_diff : ∃ w : Layout, (w = q.1 ∨ w = q.2) ∧ w ≠ p.1 ∧ w ≠ p.2 := by
        by_contra hsub
        push Not at hsub
        apply hs'_ne
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
          by_cases h1 : w = p.1
          · exact Or.inl h1
          · exact Or.inr (hsub w hw h1)
        · rw [Finset.card_pair hpne, Finset.card_pair hqne]
      rcases hex_diff with ⟨w, hwq, hwp1, hwp2⟩
      dsimp only [pairs] at hp hqpair
      rw [PEqualNP.Outside.L_lib_2049.mem_product_finset] at hp hqpair
      let F : Fin N → Layout := fun t => if t.val = 0 then p.1 else if t.val = 1 then p.2 else p.1
      let G : Fin N → Layout := fun t => if t.val = 0 then q.1 else if t.val = 1 then q.2 else p.1
      have hFmem : ∀ t, F t ∈ layouts := by
        intro t; dsimp only [F]
        by_cases h0 : t.val = 0
        · rw [PEqualNP.Outside.L_lib_2049.ite_t h0]; exact hp.1
        · rw [PEqualNP.Outside.L_lib_2049.ite_f h0]
          by_cases h1 : t.val = 1
          · rw [PEqualNP.Outside.L_lib_2049.ite_t h1]; exact hp.2
          · rw [PEqualNP.Outside.L_lib_2049.ite_f h1]; exact hp.1
      have hGmem : ∀ t, G t ∈ layouts := by
        intro t; dsimp only [G]
        by_cases h0 : t.val = 0
        · rw [PEqualNP.Outside.L_lib_2049.ite_t h0]; exact hqpair.1
        · rw [PEqualNP.Outside.L_lib_2049.ite_f h0]
          by_cases h1 : t.val = 1
          · rw [PEqualNP.Outside.L_lib_2049.ite_t h1]; exact hqpair.2
          · rw [PEqualNP.Outside.L_lib_2049.ite_f h1]; exact hp.1
      have hFG_hits : ∀ x y : Fin n,
          (@Finset.filter (Fin N) (fun t => F t x = y) (fun _ => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin N) (fun t => G t x = y) (fun _ => Classical.propDecidable _) Finset.univ).card := by
        intro x y
        rw [Finset.card_filter, Finset.card_filter]
        let t0 : Fin N := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN2⟩
        let t1 : Fin N := ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hN2⟩
        have ht01 : t0 ≠ t1 := fun hEq => Nat.zero_ne_one (congrArg Fin.val hEq)
        have hsplit : ∀ (f : Fin N → Nat),
            (∑ t : Fin N, f t) = f t0 + f t1 + ∑ t ∈ (Finset.univ.erase t0).erase t1, f t := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t0)]
          have ht1_mem : t1 ∈ Finset.univ.erase t0 := Finset.mem_erase.mpr ⟨ht01.symm, Finset.mem_univ t1⟩
          rw [← Finset.add_sum_erase _ _ ht1_mem, add_assoc]
        rw [hsplit, hsplit]
        have hhead :
            (@ite Nat (F t0 x = y) (Classical.propDecidable _) 1 0) +
            (@ite Nat (F t1 x = y) (Classical.propDecidable _) 1 0) =
            (@ite Nat (G t0 x = y) (Classical.propDecidable _) 1 0) +
            (@ite Nat (G t1 x = y) (Classical.propDecidable _) 1 0) := by
          have hF0 : F t0 = p.1 := by dsimp only [F, t0]; rw [PEqualNP.Outside.L_lib_2049.ite_t rfl]
          have hF1 : F t1 = p.2 := by
            dsimp only [F, t1]
            rw [PEqualNP.Outside.L_lib_2049.ite_f Nat.one_ne_zero, PEqualNP.Outside.L_lib_2049.ite_t rfl]
          have hG0 : G t0 = q.1 := by dsimp only [G, t0]; rw [PEqualNP.Outside.L_lib_2049.ite_t rfl]
          have hG1 : G t1 = q.2 := by
            dsimp only [G, t1]
            rw [PEqualNP.Outside.L_lib_2049.ite_f Nat.one_ne_zero, PEqualNP.Outside.L_lib_2049.ite_t rfl]
          have hqxy := hqhits x y
          dsimp only [hits] at hqxy
          rw [PEqualNP.Outside.L_lib_2049.ite_eq_ite_any _ (Classical.propDecidable _) 1 0,
              PEqualNP.Outside.L_lib_2049.ite_eq_ite_any _ (Classical.propDecidable _) 1 0,
              PEqualNP.Outside.L_lib_2049.ite_eq_ite_any _ (Classical.propDecidable _) 1 0,
              PEqualNP.Outside.L_lib_2049.ite_eq_ite_any _ (Classical.propDecidable _) 1 0] at hqxy
          rw [hF0, hF1, hG0, hG1]
          exact hqxy
        rw [hhead]
        congr 1
        apply Finset.sum_congr rfl
        intro t ht
        have hne1 : t.val ≠ 1 := fun h1 => (Finset.mem_erase.mp ht).1 (Fin.ext h1)
        have hne0 : t.val ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h0)
        have hFt : F t = p.1 := by
          dsimp only [F]
          rw [PEqualNP.Outside.L_lib_2049.ite_f hne0, PEqualNP.Outside.L_lib_2049.ite_f hne1]
        have hGt : G t = p.1 := by
          dsimp only [G]
          rw [PEqualNP.Outside.L_lib_2049.ite_f hne0, PEqualNP.Outside.L_lib_2049.ite_f hne1]
        apply PEqualNP.Outside.L_lib_2049.ite_eq_of_iff_any
        rw [hFt, hGt]
      have hcnt_eq := hrig F G hFmem hGmem (fun x y =>
        (PEqualNP.Outside.L_lib_2049.card_filter_eq_any _ _ _ _).trans
          ((hFG_hits x y).trans (PEqualNP.Outside.L_lib_2049.card_filter_eq_any _ _ _ _))) w
      have hF0 : (Finset.univ.filter (fun t => F t = w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at ht
        have htw := ht.2
        dsimp only [F] at htw
        by_cases h0 : t.val = 0
        · rw [PEqualNP.Outside.L_lib_2049.ite_t h0] at htw; exact hwp1 htw.symm
        · rw [PEqualNP.Outside.L_lib_2049.ite_f h0] at htw
          by_cases h1 : t.val = 1
          · rw [PEqualNP.Outside.L_lib_2049.ite_t h1] at htw; exact hwp2 htw.symm
          · rw [PEqualNP.Outside.L_lib_2049.ite_f h1] at htw; exact hwp1 htw.symm
      have hGpos : 0 < (Finset.univ.filter (fun t => G t = w)).card := by
        apply Finset.card_pos.mpr
        rcases hwq with rfl | rfl
        · refine ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hN2⟩, ?_⟩
          rw [PEqualNP.Outside.L_lib_2049.mem_filter_any]
          refine ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _, ?_⟩
          dsimp only [G]; rw [PEqualNP.Outside.L_lib_2049.ite_t rfl]
        · refine ⟨⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hN2⟩, ?_⟩
          rw [PEqualNP.Outside.L_lib_2049.mem_filter_any]
          refine ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _, ?_⟩
          dsimp only [G]
          rw [PEqualNP.Outside.L_lib_2049.ite_f Nat.one_ne_zero, PEqualNP.Outside.L_lib_2049.ite_t rfl]
      rw [PEqualNP.Outside.L_lib_2049.filter_eq_filter_any Finset.univ (fun t => F t = w) _ _] at hcnt_eq
      rw [PEqualNP.Outside.L_lib_2049.filter_eq_filter_any Finset.univ (fun t => G t = w) _ _] at hcnt_eq
      rw [hF0] at hcnt_eq
      exact Nat.ne_of_lt hGpos hcnt_eq
    · intro hcond F G hF hG hhits w
      have hreduce :
          (∀ (W1 W2 : Fin N → List Bool),
            (∀ t, W1 t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s) →
            (∀ t, W2 t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s) →
            (∀ x y, ∑ t : Fin N, PEqualNP.Outside.L_lib_2049.pathH r s (W1 t) (x, y) =
                    ∑ t : Fin N, PEqualNP.Outside.L_lib_2049.pathH r s (W2 t) (x, y)) →
            ∀ v : List Bool,
              (Finset.univ.filter (fun t : Fin N => W1 t = v)).card =
              (Finset.univ.filter (fun t : Fin N => W2 t = v)).card) →
          (@Finset.filter (Fin N) (fun t => F t = w) (fun _ => Classical.propDecidable _) Finset.univ).card =
          (@Finset.filter (Fin N) (fun t => G t = w) (fun _ => Classical.propDecidable _) Finset.univ).card := by
        intro hpath_rig
        have hexF : ∀ t, ∃ v ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s,
            PEqualNP.Outside.L_lib_2049.pathMate r s v = F t := fun t => hlay_surj (F t) (hF t)
        have hexG : ∀ t, ∃ v ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s,
            PEqualNP.Outside.L_lib_2049.pathMate r s v = G t := fun t => hlay_surj (G t) (hG t)
        let WF : Fin N → List Bool := fun t => Classical.choose (hexF t)
        let WG : Fin N → List Bool := fun t => Classical.choose (hexG t)
        have hWFmem : ∀ t, WF t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s :=
          fun t => (Classical.choose_spec (hexF t)).1
        have hWGmem : ∀ t, WG t ∈ PEqualNP.Outside.L_lib_2049.suffPaths r s :=
          fun t => (Classical.choose_spec (hexG t)).1
        have hWFeq : ∀ t, PEqualNP.Outside.L_lib_2049.pathMate r s (WF t) = F t :=
          fun t => (Classical.choose_spec (hexF t)).2
        have hWGeq : ∀ t, PEqualNP.Outside.L_lib_2049.pathMate r s (WG t) = G t :=
          fun t => (Classical.choose_spec (hexG t)).2
        have hH : ∀ x y, ∑ t : Fin N, PEqualNP.Outside.L_lib_2049.pathH r s (WF t) (x, y) =
            ∑ t : Fin N, PEqualNP.Outside.L_lib_2049.pathH r s (WG t) (x, y) := by
          rw [← PEqualNP.Outside.L_lib_2049.pool_hits_iff_pathH hWFmem hWGmem]
          intro u v
          have h1 : (Finset.univ.filter (fun t : Fin N => PEqualNP.Outside.L_lib_2049.pathMate r s (WF t) u = v)).card =
              (Finset.univ.filter (fun t : Fin N => F t u = v)).card :=
            PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun t => by
              rw [PEqualNP.Outside.L_lib_2049.mem_filter_any, PEqualNP.Outside.L_lib_2049.mem_filter_any, hWFeq t]
          have h2 : (Finset.univ.filter (fun t : Fin N => PEqualNP.Outside.L_lib_2049.pathMate r s (WG t) u = v)).card =
              (Finset.univ.filter (fun t : Fin N => G t u = v)).card :=
            PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun t => by
              rw [PEqualNP.Outside.L_lib_2049.mem_filter_any, PEqualNP.Outside.L_lib_2049.mem_filter_any, hWGeq t]
          rw [h1, h2]
          exact (PEqualNP.Outside.L_lib_2049.card_filter_eq_any _ _ _ _).trans
            ((hhits u v).trans (PEqualNP.Outside.L_lib_2049.card_filter_eq_any _ _ _ _))
        by_cases hw : w ∈ layouts
        · obtain ⟨v, hv, hmv⟩ := hlay_surj w hw
          have h1 : (@Finset.filter (Fin N) (fun t => F t = w) (fun _ => Classical.propDecidable _) Finset.univ).card =
              (Finset.univ.filter (fun t : Fin N => WF t = v)).card :=
            PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun t => by
              rw [PEqualNP.Outside.L_lib_2049.mem_filter_any, PEqualNP.Outside.L_lib_2049.mem_filter_any,
                  ← hWFeq t, ← hmv]
              exact ⟨fun hEq => ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _,
                PEqualNP.Outside.L_lib_2049.pathMate_inj (hWFmem t) hv hEq.2⟩,
                fun hEq => ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _, by rw [hEq.2]⟩⟩
          have h2 : (@Finset.filter (Fin N) (fun t => G t = w) (fun _ => Classical.propDecidable _) Finset.univ).card =
              (Finset.univ.filter (fun t : Fin N => WG t = v)).card :=
            PEqualNP.Outside.L_lib_2049.card_eq_of_mem_iff fun t => by
              rw [PEqualNP.Outside.L_lib_2049.mem_filter_any, PEqualNP.Outside.L_lib_2049.mem_filter_any,
                  ← hWGeq t, ← hmv]
              exact ⟨fun hEq => ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _,
                PEqualNP.Outside.L_lib_2049.pathMate_inj (hWGmem t) hv hEq.2⟩,
                fun hEq => ⟨PEqualNP.Outside.L_lib_2049.mem_univ_any _ _, by rw [hEq.2]⟩⟩
          rw [h1, h2]
          exact hpath_rig WF WG hWFmem hWGmem hH v
        · have h1 : (@Finset.filter (Fin N) (fun t => F t = w) (fun _ => Classical.propDecidable _) Finset.univ).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at ht
            exact hw (ht.2 ▸ hF t)
          have h2 : (@Finset.filter (Fin N) (fun t => G t = w) (fun _ => Classical.propDecidable _) Finset.univ).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht; rw [PEqualNP.Outside.L_lib_2049.mem_filter_any] at ht
            exact hw (ht.2 ▸ hG t)
          rw [h1, h2]
      rw [PEqualNP.Outside.L_lib_2049.filter_eq_filter_any Finset.univ (fun t => F t = w) _ (fun _ => Classical.propDecidable _),
          PEqualNP.Outside.L_lib_2049.filter_eq_filter_any Finset.univ (fun t => G t = w) _ (fun _ => Classical.propDecidable _)]
      rcases hcond with hN1 | hmin1 | ⟨rfl, rfl⟩
      · rcases PEqualNP.Outside.L_lib_2049.arith_eq_one_or_zero_of_le_one hN1 with rfl | rfl
        · rfl
        · have hFG : F = G := by
            funext t x
            have ht : t = 0 := Fin.ext (Nat.lt_one_iff.mp t.isLt)
            subst ht
            have hx := hhits x (F 0 x)
            rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_one, Fin.sum_univ_one] at hx
            rw [PEqualNP.Outside.L_lib_2049.ite_t rfl] at hx
            by_contra hne
            rw [PEqualNP.Outside.L_lib_2049.ite_f (Ne.symm hne)] at hx
            exact Nat.one_ne_zero hx
          rw [hFG]
      · rcases PEqualNP.Outside.L_lib_2049.arith_min_le_one_cases hmin1 with hdeg | ⟨rfl, hs⟩ | ⟨rfl, hr⟩
        · have hFG : F = G := by
            funext t
            obtain ⟨w1, hw1, heq1⟩ := hlay_surj (F t) (hF t)
            obtain ⟨w2, hw2, heq2⟩ := hlay_surj (G t) (hG t)
            rw [← heq1, ← heq2]
            congr 1
            rcases hdeg with rfl | rfl
            · rw [PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_left.mp hw1,
                  PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_left.mp hw2]
            · rw [PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_right.mp hw1,
                  PEqualNP.Outside.L_lib_2049.mem_suffPaths_zero_right.mp hw2]
          rw [hFG]
        · exact hreduce (fun W1 W2 h1 h2 hH => PEqualNP.Outside.L_lib_2049.rigid_paths_r_one hs h1 h2 hH)
        · exact hreduce (fun W1 W2 h1 h2 hH => PEqualNP.Outside.L_lib_2049.rigid_paths_s_one hr h1 h2 hH)
      · exact hreduce (fun W1 W2 h1 h2 hH => PEqualNP.Outside.L_lib_2049.rigid_paths_two_two h1 h2 hH)
  exact ⟨hConj1, hConj2, hConj3⟩
