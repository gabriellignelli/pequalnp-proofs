import Mathlib

namespace PEqualNP.Outside.L_lib_3015

def endsOf {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) : Finset (Fin m) :=
  {p.val.1, p.val.2}

def colorClass {m : ℕ} (ban : Fin m → Fin 3) (c : Fin 3) : Finset (Fin m) :=
  Finset.univ.filter (fun z => ban z = c)

lemma fin3_third_of_ne {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) : x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

lemma fin3_pair_exists : ∀ c bu bv : Fin 3, (bu = bv → bu = c) →
    ∃ a b : Fin 3, a ≠ c ∧ b ≠ c ∧ a ≠ b ∧ a ≠ bu ∧ b ≠ bv := by
  decide

lemma fin3_eq_of_ne_two : ∀ c c' x y : Fin 3,
    c' ≠ c → x ≠ y → x ≠ c → y ≠ c → x = c' ∨ y = c' := by
  decide

lemma fin3_other_two (c : Fin 3) :
    ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 ∧ ∀ x : Fin 3, x = c ∨ x = c1 ∨ x = c2 := by
  fin_cases c
  · exact ⟨1, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 2, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩
  · exact ⟨0, 1, by decide, by decide, by decide, fun x => by fin_cases x <;> simp⟩

lemma sum_colorClass_card {m : ℕ} (ban : Fin m → Fin 3) :
    (colorClass ban 0).card + (colorClass ban 1).card + (colorClass ban 2).card = m := by
  have hpart : (Finset.univ : Finset (Fin m)).card =
      ∑ c : Fin 3, (colorClass ban c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ban) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rfl
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at hpart
  exact hpart.symm

lemma sum_colorClass_card_perm {m : ℕ} (ban : Fin m → Fin 3) {c0 c1 c2 : Fin 3}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h12 : c1 ≠ c2) :
    (colorClass ban c0).card + (colorClass ban c1).card + (colorClass ban c2).card = m := by
  have h := sum_colorClass_card ban
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all <;> omega

lemma mkK_of_ne {m : ℕ} {x y : Fin m} (hxy : x ≠ y) :
    ∃ e : {ij : Fin m × Fin m // ij.1 < ij.2}, endsOf e = {x, y} := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨⟨(x, y), hlt⟩, rfl⟩
  · exact ⟨⟨(y, x), hgt⟩, Finset.pair_comm y x⟩

lemma fits_iff {m : ℕ} (hm : 6 ≤ m) (ban : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ c : Fin 3, colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) := by
  let u := p.val.1
  let v := p.val.2
  have huv : u ≠ v := ne_of_lt p.property
  constructor
  · rintro ⟨col, hban, hcol⟩
    have hnot_sub : ¬ (Finset.univ : Finset (Fin m)) ⊆ endsOf p := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z0, _, hz0⟩ := Finset.not_subset.mp hnot_sub
    let c := col z0
    have hcol_out : ∀ z : Fin m, z ∉ endsOf p → col z = c := by
      intro z hz
      by_cases hzz : z = z0
      · rw [hzz]
      · obtain ⟨e, he⟩ := mkK_of_ne hzz
        have hdisj : Disjoint (endsOf e) (endsOf p) := by
          rw [he, Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hz
          · exact hz0
        have heq := (hcol e).mpr hdisj
        have hmem1 : e.val.1 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_self _ _
        have hmem2 : e.val.2 ∈ ({z, z0} : Finset (Fin m)) := by
          rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
        have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_e
        · rw [h1, h2] at heq; exact heq
        · rw [h1, h2] at heq; exact heq.symm
        · exact absurd (h1.trans h2.symm) hne_e
    have hcu : col u ≠ c := by
      have huz : u ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_self u {v})
      obtain ⟨e, he⟩ := mkK_of_ne huz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {z0}, Finset.mem_insert_self u {v}⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({u, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcv : col v ≠ c := by
      have hvz : v ≠ z0 := fun hEq => hz0 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨e, he⟩ := mkK_of_ne hvz
      have hnd : ¬ Disjoint (endsOf e) (endsOf p) := by
        rw [he, Finset.not_disjoint_iff]
        exact ⟨v, Finset.mem_insert_self v {z0}, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
      have hne := (hcol e).not.mpr hnd
      have hmem1 : e.val.1 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_self _ _
      have hmem2 : e.val.2 ∈ ({v, z0} : Finset (Fin m)) := by
        rw [← he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne_e
      · rw [h1, h2] at hne; exact hne
      · rw [h1, h2] at hne; exact Ne.symm hne
      · exact absurd (h1.trans h2.symm) hne_e
    have hcuv : col u ≠ col v := by
      have hnd : ¬ Disjoint (endsOf p) (endsOf p) := by
        rw [Finset.not_disjoint_iff]
        exact ⟨u, Finset.mem_insert_self u {v}, Finset.mem_insert_self u {v}⟩
      exact (hcol p).not.mpr hnd
    refine ⟨c, ?_, ?_⟩
    · intro z hz
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      by_contra hnot
      exact hban z ((hcol_out z hnot).trans hz.symm)
    · intro hbuv
      exact fin3_third_of_ne hcuv hcu hcv (hban u).symm (hbuv ▸ (hban v).symm)
  · rintro ⟨c, hsub, hbuv⟩
    obtain ⟨a, b, hac, hbc, hab, hau, hbv⟩ := fin3_pair_exists c (ban u) (ban v) hbuv
    let col : Fin m → Fin 3 := fun z => if z = u then a else if z = v then b else c
    refine ⟨col, ?_, ?_⟩
    · intro z
      dsimp only [col]
      by_cases hzu : z = u
      · subst hzu; simp [hau]
      · simp only [hzu, ↓reduceIte]
        by_cases hzv : z = v
        · subst hzv; simp [hbv]
        · simp only [hzv, ↓reduceIte]
          intro hcz
          have hmem : z ∈ colorClass ban c := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hcz.symm
          have hin := hsub hmem
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with rfl | rfl
          · exact hzu rfl
          · exact hzv rfl
    · intro e
      have hne_e : e.val.1 ≠ e.val.2 := ne_of_lt e.property
      have hdisj_iff : Disjoint (endsOf e) (endsOf p) ↔
          e.val.1 ≠ u ∧ e.val.1 ≠ v ∧ e.val.2 ≠ u ∧ e.val.2 ≠ v := by
        rw [Finset.disjoint_left]
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          refine ⟨fun h1 => h (Or.inl rfl) (Or.inl h1),
                  fun h1 => h (Or.inl rfl) (Or.inr h1),
                  fun h2 => h (Or.inr rfl) (Or.inl h2),
                  fun h2 => h (Or.inr rfl) (Or.inr h2)⟩
        · rintro ⟨h1u, h1v, h2u, h2v⟩ x (rfl | rfl) (hx | hx)
          · exact h1u hx
          · exact h1v hx
          · exact h2u hx
          · exact h2v hx
      rw [hdisj_iff]
      dsimp only [col]
      by_cases h1u : e.val.1 = u
      · have h2u : e.val.2 ≠ u := fun h => hne_e (h1u.trans h.symm)
        by_cases h2v : e.val.2 = v
        · simp [h1u, h2v, huv.symm, hab]
        · simp [h1u, h2u, h2v, hac]
      · by_cases h1v : e.val.1 = v
        · have h2v : e.val.2 ≠ v := fun h => hne_e (h1v.trans h.symm)
          by_cases h2u : e.val.2 = u
          · simp [h1v, h2u, huv.symm, hab.symm]
          · simp [h1v, h2u, h2v, huv.symm, hbc]
        · by_cases h2u : e.val.2 = u
          · simp [h1u, h1v, h2u, hac.symm]
          · by_cases h2v : e.val.2 = v
            · simp [h1u, h1v, h2v, huv.symm, hbc.symm]
            · simp [h1u, h1v, h2u, h2v]

lemma main_iff {m : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin m → Fin 3, ∀ p ∈ F,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    (∃ bit : Fin m → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (endsOf p)) := by
  constructor
  · rintro ⟨ban, hban⟩
    have hfit : ∀ p ∈ F, ∃ c : Fin 3,
        colorClass ban c ⊆ endsOf p ∧ (ban p.val.1 = ban p.val.2 → ban p.val.1 = c) :=
      fun p hp => (fits_iff hm ban p).mp (hban p hp)
    by_cases hempty : ∃ c : Fin 3, (colorClass ban c).card = 0
    · rcases hempty with ⟨c, hc0⟩
      obtain ⟨c1, c2, hc1c, hc2c, hc12, hall3⟩ := fin3_other_two c
      have hsum := sum_colorClass_card_perm ban hc1c.symm hc2c.symm hc12
      rw [hc0, zero_add] at hsum
      have hno_c : ∀ z : Fin m, ban z ≠ c := by
        intro z hzc
        have hmem : z ∈ colorClass ban c := by
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hzc
        have hpos : 0 < (colorClass ban c).card := Finset.card_pos.mpr ⟨z, hmem⟩
        omega
      by_cases hsmall : ∃ c' : Fin 3, c' ≠ c ∧ 1 ≤ (colorClass ban c').card ∧ (colorClass ban c').card ≤ 2
      · rcases hsmall with ⟨c', hc'ne, hc'1, hc'2⟩
        right
        refine ⟨colorClass ban c', hc'2, fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        by_cases hcpc : cp = c
        · have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_c p.val.1 ((hbuvp hEq).trans hcpc)
          have hne_c1 : ban p.val.1 ≠ c := hno_c p.val.1
          have hne_c2 : ban p.val.2 ≠ c := hno_c p.val.2
          have hor : ban p.val.1 = c' ∨ ban p.val.2 = c' :=
            fin3_eq_of_ne_two c c' (ban p.val.1) (ban p.val.2) hc'ne hne_b hne_c1 hne_c2
          rw [Finset.not_disjoint_iff]
          rcases hor with h1 | h2
          · refine ⟨p.val.1, ?_, Finset.mem_insert_self _ _⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1
          · refine ⟨p.val.2, ?_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact h2
        · by_cases hcpc' : cp = c'
          · subst hcpc'
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (colorClass ban cp).card)
            rw [Finset.not_disjoint_iff]
            exact ⟨x, hx, hsubp hx⟩
          · exfalso
            have hbig : 3 ≤ (colorClass ban cp).card := by
              have hsum_p := sum_colorClass_card_perm ban hc'ne.symm (Ne.symm hcpc) (Ne.symm hcpc')
              rw [hc0, zero_add] at hsum_p
              omega
            have hle := Finset.card_le_card hsubp
            have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
            omega
      · left
        refine ⟨fun z => decide (ban z = c1), fun p hp => ?_⟩
        obtain ⟨cp, hsubp, hbuvp⟩ := hfit p hp
        have hcp0 : (colorClass ban cp).card = 0 := by
          have hle := Finset.card_le_card hsubp
          have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
          by_contra hpos
          have hge1 : 1 ≤ (colorClass ban cp).card := by omega
          have hcp_ne : cp ≠ c := fun hEq => by rw [hEq, hc0] at hge1; omega
          exact hsmall ⟨cp, hcp_ne, hge1, by omega⟩
        have hno_cp : ban p.val.1 ≠ cp := by
          intro hEq
          have hmem : p.val.1 ∈ colorClass ban cp := by
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and]; exact hEq
          have := Finset.card_pos.mpr ⟨p.val.1, hmem⟩
          omega
        have hne_b : ban p.val.1 ≠ ban p.val.2 := fun hEq => hno_cp (hbuvp hEq)
        have h1 := hall3 (ban p.val.1)
        have h2 := hall3 (ban p.val.2)
        have h1c := hno_c p.val.1
        have h2c := hno_c p.val.2
        rcases h1 with h1 | h1 | h1
        · exact absurd h1 h1c
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · exact absurd (h1.trans h2.symm) hne_b
          · simp [h1, h2, hc12.symm]
        · rcases h2 with h2 | h2 | h2
          · exact absurd h2 h2c
          · simp [h1, h2, hc12.symm]
          · exact absurd (h1.trans h2.symm) hne_b
    · push Not at hempty
      have hpos_all : ∀ c : Fin 3, 1 ≤ (colorClass ban c).card := fun c => Nat.pos_of_ne_zero (hempty c)
      let Small : Finset (Fin 3) := Finset.univ.filter (fun c => (colorClass ban c).card ≤ 2)
      have hmem_small : ∀ p ∈ F, ∃ c ∈ Small, colorClass ban c ⊆ endsOf p := by
        intro p hp
        obtain ⟨c, hsub, _⟩ := hfit p hp
        have hle := Finset.card_le_card hsub
        have hp2 : (endsOf p).card ≤ 2 := Finset.card_le_two
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩, hsub⟩
      by_cases hcard1 : ∃ c0 ∈ Small, (colorClass ban c0).card = 1
      · rcases hcard1 with ⟨c0, hc0S, hc01⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc01
        obtain ⟨c1, c2, hc10, hc20, hc12, hall3⟩ := fin3_other_two c0
        have hsum := sum_colorClass_card_perm ban hc10.symm hc20.symm hc12
        rw [hc01] at hsum
        have hnot_both : ¬ (c1 ∈ Small ∧ c2 ∈ Small) := by
          rintro ⟨h1, h2⟩
          simp only [Small, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
        right
        by_cases hc1S : c1 ∈ Small
        · have hc2nS : c2 ∉ Small := fun h2 => hnot_both ⟨hc1S, h2⟩
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c1)
          refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
          obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
          rw [Finset.not_disjoint_iff]
          rcases hall3 cp with rfl | rfl | rfl
          · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
          · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · exact absurd hcpS hc2nS
        · by_cases hc2S : c2 ∈ Small
          · obtain ⟨b, hb⟩ := Finset.card_pos.mp (hpos_all c2)
            refine ⟨{a, b}, Finset.card_le_two, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_insert_self a {b}, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hsubp hb⟩
          · refine ⟨{a}, by simp, fun p hp => ?_⟩
            obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
            rw [Finset.not_disjoint_iff]
            rcases hall3 cp with rfl | rfl | rfl
            · exact ⟨a, Finset.mem_singleton_self a, hsubp (ha.symm ▸ Finset.mem_singleton_self a)⟩
            · exact absurd hcpS hc1S
            · exact absurd hcpS hc2S
      · push Not at hcard1
        have hall2 : ∀ c ∈ Small, (colorClass ban c).card = 2 := by
          intro c hc
          have h1 := hpos_all c
          have h2 : (colorClass ban c).card ≤ 2 := (Finset.mem_filter.mp hc).2
          have hne1 := hcard1 c hc
          omega
        left
        let rep : Fin 3 → Fin m := fun c => Classical.choose (Finset.card_pos.mp (hpos_all c))
        have hrep_mem : ∀ c : Fin 3, rep c ∈ colorClass ban c :=
          fun c => Classical.choose_spec (Finset.card_pos.mp (hpos_all c))
        have hrep_ban : ∀ c : Fin 3, ban (rep c) = c := fun c =>
          (Finset.mem_filter.mp (hrep_mem c)).2
        refine ⟨fun z => decide (z = rep (ban z)), fun p hp => ?_⟩
        obtain ⟨cp, hcpS, hsubp⟩ := hmem_small p hp
        have hcard_p : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
        have hEq_set : colorClass ban cp = endsOf p :=
          Finset.eq_of_subset_of_card_le hsubp (by rw [hcard_p, hall2 cp hcpS])
        have h1_mem : p.val.1 ∈ colorClass ban cp := hEq_set.symm ▸ Finset.mem_insert_self _ _
        have h2_mem : p.val.2 ∈ colorClass ban cp :=
          hEq_set.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hb1 : ban p.val.1 = cp := (Finset.mem_filter.mp h1_mem).2
        have hb2 : ban p.val.2 = cp := (Finset.mem_filter.mp h2_mem).2
        have hrep_in : rep cp ∈ endsOf p := hEq_set ▸ hrep_mem cp
        simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hrep_in
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hrep_in with h1 | h2
        · dsimp only; rw [hb1, hb2, h1]; simp [hne_p.symm]
        · dsimp only; rw [hb1, hb2, h2]; simp [hne_p]
  · rintro (⟨bit, hbit⟩ | ⟨D, hDcard, hDhit⟩)
    · let ban : Fin m → Fin 3 := fun z => if bit z then 0 else 1
      refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨2, ?_, ?_⟩⟩
      · intro z hz
        simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
        cases hbz : bit z <;> simp [hbz] at hz
      · intro hEq
        exfalso
        have hne := hbit p hp
        dsimp only [ban] at hEq
        cases h1 : bit p.val.1 <;> cases h2 : bit p.val.2 <;> simp_all
    · have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
        refine ⟨fun _ => 0, fun p hp => ?_⟩
        exfalso
        have := hDhit p hp
        rw [hD0] at this
        exact this (Finset.disjoint_empty_left _)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else 1
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ⟨0, ?_, ?_⟩⟩
        · have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          intro z hz
          simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
          by_cases hza : z = a
          · exact hza ▸ ha_in
          · simp [hza] at hz
        · intro hEq
          have ha_in : a ∈ endsOf p := by
            have hnd := hDhit p hp
            rw [Finset.not_disjoint_iff] at hnd
            rcases hnd with ⟨x, hx1, hx2⟩
            rw [Finset.mem_singleton.mp hx1] at hx2
            exact hx2
          simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
          have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
          dsimp only [ban] at hEq
          rcases ha_in with h1a | h2a
          · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
            rw [← h1a] at hEq; simp [h2ne] at hEq
          · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
            rw [← h2a] at hEq; simp [h1ne] at hEq
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        let ban : Fin m → Fin 3 := fun z => if z = a then 0 else if z = b then 1 else 2
        refine ⟨ban, fun p hp => (fits_iff hm ban p).mpr ?_⟩
        have hhit : a ∈ endsOf p ∨ b ∈ endsOf p := by
          have hnd := hDhit p hp
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨x, hx1, hx2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact Or.inl hx2
          · exact Or.inr hx2
        have hne_p : p.val.1 ≠ p.val.2 := ne_of_lt p.property
        rcases hhit with ha_in | hb_in
        · refine ⟨0, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · exact hza ▸ ha_in
            · by_cases hzb : z = b
              · simp [hzb, hab.symm] at hz
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at ha_in
            dsimp only [ban] at hEq
            rcases ha_in with h1a | h2a
            · have h2ne : p.val.2 ≠ a := fun h => hne_p (h1a.symm.trans h.symm)
              rw [← h1a] at hEq
              by_cases h2b : p.val.2 = b
              · simp [h2b, hab.symm] at hEq
              · simp [h2ne, h2b] at hEq
            · have h1ne : p.val.1 ≠ a := fun h => hne_p (h.trans h2a)
              rw [← h2a] at hEq
              by_cases h1b : p.val.1 = b
              · simp [h1b, hab.symm] at hEq
              · simp [h1ne, h1b] at hEq
        · refine ⟨1, ?_, ?_⟩
          · intro z hz
            simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and, ban] at hz
            by_cases hza : z = a
            · simp [hza] at hz
            · by_cases hzb : z = b
              · exact hzb ▸ hb_in
              · simp [hza, hzb] at hz
          · intro hEq
            simp only [endsOf, Finset.mem_insert, Finset.mem_singleton] at hb_in
            dsimp only [ban] at hEq
            rcases hb_in with h1b | h2b
            · have h2ne : p.val.2 ≠ b := fun h => hne_p (h1b.symm.trans h.symm)
              rw [← h1b] at hEq
              by_cases h2a : p.val.2 = a
              · simp [hab.symm, h2a] at hEq
              · simp [hab.symm, h2a, h2ne] at hEq
            · have h1ne : p.val.1 ≠ b := fun h => hne_p (h.trans h2b)
              rw [← h2b] at hEq
              by_cases h1a : p.val.1 = a
              · simp [hab.symm, h1a] at hEq
              · simp [hab.symm, h1a, h1ne] at hEq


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

lemma exists_testBit_ne_lt_two_pow : ∀ k a b : ℕ, a < 2 ^ k → b < 2 ^ k → a ≠ b →
    ∃ r : Fin k, a.testBit r.val ≠ b.testBit r.val := by
  intro k
  induction k with
  | zero =>
      intro a b ha hb hne
      simp at ha hb
      omega
  | succ k ih =>
      intro a b ha hb hne
      by_cases h0 : a.testBit 0 ≠ b.testBit 0
      · exact ⟨⟨0, Nat.succ_pos k⟩, h0⟩
      · push Not at h0
        have hmod : a % 2 = b % 2 := by
          have ha0 := Nat.testBit_zero a
          have hb0 := Nat.testBit_zero b
          rw [ha0, hb0] at h0
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp_all
        have hdiv_ne : a / 2 ≠ b / 2 := by omega
        have ha_div : a / 2 < 2 ^ k := by rw [Nat.pow_succ] at ha; omega
        have hb_div : b / 2 < 2 ^ k := by rw [Nat.pow_succ] at hb; omega
        obtain ⟨r, hr⟩ := ih (a / 2) (b / 2) ha_div hb_div hdiv_ne
        refine ⟨⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩, ?_⟩
        dsimp only
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact hr

lemma partition_finset_pairs {α : Type*} [DecidableEq α] :
    ∀ (s : ℕ) (D : Finset α), D.card ≤ 2 * s →
      ∃ P : Fin s → Finset α, (∀ j, (P j).card ≤ 2) ∧ ∀ x ∈ D, ∃ j : Fin s, x ∈ P j := by
  intro s
  induction s with
  | zero =>
      intro D hD
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x hx => ?_⟩
      rw [hD0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ s ih =>
      intro D hD
      by_cases hle2 : D.card ≤ 2
      · refine ⟨fun j => if j.val = 0 then D else ∅, ?_, ?_⟩
        · intro j
          by_cases h0 : j.val = 0
          · simp [h0, hle2]
          · simp [h0]
        · intro x hx
          exact ⟨⟨0, Nat.succ_pos s⟩, by simp [hx]⟩
      · have hpos1 : 0 < D.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos1
        let D1 := D.erase a
        have hpos2 : 0 < D1.card := by rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
        let D2 := D1.erase b
        have hD2_card : D2.card ≤ 2 * s := by
          rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
        obtain ⟨P', hP'card, hP'cov⟩ := ih D2 hD2_card
        refine ⟨fun j => if hlt : j.val < s then P' ⟨j.val, hlt⟩ else {a, b}, ?_, ?_⟩
        · intro j
          dsimp only
          by_cases hlt : j.val < s
          · rw [dite_t hlt]; exact hP'card ⟨j.val, hlt⟩
          · rw [dite_f hlt]; exact Finset.card_le_two
        · intro x hx
          by_cases hxa : x = a
          · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
            dsimp only
            have hnot : ¬ (s < s) := Nat.lt_irrefl s
            rw [dite_f hnot, hxa]; exact Finset.mem_insert_self a {b}
          · by_cases hxb : x = b
            · refine ⟨⟨s, Nat.lt_succ_self s⟩, ?_⟩
              dsimp only
              have hnot : ¬ (s < s) := Nat.lt_irrefl s
              rw [dite_f hnot, hxb]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
            · have hx2 : x ∈ D2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
              obtain ⟨j, hj⟩ := hP'cov x hx2
              refine ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_⟩
              dsimp only
              rw [dite_t j.isLt]
              exact hj

lemma main_2980 {m t : ℕ} (hm : 6 ≤ m) (F : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∃ ban : Fin t → Fin m → Fin 3, ∀ p ∈ F, ∃ j : Fin t,
      ∃ col : Fin m → Fin 3, (∀ z, col z ≠ ban j z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))) ↔
    ∃ s ≤ t, ∃ D : Finset (Fin m), D.card ≤ 2 * s ∧
      ∃ code : Fin m → Fin (2 ^ (t - s)), ∀ p ∈ F, Disjoint D (endsOf p) →
        code p.val.1 ≠ code p.val.2 := by
  classical
  constructor
  · rintro ⟨ban, hban⟩
    let fitsB : (Fin m → Fin 3) → {ij : Fin m × Fin m // ij.1 < ij.2} → Prop :=
      fun b p => ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))
    let Fj : Fin t → Finset {ij : Fin m × Fin m // ij.1 < ij.2} :=
      fun j => F.filter (fun p => fitsB (ban j) p)
    have hsplit : ∀ j : Fin t,
        (∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2) ∨
        (∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p)) := by
      intro j
      apply (main_iff hm (Fj j)).mp
      refine ⟨ban j, fun p hp => ?_⟩
      exact (Finset.mem_filter.mp hp).2
    let S : Finset (Fin t) := Finset.univ.filter (fun j =>
      ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2)
    let R : Finset (Fin t) := Finset.univ \ S
    let s := S.card
    have hs_le : s ≤ t := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = t := by rw [Finset.card_univ, Fintype.card_fin]
    have hR_card : R.card = t - s := by
      have hdisj : Disjoint S R := disjoint_sdiff_self_right
      have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at htot
      omega
    let Dj : Fin t → Finset (Fin m) := fun j =>
      if h : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) then
        Classical.choose h
      else ∅
    have hDj : ∀ j ∈ S, (Dj j).card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint (Dj j) (endsOf p) := by
      intro j hj
      have hnb : ¬ ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 :=
        (Finset.mem_filter.mp hj).2
      have hex : ∃ D : Finset (Fin m), D.card ≤ 2 ∧ ∀ p ∈ Fj j, ¬ Disjoint D (endsOf p) :=
        (hsplit j).resolve_left hnb
      dsimp only [Dj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let D : Finset (Fin m) := S.biUnion Dj
    have hD_card : D.card ≤ 2 * s := by
      calc D.card ≤ ∑ j ∈ S, (Dj j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ S, 2 := Finset.sum_le_sum fun j hj => (hDj j hj).1
        _ = 2 * s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    let bitj : Fin t → Fin m → Bool := fun j =>
      if h : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 then
        Classical.choose h
      else fun _ => false
    have hbitj : ∀ j ∈ R, ∀ p ∈ Fj j, bitj j p.val.1 ≠ bitj j p.val.2 := by
      intro j hj
      have hnotS : j ∉ S := (Finset.mem_sdiff.mp hj).2
      have hex : ∃ bit : Fin m → Bool, ∀ p ∈ Fj j, bit p.val.1 ≠ bit p.val.2 := by
        by_contra hnb
        exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnb⟩)
      dsimp only [bitj]
      rw [dite_t hex]
      exact Classical.choose_spec hex
    let eR : Fin (t - s) ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
    let ePow : (Fin (t - s) → Bool) ≃ Fin (2 ^ (t - s)) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])
    let code : Fin m → Fin (2 ^ (t - s)) := fun z =>
      ePow (fun idx => bitj (eR idx).val z)
    refine ⟨s, hs_le, D, hD_card, code, fun p hp hdisj => ?_⟩
    obtain ⟨j, hj⟩ := hban p hp
    have hpFj : p ∈ Fj j := Finset.mem_filter.mpr ⟨hp, hj⟩
    have hjR : j ∈ R := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ j, fun hjS => ?_⟩
      have hnd := (hDj j hjS).2 p hpFj
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨x, hxDj, hxp⟩
      exact Finset.disjoint_left.mp hdisj (Finset.mem_biUnion.mpr ⟨j, hjS, hxDj⟩) hxp
    intro hcodeEq
    have hvecEq : (fun idx => bitj (eR idx).val p.val.1) = (fun idx => bitj (eR idx).val p.val.2) :=
      ePow.injective hcodeEq
    let idx0 : Fin (t - s) := eR.symm ⟨j, hjR⟩
    have hbitEq := congrFun hvecEq idx0
    have heR0 : (eR idx0).val = j := congrArg Subtype.val (Equiv.apply_symm_apply eR ⟨j, hjR⟩)
    rw [heR0] at hbitEq
    exact hbitj j hjR p hpFj hbitEq
  · rintro ⟨s, hs_le, D, hD_card, code, hcode⟩
    obtain ⟨P, hPcard, hPcov⟩ := partition_finset_pairs s D hD_card
    have hban_cov : ∀ j : Fin s, ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => ¬ Disjoint (P j) (endsOf p)),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro j
      apply (main_iff hm _).mpr
      right
      exact ⟨P j, hPcard j, fun p hp => (Finset.mem_filter.mp hp).2⟩
    have hban_bit : ∀ r : Fin (t - s), ∃ b : Fin m → Fin 3,
        ∀ p ∈ F.filter (fun p => (code p.val.1).val.testBit r.val ≠ (code p.val.2).val.testBit r.val),
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
      intro r
      apply (main_iff hm _).mpr
      left
      exact ⟨fun z => (code z).val.testBit r.val, fun p hp => (Finset.mem_filter.mp hp).2⟩
    let ban : Fin t → Fin m → Fin 3 := fun j =>
      if hlt : j.val < s then Classical.choose (hban_cov ⟨j.val, hlt⟩)
      else Classical.choose (hban_bit ⟨j.val - s, by omega⟩)
    refine ⟨ban, fun p hp => ?_⟩
    by_cases hdisj : Disjoint D (endsOf p)
    · have hne : (code p.val.1).val ≠ (code p.val.2).val :=
        fun h => hcode p hp hdisj (Fin.ext h)
      obtain ⟨r, hr⟩ := exists_testBit_ne_lt_two_pow (t - s)
        (code p.val.1).val (code p.val.2).val (code p.val.1).isLt (code p.val.2).isLt hne
      let j : Fin t := ⟨s + r.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hnot : ¬ (j.val < s) := by dsimp only [j]; omega
      rw [dite_f hnot]
      have hr' : (code p.val.1).val.testBit (j.val - s) ≠ (code p.val.2).val.testBit (j.val - s) := by
        have hval : j.val - s = r.val := by dsimp only [j]; omega
        rw [hval]; exact hr
      exact Classical.choose_spec (hban_bit ⟨j.val - s, by omega⟩) p (Finset.mem_filter.mpr ⟨hp, hr'⟩)
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hxD, hxp⟩
      obtain ⟨j0, hj0⟩ := hPcov x hxD
      let j : Fin t := ⟨j0.val, by omega⟩
      refine ⟨j, ?_⟩
      dsimp only [ban]
      have hlt : j.val < s := j0.isLt
      rw [dite_t hlt]
      have hjEq : (⟨j.val, hlt⟩ : Fin s) = j0 := Fin.ext rfl
      rw [hjEq]
      have hnd : ¬ Disjoint (P j0) (endsOf p) := Finset.not_disjoint_iff.mpr ⟨x, hj0, hxp⟩
      exact Classical.choose_spec (hban_cov j0) p (Finset.mem_filter.mpr ⟨hp, hnd⟩)

lemma endsOf_inj {m : ℕ} {p q : {ij : Fin m × Fin m // ij.1 < ij.2}}
    (h : endsOf p = endsOf q) : p = q := by
  have hp1 : p.val.1 ∈ endsOf q := h ▸ Finset.mem_insert_self p.val.1 {p.val.2}
  have hp2 : p.val.2 ∈ endsOf q := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p.val.2)
  have h1 : p.val.1 = q.val.1 ∨ p.val.1 = q.val.2 := by
    simpa [endsOf] using hp1
  have h2 : p.val.2 = q.val.1 ∨ p.val.2 = q.val.2 := by
    simpa [endsOf] using hp2
  have hplt : p.val.1.val < p.val.2.val := p.property
  have hqlt : q.val.1.val < q.val.2.val := q.property
  apply Subtype.ext
  apply Prod.ext
  · rcases h1 with h1a | h1b
    · exact h1a
    · rcases h2 with h2a | h2b
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.2.val := congrArg Fin.val h2b
        omega
  · rcases h2 with h2a | h2b
    · rcases h1 with h1a | h1b
      · have : p.val.1.val = q.val.1.val := congrArg Fin.val h1a
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
      · have : p.val.1.val = q.val.2.val := congrArg Fin.val h1b
        have : p.val.2.val = q.val.1.val := congrArg Fin.val h2a
        omega
    · exact h2b

def mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) : {ij : Fin m × Fin m // ij.1 < ij.2} :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) huv.symm⟩

lemma endsOf_mkPair {m : ℕ} (u v : Fin m) (huv : u ≠ v) :
    endsOf (mkPair u v huv) = {u, v} := by
  dsimp only [mkPair]
  by_cases h : u < v
  · rw [dite_t h]; rfl
  · rw [dite_f h]; exact Finset.pair_comm v u

lemma card_K (m : ℕ) :
    (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card = m.choose 2 := by
  have h1 : (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card =
      ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ => endsOf p) ?_ ?_ ?_
    · intro p _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt p.property)⟩
    · intro p _ q _ h
      exact endsOf_inj h
    · intro S hS
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      exact ⟨mkPair x y hxy, Finset.mem_univ _, endsOf_mkPair x y hxy⟩
  rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma covers_Xp_iff {m : ℕ} (hm : 6 ≤ m)
    (p r : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (∀ e ∈ Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
      ¬ Disjoint (endsOf e) (endsOf p)), ¬ Disjoint (endsOf e) (endsOf r)) ↔ r = p := by
  constructor
  · intro hcov
    by_contra hne
    have hendNe : endsOf p ≠ endsOf r := fun h => hne (endsOf_inj h.symm)
    have hnotSub : ¬ (endsOf p ⊆ endsOf r) := by
      intro hsub
      have hp2 : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
      have hr2 : (endsOf r).card = 2 := Finset.card_pair (ne_of_lt r.property)
      exact hendNe (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨u, hup, hur⟩ := Finset.not_subset.mp hnotSub
    have hunCard : (endsOf p ∪ endsOf r).card < (Finset.univ : Finset (Fin m)).card := by
      have hp2 : (endsOf p).card = 2 := Finset.card_pair (ne_of_lt p.property)
      have hr2 : (endsOf r).card = 2 := Finset.card_pair (ne_of_lt r.property)
      have hle : (endsOf p ∪ endsOf r).card ≤ (endsOf p).card + (endsOf r).card :=
        Finset.card_union_le _ _
      have hfin : (Finset.univ : Finset (Fin m)).card = m := by simp
      omega
    obtain ⟨w, _, hwNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hunCard
    have huw : u ≠ w := fun h => hwNot (h ▸ Finset.mem_union_left _ hup)
    let e := mkPair u w huw
    have heEnds : endsOf e = {u, w} := endsOf_mkPair u w huw
    have heXp : e ∈ Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
        ¬ Disjoint (endsOf e) (endsOf p)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      exact Finset.not_disjoint_iff.mpr ⟨u, heEnds ▸ Finset.mem_insert_self u {w}, hup⟩
    have hdisjR : Disjoint (endsOf e) (endsOf r) := by
      rw [heEnds, Finset.disjoint_left]
      intro v hv hvr
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact hur hvr
      · rw [Finset.mem_singleton.mp hv2] at hvr
        exact hwNot (Finset.mem_union_right _ hvr)
    exact hcov e heXp hdisjR
  · rintro rfl e he
    exact (Finset.mem_filter.mp he).2

lemma two_mul_choose_two_add (x : ℕ) : 2 * x.choose 2 + x = x * x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith

lemma sum_choose_two_ge_balanced {k : ℕ} (hk : 0 < k) (n : ℕ) (f : Fin k → ℕ)
    (hsum : n ≤ ∑ c : Fin k, f c) :
    (k - n % k) * (n / k).choose 2 + (n % k) * (n / k + 1).choose 2 ≤
      ∑ c : Fin k, (f c).choose 2 := by
  let l := n / k
  let z := n % k
  have hzk : z < k := Nat.mod_lt n hk
  have hn_eq : k * l + z = n := Nat.div_add_mod n k
  have hpoint : ∀ x : ℕ, 2 * (l : ℤ) * (x : ℤ) ≤ 2 * ((x.choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1) := by
    intro x
    have hx := two_mul_choose_two_add x
    have hxZ : (2 * (x.choose 2 : ℕ) : ℤ) + (x : ℤ) = (x : ℤ) * (x : ℤ) := by exact_mod_cast hx
    have hquad : 0 ≤ ((x : ℤ) - (l : ℤ)) * ((x : ℤ) - (l : ℤ) - 1) := by
      by_cases h1 : (x : ℤ) ≤ (l : ℤ)
      · nlinarith
      · have h2 : (l : ℤ) + 1 ≤ (x : ℤ) := by omega
        nlinarith
    nlinarith
  have hsum_ineq :
      ∑ c : Fin k, (2 * (l : ℤ) * (f c : ℤ)) ≤
      ∑ c : Fin k, (2 * (((f c).choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1)) :=
    Finset.sum_le_sum (fun c _ => hpoint (f c))
  have hLHS : ∑ c : Fin k, (2 * (l : ℤ) * (f c : ℤ)) =
      2 * (l : ℤ) * ((∑ c : Fin k, f c : ℕ) : ℤ) := by
    rw [← Finset.mul_sum]
    push_cast
    rfl
  have hRHS : ∑ c : Fin k, (2 * (((f c).choose 2 : ℕ) : ℤ) + (l : ℤ) * ((l : ℤ) + 1)) =
      2 * ((∑ c : Fin k, (f c).choose 2 : ℕ) : ℤ) + (k : ℤ) * ((l : ℤ) * ((l : ℤ) + 1)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [hLHS, hRHS] at hsum_ineq
  have hl1 : 2 * ((l.choose 2 : ℕ) : ℤ) + (l : ℤ) = (l : ℤ) * (l : ℤ) := by
    exact_mod_cast two_mul_choose_two_add l
  have hl2 : 2 * (((l + 1).choose 2 : ℕ) : ℤ) + ((l : ℤ) + 1) = ((l : ℤ) + 1) * ((l : ℤ) + 1) := by
    exact_mod_cast two_mul_choose_two_add (l + 1)
  have hkzZ : ((k - z : ℕ) : ℤ) = (k : ℤ) - (z : ℤ) := by omega
  have hsumZ : (n : ℤ) ≤ ((∑ c : Fin k, f c : ℕ) : ℤ) := by exact_mod_cast hsum
  have hnZ : (k : ℤ) * (l : ℤ) + (z : ℤ) = (n : ℤ) := by exact_mod_cast hn_eq
  have hS1 : (k : ℤ) * (l : ℤ) + (z : ℤ) ≤ ((∑ c : Fin k, f c : ℕ) : ℤ) := by linarith
  have h2l : 0 ≤ 2 * (l : ℤ) := by positivity
  have hmul : 2 * (l : ℤ) * ((k : ℤ) * (l : ℤ) + (z : ℤ)) ≤
      2 * (l : ℤ) * ((∑ c : Fin k, f c : ℕ) : ℤ) := by nlinarith
  have hgoalZ :
      ((k - z : ℕ) : ℤ) * ((l.choose 2 : ℕ) : ℤ) + (z : ℤ) * (((l + 1).choose 2 : ℕ) : ℤ) ≤
      ((∑ c : Fin k, (f c).choose 2 : ℕ) : ℤ) := by
    rw [hkzZ]
    nlinarith
  exact_mod_cast hgoalZ

lemma card_mono_pairs_eq {m k : ℕ} (D : Finset (Fin m)) (code : Fin m → Fin k) :
    ((Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
      (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)).card =
    ∑ c : Fin k, (((Finset.univ : Finset (Fin m)) \ D).filter (fun v => code v = c)).card.choose 2 := by
  let U := (Finset.univ : Finset (Fin m)) \ D
  let mono := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
    (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)
  change mono.card = ∑ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2
  have hpart : mono = (Finset.univ : Finset (Fin k)).biUnion (fun c =>
      mono.filter (fun p => code p.val.1 = c)) := by
    ext p
    simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun c _ => ?_)
    have hbij : (mono.filter (fun p => code p.val.1 = c)).card =
        ((U.filter (fun v => code v = c)).powersetCard 2).card := by
      refine Finset.card_bij (fun p _ => endsOf p) ?_ ?_ ?_
      · intro p hp
        have hpM : p ∈ mono := (Finset.mem_filter.mp hp).1
        have hc1 : code p.val.1 = c := (Finset.mem_filter.mp hp).2
        have hdisj : Disjoint D (endsOf p) := (Finset.mem_filter.mp hpM).2.1
        have hc12 : code p.val.1 = code p.val.2 := (Finset.mem_filter.mp hpM).2.2
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (ne_of_lt p.property)⟩
        intro v hv
        have hvNotD : v ∉ D := Finset.disjoint_right.mp hdisj hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvNotD⟩, ?_⟩
        dsimp only [endsOf] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact hc1
        · rw [Finset.mem_singleton.mp hv2]; exact hc12.symm.trans hc1
      · intro p _ q _ h
        exact endsOf_inj h
      · intro S hS
        have hsub : S ⊆ U.filter (fun v => code v = c) := (Finset.mem_powersetCard.mp hS).1
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
        let p := mkPair x y hxy
        have hpEnds : endsOf p = {x, y} := endsOf_mkPair x y hxy
        have hx := Finset.mem_filter.mp (hsub (Finset.mem_insert_self x {y}))
        have hy := Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
        have hdisj : Disjoint D (endsOf p) := by
          rw [hpEnds, Finset.disjoint_right]
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact (Finset.mem_sdiff.mp hx.1).2
          · rw [Finset.mem_singleton.mp hv2]; exact (Finset.mem_sdiff.mp hy.1).2
        have hc1 : code p.val.1 = c := by
          have hp1 : p.val.1 ∈ ({x, y} : Finset (Fin m)) := hpEnds ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hp1 with h | h
          · rw [h]; exact hx.2
          · rw [Finset.mem_singleton.mp h]; exact hy.2
        have hc2 : code p.val.2 = c := by
          have hp2 : p.val.2 ∈ ({x, y} : Finset (Fin m)) :=
            hpEnds ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp hp2 with h | h
          · rw [h]; exact hx.2
          · rw [Finset.mem_singleton.mp h]; exact hy.2
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdisj, hc1.trans hc2.symm⟩, hc1⟩, hpEnds⟩
    rw [hbij, Finset.card_powersetCard]
  · intro c1 _ c2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)

lemma card_mod_class (n k : ℕ) (hk : 0 < k) (r : Fin k) :
    ((Finset.range n).filter (fun i => i % k = r.val)).card =
      if r.val < n % k then n / k + 1 else n / k := by
  let l := n / k
  let z := n % k
  have hn : k * l + z = n := Nat.div_add_mod n k
  split_ifs with hlt
  · have hbij : ((Finset.range n).filter (fun i => i % k = r.val)).card = (Finset.range (l + 1)).card := by
      refine Finset.card_bij (fun i _ => i / k) ?_ ?_ ?_
      · intro i hi
        have hiN : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hdiv : k * (i / k) + i % k = i := Nat.div_add_mod i k
        refine Finset.mem_range.mpr ?_
        by_contra hge
        have h1 : l + 1 ≤ i / k := by omega
        have h2 : k * (l + 1) ≤ k * (i / k) := Nat.mul_le_mul_left k h1
        have hkl : k * (l + 1) = k * l + k := by ring
        have h3 : z < k := Nat.mod_lt n hk
        omega
      · intro i hi j hj hij
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hjMod : j % k = r.val := (Finset.mem_filter.mp hj).2
        have hdi : k * (i / k) + i % k = i := Nat.div_add_mod i k
        have hdj : k * (j / k) + j % k = j := Nat.div_add_mod j k
        have hmul : k * (i / k) = k * (j / k) := congrArg (k * ·) hij
        omega
      · intro q hq
        have hql : q ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        refine ⟨k * q + r.val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hmul : k * q ≤ k * l := Nat.mul_le_mul_left k hql
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    rw [hbij, Finset.card_range]
  · have hbij : ((Finset.range n).filter (fun i => i % k = r.val)).card = (Finset.range l).card := by
      refine Finset.card_bij (fun i _ => i / k) ?_ ?_ ?_
      · intro i hi
        have hiN : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hdiv : k * (i / k) + i % k = i := Nat.div_add_mod i k
        refine Finset.mem_range.mpr ?_
        by_contra hge
        have h1 : l ≤ i / k := by omega
        have h2 : k * l ≤ k * (i / k) := Nat.mul_le_mul_left k h1
        omega
      · intro i hi j hj hij
        have hiMod : i % k = r.val := (Finset.mem_filter.mp hi).2
        have hjMod : j % k = r.val := (Finset.mem_filter.mp hj).2
        have hdi : k * (i / k) + i % k = i := Nat.div_add_mod i k
        have hdj : k * (j / k) + j % k = j := Nat.div_add_mod j k
        have hmul : k * (i / k) = k * (j / k) := congrArg (k * ·) hij
        omega
      · intro q hq
        have hql : q < l := Finset.mem_range.mp hq
        refine ⟨k * q + r.val, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have hmul : k * (q + 1) ≤ k * l := Nat.mul_le_mul_left k hql
            have hkl : k * (q + 1) = k * q + k := by ring
            have hrlt : r.val < k := r.isLt
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    rw [hbij, Finset.card_range]

def actPair {m : ℕ} (σ : Equiv.Perm (Fin m)) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    {ij : Fin m × Fin m // ij.1 < ij.2} :=
  mkPair (σ p.val.1) (σ p.val.2) (fun h => ne_of_lt p.property (σ.injective h))

lemma endsOf_actPair {m : ℕ} (σ : Equiv.Perm (Fin m))
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    endsOf (actPair σ p) = (endsOf p).image σ := by
  dsimp only [actPair]
  rw [endsOf_mkPair]
  simp [endsOf]

lemma actPair_mul {m : ℕ} (τ σ : Equiv.Perm (Fin m))
    (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    actPair (τ * σ) p = actPair τ (actPair σ p) := by
  apply endsOf_inj
  rw [endsOf_actPair, endsOf_actPair, endsOf_actPair, Finset.image_image]
  rfl

lemma actPair_one {m : ℕ} (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    actPair (1 : Equiv.Perm (Fin m)) p = p := by
  apply endsOf_inj
  rw [endsOf_actPair]
  simp

lemma exists_perm_actPair {m : ℕ} (p q : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    ∃ τ : Equiv.Perm (Fin m), actPair τ p = q := by
  let τ1 : Equiv.Perm (Fin m) := Equiv.swap p.val.1 q.val.1
  let τ2 : Equiv.Perm (Fin m) := Equiv.swap (τ1 p.val.2) q.val.2
  refine ⟨τ2 * τ1, ?_⟩
  apply endsOf_inj
  rw [endsOf_actPair]
  have h1 : τ2 (τ1 p.val.1) = q.val.1 := by
    have ht1 : τ1 p.val.1 = q.val.1 := Equiv.swap_apply_left _ _
    rw [ht1]
    have hne1 : q.val.1 ≠ τ1 p.val.2 := by
      intro heq
      rw [← ht1] at heq
      exact ne_of_lt p.property (τ1.injective heq)
    have hne2 : q.val.1 ≠ q.val.2 := ne_of_lt q.property
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have h2 : τ2 (τ1 p.val.2) = q.val.2 := Equiv.swap_apply_left _ _
  simp [endsOf, h1, h2]

lemma fits_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (b : Fin m → Fin 3)
    (p : {ij : Fin m × Fin m // ij.1 < ij.2})
    (h : ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b z) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf (actPair σ p)))) :
    ∃ col : Fin m → Fin 3, (∀ z, col z ≠ b (σ z)) ∧
      ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
        (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)) := by
  rcases h with ⟨col, hcolBan, hcolEq⟩
  refine ⟨fun z => col (σ z), fun z => hcolBan (σ z), fun e => ?_⟩
  have hswap : col (σ e.val.1) = col (σ e.val.2) ↔
      col (actPair σ e).val.1 = col (actPair σ e).val.2 := by
    dsimp only [actPair, mkPair]
    by_cases hlt : σ e.val.1 < σ e.val.2
    · rw [dite_t hlt]
    · rw [dite_f hlt]; exact eq_comm
  rw [hswap, hcolEq (actPair σ e), endsOf_actPair, endsOf_actPair]
  constructor
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro v hve hvp
    exact hd (Finset.mem_image_of_mem σ hve) (Finset.mem_image_of_mem σ hvp)
  · intro hd
    rw [Finset.disjoint_left] at hd ⊢
    intro w hwe hwp
    rcases Finset.mem_image.mp hwe with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_image.mp hwp with ⟨v2, hv2, heq⟩
    have hv12 : v2 = v1 := σ.injective heq
    rw [hv12] at hv2
    exact hd hv1 hv2

lemma card_perm_actPair_mem {m : ℕ} (p0 : {ij : Fin m × Fin m // ij.1 < ij.2})
    (F0 : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) :
    (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card *
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card =
    F0.card * (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by
  have hfiber : ∀ q : {ij : Fin m × Fin m // ij.1 < ij.2},
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)).card =
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card := by
    intro q
    obtain ⟨τ, hτ⟩ := exists_perm_actPair p0 q
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hq : actPair σ p0 = q := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [actPair_mul, hq, ← hτ, ← actPair_mul, inv_mul_cancel, actPair_one]
    · intro σ1 _ σ2 _ h
      exact mul_left_cancel h
    · intro σ hσ
      have hp : actPair σ p0 = p0 := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [actPair_mul, hp, hτ]
      · simp
  set c0 := ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = p0)).card
  have hsumF0 : ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card =
      F0.card * c0 := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0) =
        F0.biUnion (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)) := by
      ext σ; simp
    rw [hpart, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => hfiber q)]
      simp [c0]
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsumAll : (Finset.univ : Finset (Equiv.Perm (Fin m))).card =
      (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card * c0 := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) =
        (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).biUnion
          (fun q => (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 = q)) := by
      ext σ; simp
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun q _ => hfiber q)]
      simp [c0]
    · intro q1 _ q2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hsumF0, hsumAll]
  ring

lemma filter_card_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]

lemma main_3015 {m t a b : ℕ}
    (hm : 6 ≤ m) (_hb : 0 < b) (_hab : a ≤ b) :
    (∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → Fin m → Fin 3,
      ∀ X : Finset {ij : Fin m × Fin m // ij.1 < ij.2},
        (∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) →
        a * seeds ≤ b * (@Finset.filter (Fin seeds) (fun u =>
          ∃ j : Fin t, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) ∧
            ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu u j z) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
          (Classical.decPred _) Finset.univ).card) ↔
    ∃ s ≤ t, let n := m - 2 * s
             let k := 2 ^ (t - s)
             let l := n / k
             let z := n % k
             a * m.choose 2 + b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) ≤ b * m.choose 2 := by
  let N := m.choose 2
  have hKcard : (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).card = N := card_K m
  constructor
  · rintro ⟨seeds, hseeds, menu, hmenu⟩
    let fitsU : Fin seeds → {ij : Fin m × Fin m // ij.1 < ij.2} → Prop := fun u p =>
      ∃ j : Fin t, ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu u j z) ∧
        ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
          (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p))
    have hpBound : ∀ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        a * seeds ≤ b * (@Finset.filter (Fin seeds) (fun u => fitsU u p)
          (Classical.decPred _) Finset.univ).card := by
      intro p
      let Xp := Finset.univ.filter (fun e : {ij : Fin m × Fin m // ij.1 < ij.2} =>
        ¬ Disjoint (endsOf e) (endsOf p))
      have hcovp : ∀ e ∈ Xp, ¬ Disjoint (endsOf e) (endsOf p) :=
        fun e he => (Finset.mem_filter.mp he).2
      have h1 := hmenu Xp ⟨p, hcovp⟩
      have hfeq : (@Finset.filter (Fin seeds) (fun u =>
          ∃ j : Fin t, ∃ r : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ Xp, ¬ Disjoint (endsOf e) (endsOf r)) ∧
            ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu u j z) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf r)))
          (Classical.decPred _) Finset.univ) =
          (@Finset.filter (Fin seeds) (fun u => fitsU u p)
            (Classical.decPred _) Finset.univ) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fitsU]
        constructor
        · rintro ⟨j, r, hrCov, hcol⟩
          have hrp : r = p := (covers_Xp_iff hm p r).mp hrCov
          subst hrp
          exact ⟨j, hcol⟩
        · rintro ⟨j, hcol⟩
          exact ⟨j, p, hcovp, hcol⟩
      rw [hfeq] at h1
      exact h1
    have hsum1 : N * (a * seeds) ≤ b * ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
        (@Finset.filter (Fin seeds) (fun u => fitsU u p)
          (Classical.decPred _) Finset.univ).card := by
      calc N * (a * seeds)
          = ∑ _p : {ij : Fin m × Fin m // ij.1 < ij.2}, (a * seeds) := by
            rw [Finset.sum_const, hKcard, smul_eq_mul]
        _ ≤ ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
              b * (@Finset.filter (Fin seeds) (fun u => fitsU u p)
                (Classical.decPred _) Finset.univ).card :=
            Finset.sum_le_sum (fun p _ => hpBound p)
        _ = b * ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
              (@Finset.filter (Fin seeds) (fun u => fitsU u p)
                (Classical.decPred _) Finset.univ).card := by
            rw [Finset.mul_sum]
    have hswapSum :
        ∑ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          (@Finset.filter (Fin seeds) (fun u => fitsU u p)
            (Classical.decPred _) Finset.univ).card =
        ∑ u : Fin seeds,
          (@Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p => fitsU u p)
            (Classical.decPred _) Finset.univ).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswapSum] at hsum1
    have hexU : ∃ u : Fin seeds, a * N ≤
        b * (@Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p => fitsU u p)
          (Classical.decPred _) Finset.univ).card := by
      by_contra hall
      push Not at hall
      have hlt : ∑ u : Fin seeds,
            (b * (@Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p => fitsU u p)
              (Classical.decPred _) Finset.univ).card) <
          ∑ _u : Fin seeds, (a * N) := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨⟨0, hseeds⟩, Finset.mem_univ _⟩
        · intro u _; exact hall u
      rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
      have hcomm : seeds * (a * N) = N * (a * seeds) := by ring
      omega
    obtain ⟨u0, hu0⟩ := hexU
    let F0 := @Finset.filter {ij : Fin m × Fin m // ij.1 < ij.2} (fun p => fitsU u0 p)
      (Classical.decPred _) Finset.univ
    have hF0cov : ∀ p ∈ F0, fitsU u0 p :=
      fun p hp => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hp).2
    obtain ⟨s, hs, D, hDcard, code, hcode⟩ := (main_2980 hm F0).mp ⟨menu u0, hF0cov⟩
    refine ⟨s, hs, ?_⟩
    dsimp only
    let n := m - 2 * s
    let k := 2 ^ (t - s)
    let l := n / k
    let z := n % k
    have hk : 0 < k := Nat.two_pow_pos _
    let mono := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
      (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)
    have hdisjMF : Disjoint mono F0 := by
      rw [Finset.disjoint_left]
      intro p hpM hpF
      exact hcode p hpF (Finset.mem_filter.mp hpM).2.1 (Finset.mem_filter.mp hpM).2.2
    have hMFle : mono.card + F0.card ≤ N := by
      rw [← Finset.card_union_of_disjoint hdisjMF, ← hKcard]
      exact Finset.card_le_card (Finset.subset_univ _)
    let U := (Finset.univ : Finset (Fin m)) \ D
    have hUcard : n ≤ U.card := by
      have h1 : U.card + D.card = (Finset.univ : Finset (Fin m)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
      have hfin : (Finset.univ : Finset (Fin m)).card = m := by simp
      omega
    have hUsum : U.card = ∑ c : Fin k, (U.filter (fun v => code v = c)).card := by
      have hpart : U = (Finset.univ : Finset (Fin k)).biUnion (fun c => U.filter (fun v => code v = c)) := by
        ext v; simp
      conv_lhs => rw [hpart]
      rw [Finset.card_biUnion]
      intro c1 _ c2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have hmonoEq : mono.card = ∑ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2 :=
      card_mono_pairs_eq D code
    have hbal : (k - z) * l.choose 2 + z * (l + 1).choose 2 ≤
        ∑ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2 :=
      sum_choose_two_ge_balanced hk n (fun c => (U.filter (fun v => code v = c)).card) (by omega)
    have hB_le_mono : (k - z) * l.choose 2 + z * (l + 1).choose 2 ≤ mono.card := by
      rw [hmonoEq]; exact hbal
    have h1 : b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) + b * F0.card ≤ b * N := by
      calc b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) + b * F0.card
          = b * (((k - z) * l.choose 2 + z * (l + 1).choose 2) + F0.card) := by ring
        _ ≤ b * N := Nat.mul_le_mul_left b (by omega)
    have hu0' : a * N ≤ b * F0.card := hu0
    have h2 : a * N + b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) ≤ b * N := by
      calc a * N + b * ((k - z) * l.choose 2 + z * (l + 1).choose 2)
          = b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) + a * N := by ring
        _ ≤ b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) + b * F0.card := Nat.add_le_add_left hu0' _
        _ ≤ b * N := h1
    exact h2
  · rintro ⟨s, hs, hineq⟩
    dsimp only at hineq
    let n := m - 2 * s
    let k := 2 ^ (t - s)
    let l := n / k
    let z := n % k
    have hineq' : a * N + b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) ≤ b * N := hineq
    have hk : 0 < k := Nat.two_pow_pos _
    let D : Finset (Fin m) := Finset.univ.filter (fun v : Fin m => v.val < 2 * s)
    have hDcard : D.card ≤ 2 * s := by
      have hbij : D.card ≤ (Finset.range (2 * s)).card := by
        refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
        · intro v hv
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact Fin.ext h
      simpa using hbij
    let U := (Finset.univ : Finset (Fin m)) \ D
    let code : Fin m → Fin k := fun v => ⟨(v.val - 2 * s) % k, Nat.mod_lt _ hk⟩
    have hclassCard : ∀ c : Fin k, (U.filter (fun v => code v = c)).card =
        if c.val < z then l + 1 else l := by
      intro c
      have hbij : (U.filter (fun v => code v = c)).card =
          ((Finset.range n).filter (fun i => i % k = c.val)).card := by
        refine Finset.card_bij (fun v _ => v.val - 2 * s) ?_ ?_ ?_
        · intro v hv
          have hvU : v ∈ U := (Finset.mem_filter.mp hv).1
          have hvc : code v = c := (Finset.mem_filter.mp hv).2
          have hvNotD : ¬ (v.val < 2 * s) := by
            intro hlt
            exact (Finset.mem_sdiff.mp hvU).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          exact congrArg Fin.val hvc
        · intro v1 hv1 v2 hv2 h
          have hv1NotD : ¬ (v1.val < 2 * s) := fun hlt =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv1).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v1, hlt⟩)
          have hv2NotD : ¬ (v2.val < 2 * s) := fun hlt =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv2).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v2, hlt⟩)
          exact Fin.ext (by omega)
        · intro i hi
          have hiN : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          have hiMod : i % k = c.val := (Finset.mem_filter.mp hi).2
          let v : Fin m := ⟨2 * s + i, by omega⟩
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩, ?_⟩, ?_⟩
          · intro hvD
            have : v.val < 2 * s := (Finset.mem_filter.mp hvD).2
            dsimp only [v] at this; omega
          · apply Fin.ext
            dsimp only [code, v]
            rw [show 2 * s + i - 2 * s = i by omega]
            exact hiMod
          · dsimp only [v]; omega
      exact hbij.trans (card_mod_class n k hk c)
    let mono := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}).filter
      (fun p => Disjoint D (endsOf p) ∧ code p.val.1 = code p.val.2)
    have hmonoCard : mono.card = (k - z) * l.choose 2 + z * (l + 1).choose 2 := by
      have heqM : mono.card = ∑ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2 :=
        card_mono_pairs_eq D code
      rw [heqM]
      have hterm : ∀ c : Fin k, (U.filter (fun v => code v = c)).card.choose 2 =
          if c.val < z then (l + 1).choose 2 else l.choose 2 := by
        intro c
        rw [hclassCard c]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl (fun c _ => hterm c)]
      rw [Finset.sum_ite]
      have hzlt : z < k := Nat.mod_lt n hk
      have hcardLt : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => c.val < z)).card = z := by
        have hbij : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => c.val < z)).card =
            (Finset.range z).card := by
          refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
          · intro c hc; exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2
          · intro c1 _ c2 _ h; exact Fin.ext h
          · intro i hi
            have hiz : i < z := Finset.mem_range.mp hi
            exact ⟨⟨i, lt_trans hiz hzlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hcardGe : ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => ¬ c.val < z)).card = k - z := by
        have hdisj : Disjoint ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => c.val < z))
            ((Finset.univ : Finset (Fin k)).filter (fun c : Fin k => ¬ c.val < z)) := by
          rw [Finset.disjoint_left]
          intro c h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hun : (Finset.univ : Finset (Fin k)).filter (fun c : Fin k => c.val < z) ∪
            (Finset.univ : Finset (Fin k)).filter (fun c : Fin k => ¬ c.val < z) = Finset.univ := by
          ext c; simp; exact lt_or_ge c.val z
        have hadd := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin, hcardLt] at hadd
        omega
      simp only [Finset.sum_const, smul_eq_mul]
      rw [hcardLt, hcardGe]
      ring
    let F0 := (Finset.univ : Finset {ij : Fin m × Fin m // ij.1 < ij.2}) \ mono
    have hF0card : F0.card + mono.card = N := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ mono)
      rw [hKcard] at h1
      exact h1
    have hcodeF0 : ∀ p ∈ F0, Disjoint D (endsOf p) → code p.val.1 ≠ code p.val.2 := by
      intro p hpF0 hdisj heq
      have hpNotM : p ∉ mono := (Finset.mem_sdiff.mp hpF0).2
      exact hpNotM (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hdisj, heq⟩)
    obtain ⟨menu0, hmenu0⟩ := (main_2980 hm F0).mpr ⟨s, hs, D, hDcard, code, hcodeF0⟩
    let seeds := Fintype.card (Equiv.Perm (Fin m))
    have hseedsPos : 0 < seeds := Fintype.card_pos_iff.mpr ⟨1⟩
    let eP : Fin seeds ≃ Equiv.Perm (Fin m) := (Fintype.equivFin (Equiv.Perm (Fin m))).symm
    let menu : Fin seeds → Fin t → Fin m → Fin 3 := fun u j v => menu0 j (eP u v)
    refine ⟨seeds, hseedsPos, menu, fun X ⟨p0, hp0Cov⟩ => ?_⟩
    have hsub : ((Finset.univ : Finset (Fin seeds)).filter (fun u => actPair (eP u) p0 ∈ F0)).card ≤
        (@Finset.filter (Fin seeds) (fun u =>
          ∃ j : Fin t, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
            (∀ e ∈ X, ¬ Disjoint (endsOf e) (endsOf p)) ∧
            ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu u j z) ∧
              ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
                (col e.val.1 = col e.val.2 ↔ Disjoint (endsOf e) (endsOf p)))
          (Classical.decPred _) Finset.univ).card := by
      apply Finset.card_le_card
      intro u hu
      have hact : actPair (eP u) p0 ∈ F0 := (Finset.mem_filter.mp hu).2
      obtain ⟨j, hj⟩ := hmenu0 (actPair (eP u) p0) hact
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ u, j, p0, hp0Cov, ?_⟩
      exact fits_comp_perm (eP u) (menu0 j) p0 hj
    have hbijP : ((Finset.univ : Finset (Fin seeds)).filter (fun u => actPair (eP u) p0 ∈ F0)).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card := by
      refine Finset.card_bij (fun u _ => eP u) ?_ ?_ ?_
      · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u1 _ u2 _ h; exact eP.injective h
      · intro σ hσ
        refine ⟨eP.symm σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eP.apply_symm_apply σ⟩
        simpa using (Finset.mem_filter.mp hσ).2
    have hcnt : N * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card =
        F0.card * seeds := by
      have h0 := card_perm_actPair_mem p0 F0
      rw [hKcard, Finset.card_univ] at h0
      exact h0
    have hNpos : 0 < N := Nat.choose_pos (by omega)
    have haN : a * N ≤ b * F0.card := by
      have h1 : b * F0.card + b * mono.card = b * N := by
        rw [← mul_add, hF0card]
      rw [hmonoCard] at h1
      omega
    have hmulN : N * (a * seeds) ≤
        N * (b * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card) := by
      calc N * (a * seeds)
          = (a * N) * seeds := by ring
        _ ≤ (b * F0.card) * seeds := Nat.mul_le_mul_right seeds haN
        _ = b * (F0.card * seeds) := by ring
        _ = b * (N * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card) := by
            rw [← hcnt]
        _ = N * (b * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card) := by
            ring
    have hcancel : a * seeds ≤
        b * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => actPair σ p0 ∈ F0)).card :=
      Nat.le_of_mul_le_mul_left hmulN hNpos
    rw [← hbijP] at hcancel
    exact le_trans hcancel (Nat.mul_le_mul_left b hsub)

lemma pair_eq_endsOf {m : ℕ} (d : DecidableEq (Fin m)) (p : {ij : Fin m × Fin m // ij.1 < ij.2}) :
    @Insert.insert (Fin m) (Finset (Fin m)) (@Finset.instInsert (Fin m) d) p.val.1 {p.val.2} = endsOf p := by
  ext x
  rw [@Finset.mem_insert _ d, Finset.mem_singleton]
  simp only [endsOf, Finset.mem_insert, Finset.mem_singleton]

lemma bridge_3015 {m t a b : ℕ} (hm : 6 ≤ m) (hb : 0 < b) (hab : a ≤ b)
    (ends' : {ij : Fin m × Fin m // ij.1 < ij.2} → Finset (Fin m))
    (hends : ∀ p, ends' p = endsOf p)
    (d : ∀ (seeds : ℕ) (menu : Fin seeds → Fin t → Fin m → Fin 3)
         (X : Finset {ij : Fin m × Fin m // ij.1 < ij.2}),
      DecidablePred (fun u : Fin seeds =>
        ∃ j : Fin t, ∃ p : {ij : Fin m × Fin m // ij.1 < ij.2},
          (∀ e ∈ X, ¬ Disjoint (ends' e) (ends' p)) ∧
          ∃ col : Fin m → Fin 3, (∀ z, col z ≠ menu u j z) ∧
            ∀ e : {ij : Fin m × Fin m // ij.1 < ij.2},
              (col e.val.1 = col e.val.2 ↔ Disjoint (ends' e) (ends' p)))) :
    (∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → Fin m → Fin 3,
      ∀ X : Finset {ij : Fin m × Fin m // ij.1 < ij.2},
        (∃ p : {ij : Fin m × Fin m // ij.1 < ij.2}, ∀ e ∈ X, ¬ Disjoint (ends' e) (ends' p)) →
        a * seeds ≤ b * (@Finset.filter (Fin seeds) _ (d seeds menu X) Finset.univ).card) ↔
    ∃ s ≤ t, let n := m - 2 * s
             let k := 2 ^ (t - s)
             let l := n / k
             let z := n % k
             a * m.choose 2 + b * ((k - z) * l.choose 2 + z * (l + 1).choose 2) ≤ b * m.choose 2 := by
  have hEq : ends' = endsOf := funext hends
  subst hEq
  rw [← main_3015 (t := t) hm hb hab]
  constructor
  · rintro ⟨seeds, hseeds, menu, hmenu⟩
    refine ⟨seeds, hseeds, menu, fun X hX => ?_⟩
    have h1 := hmenu X hX
    rwa [filter_card_congr_dec _ _ (d seeds menu X) (Classical.decPred _)] at h1
  · rintro ⟨seeds, hseeds, menu, hmenu⟩
    refine ⟨seeds, hseeds, menu, fun X hX => ?_⟩
    have h1 := hmenu X hX
    rwa [filter_card_congr_dec _ _ (Classical.decPred _) (d seeds menu X)] at h1

end PEqualNP.Outside.L_lib_3015

theorem PEqualNP.Outside.L_lib_3015 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m t a b : ℕ, 6 ≤ m → 0 < b → a ≤ b →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let covers := fun (X : Finset K) (p : K) => ∀ e ∈ X, ¬ Disjoint (ends e) (ends p)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  let N := m.choose 2
  (∃ seeds : ℕ, 0 < seeds ∧ ∃ menu : Fin seeds → Fin t → V → Fin 3,
    ∀ X : Finset K, (∃ p : K, covers X p) →
      a*seeds ≤ b*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
        ∃ j : Fin t, ∃ p : K, covers X p ∧ fits (menu u j) p)).card) ↔
  ∃ s ≤ t, let n := m-2*s
           let k := 2^(t-s)
           let l := n/k
           let z := n % k
           a*N + b*((k-z)*l.choose 2 + z*(l+1).choose 2) ≤ b*N := by
  intro m t a b hm hb hab
  exact PEqualNP.Outside.L_lib_3015.bridge_3015 (t := t) hm hb hab _
    (fun p => PEqualNP.Outside.L_lib_3015.pair_eq_endsOf _ p) _
