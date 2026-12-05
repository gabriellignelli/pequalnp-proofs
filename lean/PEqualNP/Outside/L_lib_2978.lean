import Mathlib

namespace PEqualNP.Outside.L_lib_2978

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

end PEqualNP.Outside.L_lib_2978

theorem PEqualNP.Outside.L_lib_2978 : ∀ m : ℕ, 6 ≤ m →
  let V := Fin m
  let K := {ij : V × V // ij.1 < ij.2}
  let ends := fun p : K => ({p.val.1, p.val.2} : Finset V)
  let fits := fun (ban : V → Fin 3) (p : K) =>
    ∃ col : V → Fin 3, (∀ z, col z ≠ ban z) ∧ ∀ e : K,
      (col e.val.1 = col e.val.2 ↔ Disjoint (ends e) (ends p))
  ∀ F : Finset K,
    (∃ ban : V → Fin 3, ∀ p ∈ F, fits ban p) ↔
    (∃ bit : V → Bool, ∀ p ∈ F, bit p.val.1 ≠ bit p.val.2) ∨
    (∃ D : Finset V, D.card ≤ 2 ∧ ∀ p ∈ F, ¬ Disjoint D (ends p)) := by
  intro m hm _ _ _ _ F
  exact PEqualNP.Outside.L_lib_2978.main_iff hm F
