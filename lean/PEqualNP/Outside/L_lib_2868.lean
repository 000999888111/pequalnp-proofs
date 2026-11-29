import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2868_aux


def boxCount (d : Nat) : Nat := if d = 1 then 2 else 3

def omitWord (d : Nat) (m : Fin (boxCount d)) (j : Fin (d + 1)) : Fin 3 :=
  if h : d = 1 then
    if j = 0 then
      ⟨m.val, by have hm : m.val < 2 := by simpa [boxCount, h] using m.isLt
                 omega⟩
    else
      ⟨1 - m.val, by omega⟩
  else
    if j = 0 then
      ⟨(m.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    else
      ⟨m.val, by simpa [boxCount, h] using m.isLt⟩

theorem local_upper (d : Nat) (hd : 0 < d) (c : Fin (d + 1) → Fin 3)
    (hc : ∀ j : Fin d, c j.succ ≠ c 0) :
    ∃ m : Fin (boxCount d), ∀ j, c j ≠ omitWord d m j := by
  by_cases h : d = 1
  · subst d
    have hne : (c 1).val ≠ (c 0).val := fun he => hc 0 (Fin.ext he)
    let b : Nat := if (c 0).val = 0 ∨ (c 1).val = 1 then 1 else 0
    have hb : b < 2 := by
      dsimp [b]
      split <;> omega
    have hcenter : (c 0).val ≠ b := by
      dsimp [b]
      split <;> omega
    have hleaf : (c 1).val ≠ 1 - b := by
      dsimp [b]
      split <;> omega
    let m : Fin (boxCount 1) := ⟨b, by simpa [boxCount] using hb⟩
    refine ⟨m, ?_⟩
    intro j
    by_cases hj : j = 0
    · subst j
      rw [omitWord, dif_pos rfl, if_pos rfl]
      exact fun he => hcenter (congrArg Fin.val he)
    · have hjv : j.val ≠ 0 := fun he => hj (Fin.ext (by simpa using he))
      have hjlt := j.isLt
      have hj1 : j = 1 := by
        apply Fin.ext
        change j.val = 1
        omega
      rw [omitWord, dif_pos rfl, if_neg hj, hj1]
      exact fun he => hleaf (congrArg Fin.val he)
  · let m : Fin (boxCount d) := ⟨(c 0).val, by simpa [boxCount, h] using (c 0).isLt⟩
    refine ⟨m, ?_⟩
    intro j
    by_cases hj : j = 0
    · subst j
      rw [omitWord, dif_neg h, if_pos rfl]
      intro he
      have hv : (c 0).val = ((c 0).val + 1) % 3 := congrArg Fin.val he
      have hlt := (c 0).isLt
      omega
    · have hjv : j.val ≠ 0 := fun he => hj (Fin.ext (by simpa using he))
      have hjlt := j.isLt
      let i : Fin d := ⟨j.val - 1, by omega⟩
      have hi : i.succ = j := by
        apply Fin.ext
        change j.val - 1 + 1 = j.val
        omega
      rw [omitWord, dif_neg h, if_neg hj]
      intro he
      apply hc i
      rw [hi]
      exact Fin.ext (congrArg Fin.val he)




def sampleWord (d : Nat) (p : Equiv.Perm (Fin 3)) (j : Fin (d + 1)) : Fin 3 :=
  if j.val = 0 then p 0 else if j.val = 1 then p 1 else p 2

theorem sample_legal (d : Nat) (p : Equiv.Perm (Fin 3)) (j : Fin d) :
    sampleWord d p j.succ ≠ sampleWord d p 0 := by
  have hsucc : j.succ.val ≠ 0 := Nat.succ_ne_zero _
  have hzero : (0 : Fin (d + 1)).val = 0 := by simp
  simp only [sampleWord, hsucc, hzero, if_false, if_true]
  split
  · intro h
    exact (by decide : (1 : Fin 3) ≠ 0) (p.injective h)
  · intro h
    exact (by decide : (2 : Fin 3) ≠ 0) (p.injective h)

private theorem count_two :
    ∀ a b : Fin 3,
      (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
        p 0 ≠ a ∧ p 1 ≠ b)).card ≤ 3 := by
  decide +kernel

private theorem count_three :
    ∀ a b c : Fin 3,
      (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
        p 0 ≠ a ∧ p 1 ≠ b ∧ p 2 ≠ c)).card ≤ 2 := by
  decide +kernel

theorem local_bound (d : Nat) (hd : 0 < d) (m : Fin (d + 1) → Fin 3) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
      ∀ j, sampleWord d p j ≠ m j)).card ≤ (if d = 1 then 3 else 2) := by
  let one : Fin (d + 1) := ⟨1, by omega⟩
  by_cases h : d = 1
  · rw [if_pos h]
    calc
      _ ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
          p 0 ≠ m 0 ∧ p 1 ≠ m one)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨by simpa [sampleWord] using hp 0,
          by simpa [sampleWord, one] using hp one⟩
      _ ≤ 3 := count_two (m 0) (m one)
  · rw [if_neg h]
    let two : Fin (d + 1) := ⟨2, by omega⟩
    calc
      _ ≤ (Finset.univ.filter (fun p : Equiv.Perm (Fin 3) =>
          p 0 ≠ m 0 ∧ p 1 ≠ m one ∧ p 2 ≠ m two)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨by simpa [sampleWord] using hp 0,
          by simpa [sampleWord, one] using hp one,
          by simpa [sampleWord, two] using hp two⟩
      _ ≤ 2 := count_three (m 0) (m one) (m two)



open scoped BigOperators in
theorem lower_bound {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i)
    (Q : Finset (((i : Fin k) × Fin (d i + 1)) → Fin 3))
    (hQ : ∀ c : ((i : Fin k) × Fin (d i + 1)) → Fin 3,
      (∀ i (j : Fin (d i)), c ⟨i, j.succ⟩ ≠ c ⟨i, 0⟩) →
      ∃ m ∈ Q, ∀ v, c v ≠ m v) :
    (∏ i : Fin k, if d i = 1 then 2 else 3) ≤ Q.card := by
  classical
  let allowed (m : ((i : Fin k) × Fin (d i + 1)) → Fin 3) (i : Fin k) :
      Finset (Equiv.Perm (Fin 3)) :=
    Finset.univ.filter fun p => ∀ j, sampleWord (d i) p j ≠ m ⟨i, j⟩
  let assignments (m : ((i : Fin k) × Fin (d i + 1)) → Fin 3) :
      Finset (Fin k → Equiv.Perm (Fin 3)) := Fintype.piFinset (allowed m)
  let cost (i : Fin k) : Nat := if d i = 1 then 2 else 3
  let capacity (i : Fin k) : Nat := if d i = 1 then 3 else 2
  have covered : (Finset.univ : Finset (Fin k → Equiv.Perm (Fin 3))) ⊆
      Q.biUnion assignments := by
    intro p _
    let c (v : (i : Fin k) × Fin (d i + 1)) : Fin 3 :=
      sampleWord (d v.1) (p v.1) v.2
    obtain ⟨m, hm, havoid⟩ := hQ c (fun i j => sample_legal (d i) (p i) j)
    refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
    change p ∈ Fintype.piFinset (allowed m)
    refine Fintype.mem_piFinset.mpr fun i => ?_
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun j => havoid ⟨i, j⟩
  have assignment_bound (m : ((i : Fin k) × Fin (d i + 1)) → Fin 3) :
      (assignments m).card ≤ ∏ i, capacity i := by
    change (Fintype.piFinset (allowed m)).card ≤ ∏ i, capacity i
    rw [Fintype.card_piFinset]
    apply Finset.prod_le_prod
    intro i _
    simpa only [allowed, capacity, Finset.filter_congr_decidable] using
      local_bound (d i) (hd i) (fun j => m ⟨i, j⟩)
  have perm_card : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin] <;> rfl
  have total :
      (∏ i : Fin k, cost i) * (∏ i : Fin k, capacity i) ≤
        Q.card * (∏ i : Fin k, capacity i) := by
    calc
      (∏ i : Fin k, cost i) * (∏ i : Fin k, capacity i) =
          ∏ i : Fin k, (6 : Nat) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        by_cases h : d i = 1 <;> simp [cost, capacity, h]
      _ = (Finset.univ : Finset (Fin k → Equiv.Perm (Fin 3))).card := by
        rw [Finset.card_univ, Fintype.card_pi, perm_card]
      _ ≤ (Q.biUnion assignments).card := Finset.card_le_card covered
      _ ≤ ∑ m ∈ Q, (assignments m).card := Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Q, ∏ i : Fin k, capacity i :=
        Finset.sum_le_sum fun m _ => assignment_bound m
      _ = Q.card * (∏ i : Fin k, capacity i) := Finset.sum_const_nat (fun _ _ => rfl)
  have capacity_pos : 0 < ∏ i : Fin k, capacity i := by
    apply Finset.prod_pos
    intro i _
    by_cases h : d i = 1 <;> simp [capacity, h]
  exact le_of_mul_le_mul_right total capacity_pos

private abbrev Vert {k : Nat} (d : Fin k → Nat) := (i : Fin k) × Fin (d i + 1)

private abbrev Shift {k : Nat} (d : Fin k → Nat) :=
  (i : Fin k) → Fin (d i) → Equiv.Perm (Fin 3)

private def relabelAt {k : Nat} {d : Fin k → Nat} (shift : Shift d) (v : Vert d) :
    Equiv.Perm (Fin 3) :=
  Fin.cases (Equiv.refl _) (shift v.1) v.2

private def relabel {k : Nat} {d : Fin k → Nat} (shift : Shift d) :
    (Vert d → Fin 3) ≃ (Vert d → Fin 3) where
  toFun c v := relabelAt shift v (c v)
  invFun c v := (relabelAt shift v).symm (c v)
  left_inv c := by funext v; exact (relabelAt shift v).symm_apply_apply (c v)
  right_inv c := by funext v; exact (relabelAt shift v).apply_symm_apply (c v)

private def Good {k : Nat} {d : Fin k → Nat} (c : Vert d → Fin 3) : Prop :=
  ∀ i (j : Fin (d i)), c ⟨i,j.succ⟩ ≠ c ⟨i,0⟩

private def GoodShift {k : Nat} {d : Fin k → Nat} (shift : Shift d) (c : Vert d → Fin 3) : Prop :=
  ∀ i (j : Fin (d i)), c ⟨i,j.succ⟩ ≠ shift i j (c ⟨i,0⟩)

private def Cover {k : Nat} {d : Fin k → Nat} (GoodWord : (Vert d → Fin 3) → Prop)
    (Q : Finset (Vert d → Fin 3)) : Prop :=
  ∀ c, GoodWord c → ∃ m ∈ Q, ∀ v, c v ≠ m v

private lemma goodRelabel {k : Nat} {d : Fin k → Nat} (shift : Shift d) (c : Vert d → Fin 3) :
    GoodShift shift (relabel shift c) ↔ Good c := by
  unfold GoodShift Good
  simp [relabel, relabelAt, Equiv.apply_eq_iff_eq]

private lemma avoidingRelabel {k : Nat} {d : Fin k → Nat} (shift : Shift d)
    (c m : Vert d → Fin 3) : (∀ v, relabel shift c v ≠ relabel shift m v) ↔ ∀ v, c v ≠ m v := by
  change (∀ v, relabelAt shift v (c v) ≠ relabelAt shift v (m v)) ↔ _
  simp [Equiv.apply_eq_iff_eq]

private lemma shiftedCover {k : Nat} {d : Fin k → Nat} (shift : Shift d)
    (Q : Finset (Vert d → Fin 3)) :
    Cover (GoodShift shift) (Q.map (relabel shift).toEmbedding) ↔ Cover Good Q := by
  constructor
  · intro h c hc
    obtain ⟨m,hm,hm'⟩ := h _ ((goodRelabel shift c).2 hc)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨a,ha,(avoidingRelabel shift c a).1 hm'⟩
  · intro h c hc
    obtain ⟨a,rfl⟩ := (relabel shift).surjective c
    obtain ⟨m,hm,hm'⟩ := h a ((goodRelabel shift a).1 hc)
    exact ⟨relabel shift m,Finset.mem_map.mpr ⟨m,hm,rfl⟩,(avoidingRelabel shift a m).2 hm'⟩

private lemma lowerShift {k : Nat} {d : Fin k → Nat} (shift : Shift d) (hd : ∀ i, 0 < d i)
    (Q : Finset (Vert d → Fin 3)) (hQ : Cover (GoodShift shift) Q) :
    (∏ i : Fin k, boxCount (d i)) ≤ Q.card := by
  let P := Q.map (relabel shift).symm.toEmbedding
  have hp : P.map (relabel shift).toEmbedding = Q := by
    ext a
    simp only [P, Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
      simpa using hc
    · intro ha
      exact ⟨(relabel shift).symm a, ⟨a,ha,rfl⟩, (relabel shift).apply_symm_apply a⟩
  have verify : Cover Good P := (shiftedCover shift P).1 (hp.symm ▸ hQ)
  have low := lower_bound d hd P verify
  simpa [P,boxCount] using low

private lemma upperCover {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) :
    ∃ Q : Finset (Vert d → Fin 3), Cover Good Q ∧ Q.card ≤ ∏ i : Fin k, boxCount (d i) := by
  classical
  let lift (m : (i : Fin k) → Fin (boxCount (d i))) (v : Vert d) : Fin 3 :=
    omitWord (d v.1) (m v.1) v.2
  refine ⟨Finset.univ.image lift,?_,?_⟩
  · intro c hc
    choose m hm using fun i => local_upper (d i) (hd i) (fun j => c ⟨i,j⟩) (hc i)
    exact ⟨lift m, Finset.mem_image.mpr ⟨m,Finset.mem_univ _,rfl⟩,
      fun v => hm v.1 v.2⟩
  · calc
      (Finset.univ.image lift).card ≤ (Finset.univ : Finset ((i : Fin k) → Fin (boxCount (d i)))).card :=
        Finset.card_image_le
      _ = ∏ i : Fin k, boxCount (d i) := by simp [Fintype.card_pi]

private lemma productCount {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) :
    (∏ i : Fin k, boxCount (d i)) =
      2 ^ (Finset.univ.filter (fun i => d i = 1)).card *
      3 ^ (Finset.univ.filter (fun i => 1 < d i)).card := by
  classical
  calc
    (∏ i : Fin k, boxCount (d i)) =
        ∏ i : Fin k, (if d i = 1 then (2 : Nat) else 1) * (if 1 < d i then 3 else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases he : d i = 1
      · simp [boxCount,he]
      · have hl : 1 < d i := by have := hd i; omega
        simp [boxCount,he,hl]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
      simp

private lemma exactCover {k : Nat} (d : Fin k → Nat) (hd : ∀ i, 0 < d i) (shift : Shift d) :
    IsLeast {n : Nat | ∃ Q, Cover (GoodShift shift) Q ∧ Q.card = n}
      (2 ^ (Finset.univ.filter (fun i => d i = 1)).card *
        3 ^ (Finset.univ.filter (fun i => 1 < d i)).card) := by
  rw [← productCount d hd]
  obtain ⟨Q,hQ,hc⟩ := upperCover d hd
  let M := Q.map (relabel shift).toEmbedding
  have hm : Cover (GoodShift shift) M := (shiftedCover shift Q).2 hQ
  have hc' : M.card ≤ ∏ i : Fin k, boxCount (d i) := by simpa [M] using hc
  refine ⟨⟨M,hm,Nat.le_antisymm hc' (lowerShift shift hd M hm)⟩,?_⟩
  rintro n ⟨N,hN,rfl⟩
  exact lowerShift shift hd N hN

end PEqualNP.Outside.L_lib_2868_aux

open PEqualNP.Outside.L_lib_2868_aux in
theorem PEqualNP.Outside.L_lib_2868 : (∀ k : Nat, ∀ d : Fin k → Nat, (∀ i, 0 < d i) →
  let V := (i : Fin k) × Fin (d i + 1)
  ∀ shift : (i : Fin k) → Fin (d i) → Equiv.Perm (Fin 3),
    let legal := fun c : V → Fin 3 =>
      ∀ i (j : Fin (d i)), c ⟨i,j.succ⟩ ≠ shift i j (c ⟨i,0⟩)
    let covers := fun Q : Finset (V → Fin 3) =>
      ∀ c, legal c → ∃ m ∈ Q, ∀ v, c v ≠ m v
    let edges := (Finset.univ.filter (fun i : Fin k => d i = 1)).card
    let larger := (Finset.univ.filter (fun i : Fin k => 1 < d i)).card
    IsLeast {s : Nat | ∃ Q, covers Q ∧ Q.card = s} (2^edges * 3^larger)) := by
  intro k d hd
  dsimp only
  intro shift
  exact exactCover d hd shift
