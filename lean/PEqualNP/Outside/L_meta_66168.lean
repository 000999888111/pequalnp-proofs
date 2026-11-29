import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66168_aux

open Classical

noncomputable def wordsAux {n q : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n → Fin q) :=
  Finset.univ.filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)

noncomputable def scoreAux {n q m : ℕ} (w : Fin m → (Fin n → Fin q) → ℚ)
    (G : SimpleGraph (Fin n)) (i : Fin m) : ℚ :=
  (wordsAux G).sum (w i)

def runHist {m : ℕ} (d : ℕ) (ask : List (Fin m × ℚ) → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) : List (Fin m × ℚ) :=
  (List.range d).foldl (fun h _ => h ++ [(ask h, ans h (ask h))]) []

lemma runHist_zero {m : ℕ} (ask : List (Fin m × ℚ) → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) :
    runHist 0 ask ans = [] := rfl

lemma runHist_succ {m : ℕ} (d : ℕ) (ask : List (Fin m × ℚ) → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) :
    runHist (d + 1) ask ans =
      runHist d ask ans ++ [(ask (runHist d ask ans), ans (runHist d ask ans) (ask (runHist d ask ans)))] := by
  unfold runHist
  rw [List.range_succ, List.foldl_append]
  rfl

lemma runHist_length {m : ℕ} (d : ℕ) (ask : List (Fin m × ℚ) → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) :
    (runHist d ask ans).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [runHist_succ, List.length_append, ih, List.length_singleton]

lemma runHist_eq_of_agree {m : ℕ} (d : ℕ) (ask : List (Fin m × ℚ) → Fin m)
    (ans1 ans2 : List (Fin m × ℚ) → Fin m → ℚ)
    (hagree : ∀ p ∈ runHist d ask ans1, ans2 (runHist d ask ans1) p.1 = ans1 (runHist d ask ans1) p.1)
    (hconst1 : ∀ h1 h2 i, ans1 h1 i = ans1 h2 i)
    (hconst2 : ∀ h1 h2 i, ans2 h1 i = ans2 h2 i) :
    runHist d ask ans2 = runHist d ask ans1 := by
  have hgen : ∀ k ≤ d,
      (∀ p ∈ runHist k ask ans1, ans2 [] p.1 = ans1 [] p.1) →
      runHist k ask ans2 = runHist k ask ans1 := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk hmem
      have hsub : ∀ p ∈ runHist k ask ans1, ans2 [] p.1 = ans1 [] p.1 := fun p hp => by
        apply hmem p
        rw [runHist_succ]
        exact List.mem_append_left _ hp
      have hprev := ih (by omega) hsub
      rw [runHist_succ, runHist_succ, hprev]
      have hlast : ans2 [] (ask (runHist k ask ans1)) = ans1 [] (ask (runHist k ask ans1)) := by
        apply hmem (ask (runHist k ask ans1), ans1 (runHist k ask ans1) (ask (runHist k ask ans1)))
        rw [runHist_succ]
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      rw [hconst2 (runHist k ask ans1) [] _, hconst1 (runHist k ask ans1) [] _, hlast]
  apply hgen d le_rfl
  intro p hp
  rw [← hconst2 (runHist d ask ans1) [] p.1, ← hconst1 (runHist d ask ans1) [] p.1]
  exact hagree p hp

lemma runHist_nonadapt_mem {m : ℕ} (d : ℕ) (seq : ℕ → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) :
    ∀ k < d, ∃ y : ℚ, (seq k, y) ∈ runHist d (fun h => seq h.length) ans ∧
      ∃ h : List (Fin m × ℚ), y = ans h (seq k) := by
  induction d with
  | zero => intro k hk; omega
  | succ d ih =>
    intro k hk
    by_cases hlt : k < d
    · obtain ⟨y, hy_mem, h, rfl⟩ := ih k hlt
      refine ⟨ans h (seq k), ?_, h, rfl⟩
      rw [runHist_succ]
      exact List.mem_append_left _ hy_mem
    · have hk_eq : k = d := by omega
      subst hk_eq
      refine ⟨ans (runHist k (fun h => seq h.length) ans) (seq k), ?_,
        runHist k (fun h => seq h.length) ans, rfl⟩
      rw [runHist_succ, runHist_length]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

lemma runHist_mem_ans {m : ℕ} (d : ℕ) (ask : List (Fin m × ℚ) → Fin m)
    (ans : List (Fin m × ℚ) → Fin m → ℚ) :
    ∀ p ∈ runHist d ask ans, ∃ h : List (Fin m × ℚ), p.2 = ans h p.1 := by
  induction d with
  | zero => intro p hp; simp [runHist_zero] at hp
  | succ d ih =>
    intro p hp
    rw [runHist_succ] at hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact ih p h1
    · rw [List.mem_singleton.mp h2]
      exact ⟨runHist d ask ans, rfl⟩

lemma clique_words_empty {n q : ℕ} (hqn : q < n) :
    wordsAux (n := n) (q := q) (⊤ : SimpleGraph (Fin n)) = ∅ := by
  ext z
  simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hproper
  have hinj : Function.Injective z := by
    intro u v heq
    by_contra hne
    exact hproper u v hne heq
  have hcard := Fintype.card_le_of_injective z hinj
  simp only [Fintype.card_fin] at hcard
  omega

lemma exists_surjective_proper {n q : ℕ} (hqn : q ≤ n)
    (G : SimpleGraph (Fin n)) (hne : (wordsAux (q := q) G).Nonempty) :
    ∃ z : Fin n → Fin q, z ∈ wordsAux G ∧ Function.Surjective z := by
  suffices hgen : ∀ k : ℕ, ∀ z ∈ wordsAux (q := q) G,
      q - (Finset.univ.image z).card = k →
      ∃ z' : Fin n → Fin q, z' ∈ wordsAux G ∧ Function.Surjective z' by
    rcases hne with ⟨z0, hz0⟩
    exact hgen _ z0 hz0 rfl
  intro k
  induction k with
  | zero =>
    intro z hz hk
    refine ⟨z, hz, fun c => ?_⟩
    have hcard_le : (Finset.univ.image z).card ≤ q := by
      have := Finset.card_le_univ (Finset.univ.image z)
      simpa [Fintype.card_fin] using this
    have hcard_eq : (Finset.univ.image z).card = q := by omega
    have himg_eq : Finset.univ.image z = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard_eq)
    have hc : c ∈ Finset.univ.image z := by rw [himg_eq]; exact Finset.mem_univ c
    rcases Finset.mem_image.mp hc with ⟨v, _, hv⟩
    exact ⟨v, hv⟩
  | succ k ih =>
    intro z hz hk
    have hcard_lt : (Finset.univ.image z).card < q := by omega
    have hmiss : ∃ c : Fin q, c ∉ Finset.univ.image z := by
      by_contra hall
      push Not at hall
      have himg : Finset.univ.image z = Finset.univ := by
        ext c; simp [hall c]
      rw [himg, Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    rcases hmiss with ⟨c0, hc0⟩
    have hdup : ∃ u v : Fin n, u ≠ v ∧ z u = z v := by
      by_contra hnodup
      push Not at hnodup
      have hinj : Function.Injective z := by
        intro u v heq
        by_contra hne
        exact hnodup u v hne heq
      have hcard : (Finset.univ.image z).card = n := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hdup with ⟨u0, v0, huv0, hzuv0⟩
    let z1 : Fin n → Fin q := fun v => if v = u0 then c0 else z v
    have hz1_mem : z1 ∈ wordsAux G := by
      simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro u v huv
      dsimp only [z1]
      split_ifs with hu hv
      · subst hu; subst hv; exact absurd huv (G.loopless.irrefl _)
      · intro heq
        exact hc0 (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, heq.symm⟩)
      · intro heq
        exact hc0 (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, heq⟩)
      · exact hz u v huv
    have himg1 : Finset.univ.image z1 = insert c0 (Finset.univ.image z) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, z1]
      constructor
      · rintro ⟨v, hv⟩
        by_cases hvu : v = u0
        · simp only [hvu, ite_true] at hv; exact Or.inl hv.symm
        · simp only [hvu, ite_false] at hv; exact Or.inr ⟨v, hv⟩
      · rintro (rfl | ⟨v, hv⟩)
        · exact ⟨u0, by simp⟩
        · by_cases hvu : v = u0
          · subst hvu
            refine ⟨v0, ?_⟩
            have hne : v0 ≠ v := huv0.symm
            simp only [hne, ite_false]
            exact hzuv0.symm.trans hv
          · exact ⟨v, by simp [hvu, hv]⟩
    have hcard1 : (Finset.univ.image z1).card = (Finset.univ.image z).card + 1 := by
      rw [himg1, Finset.card_insert_of_notMem hc0]
    exact ih z1 hz1_mem (by omega)

def fiberGraph {n q : ℕ} (z : Fin n → Fin q) : SimpleGraph (Fin n) where
  Adj u v := z u ≠ z v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma orbit_inj_of_surj {n q : ℕ} {z : Fin n → Fin q} (hsurj : Function.Surjective z) :
    Function.Injective (fun g : Equiv.Perm (Fin q) => (fun v : Fin n => g (z v))) := by
  intro g1 g2 heq
  apply Equiv.ext
  intro c
  rcases hsurj c with ⟨v, rfl⟩
  exact congrFun heq v

lemma fiberGraph_words {n q : ℕ} {z : Fin n → Fin q} (hsurj : Function.Surjective z) :
    wordsAux (fiberGraph z) =
      (Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun g => fun v => g (z v)) := by
  ext y
  rw [wordsAux, Finset.mem_filter, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, fiberGraph]
  constructor
  · intro hy
    choose pre hpre using hsurj
    let f : Fin q → Fin q := fun c => y (pre c)
    have hf_inj : Function.Injective f := by
      intro c1 c2 heq
      by_contra hne
      have hzne : z (pre c1) ≠ z (pre c2) := by rw [hpre c1, hpre c2]; exact hne
      exact hy (pre c1) (pre c2) hzne heq
    let g : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨g, funext fun v => ?_⟩
    have hne_other : ∀ c : Fin q, c ≠ z v → y v ≠ g c := by
      intro c hc
      have hzne : z v ≠ z (pre c) := by rw [hpre c]; exact hc.symm
      exact hy v (pre c) hzne
    have hinv : g (g⁻¹ (y v)) = y v := g.apply_symm_apply (y v)
    by_contra hne
    have h1 : g⁻¹ (y v) ≠ z v := fun h => hne (by rw [← h, hinv])
    exact hne_other (g⁻¹ (y v)) h1 hinv.symm
  · rintro ⟨g, rfl⟩ u v huv
    exact fun h => huv (g.injective h)

lemma orbit_sum_eq_fiber_score {n q m : ℕ} (w : Fin m → (Fin n → Fin q) → ℚ)
    {z : Fin n → Fin q} (hsurj : Function.Surjective z) (i : Fin m) :
    scoreAux w (fiberGraph z) i =
      (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g => w i (fun v => g (z v))) := by
  unfold scoreAux
  rw [fiberGraph_words hsurj, Finset.sum_image (fun g1 _ g2 _ h => orbit_inj_of_surj hsurj h)]

lemma orbit_sum_le_score {n q m : ℕ} (w : Fin m → (Fin n → Fin q) → ℚ)
    (hw : ∀ i z, 0 ≤ w i z) (G : SimpleGraph (Fin n))
    {z : Fin n → Fin q} (hz : z ∈ wordsAux G) (hsurj : Function.Surjective z) (i : Fin m) :
    (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g => w i (fun v => g (z v))) ≤
      scoreAux w G i := by
  rw [← orbit_sum_eq_fiber_score w hsurj i]
  unfold scoreAux
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    rw [fiberGraph_words hsurj] at hy
    rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
    simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro u v huv heq
    exact hz u v huv (g.injective heq)
  · intro y _ _; exact hw i y

def winAux {n q m : ℕ} (d : ℕ) (w : Fin m → (Fin n → Fin q) → ℚ)
    (err : Fin m → ℚ) (p : ℚ) : Prop :=
  ∃ S : ℕ, 0 < S ∧ ∃ (ask : Fin S → List (Fin m × ℚ) → Fin m)
    (accept : Fin S → List (Fin m × ℚ) → Bool),
    ∀ (G : SimpleGraph (Fin n)) (ans : List (Fin m × ℚ) → Fin m → ℚ),
      (∀ h i, |ans h i - scoreAux w G i| ≤ err i) →
      p * (S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
        accept s (runHist d (ask s) ans) = decide (wordsAux (q := q) G).Nonempty)).card : ℚ)

def rhsAux {n q m : ℕ} (d : ℕ) (w : Fin m → (Fin n → Fin q) → ℚ)
    (err : Fin m → ℚ) (delta : ℚ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ ∃ C : Fin t → Finset (Fin m),
    (∀ s, (C s).card ≤ d) ∧ ∀ z : Fin n → Fin q, Function.Surjective z →
      (1 - 2 * delta) * (t : ℚ) ≤ (1 - delta) *
        (((Finset.univ : Finset (Fin t)).filter (fun s =>
          ∃ i ∈ C s, 2 * err i < (Finset.univ : Finset (Equiv.Perm (Fin q))).sum
            (fun g => w i (fun v => g (z v))))).card : ℚ)

lemma main_aux (n q m d : ℕ) (_hq2 : 2 ≤ q) (hqn : q < n) (hm : 0 < m)
    (w : Fin m → (Fin n → Fin q) → ℚ) (err : Fin m → ℚ)
    (hw : ∀ i z, 0 ≤ w i z) (herr : ∀ i, 0 ≤ err i)
    (delta : ℚ) (hd0 : 0 ≤ delta) (hd1 : 2 * delta ≤ 1) :
    winAux d w err (1 - delta) ↔ rhsAux d w err delta := by
  constructor
  · rintro ⟨S, hS_pos, ask, accept, hwin⟩
    let ans0 : List (Fin m × ℚ) → Fin m → ℚ := fun _ i => err i
    have hans0_ok : ∀ h i, |ans0 h i - scoreAux w (⊤ : SimpleGraph (Fin n)) i| ≤ err i := by
      intro h i
      have hsc0 : scoreAux w (⊤ : SimpleGraph (Fin n)) i = 0 := by
        unfold scoreAux; rw [clique_words_empty hqn]; simp
      rw [hsc0]
      simp only [ans0, sub_zero, abs_of_nonneg (herr i), le_refl]
    have hwin0 := hwin (⊤ : SimpleGraph (Fin n)) ans0 hans0_ok
    have htop_dec : decide (wordsAux (q := q) (⊤ : SimpleGraph (Fin n))).Nonempty = false := by
      rw [clique_words_empty hqn]
      exact decide_eq_false Finset.not_nonempty_empty
    rw [htop_dec] at hwin0
    let R : Finset (Fin S) := Finset.univ.filter (fun s => accept s (runHist d (ask s) ans0) = false)
    have hR_lb : (1 - delta) * (S : ℚ) ≤ (R.card : ℚ) := hwin0
    have hS_qpos : (0 : ℚ) < (S : ℚ) := Nat.cast_pos.mpr hS_pos
    have hR_pos : 0 < R.card := by
      by_contra h0
      have hR0 : R.card = 0 := by omega
      rw [hR0, Nat.cast_zero] at hR_lb
      nlinarith
    let t := R.card
    let e : Fin t ≃ R := (Fintype.equivFinOfCardEq (by simp [t])).symm
    let C : Fin t → Finset (Fin m) := fun s => ((runHist d (ask (e s).val) ans0).map Prod.fst).toFinset
    refine ⟨t, hR_pos, C, ?_, ?_⟩
    · intro s
      calc
        (C s).card ≤ ((runHist d (ask (e s).val) ans0).map Prod.fst).length := List.toFinset_card_le _
        _ = (runHist d (ask (e s).val) ans0).length := List.length_map _
        _ = d := runHist_length d _ _
    · intro z hsurj
      let Gz := fiberGraph z
      let orb : Fin m → ℚ := fun i =>
        (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g => w i (fun v => g (z v)))
      have horb_eq : ∀ i, scoreAux w Gz i = orb i := fun i => orbit_sum_eq_fiber_score w hsurj i
      have horb_nonneg : ∀ i, 0 ≤ orb i := fun i => Finset.sum_nonneg (fun g _ => hw i _)
      let ansz : List (Fin m × ℚ) → Fin m → ℚ := fun _ i =>
        if orb i ≤ 2 * err i then err i else orb i
      have hansz_ok : ∀ h i, |ansz h i - scoreAux w Gz i| ≤ err i := by
        intro h i
        rw [horb_eq i]
        dsimp only [ansz]
        split_ifs with hle
        · rw [abs_le]
          have h0 := horb_nonneg i
          constructor <;> linarith
        · rw [sub_self, abs_zero]
          exact herr i
      have hwinz := hwin Gz ansz hansz_ok
      have hGz_ne : (wordsAux (q := q) Gz).Nonempty := by
        refine ⟨z, ?_⟩
        simp only [wordsAux, Finset.mem_filter, Finset.mem_univ, true_and, Gz, fiberGraph]
        exact fun _ _ h => h
      have hGz_dec : decide (wordsAux Gz).Nonempty = true := decide_eq_true hGz_ne
      rw [hGz_dec] at hwinz
      let HitR : Finset (Fin S) := R.filter (fun s =>
        ∃ i ∈ ((runHist d (ask s) ans0).map Prod.fst).toFinset, 2 * err i < orb i)
      let AccZ : Finset (Fin S) := Finset.univ.filter (fun s => accept s (runHist d (ask s) ansz) = true)
      have hAccZ_sub : AccZ ⊆ HitR ∪ (Finset.univ \ R) := by
        intro s hs
        by_cases hsR : s ∈ R
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨hsR, ?_⟩
          by_contra hno
          push Not at hno
          have heq_hist : runHist d (ask s) ansz = runHist d (ask s) ans0 := by
            apply runHist_eq_of_agree d (ask s) ans0 ansz _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            intro p hp
            have hp_mem : p.1 ∈ ((runHist d (ask s) ans0).map Prod.fst).toFinset :=
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
            have hle := hno p.1 hp_mem
            simp only [ansz, ans0, hle, ite_true]
          have haccT : accept s (runHist d (ask s) ansz) = true := (Finset.mem_filter.mp hs).2
          have haccF : accept s (runHist d (ask s) ans0) = false := (Finset.mem_filter.mp hsR).2
          rw [heq_hist, haccF] at haccT
          exact absurd haccT (by decide)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsR⟩)
      have hAccZ_card : AccZ.card ≤ HitR.card + (S - R.card) := by
        calc
          AccZ.card ≤ (HitR ∪ (Finset.univ \ R)).card := Finset.card_le_card hAccZ_sub
          _ ≤ HitR.card + (Finset.univ \ R).card := Finset.card_union_le _ _
          _ = HitR.card + (S - R.card) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
      have hR_le_S : R.card ≤ S := by
        have := Finset.card_le_univ R; simpa [Fintype.card_fin] using this
      have hAccZ_q : (1 - delta) * (S : ℚ) ≤ (HitR.card : ℚ) + ((S : ℚ) - (R.card : ℚ)) := by
        have h1 : (AccZ.card : ℚ) ≤ (HitR.card : ℚ) + ((S - R.card : ℕ) : ℚ) := by
          exact_mod_cast hAccZ_card
        rw [Nat.cast_sub hR_le_S] at h1
        exact le_trans hwinz h1
      have hHit_eq : (((Finset.univ : Finset (Fin t)).filter (fun s =>
          ∃ i ∈ C s, 2 * err i < orb i)).card) = HitR.card := by
        let φ : Fin t → Fin S := fun s => (e s).val
        have hφ_inj : Function.Injective φ := fun s1 s2 h => e.injective (Subtype.ext h)
        have himg : ((Finset.univ : Finset (Fin t)).filter (fun s =>
            ∃ i ∈ C s, 2 * err i < orb i)).image φ = HitR := by
          ext s
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, HitR, φ, C]
          constructor
          · rintro ⟨k, hk, rfl⟩
            exact ⟨(e k).property, hk⟩
          · rintro ⟨hsR, hk⟩
            refine ⟨e.symm ⟨s, hsR⟩, ?_, ?_⟩
            · simpa using hk
            · simp
        rw [← himg, Finset.card_image_of_injective _ hφ_inj]
      rw [hHit_eq]
      change (1 - 2 * delta) * (R.card : ℚ) ≤ (1 - delta) * (HitR.card : ℚ)
      nlinarith
  · rintro ⟨t, ht_pos, C, hC_card, hC_hit⟩
    let i0 : Fin m := ⟨0, hm⟩
    let b : ℕ := delta.den
    have hb_pos : 0 < b := delta.pos
    have hnum_nonneg : 0 ≤ delta.num := Rat.num_nonneg.mpr hd0
    let a : ℕ := delta.num.toNat
    have ha_eq : (a : ℚ) / (b : ℚ) = delta := by
      have ha_int : (a : ℤ) = delta.num := Int.toNat_of_nonneg hnum_nonneg
      calc
        (a : ℚ) / (b : ℚ) = ((a : ℤ) : ℚ) / (delta.den : ℚ) := by rw [Int.cast_natCast]
        _ = (delta.num : ℚ) / (delta.den : ℚ) := by rw [ha_int]
        _ = delta := Rat.num_div_den delta
    have ha_le_b : a ≤ b := by
      have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb_pos
      have h1 : (a : ℚ) ≤ (b : ℚ) := by
        have : (a : ℚ) = delta * (b : ℚ) := by rw [← ha_eq]; field_simp
        nlinarith
      exact_mod_cast h1
    let S := b * t
    have hS_pos : 0 < S := Nat.mul_pos hb_pos ht_pos
    let ask : Fin S → List (Fin m × ℚ) → Fin m := fun s h =>
      if s.val < a * t then i0
      else
        let k : Fin t := ⟨(s.val - a * t) % t, Nat.mod_lt _ ht_pos⟩
        ((C k).toList).getD h.length i0
    let accept : Fin S → List (Fin m × ℚ) → Bool := fun s h =>
      if s.val < a * t then true
      else h.any (fun p => decide (err p.1 < p.2))
    refine ⟨S, hS_pos, ask, accept, fun G ans hans => ?_⟩
    by_cases hG : (wordsAux (q := q) G).Nonempty
    · have hG_dec : decide (wordsAux G).Nonempty = true := decide_eq_true hG
      rw [hG_dec]
      obtain ⟨z, hz_mem, hz_surj⟩ := exists_surjective_proper (le_of_lt hqn) G hG
      let orb : Fin m → ℚ := fun i =>
        (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g => w i (fun v => g (z v)))
      let HitT : Finset (Fin t) := Finset.univ.filter (fun k => ∃ i ∈ C k, 2 * err i < orb i)
      have hHit_bound : (1 - 2 * delta) * (t : ℚ) ≤ (1 - delta) * (HitT.card : ℚ) :=
        hC_hit z hz_surj
      let Good1 : Finset (Fin S) := Finset.univ.filter (fun s => s.val < a * t)
      let Good2 : Finset (Fin S) := Finset.univ.filter (fun s =>
        a * t ≤ s.val ∧ (⟨(s.val - a * t) % t, Nat.mod_lt _ ht_pos⟩ : Fin t) ∈ HitT)
      have hGood1_card : Good1.card = a * t := by
        let e1 : Fin (a * t) → Fin S := fun j => ⟨j.val, by
          have := j.isLt; have : a * t ≤ b * t := Nat.mul_le_mul_right t ha_le_b; omega⟩
        have he1_inj : Function.Injective e1 := fun x1 x2 h => Fin.ext (congrArg (fun y : Fin S => y.val) h)
        have himg : Finset.univ.image e1 = Good1 := by
          ext s
          simp only [Good1, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩; exact j.isLt
          · intro hs; exact ⟨⟨s.val, hs⟩, Fin.ext rfl⟩
        rw [← himg, Finset.card_image_of_injective _ he1_inj, Finset.card_univ, Fintype.card_fin]
      have hGood2_card : Good2.card = (b - a) * HitT.card := by
        let e2 : Fin (b - a) × Fin t → Fin S := fun p =>
          ⟨a * t + p.1.val * t + p.2.val, by
            have h1 := p.1.isLt; have h2 := p.2.isLt
            have h3 : (p.1.val + 1) * t ≤ (b - a) * t := Nat.mul_le_mul_right t h1
            have h4 : a * t + (b - a) * t = b * t := by rw [← Nat.add_mul, Nat.add_sub_of_le ha_le_b]
            dsimp only [S]
            nlinarith⟩
        have he2_inj : Function.Injective e2 := by
          intro p1 p2 h
          have hv := congrArg Fin.val h
          dsimp only [e2] at hv
          have hsub : p1.1.val * t + p1.2.val = p2.1.val * t + p2.2.val := by omega
          have hmod : p1.2.val = p2.2.val := by
            have h1 := congrArg (fun x => x % t) hsub
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt p1.2.isLt, Nat.mod_eq_of_lt p2.2.isLt] at h1
            exact h1
          have hdiv : p1.1.val = p2.1.val := by nlinarith
          exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
        have himg : ((Finset.univ : Finset (Fin (b - a))) ×ˢ HitT).image e2 = Good2 := by
          ext s
          simp only [Good2, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_filter]
          constructor
          · rintro ⟨⟨r, k⟩, hkHit, rfl⟩
            refine ⟨by dsimp [e2]; omega, ?_⟩
            have hmod : (a * t + r.val * t + k.val - a * t) % t = k.val := by
              rw [show a * t + r.val * t + k.val - a * t = r.val * t + k.val by omega,
                Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
            have hfin : (⟨(a * t + r.val * t + k.val - a * t) % t, Nat.mod_lt _ ht_pos⟩ : Fin t) = k :=
              Fin.ext hmod
            rwa [hfin]
          · rintro ⟨hge, hkHit⟩
            let qv := (s.val - a * t) / t
            let rv := (s.val - a * t) % t
            have hqv_lt : qv < b - a := by
              have h1 : s.val - a * t < (b - a) * t := by
                have h2 : a * t + (b - a) * t = b * t := by rw [← Nat.add_mul, Nat.add_sub_of_le ha_le_b]
                have := s.isLt
                omega
              exact (Nat.div_lt_iff_lt_mul ht_pos).mpr h1
            refine ⟨(⟨qv, hqv_lt⟩, ⟨rv, Nat.mod_lt _ ht_pos⟩), hkHit, ?_⟩
            apply Fin.ext
            dsimp only [e2, qv, rv]
            have hdm := Nat.div_add_mod (s.val - a * t) t
            rw [mul_comm] at hdm
            omega
        rw [← himg, Finset.card_image_of_injective _ he2_inj, Finset.card_product,
          Finset.card_univ, Fintype.card_fin]
      have hdisj : Disjoint Good1 Good2 := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2.1
        omega
      have hsub : Good1 ∪ Good2 ⊆ Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = true) := by
        intro s hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
        rcases Finset.mem_union.mp hs with h1 | h2
        · have hlt : s.val < a * t := (Finset.mem_filter.mp h1).2
          simp [accept, hlt]
        · rcases (Finset.mem_filter.mp h2).2 with ⟨hge, hkHit⟩
          have hnot : ¬ s.val < a * t := by omega
          simp only [accept, hnot, ite_false, List.any_eq_true, decide_eq_true_eq]
          set k : Fin t := ⟨(s.val - a * t) % t, Nat.mod_lt _ ht_pos⟩
          rcases (Finset.mem_filter.mp hkHit).2 with ⟨i, hiC, hi_gt⟩
          have hi_list : i ∈ (C k).toList := Finset.mem_toList.mpr hiC
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hi_list
          have hidx_d : idx < d := lt_of_lt_of_le hidx_lt (by rw [Finset.length_toList]; exact hC_card k)
          have hask_eq : ask s = fun h => ((C k).toList).getD h.length i0 := by
            funext h; simp [ask, hnot, k]
          rw [hask_eq]
          obtain ⟨y, hy_mem, h, rfl⟩ := runHist_nonadapt_mem d (fun idx' => ((C k).toList).getD idx' i0) ans idx hidx_d
          have hseq_i : ((C k).toList).getD idx i0 = i := by
            rw [List.getD_eq_getElem _ _ hidx_lt, hidx_eq]
          rw [hseq_i] at hy_mem
          refine ⟨(i, ans h i), hy_mem, ?_⟩
          have hsc_ge : orb i ≤ scoreAux w G i := orbit_sum_le_score w hw G hz_mem hz_surj i
          have hans_err := (abs_le.mp (hans h i)).1
          linarith
      have hcard_ge : a * t + (b - a) * HitT.card ≤
          (Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = true)).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hGood1_card, hGood2_card] at h1
        exact h1
      have hq_ge : (a : ℚ) * (t : ℚ) + ((b : ℚ) - (a : ℚ)) * (HitT.card : ℚ) ≤
          ((Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = true)).card : ℚ) := by
        have h1 : ((a * t + (b - a) * HitT.card : ℕ) : ℚ) ≤
            ((Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = true)).card : ℚ) := by
          exact_mod_cast hcard_ge
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha_le_b] at h1
        exact h1
      have ha_val : (a : ℚ) = delta * (b : ℚ) := by
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
        rw [← ha_eq]; field_simp
      have hS_val : (S : ℚ) = (b : ℚ) * (t : ℚ) := by simp [S]
      rw [hS_val]
      have hmul : (1 - delta) * ((b : ℚ) * (t : ℚ)) ≤
          (a : ℚ) * (t : ℚ) + ((b : ℚ) - (a : ℚ)) * (HitT.card : ℚ) := by
        rw [ha_val]
        have hb_nn : (0 : ℚ) ≤ (b : ℚ) := Nat.cast_nonneg b
        nlinarith
      exact le_trans hmul hq_ge
    · have hG_emp : wordsAux (q := q) G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
      have hG_dec : decide (wordsAux (q := q) G).Nonempty = false := decide_eq_false hG
      rw [hG_dec]
      let Good : Finset (Fin S) := Finset.univ.filter (fun s => a * t ≤ s.val)
      have hGood_card : Good.card = (b - a) * t := by
        let e : Fin ((b - a) * t) → Fin S := fun j =>
          ⟨a * t + j.val, by
            have := j.isLt
            have h1 : a * t + (b - a) * t = b * t := by rw [← Nat.add_mul, Nat.add_sub_of_le ha_le_b]
            omega⟩
        have he_inj : Function.Injective e := fun x1 x2 h => Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [e] at hv; omega)
        have himg : Finset.univ.image e = Good := by
          ext s
          simp only [Good, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨j, rfl⟩; dsimp [e]; omega
          · intro hge
            have hlt : s.val - a * t < (b - a) * t := by
              have h1 : a * t + (b - a) * t = b * t := by rw [← Nat.add_mul, Nat.add_sub_of_le ha_le_b]
              have := s.isLt
              omega
            refine ⟨⟨s.val - a * t, hlt⟩, Fin.ext (by dsimp [e]; omega)⟩
        rw [← himg, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
      have hsub : Good ⊆ Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = false) := by
        intro s hs
        have hge : a * t ≤ s.val := (Finset.mem_filter.mp hs).2
        have hnot : ¬ s.val < a * t := by omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩
        simp only [accept, hnot, ite_false]
        rw [Bool.eq_false_iff]
        intro htrue
        rw [List.any_eq_true] at htrue
        rcases htrue with ⟨p, hp_mem, hp_lt⟩
        rw [decide_eq_true_eq] at hp_lt
        obtain ⟨h, hp2⟩ := runHist_mem_ans d (ask s) ans p hp_mem
        have hsc0 : scoreAux w G p.1 = 0 := by unfold scoreAux; rw [hG_emp]; simp
        have hbound := (abs_le.mp (hans h p.1)).2
        rw [hsc0, sub_zero, ← hp2] at hbound
        linarith
      have hcard_ge : (b - a) * t ≤
          (Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = false)).card := by
        rw [← hGood_card]; exact Finset.card_le_card hsub
      have hq_ge : ((b : ℚ) - (a : ℚ)) * (t : ℚ) ≤
          ((Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = false)).card : ℚ) := by
        have h1 : (((b - a) * t : ℕ) : ℚ) ≤
            ((Finset.univ.filter (fun s => accept s (runHist d (ask s) ans) = false)).card : ℚ) := by
          exact_mod_cast hcard_ge
        rw [Nat.cast_mul, Nat.cast_sub ha_le_b] at h1
        exact h1
      have ha_val : (a : ℚ) = delta * (b : ℚ) := by
        have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
        rw [← ha_eq]; field_simp
      have hS_val : (S : ℚ) = (b : ℚ) * (t : ℚ) := by simp [S]
      rw [hS_val]
      have heq : (1 - delta) * ((b : ℚ) * (t : ℚ)) = ((b : ℚ) - (a : ℚ)) * (t : ℚ) := by
        rw [ha_val]; ring
      linarith

lemma card_filter_eq_of_iff {α : Type*} (s : Finset α) {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ a ∈ s, p a ↔ q a) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨ha, hp⟩ => ⟨ha, (h a ha).mp hp⟩, fun ⟨ha, hq⟩ => ⟨ha, (h a ha).mpr hq⟩⟩

lemma decide_eq_decide_inst {p q : Prop} (dp : Decidable p) (dq : Decidable q) (h : p ↔ q) :
    @decide p dp = @decide q dq := by
  cases dp with
  | isTrue hp =>
    cases dq with
    | isTrue _ => rfl
    | isFalse hnq => exact absurd (h.mp hp) hnq
  | isFalse hnp =>
    cases dq with
    | isTrue hq => exact absurd (h.mpr hq) hnp
    | isFalse _ => rfl

lemma sum_univ_eq_fintype {α : Type*} (f1 f2 : Fintype α) (g : α → ℚ) :
    (@Finset.univ α f1).sum g = (@Finset.univ α f2).sum g := by
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x; simp

end PEqualNP.Outside.L_meta_66168_aux

theorem PEqualNP.Outside.L_meta_66168 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q m d : Nat), 2 ≤ q → q < n → 0 < m →
    let W := Fin n → Fin q
    let I := Fin m
    let words := fun (G : SimpleGraph (Fin n)) =>
      (Finset.univ : Finset W).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)
    ∀ (w : I → W → ℚ) (err : I → ℚ), (∀ i z, 0 ≤ w i z) → (∀ i, 0 ≤ err i) →
    let score := fun (G : SimpleGraph (Fin n)) (i : I) => (words G).sum (w i)
    let H := List (I × ℚ)
    let win := fun (p : ℚ) =>
      ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → H → I) (accept : Fin S → H → Bool),
        ∀ (G : SimpleGraph (Fin n)), ∀ ans : H → I → ℚ,
          (∀ h i, |ans h i - score G i| ≤ err i) →
          let hist := fun s : Fin S => (List.range d).foldl
            (fun (h : H) _ => h ++ [(ask s h, ans h (ask s h))]) ([] : H)
          p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
            accept s (hist s) = decide (words G).Nonempty)).card : ℚ)
    ∀ delta : ℚ, 0 ≤ delta → 2*delta ≤ 1 →
      (win (1-delta) ↔ ∃ t : Nat, 0 < t ∧ ∃ C : Fin t → Finset I,
        (∀ s, (C s).card ≤ d) ∧ ∀ z : W, Function.Surjective z →
          (1-2*delta)*(t : ℚ) ≤ (1-delta) *
            (((Finset.univ : Finset (Fin t)).filter (fun s =>
              ∃ i ∈ C s, 2*err i < (Finset.univ : Finset (Equiv.Perm (Fin q))).sum
                (fun g => w i (fun v => g (z v))))).card : ℚ)) := by
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n q m d hq2 hqn hm W I words w err hw herr score H win delta hd0 hd1
  have hwords_eq : ∀ G : SimpleGraph (Fin n),
      PEqualNP.Outside.L_meta_66168_aux.wordsAux G = words G := by
    intro G
    dsimp only [PEqualNP.Outside.L_meta_66168_aux.wordsAux, words]
    ext z; simp
  have hscore_eq : ∀ (G : SimpleGraph (Fin n)) (i : I),
      PEqualNP.Outside.L_meta_66168_aux.scoreAux w G i = score G i := by
    intro G i
    dsimp only [PEqualNP.Outside.L_meta_66168_aux.scoreAux, score]
    rw [hwords_eq G]
  have hwin_iff : win (1 - delta) ↔ PEqualNP.Outside.L_meta_66168_aux.winAux d w err (1 - delta) := by
    dsimp only [win, PEqualNP.Outside.L_meta_66168_aux.winAux]
    constructor
    · rintro ⟨S, hS, ask, accept, hbd⟩
      refine ⟨S, hS, ask, accept, fun G ans hans => ?_⟩
      have hans' : ∀ h i, |ans h i - score G i| ≤ err i := fun h i => by
        rw [← hscore_eq G i]; exact hans h i
      have h1 := hbd G ans hans'
      refine le_trans h1 (le_of_eq ?_)
      apply congrArg (fun k : ℕ => (k : ℚ))
      apply PEqualNP.Outside.L_meta_66168_aux.card_filter_eq_of_iff
      intro s _
      have hdec := PEqualNP.Outside.L_meta_66168_aux.decide_eq_decide_inst
        (p := (words G).Nonempty)
        (q := (PEqualNP.Outside.L_meta_66168_aux.wordsAux (q := q) G).Nonempty)
        (dp := _inst (words G).Nonempty)
        (dq := Finset.decidableNonempty)
        (by rw [hwords_eq G])
      change accept s (PEqualNP.Outside.L_meta_66168_aux.runHist d (ask s) ans) =
          @decide (words G).Nonempty (_inst _) ↔
        accept s (PEqualNP.Outside.L_meta_66168_aux.runHist d (ask s) ans) =
          @decide (PEqualNP.Outside.L_meta_66168_aux.wordsAux (q := q) G).Nonempty Finset.decidableNonempty
      rw [hdec]
    · rintro ⟨S, hS, ask, accept, hbd⟩
      refine ⟨S, hS, ask, accept, fun G ans hans => ?_⟩
      have hans' : ∀ h i, |ans h i - PEqualNP.Outside.L_meta_66168_aux.scoreAux w G i| ≤ err i := fun h i => by
        rw [hscore_eq G i]; exact hans h i
      have h1 := hbd G ans hans'
      refine le_trans h1 (le_of_eq ?_)
      apply congrArg (fun k : ℕ => (k : ℚ))
      apply PEqualNP.Outside.L_meta_66168_aux.card_filter_eq_of_iff
      intro s _
      have hdec := PEqualNP.Outside.L_meta_66168_aux.decide_eq_decide_inst
        (p := (PEqualNP.Outside.L_meta_66168_aux.wordsAux (q := q) G).Nonempty)
        (q := (words G).Nonempty)
        (dp := Finset.decidableNonempty)
        (dq := _inst (words G).Nonempty)
        (by rw [hwords_eq G])
      change accept s (PEqualNP.Outside.L_meta_66168_aux.runHist d (ask s) ans) =
          @decide (PEqualNP.Outside.L_meta_66168_aux.wordsAux (q := q) G).Nonempty Finset.decidableNonempty ↔
        accept s (PEqualNP.Outside.L_meta_66168_aux.runHist d (ask s) ans) =
          @decide (words G).Nonempty (_inst _)
      rw [hdec]
  have hrhs_iff : PEqualNP.Outside.L_meta_66168_aux.rhsAux d w err delta ↔
      ∃ t : ℕ, 0 < t ∧ ∃ C : Fin t → Finset I,
        (∀ s, (C s).card ≤ d) ∧ ∀ z : W, Function.Surjective z →
          (1 - 2 * delta) * (t : ℚ) ≤ (1 - delta) *
            (((Finset.univ : Finset (Fin t)).filter (fun s =>
              ∃ i ∈ C s, 2 * err i < (Finset.univ : Finset (Equiv.Perm (Fin q))).sum
                (fun g => w i (fun v => g (z v))))).card : ℚ) := by
    dsimp only [PEqualNP.Outside.L_meta_66168_aux.rhsAux]
    constructor
    · rintro ⟨t, ht, C, hC, hbd⟩
      refine ⟨t, ht, C, hC, fun z hz => ?_⟩
      have h1 := hbd z hz
      refine le_trans h1 (le_of_eq ?_)
      apply congrArg (fun k : ℕ => (1 - delta) * (k : ℚ))
      apply PEqualNP.Outside.L_meta_66168_aux.card_filter_eq_of_iff
      intro s _
      constructor <;> rintro ⟨i, hi, hlt⟩ <;> refine ⟨i, hi, ?_⟩
      · exact lt_of_lt_of_eq hlt (PEqualNP.Outside.L_meta_66168_aux.sum_univ_eq_fintype _ _ (fun g : Equiv.Perm (Fin q) => w i (fun v => g (z v))))
      · exact lt_of_lt_of_eq hlt (PEqualNP.Outside.L_meta_66168_aux.sum_univ_eq_fintype _ _ (fun g : Equiv.Perm (Fin q) => w i (fun v => g (z v))))
    · rintro ⟨t, ht, C, hC, hbd⟩
      refine ⟨t, ht, C, hC, fun z hz => ?_⟩
      have h1 := hbd z hz
      refine le_trans h1 (le_of_eq ?_)
      apply congrArg (fun k : ℕ => (1 - delta) * (k : ℚ))
      apply PEqualNP.Outside.L_meta_66168_aux.card_filter_eq_of_iff
      intro s _
      constructor <;> rintro ⟨i, hi, hlt⟩ <;> refine ⟨i, hi, ?_⟩
      · exact lt_of_lt_of_eq hlt (PEqualNP.Outside.L_meta_66168_aux.sum_univ_eq_fintype _ _ (fun g : Equiv.Perm (Fin q) => w i (fun v => g (z v))))
      · exact lt_of_lt_of_eq hlt (PEqualNP.Outside.L_meta_66168_aux.sum_univ_eq_fintype _ _ (fun g : Equiv.Perm (Fin q) => w i (fun v => g (z v))))
  rw [hwin_iff, ← hrhs_iff]
  exact PEqualNP.Outside.L_meta_66168_aux.main_aux n q m d hq2 hqn hm w err hw herr delta hd0 hd1
