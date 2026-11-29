import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3285

lemma prod_bound (a b q : Nat) (h : a + b ≤ q) : a * b ≤ (q/2) * (q - q/2) := by
  have h1 : 4 * (a*b) ≤ (a+b)*(a+b) := by
    have := two_mul_le_add_sq (a:ℤ) b
    have h2 : (4:ℤ) * (a*b) ≤ (a+b)*(a+b) := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast h2
  have h4 : 4 * (a*b) ≤ q*q := le_trans h1 (Nat.mul_le_mul h h)
  rcases Nat.even_or_odd' q with ⟨t, rfl | rfl⟩
  · have e1 : 2*t/2 = t := by omega
    have e2 : 2*t - t = t := by omega
    rw [e1, e2]; nlinarith
  · have e1 : (2*t+1)/2 = t := by omega
    have e2 : 2*t+1 - t = t+1 := by omega
    rw [e1, e2]
    by_contra hc
    have h5 : t*(t+1)+1 ≤ a*b := by omega
    nlinarith

lemma card_pairs (q : Nat) :
    Fintype.card {p : Fin q × Fin q // p.1 ≠ p.2} = q*(q-1) := by
  rw [Fintype.card_subtype]
  have : (Finset.univ.filter (fun p : Fin q × Fin q => p.1 ≠ p.2))
      = (Finset.univ : Finset (Fin q)).offDiag := by
    ext p; simp
  rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

lemma choose_id (q s : Nat) (hs : 1 ≤ s) (hq : s + 1 ≤ q) :
    Nat.choose (q-2) (s-1) * (q*(q-1)) = Nat.choose q s * (s*(q-s)) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t+1 := ⟨s-1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n+2 := ⟨q-2, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (n+1) t
  have h2 := Nat.choose_mul_succ_eq n t
  have e1 : n+2-2 = n := by omega
  have e2 : t+1-1 = t := by omega
  have e3 : n+2-1 = n+1 := by omega
  have e4 : n+2-(t+1) = n+1-t := by omega
  rw [e1, e2, e3, e4]
  have e5 : n+1+1 = n+2 := rfl
  rw [e5] at h1
  calc Nat.choose n t * ((n+2)*(n+1))
      = (Nat.choose n t * (n+1)) * (n+2) := by ring
    _ = (Nat.choose (n+1) t * (n+1-t)) * (n+2) := by rw [h2]
    _ = ((n+2) * Nat.choose (n+1) t) * (n+1-t) := by ring
    _ = (Nat.choose (n+2) (t+1) * (t+1)) * (n+1-t) := by rw [h1]
    _ = _ := by ring

lemma hit_count (q s : Nat) (hs : 1 ≤ s) (a b : Fin q) (hab : a ≠ b) :
    Nat.choose (q-2) (s-1) ≤
      (Finset.univ.filter (fun S : {S : Finset (Fin q) // S.card = s} => a ∈ S.1 ∧ b ∉ S.1)).card := by
  let U : Finset (Fin q) := (Finset.univ.erase a).erase b
  have hU : U.card = q - 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · simp [hab.symm]
  rw [← hU, ← Finset.card_powersetCard]
  have haT : ∀ T ∈ U.powersetCard (s-1), a ∉ T ∧ b ∉ T ∧ T.card = s-1 := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    refine ⟨fun h => ?_, fun h => ?_, hT.2⟩
    · have := hT.1 h; simp [U] at this
    · have := hT.1 h; simp [U] at this
  have hc : ∀ T ∈ U.powersetCard (s-1), (insert a T).card = s := by
    intro T hT
    rw [Finset.card_insert_of_notMem (haT T hT).1, (haT T hT).2.2]; omega
  have hinj : Set.InjOn (insert a) (U.powersetCard (s-1) : Set (Finset (Fin q))) := by
    intro T hT T' hT' h
    have := congrArg (fun X => X.erase a) h
    simpa [Finset.erase_insert (haT T hT).1, Finset.erase_insert (haT T' hT').1] using this
  rw [← Finset.card_image_of_injOn hinj]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := Subtype.val))
  intro X hX
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hX
  refine Finset.mem_image.2 ⟨⟨insert a T, hc T hT⟩, ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, fun h => ?_⟩
  rcases Finset.mem_insert.1 h with h | h
  · exact hab h.symm
  · exact (haT T hT).2.1 h

lemma exists_cover {Ω Q : Type} [Fintype Ω] [Fintype Q] [DecidableEq Ω]
    (hit : Q → Ω → Prop) [∀ x w, Decidable (hit x w)] (H N : Nat)
    (hH : ∀ x, H ≤ (Finset.univ.filter (fun w => hit x w)).card)
    (hN : Fintype.card Q * (Fintype.card Ω - H)^N < (Fintype.card Ω)^N) :
    ∃ f : Fin N → Ω, ∀ x, ∃ j, hit x (f j) := by
  classical
  by_contra hc
  push Not at hc
  have hsub : (Finset.univ : Finset (Fin N → Ω)) ⊆ Finset.univ.biUnion
      (fun x : Q => Fintype.piFinset (fun _ : Fin N => Finset.univ.filter (fun w => ¬ hit x w))) := by
    intro f _
    obtain ⟨x, hx⟩ := hc f
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_univ _, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    simpa using hx j
  have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have h2 : ∀ x : Q, (Fintype.piFinset (fun _ : Fin N =>
      Finset.univ.filter (fun w => ¬ hit x w))).card ≤ (Fintype.card Ω - H)^N := by
    intro x
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply Nat.pow_le_pow_left
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (fun w => hit x w)
    have := hH x
    rw [Finset.card_univ] at *
    omega
  have h3 := le_trans h1 (Finset.sum_le_sum (fun x _ => h2 x))
  rw [Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul] at h3
  omega

lemma num_bound (q k A B M H N : Nat) (hq : 2 ≤ q) (hA : A ≤ q*q) (hApos : 0 < A)
    (hB : 0 < B) (hM : 0 < M) (hHM : H ≤ M) (hid : H * A^k = M * B^k)
    (hN : 2*q*(k+1) * A^k ≤ N * B^k) :
    A^k * (M - H)^N < M^N := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hApos
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hAk : (0:ℝ) < (A:ℝ)^k := pow_pos hAr k
  set p : ℝ := (B:ℝ)^k / (A:ℝ)^k with hp
  have hHp : (H:ℝ) = M * p := by
    have : (H:ℝ) * (A:ℝ)^k = M * (B:ℝ)^k := by exact_mod_cast hid
    rw [hp, mul_div_assoc', eq_div_iff hAk.ne']; exact this
  have hNp : (2*q*(k+1) : ℝ) ≤ N * p := by
    have : (2*q*(k+1) : ℝ) * (A:ℝ)^k ≤ N * (B:ℝ)^k := by exact_mod_cast hN
    rw [hp, mul_div_assoc', le_div_iff₀ hAk]; exact this
  have h1 : ((M - H : Nat):ℝ) ≤ M * Real.exp (-p) := by
    rw [Nat.cast_sub hHM, hHp]
    have := Real.add_one_le_exp (-p)
    nlinarith
  have h2 : (A:ℝ) ≤ Real.exp (2*q) := by
    have hq1 : (q:ℝ) ≤ Real.exp q := by
      have := Real.add_one_le_exp (q:ℝ); linarith
    have : (A:ℝ) ≤ q*q := by exact_mod_cast hA
    rw [two_mul, Real.exp_add]
    exact le_trans this (mul_le_mul hq1 hq1 (by positivity) (by positivity))
  have h3 : (A:ℝ)^k * Real.exp (-p)^N < 1 := by
    have h4 : (A:ℝ)^k ≤ Real.exp (2*q*k) := by
      have := pow_le_pow_left₀ hAr.le h2 k
      rw [← Real.exp_nat_mul] at this
      rwa [mul_comm (2*(q:ℝ)) k]
    rw [← Real.exp_nat_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    have : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    nlinarith
  have h5 : (A:ℝ)^k * ((M - H : Nat):ℝ)^N < (M:ℝ)^N := by
    have h6 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 N
    rw [mul_pow] at h6
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h6 hAk.le) ?_
    have := mul_lt_mul_of_pos_left h3 (pow_pos hMr N)
    nlinarith
  exact_mod_cast h5

end PEqualNP.Outside.L_lib_3285

open PEqualNP.Outside.L_lib_3285 in
theorem PEqualNP.Outside.L_lib_3285 : (∀ (q : Nat) (act : Fin q → Fin q → Fin q), 2 ≤ q →
  (∀ g a b, act g a = act g b → a = b) →
  (∀ x h j, act h x = act j x → h = j) →
  let word := fun n : Nat => Fin n → Fin q
  let accepts := fun (n : Nat) (x y : word n) =>
    ∃ g : Fin q, ∀ i, act g (x i) ≠ y i
  let cover := fun (n c : Nat) (v : Prop → Prop) =>
    ∃ L R : Fin c → word n → Prop, ∀ x y,
      (∃ j, L j x ∧ R j y) ↔ v (accepts n x y)
  let A := q * (q - 1)
  let B := (q / 2) * (q - q / 2)
  (∀ m c : Nat, cover (m + (q - 1)) c (fun p => p) → A^m ≤ c * B^m) ∧
    (∀ k : Nat, ∃ c : Nat, cover k c (fun p => p) ∧
      c * B^k ≤ q * (2*q*(k+1)+1) * A^k) ∧
    (∀ k : Nat, cover k ((k*q)^q) (fun p => ¬ p))) := by
  intro q act hq hinj hcol word accepts cover A B
  have hs1 : 1 ≤ q/2 := by omega
  have hs2 : q/2 + 1 ≤ q := by omega
  have hBpos : 0 < B := Nat.mul_pos hs1 (by omega)
  have hApos : 0 < A := Nat.mul_pos (by omega) (by omega)
  have hBA : B ≤ A := Nat.mul_le_mul (by omega) (by omega)
  have hbij : ∀ g, Function.Bijective (act g) := fun g =>
    Finite.injective_iff_bijective.1 (fun a b h => hinj g a b h)
  refine ⟨?_, ?_, ?_⟩
  · intro m c ⟨L, R, hLR⟩
    let g0 : Fin q := ⟨0, by omega⟩
    have hcard : Fintype.card {g : Fin q // g ≠ g0} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    let e : Fin (q-1) ≃ {g : Fin q // g ≠ g0} := (Fintype.equivFinOfCardEq hcard).symm
    let x0 : Fin (q-1) → Fin q := fun _ => g0
    let y0 : Fin (q-1) → Fin q := fun j => act (e j).1 g0
    have key : ∀ x y : Fin m → Fin q,
        accepts (m+(q-1)) (Fin.append x x0) (Fin.append y y0) ↔ ∀ i, act g0 (x i) ≠ y i := by
      intro x y
      constructor
      · rintro ⟨g, hg⟩
        by_cases h : g = g0
        · intro i
          have := hg (Fin.castAdd (q-1) i)
          rw [Fin.append_left, Fin.append_left, h] at this
          exact this
        · exfalso
          have := hg (Fin.natAdd m (e.symm ⟨g, h⟩))
          rw [Fin.append_right, Fin.append_right] at this
          apply this
          simp only [x0, y0, Equiv.apply_symm_apply]
      · intro h
        refine ⟨g0, fun i => ?_⟩
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · rw [Fin.append_left, Fin.append_left]; exact h i
        · rw [Fin.append_right, Fin.append_right]
          intro hh
          exact (e j).2 (hcol _ _ _ hh).symm
    let σ : Fin q ≃ Fin q := Equiv.ofBijective (act g0) (hbij g0)
    let D := {p : Fin q × Fin q // p.1 ≠ p.2}
    let wx : (Fin m → D) → Fin (m+(q-1)) → Fin q := fun w => Fin.append (fun i => (w i).1.1) x0
    let wy : (Fin m → D) → Fin (m+(q-1)) → Fin q := fun w => Fin.append (fun i => σ (w i).1.2) y0
    classical
    let Rc : Fin c → Finset (Fin m → D) := fun j =>
      Finset.univ.filter (fun w => L j (wx w) ∧ R j (wy w))
    have hcov : (Finset.univ : Finset (Fin m → D)) ⊆ Finset.univ.biUnion Rc := by
      intro w _
      have hacc : accepts (m+(q-1)) (wx w) (wy w) := by
        refine (key _ _).2 (fun i h => ?_)
        exact (w i).2 (σ.injective h)
      obtain ⟨j, hj⟩ := (hLR (wx w) (wy w)).2 hacc
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
    have hR : ∀ j, (Rc j).card ≤ B^m := by
      intro j
      let X : Fin m → Finset (Fin q) := fun i => (Rc j).image (fun w => (w i).1.1)
      let Y : Fin m → Finset (Fin q) := fun i => (Rc j).image (fun w => (w i).1.2)
      have hdis : ∀ i, Disjoint (X i) (Y i) := by
        intro i
        rw [Finset.disjoint_left]
        intro a ha hb
        obtain ⟨w, hw, h1⟩ := Finset.mem_image.1 ha
        obtain ⟨w', hw', h2⟩ := Finset.mem_image.1 hb
        have hL := (Finset.mem_filter.1 hw).2.1
        have hR' := (Finset.mem_filter.1 hw').2.2
        have hacc := (hLR (wx w) (wy w')).1 ⟨j, hL, hR'⟩
        have := (key _ _).1 hacc i
        apply this
        rw [h1, h2]; rfl
      have hle : (Rc j).card ≤ (Fintype.piFinset (fun i => X i ×ˢ Y i)).card := by
        refine Finset.card_le_card_of_injOn (fun w i => (w i).1) ?_ ?_
        · intro w hw
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro i
          exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩
        · intro w _ w' _ h
          funext i
          exact Subtype.ext (congrFun h i)
      refine le_trans hle ?_
      rw [Fintype.card_piFinset]
      refine le_trans (Finset.prod_le_prod' (g := fun _ => B) (fun i _ => ?_)) (by simp)
      rw [Finset.card_product]
      apply prod_bound
      rw [← Finset.card_union_of_disjoint (hdis i)]
      simpa using Finset.card_le_univ (X i ∪ Y i)
    have h1 := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    have h2 := le_trans h1 (Finset.sum_le_sum (fun j _ => hR j))
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_pairs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    exact h2
  · intro k
    classical
    let N := (2*q*(k+1) * A^k) / B^k + 1
    have hN1 : 2*q*(k+1) * A^k ≤ N * B^k := by
      have := Nat.lt_div_mul_add (a := 2*q*(k+1) * A^k) (pow_pos hBpos k)
      have e : N * B^k = (2*q*(k+1) * A^k) / B^k * B^k + B^k := by simp only [N]; ring
      omega
    have hN2 : N * B^k ≤ (2*q*(k+1)+1) * A^k := by
      have h1 := Nat.div_mul_le_self (2*q*(k+1) * A^k) (B^k)
      have h2 := Nat.pow_le_pow_left hBA k
      have e : N * B^k = (2*q*(k+1) * A^k) / B^k * B^k + B^k := by simp only [N]; ring
      have e' : (2*q*(k+1)+1) * A^k = 2*q*(k+1) * A^k + A^k := by ring
      omega
    let Sub := {S : Finset (Fin q) // S.card = q/2}
    let Ω := Fin k → Sub
    let D := {p : Fin q × Fin q // p.1 ≠ p.2}
    let hit : (Fin k → D) → Ω → Prop := fun x w => ∀ i, (x i).1.1 ∈ (w i).1 ∧ (x i).1.2 ∉ (w i).1
    let s := q/2
    let H := (Nat.choose (q-2) (s-1))^k
    have hSub : Fintype.card Sub = Nat.choose q s := by
      simp only [Sub, s]
      rw [Fintype.card_finset_len, Fintype.card_fin]
    have hΩ : Fintype.card Ω = (Nat.choose q s)^k := by
      simp only [Ω]
      rw [Fintype.card_fun, Fintype.card_fin, hSub]
    have hHle : ∀ x : Fin k → D, H ≤ (Finset.univ.filter (fun w => hit x w)).card := by
      intro x
      have : (Finset.univ.filter (fun w => hit x w)) = Fintype.piFinset (fun i =>
          Finset.univ.filter (fun S : Sub => (x i).1.1 ∈ S.1 ∧ (x i).1.2 ∉ S.1)) := by
        ext w
        refine Iff.trans ?_ Fintype.mem_piFinset.symm
        simp [hit]
      rw [this, Fintype.card_piFinset]
      refine le_trans (le_of_eq (by simp [H])) (Finset.prod_le_prod' (fun i _ =>
        hit_count q s hs1 _ _ (x i).2))
    have hid : H * A^k = (Nat.choose q s)^k * B^k := by
      simp only [H]
      rw [← mul_pow, ← mul_pow]
      congr 1
      exact choose_id q s hs1 hs2
    have hMpos : 0 < (Nat.choose q s)^k := pow_pos (Nat.choose_pos (by omega)) k
    have hHM : H ≤ (Nat.choose q s)^k := by
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hApos k)
      rw [hid]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBA k)
    have hnum := num_bound q k A B _ H N hq (Nat.mul_le_mul_left q (by omega)) hApos hBpos
      hMpos hHM hid hN1
    obtain ⟨f, hf⟩ := exists_cover (Ω := Ω) (Q := Fin k → D) hit H N hHle (by
      rw [hΩ, Fintype.card_fun, Fintype.card_fin, card_pairs]
      exact hnum)
    let I := Fin q × Fin N
    let E : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    refine ⟨Fintype.card I, ⟨fun j x => ∀ i, x i ∈ (f (E j).2 i).1,
      fun j y => ∀ i, ∀ a ∈ (f (E j).2 i).1, act (E j).1 a ≠ y i, ?_⟩, ?_⟩
    · intro x y
      constructor
      · rintro ⟨j, h1, h2⟩
        exact ⟨(E j).1, fun i => h2 i _ (h1 i)⟩
      · rintro ⟨g, hg⟩
        let σ : Fin q ≃ Fin q := Equiv.ofBijective (act g) (hbij g)
        have hσ : ∀ b, act g (σ.symm b) = b := fun b => σ.apply_symm_apply b
        let z : Fin k → D := fun i => ⟨(x i, σ.symm (y i)), fun h => hg i (by
          have h' : x i = σ.symm (y i) := h
          rw [h', hσ])⟩
        obtain ⟨t, ht⟩ := hf z
        refine ⟨E.symm (g, t), ?_, ?_⟩
        · intro i
          rw [Equiv.apply_symm_apply]
          exact (ht i).1
        · intro i a ha h
          rw [Equiv.apply_symm_apply] at ha h
          apply (ht i).2
          have : σ.symm (y i) = a := by
            rw [← h]; exact σ.symm_apply_apply a
          show σ.symm (y i) ∈ (f t i).1
          rw [this]; exact ha
    · have : Fintype.card I = q * N := by simp [I]
      rw [this, mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left q hN2
  · intro k
    let W := Fin q → Fin k × Fin q
    have hW : Fintype.card W = (k*q)^q := by simp [W]
    let E : Fin ((k*q)^q) ≃ W := (Fintype.equivFinOfCardEq hW).symm
    refine ⟨fun j x => ∀ g, x (E j g).1 = (E j g).2,
      fun j y => ∀ g, y (E j g).1 = act g (E j g).2, fun x y => ?_⟩
    constructor
    · rintro ⟨j, h1, h2⟩ ⟨g, hg⟩
      apply hg (E j g).1
      rw [h1 g, h2 g]
    · intro h
      have h' : ∀ g, ∃ i, act g (x i) = y i := by
        intro g
        by_contra hc
        push Not at hc
        exact h ⟨g, hc⟩
      choose i hi using h'
      refine ⟨E.symm (fun g => (i g, x (i g))), ?_, ?_⟩
      · intro g; rw [Equiv.apply_symm_apply]
      · intro g; rw [Equiv.apply_symm_apply]; exact (hi g).symm
