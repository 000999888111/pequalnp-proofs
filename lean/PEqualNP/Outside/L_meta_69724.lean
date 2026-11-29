import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators

abbrev History (W : Type*) := List (W × ℚ)

def record (ask : History W → W) (answer : History W → W → ℚ)
    (hist : History W) : History W :=
  hist ++ [(ask hist, answer hist (ask hist))]

def lowAnswer (f : W → ℚ) (e : ℚ) (_hist : History W) (x : W) : ℚ :=
  if f x ≤ 2 * e then e else f x

lemma lowAnswer_legal (f : W → ℚ) (e : ℚ) (he : 0 ≤ e)
    (nonneg : ∀ x, 0 ≤ f x) :
    ∀ hist x, |lowAnswer f e hist x - f x| ≤ e := by
  intro hist x
  unfold lowAnswer
  split
  · rename_i h
    exact abs_le.mpr ⟨by linarith, by linarith [nonneg x]⟩
  · simpa using he

lemma prefix_fold {W A : Type*} (ask : History W → W)
    (answer : History W → W → ℚ) (steps : List A) (h : History W) :
    h <+: steps.foldl (fun hist _ => record ask answer hist) h := by
  induction steps generalizing h with
  | nil => simp
  | cons step steps ih =>
    change h <+: steps.foldl (fun hist _ => record ask answer hist) (record ask answer h)
    exact (List.prefix_append _ _).trans (ih _)

lemma fold_eq_of_low {W A : Type*} (ask : History W → W) (f : W → ℚ)
    (e : ℚ) (steps : List A) (start : History W)
    (good : ∀ j ∈ steps.foldl (fun h _ => record ask (fun _ _ => e) h) start, f j.1 ≤ 2 * e) :
    steps.foldl (fun h _ => record ask (lowAnswer f e) h) start =
      steps.foldl (fun h _ => record ask (fun _ _ => e) h) start := by
  induction steps generalizing start with
  | nil => rfl
  | cons step steps ih =>
    simp only [List.foldl_cons] at good ⊢
    have hp := prefix_fold ask (fun _ _ => e) steps (record ask (fun _ _ => e) start)
    have hm : (ask start, e) ∈ record ask (fun _ _ => e) start := by simp [record]
    have low := good _ (hp.subset hm)
    have step : record ask (lowAnswer f e) start = record ask (fun _ _ => e) start := by
      simp [record, lowAnswer, low]
    rw [step]
    exact ih _ good

def proper (G : SimpleGraph V) (z : V → C) : Prop :=
  ∀ u v, G.Adj u v → z u ≠ z v

def completeFor (z : V → C) : SimpleGraph V where
  Adj u v := z u ≠ z v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ => not_not_intro rfl⟩

lemma proper_completeFor (z : V → C) : proper (completeFor z) z :=
  fun _ _ h => h

lemma no_proper_top {n q : ℕ} (h : q < n) (z : Fin n → Fin q) :
    ¬ proper (⊤ : SimpleGraph (Fin n)) z := by
  intro p
  have inj : Function.Injective z := by
    intro u v eq
    by_contra ne
    exact p u v (by simpa using ne) eq
  have cards := Fintype.card_le_of_injective z inj
  simp at cards
  omega

lemma proper_permutation {V C : Type*} [Fintype C] {z : V → C}
    (surj : Function.Surjective z) (y : V → C) :
    proper (completeFor z) y ↔ ∃ g : Equiv.Perm C, y = g ∘ z := by
  classical
  constructor
  · intro h
    choose chooseSite chooseSite_eq using surj
    let colorMap : C → C := fun c => y (chooseSite c)
    have inj : Function.Injective colorMap := by
      intro c c' heq
      by_contra hne
      have hadj : (completeFor z).Adj (chooseSite c) (chooseSite c') := by
        change z (chooseSite c) ≠ z (chooseSite c')
        rwa [chooseSite_eq, chooseSite_eq]
      exact h _ _ hadj heq
    let g : Equiv.Perm C := Equiv.ofBijective colorMap ⟨inj, Finite.surjective_of_injective inj⟩
    refine ⟨g, ?_⟩
    funext u
    change y u = g (z u)
    obtain ⟨c, hc⟩ := g.surjective (y u)
    have ceq : c = z u := by
      by_contra hne
      have hadj : (completeFor z).Adj (chooseSite c) u := by
        change z (chooseSite c) ≠ z u
        rwa [chooseSite_eq]
      exact h _ _ hadj hc
    simpa only [ceq] using hc.symm
  · rintro ⟨g, rfl⟩ u v h heq
    exact h (g.injective heq)

lemma sub_completeFor (G : SimpleGraph V) (z : V → C) (hz : proper G z) :
    G ≤ completeFor z := by
  intro u v h
  exact hz u v h

lemma proper_of_supergraph {G D : SimpleGraph V} (incl : G ≤ D) (y : V → C) :
    proper D y → proper G y := by
  intro p u v e
  exact p u v (incl e)

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

lemma proper_surjective {n q : ℕ} {G : SimpleGraph (Fin n)}
    (hqn : q < n) (old : Fin n → Fin q) (hold : proper G old) :
    ∃ z : Fin n → Fin q, proper G z ∧ Function.Surjective z := by
  classical
  let choices := (Finset.univ : Finset (Fin n → Fin q)).filter (proper G)
  let used (z : Fin n → Fin q) := (Finset.univ : Finset (Fin n)).image z
  have available : choices.Nonempty := ⟨old, by simp [choices,hold]⟩
  obtain ⟨z,hz,best⟩ := choices.exists_max_image (fun z => (used z).card) available
  have color : proper G z := (Finset.mem_filter.mp hz).2
  by_cases surj : Function.Surjective z
  · exact ⟨z,color,surj⟩
  have missing : ∃ c, c ∉ used z := by
    by_contra! hm
    exact surj fun c => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (hm c)
      exact ⟨i,hi⟩
  obtain ⟨c,hc⟩ := missing
  have avoid (i : Fin n) : z i ≠ c := fun e =>
    hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
  have hni : ¬ Function.Injective z := by
    intro inj
    have h := Fintype.card_le_of_injective z inj
    simp at h
    omega
  have repeated : ∃ u v, u ≠ v ∧ z u = z v := by
    by_contra! hn
    exact hni fun u v eq => by
      by_contra ne
      exact hn u v ne eq
  obtain ⟨u,v,ne,eq⟩ := repeated
  let changeColor := Function.update z u c
  have color' : proper G changeColor := by
    intro i j adj
    change Function.update z u c i ≠ Function.update z u c j
    by_cases hi : i = u
    · subst i
      have hj : j ≠ u := (G.ne_of_adj adj).symm
      rw [Function.update_self,Function.update_of_ne hj]
      exact (avoid j).symm
    · by_cases hj : j = u
      · subst j
        rw [Function.update_of_ne hi,Function.update_self]
        exact avoid i
      · rw [Function.update_of_ne hi,Function.update_of_ne hj]
        exact color _ _ adj
  have contains : used z ⊆ used changeColor := by
    intro d hd
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hd
    by_cases ie : i = u
    · subst i
      exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by
        simpa [changeColor,Function.update_of_ne ne.symm] using eq.symm.trans hi⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by
        simpa [changeColor,Function.update_of_ne ie] using hi⟩
  have extra : c ∈ used changeColor :=
    Finset.mem_image.mpr ⟨u,Finset.mem_univ _,by simp [changeColor]⟩
  have more : used z ⊂ used changeColor := Finset.ssubset_iff_subset_ne.mpr
    ⟨contains,fun e => hc (e ▸ extra)⟩
  have ge := best changeColor (by simp [choices,color'])
  exact ((not_lt_of_ge ge) (Finset.card_lt_card more)).elim

open scoped BigOperators Classical

variable {V C : Type*}

noncomputable def words [Fintype V] [Fintype C] (G : SimpleGraph V) : Finset (V → C) :=
  (Finset.univ : Finset (V → C)).filter (fun z => proper G z)

noncomputable def agree [Fintype V] (x z : V → C) : ℕ :=
  ((Finset.univ : Finset V).filter (fun j => x j = z j)).card

noncomputable def score [Fintype V] [Fintype C] (B : ℚ) (G : SimpleGraph V) (x : V → C) : ℚ :=
  (words G).sum (fun z => B ^ agree x z)

lemma score_nonneg [Fintype V] [Fintype C] {B : ℚ} (hB : 0 ≤ B)
    (G : SimpleGraph V) (x : V → C) : 0 ≤ score B G x := by
  unfold score
  exact Finset.sum_nonneg fun _ _ => pow_nonneg hB _

lemma score_of_completion [Fintype V] [Fintype C] {G D : SimpleGraph V}
    (incl : G ≤ D) {B : ℚ} (hB : 0 ≤ B) (x : V → C) :
    score B D x ≤ score B G x := by
  classical
  unfold score
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro y hy
    simp only [words,Finset.mem_filter,Finset.mem_univ,true_and] at hy ⊢
    exact proper_of_supergraph incl y hy
  · intro _ _ _
    exact pow_nonneg hB _

lemma score_complete [Fintype V] [Fintype C] {z : V → C} (surj : Function.Surjective z)
    (B : ℚ) (x : V → C) :
    score B (completeFor z) x = ∑ g : Equiv.Perm C, B ^ agree x ((g : C → C) ∘ z) := by
  classical
  unfold score
  symm
  apply Finset.sum_bij (fun (g : Equiv.Perm C) _ => (g : C → C) ∘ z)
  · intro g _
    simp only [words,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (proper_permutation surj _).mpr ⟨g,rfl⟩
  · intro g gMem g' g'Mem eq
    ext a
    obtain ⟨u,rfl⟩ := surj a
    exact congrFun eq u
  · intro y hy
    simp only [words,Finset.mem_filter,Finset.mem_univ,true_and] at hy
    obtain ⟨g,rfl⟩ := (proper_permutation surj _).mp hy
    exact ⟨g,Finset.mem_univ _,rfl⟩
  · intro g hg
    rfl

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

noncomputable def ind (p : Prop) : ℚ := if p then 1 else 0

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  classical
  unfold ind
  split <;> norm_num

lemma ind_sum_card {A : Type*} [Fintype A] (p : A → Prop) :
    ∑ a : A, ind (p a) = ((Finset.univ.filter p).card : ℚ) := by
  classical
  simp [ind,Finset.sum_ite]

lemma upperGame {S Y : Type*} [Fintype S] [Fintype Y]
    (hS : 0 < (Fintype.card S : ℚ)) {p v : ℚ} (hv : v ≤ 1)
    (ν : Y → ℚ) (nonneg : ∀ y, 0 ≤ ν y) (total : ∑ y, ν y = 1)
    (reject : S → Bool) (hit : S → Y → Prop)
    (successFalse : p * (Fintype.card S : ℚ) ≤ ∑ s, ind (reject s = true))
    (successTrue : ∀ y, p * (Fintype.card S : ℚ) ≤
      ∑ s, (if reject s then ind (hit s y) else 1))
    (signal : ∀ s, ∑ y, ν y * ind (hit s y) ≤ v) :
    p * (2-v) ≤ 1 := by
  classical
  let size : ℚ := Fintype.card S
  have estimate : p * size ≤ size - (1-v) * (∑ s, ind (reject s = true)) := by
    calc
      p * size = ∑ y, ν y * (p * size) := by rw [← Finset.sum_mul,total,one_mul]
      _ ≤ ∑ y, ν y * ∑ s, (if reject s then ind (hit s y) else 1) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (successTrue y) (nonneg y)
      _ = ∑ s, ∑ y, ν y * (if reject s then ind (hit s y) else 1) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ s, (1 - (1-v) * ind (reject s = true)) := by
        apply Finset.sum_le_sum
        intro s _
        cases h : reject s
        · simp [h,ind,total]
        · simpa [h,ind] using signal s
      _ = size - (1-v) * (∑ s, ind (reject s = true)) := by
        simp [Finset.sum_sub_distrib,Finset.mul_sum,size]
  have high : p * size ≤ size - (1-v) * (p*size) := le_trans estimate (by
    have mul := mul_le_mul_of_nonneg_left successFalse (sub_nonneg.mpr hv)
    linarith)
  by_contra! bad
  have pos := mul_pos (sub_pos.mpr bad) hS
  have eq : (p * (2-v)-1) * size = p * size - (size - (1-v) * (p*size)) := by ring
  rw [eq] at pos
  linarith

def run (d : ℕ) (ask : History W → W) (ans : History W → W → ℚ) : History W :=
  (List.range d).foldl (fun hist _ => record ask ans hist) []

def hit {W : Type*} (σ : W → ℚ) (e : ℚ) (hist : History W) : Prop :=
  ∃ j ∈ hist, 2*e < σ j.1

lemma success_upper_of_signal {W : Type*}
    (d : ℕ) (ask : History W → W) (accept : History W → Bool)
    (σ : W → ℚ) (e : ℚ) :
    let base := run d ask (fun _ _ => e)
    ind (accept (run d ask (lowAnswer σ e)) = true) ≤
      (if !(accept base) then ind (hit σ e base) else 1) := by
  classical
  let base := run d ask (fun _ _ => e)
  change ind (accept (run d ask (lowAnswer σ e)) = true) ≤
    (if !(accept base) then ind (hit σ e base) else 1)
  cases hb : accept base
  · by_cases pos : hit σ e base
    · simpa [hb,ind,pos] using ind_le_one (accept (run d ask (lowAnswer σ e)) = true)
    · have low : ∀ j ∈ base, σ j.1 ≤ 2*e := fun j hj =>
        le_of_not_gt fun bad => pos ⟨j,hj,bad⟩
      have same : run d ask (lowAnswer σ e) = base :=
        fold_eq_of_low ask σ e _ [] low
      simp [same,hb,ind,pos]
  · simpa [hb] using ind_le_one (accept (run d ask (lowAnswer σ e)) = true)

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

lemma between_bounds (lower upper : Finset ℚ)
    (consistent : ∀ a ∈ lower, ∀ b ∈ upper, a ≤ b) :
    ∃ x : ℚ, (∀ a ∈ lower, a ≤ x) ∧ (∀ b ∈ upper, x ≤ b) := by
  classical
  by_cases h : lower.Nonempty
  · exact ⟨lower.max' h, fun a ha => lower.le_max' a ha,
      fun b hb => consistent _ (lower.max'_mem h) b hb⟩
  by_cases h' : upper.Nonempty
  · exact ⟨upper.min' h', fun a ha => (h ⟨a,ha⟩).elim,
      fun b hb => upper.min'_le b hb⟩
  exact ⟨0, fun a ha => (h ⟨a,ha⟩).elim, fun b hb => (h' ⟨b,hb⟩).elim⟩

universe u

lemma rationalFeasible (n : ℕ) :
    ∀ {I : Type u} [Fintype I] (A : I → Fin n → ℚ) (b : I → ℚ),
    (∃ x : Fin n → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) →
    ∃ x : Fin n → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i := by
  classical
  induction n with
  | zero =>
    intro I _ A b h
    obtain ⟨x,hx⟩ := h
    refine ⟨Fin.elim0, ?_⟩
    intro i
    have h := hx i
    simp only [Finset.univ_eq_empty,Finset.sum_empty] at h ⊢
    exact_mod_cast h
  | succ n ih =>
    intro I inst A b h
    obtain ⟨x,hx⟩ := h
    let a : I → ℚ := fun i => A i 0
    let rest : I → Fin n → ℚ := fun i j => A i j.succ
    let next : I ⊕ (I × I) → Fin n → ℚ := fun row j =>
      match row with
      | .inl i => if a i = 0 then rest i j else 0
      | .inr (i,k) =>
        if a i < 0 ∧ 0 < a k then rest k j / a k - rest i j / a i else 0
    let bnext : I ⊕ (I × I) → ℚ := fun row =>
      match row with
      | .inl i => if a i = 0 then b i else 0
      | .inr (i,k) =>
        if a i < 0 ∧ 0 < a k then b k / a k - b i / a i else 0
    have old (i : I) : (a i : ℝ) * x 0 + (∑ j : Fin n, (rest i j : ℝ) * x j.succ) ≤ b i := by
      simpa only [Fin.sum_univ_succ,a,rest] using hx i
    have hnext : ∃ y : Fin n → ℝ, ∀ row,
        (∑ j, (next row j : ℝ) * y j) ≤ (bnext row : ℝ) := by
      refine ⟨fun j => x j.succ,?_⟩
      intro row
      rcases row with i | ⟨i,k⟩
      · by_cases hzero : a i = 0
        · have h := old i
          simp [hzero] at h
          simpa only [next,bnext,if_pos hzero] using h
        · simp [next,bnext,hzero]
      · by_cases hk : a i < 0 ∧ 0 < a k
        · have h1 : ((b i : ℝ) - ∑ j : Fin n, (rest i j : ℝ)*x j.succ) / (a i : ℝ) ≤ x 0 :=
            (div_le_iff_of_neg (by exact_mod_cast hk.1)).mpr (by linarith [old i])
          have h2 : x 0 ≤ ((b k : ℝ) - ∑ j : Fin n, (rest k j : ℝ)*x j.succ) / (a k : ℝ) :=
            (le_div_iff₀ (by exact_mod_cast hk.2)).mpr (by linarith [old k])
          have h := h1.trans h2
          simp only [sub_div] at h
          simp only [next,bnext,if_pos hk,Rat.cast_sub,Rat.cast_div,sub_mul,div_mul_eq_mul_div,
            Finset.sum_sub_distrib,← Finset.sum_div]
          linarith
        · simp [next,bnext,hk]
    obtain ⟨y,hy⟩ := ih next bnext hnext
    let bound (i : I) : ℚ := (b i - ∑ j : Fin n, rest i j * y j) / a i
    let lower := (Finset.univ.filter (fun i : I => a i < 0)).image bound
    let upper := (Finset.univ.filter (fun i : I => 0 < a i)).image bound
    have between : ∀ v ∈ lower, ∀ w ∈ upper, v ≤ w := by
      intro v hv w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hw
      have sign : a i < 0 ∧ 0 < a k := ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hk).2⟩
      have h := hy (.inr (i,k))
      simp only [next,bnext,if_pos sign,sub_mul,div_mul_eq_mul_div,Finset.sum_sub_distrib,
        ← Finset.sum_div] at h
      simp only [bound,sub_div]
      linarith
    obtain ⟨x₀,hl,hu⟩ := between_bounds lower upper between
    refine ⟨Fin.cons x₀ y,?_⟩
    intro i
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    change a i * x₀ + (∑ j : Fin n, rest i j * y j) ≤ b i
    rcases lt_trichotomy (a i) 0 with hn | hz | hp
    · have belongs : bound i ∈ lower :=
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
      have hi := (div_le_iff_of_neg hn).mp (hl _ belongs)
      unfold bound at hi
      linarith
    · have h := hy (.inl i)
      simp only [next,bnext,if_pos hz] at h
      simpa only [hz,zero_mul,zero_add] using h
    · have belongs : bound i ∈ upper :=
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
      have hi := (le_div_iff₀ hp).mp (hu _ belongs)
      unfold bound at hi
      linarith

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

def lin {I : Type*} [Fintype I] (c : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i * c i
  map_add' x y := by
    simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma lin_apply {I : Type*} [Fintype I] (c w : I → ℝ) :
    lin c w = ∑ i, w i * c i := rfl

lemma lin_single {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ) (i : I) :
    lin c (Pi.single i 1) = c i := by
  classical
  simp [lin_apply,Pi.single_apply,ite_mul]

lemma realSaddle {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℝ) :
    ∃ (v : ℝ) (μ : I → ℝ) (ν : J → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ j, 0 ≤ ν j) ∧ (∑ j, ν j) = 1 ∧
      (∀ j, v ≤ ∑ i, μ i * A i j) ∧
      (∀ i, ∑ j, ν j * A i j ≤ v) := by
  classical
  let X := stdSimplex ℝ J
  let Y := stdSimplex ℝ I
  let f (ν : J → ℝ) (μ : I → ℝ) := lin (fun i => lin (A i) ν) μ
  have comm (μ : I → ℝ) : (fun ν => f ν μ) = fun ν => lin (fun j => lin (fun i => A i j) μ) ν := by
    funext ν
    simp only [f,lin_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hX : X.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary J)⟩
  have hY : Y.Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  obtain ⟨ν,hν,μ,hμ,hs⟩ := Sion.exists_isSaddlePointOn (X:=X) (Y:=Y) (f:=f)
    hX (convex_stdSimplex ℝ _) (isCompact_stdSimplex ℝ _)
    (fun μ _ => by
      rw [comm μ]
      exact (LinearMap.continuous_of_finiteDimensional _).continuousOn.lowerSemicontinuousOn)
    (fun μ _ => by
      rw [comm μ]
      exact (LinearMap.convexOn _ (convex_stdSimplex ℝ _)).quasiconvexOn)
    (convex_stdSimplex ℝ _) hY (isCompact_stdSimplex ℝ _)
    (fun ν _ => (LinearMap.continuous_of_finiteDimensional
      (lin (fun i => lin (A i) ν))).continuousOn.upperSemicontinuousOn)
    (fun ν _ => (LinearMap.concaveOn
      (lin (fun i => lin (A i) ν)) (convex_stdSimplex ℝ _)).quasiconcaveOn)
  refine ⟨f ν μ, μ, ν, hμ.1,hμ.2,hν.1,hν.2,?_,?_⟩
  · intro j
    have h := hs (Pi.single j 1) (single_mem_stdSimplex ℝ j) μ hμ
    have single : (fun i => lin (A i) (Pi.single j 1)) = fun i => A i j := by
      funext i
      exact lin_single (A i) j
    change f ν μ ≤ lin (fun i => lin (A i) (Pi.single j 1)) μ at h
    rw [single] at h
    exact h
  · intro i
    have h := hs ν hν (Pi.single i 1) (single_mem_stdSimplex ℝ i)
    change lin (fun i => lin (A i) ν) (Pi.single i 1) ≤ f ν μ at h
    rw [lin_single] at h
    exact h

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

lemma rationalFeasibleFun {I X : Type*} [Fintype I] [Fintype X]
    (A : I → X → ℚ) (b : I → ℚ)
    (h : ∃ x : X → ℝ, ∀ i, ∑ j, (A i j : ℝ) * x j ≤ (b i : ℝ)) :
    ∃ x : X → ℚ, ∀ i, ∑ j, A i j * x j ≤ b i := by
  classical
  let e := Fintype.equivFin X
  obtain ⟨x,hx⟩ := h
  have h' : ∃ z : Fin (Fintype.card X) → ℝ, ∀ i,
      ∑ j, (A i (e.symm j) : ℝ) * z j ≤ (b i : ℝ) := by
    refine ⟨fun j => x (e.symm j), fun i => ?_⟩
    have hsum : (∑ j, (A i (e.symm j) : ℝ) * x (e.symm j)) =
        ∑ k, (A i k : ℝ) * x k := e.symm.sum_comp (fun k : X => (A i k : ℝ) * x k)
    exact hsum.le.trans (hx i)
  obtain ⟨y,hy⟩ := rationalFeasible (Fintype.card X) (fun i j => A i (e.symm j)) b h'
  refine ⟨fun j => y (e j),fun i => ?_⟩
  have hsum := e.symm.sum_comp (fun j => A i j * y (e j))
  simp only [Equiv.apply_symm_apply] at hsum
  rw [← hsum]
  exact hy i

abbrev Coordinate (I J : Type*) := I ⊕ (J ⊕ Unit)
abbrev Constraint (I J : Type*) := I ⊕ (J ⊕ (J ⊕ (I ⊕ (Bool × Bool))))

def rowPos (i : I) : Constraint I J := .inl i
def colPos (j : J) : Constraint I J := .inr (.inl j)
def colPay (j : J) : Constraint I J := .inr (.inr (.inl j))
def rowPay (i : I) : Constraint I J := .inr (.inr (.inr (.inl i)))
def sums (col neg : Bool) : Constraint I J := .inr (.inr (.inr (.inr (col,neg))))

noncomputable def coeff (A : I → J → ℚ) (r : Constraint I J) (x : Coordinate I J) : ℚ :=
  match r with
  | .inl i =>
    match x with
    | .inl k => if i=k then -1 else 0
    | _ => 0
  | .inr (.inl j) =>
    match x with
    | .inr (.inl k) => if j=k then -1 else 0
    | _ => 0
  | .inr (.inr (.inl j)) =>
    match x with
    | .inl k => -A k j
    | .inr (.inr _) => 1
    | _ => 0
  | .inr (.inr (.inr (.inl i))) =>
    match x with
    | .inr (.inl k) => A i k
    | .inr (.inr _) => -1
    | _ => 0
  | .inr (.inr (.inr (.inr (side,neg)))) =>
    match x with
    | .inl _ => if side then 0 else if neg then -1 else 1
    | .inr (.inl _) => if side then if neg then -1 else 1 else 0
    | _ => 0

def limits : Constraint I J → ℚ
  | .inr (.inr (.inr (.inr (_,neg)))) => if neg then -1 else 1
  | _ => 0

def vals (μ : I → R) (ν : J → R) (v : R) : Coordinate I J → R
  | .inl i => μ i
  | .inr (.inl j) => ν j
  | .inr (.inr _) => v

lemma rationalSaddle {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℚ) :
    ∃ (v : ℚ) (μ : I → ℚ) (ν : J → ℚ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ j, 0 ≤ ν j) ∧ (∑ j, ν j) = 1 ∧
      (∀ j, v ≤ ∑ i, μ i * A i j) ∧
      (∀ i, ∑ j, ν j * A i j ≤ v) := by
  classical
  obtain ⟨v,μ,ν,mupos,musum,nupos,nusum,hleft,hright⟩ :=
      realSaddle (fun i j => (A i j : ℝ))
  have soluble : ∃ x : Coordinate I J → ℝ, ∀ r,
      (∑ k, (coeff A r k : ℝ) * x k) ≤ (limits r : ℝ) := by
    refine ⟨vals μ ν v,?_⟩
    intro r
    rcases r with i | j | j | i | ⟨c,s⟩
    · simpa [coeff,limits,vals,Fintype.sum_sum_type,apply_ite,ite_mul,eq_comm] using mupos i
    · simpa [coeff,limits,vals,Fintype.sum_sum_type,apply_ite,ite_mul,eq_comm] using nupos j
    · have h : -(∑ i, μ i * (A i j : ℝ)) + v ≤ 0 := by linarith [hleft j]
      simpa [coeff,limits,vals,Fintype.sum_sum_type,mul_comm,Finset.sum_neg_distrib] using h
    · have h : (∑ j, ν j * (A i j : ℝ)) + -v ≤ 0 := by linarith [hright i]
      simpa [coeff,limits,vals,Fintype.sum_sum_type,mul_comm] using h
    · cases c <;> cases s <;> simp [coeff,limits,vals,Fintype.sum_sum_type,Finset.sum_neg_distrib,musum,nusum]
  obtain ⟨x,hx⟩ := rationalFeasibleFun (coeff A) limits soluble
  let μ' : I → ℚ := fun i => x (.inl i)
  let ν' : J → ℚ := fun j => x (.inr (.inl j))
  let v' : ℚ := x (.inr (.inr ()))
  have hp : ∀ i, 0 ≤ μ' i := by
    intro i
    simpa [μ',coeff,limits,rowPos,Fintype.sum_sum_type,ite_mul,eq_comm] using hx (rowPos i)
  have hn : ∀ j, 0 ≤ ν' j := by
    intro j
    simpa [ν',coeff,limits,colPos,Fintype.sum_sum_type,ite_mul,eq_comm] using hx (colPos j)
  have mp : (∑ i, μ' i) = 1 := by
    have upper := hx (sums false false)
    have lower := hx (sums false true)
    simp [sums,coeff,limits,Fintype.sum_sum_type,Finset.sum_neg_distrib] at upper lower
    dsimp [μ']
    linarith
  have np : (∑ j, ν' j) = 1 := by
    have upper := hx (sums true false)
    have lower := hx (sums true true)
    simp [sums,coeff,limits,Fintype.sum_sum_type,Finset.sum_neg_distrib] at upper lower
    dsimp [ν']
    linarith
  refine ⟨v',μ',ν',hp,mp,hn,np,?_,?_⟩
  · intro j
    have raw := hx (colPay j)
    have h : -(∑ i, μ' i * A i j) + v' ≤ 0 := by
      simpa [coeff,limits,colPay,Fintype.sum_sum_type,Finset.sum_neg_distrib,mul_comm,μ',v'] using raw
    linarith
  · intro i
    have raw := hx (rowPay i)
    have h : (∑ j, ν' j * A i j) - v' ≤ 0 := by
      simpa [coeff,limits,rowPay,Fintype.sum_sum_type,sub_eq_add_neg,mul_comm,ν',v'] using raw
    linarith

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

variable {A B : Type*} {a : B → ℕ}

lemma fixed_univ {α : Type*} (a b : Fintype α) :
    @Finset.univ α a = @Finset.univ α b := by
  cases (Subsingleton.elim a b : a=b)
  rfl

abbrev Fiber (z : A → B) (b : B) := {i : A // z i = b}

noncomputable def frequency {A B : Type*} [Fintype A] (z : A → B) (b : B) : ℕ :=
  Fintype.card (Fiber z b)

lemma frequency_sum {A B : Type*} [Fintype A] [Fintype B] (z : A → B) :
    ∑ b, frequency z b = Fintype.card A := by
  classical
  unfold frequency
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv z)

abbrev Slots (a : B → ℕ) := Σ b : B, Fin (a b)

abbrev Shape (A : Type*) {B : Type*} [Fintype A] (a : B → ℕ) :=
  {z : A → B // ∀ b, frequency z b = a b}

def slotFiber (a : B → ℕ) (b : B) : Fiber (fun s : Slots a => s.1) b ≃ Fin (a b) where
  toFun s := s.property ▸ s.1.2
  invFun k := ⟨⟨b,k⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨c,k⟩,h⟩
    change c = b at h
    subst c
    rfl
  right_inv _ := rfl

def label (e : A ≃ Slots a) : A → B := fun i => (e i).1

def fiberOfSlots (e : A ≃ Slots a) (b : B) : Fiber (label e) b ≃ Fin (a b) :=
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (slotFiber a b)

noncomputable def shapeLabel [Fintype A] (e : A ≃ Slots a) : Shape A a :=
  ⟨label e, fun b => by
    simpa only [frequency,Fintype.card_fin] using Fintype.card_congr (fiberOfSlots e b)⟩

def packSlots [Fintype A] (z : Shape A a) (choices : ∀ b, Fiber z.val b ≃ Fin (a b)) : A ≃ Slots a :=
  (Equiv.sigmaFiberEquiv z.val).symm.trans (Equiv.sigmaCongrRight choices)

lemma fiberOfSlots_pack [Fintype A] (z : Shape A a)
    (choices : ∀ b, Fiber z.val b ≃ Fin (a b)) (b : B) :
    fiberOfSlots (packSlots z choices) b = choices b := by
  ext i
  rcases i with ⟨i,h⟩
  change z.val i = b at h
  subst b
  rfl

noncomputable def splitSlots {A B : Type*} [Fintype A] (a : B → ℕ) :
    (A ≃ Slots a) ≃ (Σ z : Shape A a, ∀ b, Fiber z.val b ≃ Fin (a b)) where
  toFun e := ⟨shapeLabel e, fiberOfSlots e⟩
  invFun p := packSlots p.1 p.2
  left_inv := by
    intro e
    apply Equiv.ext
    intro i
    have h : packSlots (shapeLabel e) (fiberOfSlots e) i =
        ⟨(e i).1,(e i).2⟩ := rfl
    exact h
  right_inv := by
    rintro ⟨z,p⟩
    have h : shapeLabel (packSlots z p) = z := rfl
    apply Sigma.ext h
    exact heq_of_eq (funext (fiberOfSlots_pack z p))

lemma shape_nonempty {A B : Type*} [Fintype A] [Fintype B] (a : B → ℕ)
    (size : ∑ b, a b = Fintype.card A) : Nonempty (Shape A a) := by
  classical
  have cards : Fintype.card A = Fintype.card (Slots a) := by simpa using size.symm
  exact ⟨shapeLabel (Fintype.equivOfCardEq cards)⟩

lemma card_shape_mul {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (a : B → ℕ)
    (size : ∑ b, a b = Fintype.card A) :
    Fintype.card (Shape A a) * (∏ b, (a b).factorial) = (Fintype.card A).factorial := by
  classical
  have cards : Fintype.card A = Fintype.card (Slots a) := by simpa using size.symm
  let base := Fintype.equivOfCardEq cards
  have left : Fintype.card (A ≃ Slots a) = (Fintype.card A).factorial :=
    (Fintype.card_congr (Equiv.equivCongr (Equiv.refl A) base.symm)).trans (Fintype.card_perm)
  have right : Fintype.card (Σ z : Shape A a, ∀ b, Fiber z.val b ≃ Fin (a b)) =
      Fintype.card (Shape A a) * ∏ b, (a b).factorial := by
    rw [Fintype.card_sigma]
    have each (z : Shape A a) :
        Fintype.card (∀ b, Fiber z.val b ≃ Fin (a b)) = ∏ b, (a b).factorial := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro b _
      have equal : Fintype.card (Fiber z.val b) = Fintype.card (Fin (a b)) := by
        simpa only [Fintype.card_fin, frequency] using z.property b
      let e := Fintype.equivOfCardEq equal
      rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)),Fintype.card_perm,Fintype.card_fin]
    simpa only [each,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  rw [← right, ← Fintype.card_congr (splitSlots (A:=A) a), left]

lemma card_shape {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] (a : B → ℕ)
    (size : ∑ b, a b = Fintype.card A) :
    Fintype.card (Shape A a) = (Fintype.card A).factorial / (∏ b, (a b).factorial) := by
  classical
  have positive : 0 < ∏ b, (a b).factorial := Finset.prod_pos fun b _ => Nat.factorial_pos _
  rw [← card_shape_mul a size, Nat.mul_div_cancel _ positive]

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

variable {A P C : Type*} [Fintype A]

noncomputable def entry (pat : A → P) (z : A → C) (u : P) (c : C) :=
  frequency (fun j : Fiber pat u => z j.val) c

lemma entry_row [Fintype C] (pat : A → P) (z : A → C) (u : P) :
    ∑ c, entry pat z u c = frequency pat u :=
  frequency_sum (fun j : Fiber pat u => z j.val)

def flipFiber (pat : A → P) (z : A → C) (u : P) (c : C) :
    Fiber (fun j : Fiber pat u => z j.val) c ≃
      Fiber (fun j : Fiber z c => pat j.val) u where
  toFun j := ⟨⟨j.val.val, j.property⟩, j.val.property⟩
  invFun j := ⟨⟨j.val.val, j.property⟩, j.val.property⟩
  left_inv j := rfl
  right_inv j := rfl

lemma entry_swap (pat : A → P) (z : A → C) (u : P) (c : C) :
    entry pat z u c = entry z pat c u :=
  Fintype.card_congr (flipFiber pat z u c)

lemma entry_col [Fintype P] (pat : A → P) (z : A → C) (c : C) :
    ∑ u, entry pat z u c = frequency z c := by
  calc
    _ = ∑ u, entry z pat c u := Finset.sum_congr rfl (fun u _ => entry_swap pat z u c)
    _ = _ := entry_row z pat c

lemma entry_le (pat : A → P) (z : A → C) (u : P) (c : C) :
    entry pat z u c ≤ Fintype.card A := by
  unfold entry frequency
  exact Fintype.card_le_of_injective
      (fun j : Fiber (fun j : Fiber pat u => z j.val) c => j.val.val)
      (fun _ _ eq => Subtype.ext (Subtype.ext eq))

abbrev Writes (pat : A → P) (M : P → C → ℕ) :=
  {z : A → C // ∀ u c, entry pat z u c = M u c}

def siteColor (pat : A → P) (M : P → C → ℕ)
    (z : ∀ u : P, Shape (Fiber pat u) (M u)) (j : A) : C :=
  (z (pat j)).val ⟨j,rfl⟩

lemma siteColor_on (pat : A → P) (M : P → C → ℕ)
    (z : ∀ u : P, Shape (Fiber pat u) (M u)) (u : P) :
    (fun j : Fiber pat u => siteColor pat M z j.val) = (z u).val := by
  funext j
  rcases j with ⟨j,hj⟩
  change pat j = u at hj
  subst u
  rfl

noncomputable def writesSplit (pat : A → P) (M : P → C → ℕ) :
    Writes pat M ≃ (∀ u : P, Shape (Fiber pat u) (M u)) where
  toFun z u := ⟨fun j => z.val j.val, z.property u⟩
  invFun z := ⟨siteColor pat M z, fun u c => by
    change frequency (fun j : Fiber pat u => siteColor pat M z j.val) c = M u c
    rw [siteColor_on]
    exact (z u).property c⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by funext u; apply Subtype.ext; exact siteColor_on _ _ z u

set_option maxHeartbeats 800000 in
lemma card_writes [DecidableEq A] [Fintype C] [Fintype P] (pat : A → P) (M : P → C → ℕ)
    (row : ∀ u, ∑ c, M u c = frequency pat u) :
    Fintype.card (Writes pat M) =
      ∏ u, (frequency pat u).factorial / (∏ c, (M u c).factorial) := by
  classical
  rw [Fintype.card_congr (writesSplit pat M), Fintype.card_pi]
  exact Finset.prod_congr rfl fun u _ => card_shape (M u) (row u)

variable {d : Nat}

def agreementFiber (pat : A → Fin d → C) (z : A → C)
    (g : Equiv.Perm C) (i : Fin d) (u : Fin d → C) :
    Fiber (fun j : {j : A // pat j i = g (z j)} => pat j.val) u ≃
      Fiber (fun j : Fiber pat u => z j.val) (g.symm (u i)) where
  toFun j := ⟨⟨j.val.val,j.property⟩,by
    have e := congrFun j.property i
    apply g.injective
    rw [Equiv.apply_symm_apply,← e]
    exact j.val.property.symm⟩
  invFun j := ⟨⟨j.val.val,by
    have e := congrFun j.val.property i
    have v := congrArg g j.property
    rw [Equiv.apply_symm_apply] at v
    exact e.trans v.symm⟩, j.val.property⟩
  left_inv j := Subtype.ext (Subtype.ext rfl)
  right_inv j := Subtype.ext (Subtype.ext rfl)

lemma agreement_sum [Fintype C] (pat : A → Fin d → C) (z : A → C)
    (g : Equiv.Perm C) (i : Fin d) :
    agree (fun j => pat j i) ((g : C → C) ∘ z) = ∑ u, entry pat z u (g.symm (u i)) := by
  classical
  calc
    agree (fun j => pat j i) ((g : C → C) ∘ z) =
        Fintype.card {j : A // pat j i = g (z j)} := by
          simp [agree,Fintype.card_subtype,Function.comp_apply]
    _ = ∑ u, frequency (fun j : {j : A // pat j i = g (z j)} => pat j.val) u :=
      (frequency_sum _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      unfold frequency entry
      have equal := Fintype.card_congr (agreementFiber pat z g i u)
      convert equal using 1 <;>
        exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

lemma completion_signal [Fintype C] (pat : A → Fin d → C) {z : A → C}
    (hz : Function.Surjective z) (B : ℚ) (i : Fin d) :
    score B (completeFor z) (fun j => pat j i) =
      ∑ g : Equiv.Perm C, B^(∑ u, entry pat z u (g (u i))) := by
  classical
  rw [score_complete hz]
  calc
    _ = ∑ g : Equiv.Perm C, B^(∑ u, entry pat z u (g.symm (u i))) :=
      Finset.sum_congr rfl (fun g _ => congrArg (HPow.hPow B) (agreement_sum pat z g i))
    _ = _ := Equiv.sum_comp (Equiv.inv (Equiv.Perm C))
      (fun g : Equiv.Perm C => B^(∑ u, entry pat z u (g (u i))))

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

abbrev MatrixCounts (n : ℕ) (R C : Type*) := R → C → Fin (n+1)

variable {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]

noncomputable def actual (pat : Fin n → R) (z : Fin n → C) : MatrixCounts n R C :=
  fun u c => ⟨entry pat z u c, by
    apply Nat.lt_succ_of_le
    simpa using entry_le pat z u c⟩

def matching (h : R → ℕ) (a : C → ℕ) (M : MatrixCounts n R C) : Prop :=
  (∀ u, (∑ c, (M u c).val) = h u) ∧ (∀ c, (∑ u, (M u c).val) = a c)

lemma actual_matching (pat : Fin n → R) (z : Fin n → C) :
    matching (frequency pat) (frequency z) (actual pat z) :=
  ⟨entry_row pat z, entry_col pat z⟩

noncomputable def acceptedTables (h : R → ℕ) (a : C → ℕ)
    (good : MatrixCounts n R C → Prop) : Finset (MatrixCounts n R C) :=
  Finset.univ.filter (fun M => matching h a M ∧ good M)

noncomputable def ways (h : R → ℕ) (M : MatrixCounts n R C) : ℕ :=
  ∏ u, (h u).factorial / (∏ c, (M u c).val.factorial)

noncomputable def eventEquiv (pat : Fin n → R) (a : C → ℕ)
    (good : MatrixCounts n R C → Prop) :
    {z : Shape (Fin n) a // good (actual pat z.val)} ≃
      (Σ M : ↥(acceptedTables (frequency pat) a good), Writes pat (fun u c => (M.val u c).val)) where
  toFun z := ⟨⟨actual pat z.val.val, by
    simp only [acceptedTables, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨entry_row pat z.val.val,fun c => (entry_col pat z.val.val c).trans (z.val.property c)⟩,z.property⟩⟩,
    ⟨z.val.val, fun _ _ => rfl⟩⟩
  invFun x := by
    have belongs := (Finset.mem_filter.mp x.1.property).2
    have belongs' : matching (frequency pat) a x.1.val ∧ good x.1.val := belongs
    have eq : actual pat x.2.val = x.1.val := by
      funext u c
      exact Fin.ext (x.2.property u c)
    refine ⟨⟨x.2.val,?_⟩,?_⟩
    · intro c
      rw [← entry_col pat x.2.val c]
      exact (Finset.sum_congr rfl fun u _ => x.2.property u c).trans (belongs'.1.2 c)
    · simpa only [eq] using belongs'.2
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv x := by
    rcases x with ⟨M,z⟩
    have eq : actual pat z.val = M.val := by
      funext u c
      exact Fin.ext (z.property u c)
    have glue : ∀ p q : (Σ N : ↥(acceptedTables (frequency pat) a good),
        Writes pat (fun u c => (N.val u c).val)),
        p.fst = q.fst → p.snd.val = q.snd.val → p = q := by
      rintro ⟨N,f⟩ ⟨N',f'⟩ e h
      cases e
      cases (Subtype.ext h : f = f')
      rfl
    apply glue
    · exact Subtype.ext eq
    · rfl

lemma event_card (pat : Fin n → R) (a : C → ℕ)
    (good : MatrixCounts n R C → Prop) :
    Fintype.card {z : Shape (Fin n) a // good (actual pat z.val)} =
      ∑ M ∈ acceptedTables (frequency pat) a good, ways (frequency pat) M := by
  classical
  rw [Fintype.card_congr (eventEquiv pat a good), Fintype.card_sigma]
  calc
    _ = ∑ M : ↥(acceptedTables (frequency pat) a good), ways (frequency pat) M.val := by
      apply Finset.sum_congr rfl
      intro M _
      have membership : matching (frequency pat) a M.val ∧ good M.val :=
        (Finset.mem_filter.mp M.property).2
      exact card_writes pat (fun u c => (M.val u c).val) membership.1.1
    _ = _ := Finset.sum_coe_sort _ _

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

variable {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]

def transpose (M : MatrixCounts n R C) : MatrixCounts n C R :=
  fun c u => M u c

lemma transpose_transpose (M : MatrixCounts n R C) :
    transpose (transpose M) = M :=
  rfl

lemma transpose_actual (pat : Fin n → R) (z : Fin n → C) :
    transpose (actual pat z) = actual z pat := by
  funext c u
  exact Fin.ext (entry_swap pat z u c)

lemma transpose_matching {h : R → ℕ} {a : C → ℕ} {M : MatrixCounts n R C}
    (fit : matching h a M) : matching a h (transpose M) :=
  ⟨fit.2,fit.1⟩

lemma ways_mul (h : R → ℕ) (M : MatrixCounts n R C)
    (row : ∀ u, ∑ c, (M u c).val = h u) :
    ways h M * (∏ u, ∏ c, (M u c).val.factorial) = ∏ u, (h u).factorial := by
  classical
  unfold ways
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro u _
  have h := Nat.multinomial_spec (Finset.univ : Finset C) (fun c => (M u c).val)
  rw [row u] at h
  simpa [Nat.multinomial,mul_comm,row u] using h

lemma ways_ratio (h : R → ℕ) (a : C → ℕ) (M : MatrixCounts n R C)
    (hsum : ∑ u, h u = n) (asum : ∑ c, a c = n) (fit : matching h a M) :
    (ways h M : ℚ) / (Fintype.card (Shape (Fin n) a) : ℚ) =
      (ways a (transpose M) : ℚ) / (Fintype.card (Shape (Fin n) h) : ℚ) := by
  classical
  have ha : ∑ c, a c = Fintype.card (Fin n) := by simpa using asum
  have hh : ∑ u, h u = Fintype.card (Fin n) := by simpa using hsum
  haveI := shape_nonempty (A := Fin n) a ha
  haveI := shape_nonempty (A := Fin n) h hh
  have ca : 0 < (Fintype.card (Shape (Fin n) a) : ℚ) := by exact_mod_cast Fintype.card_pos
  have ch : 0 < (Fintype.card (Shape (Fin n) h) : ℚ) := by exact_mod_cast Fintype.card_pos
  apply (div_eq_div_iff (ne_of_gt ca) (ne_of_gt ch)).mpr
  have x := ways_mul h M fit.1
  have y := ways_mul a (transpose M) (transpose_matching fit).1
  change ways a (transpose M) * (∏ c, ∏ u, (M u c).val.factorial) = _ at y
  rw [Finset.prod_comm] at y
  have hx := card_shape_mul (A:=Fin n) h hh
  have hy := card_shape_mul (A:=Fin n) a ha
  let prodM := ∏ u, ∏ c, (M u c).val.factorial
  have prodPos : 0 < prodM := Finset.prod_pos fun u _ => Finset.prod_pos fun c _ => Nat.factorial_pos _
  have eq : ways h M * Fintype.card (Shape (Fin n) h) =
      ways a (transpose M) * Fintype.card (Shape (Fin n) a) := by
    apply Nat.eq_of_mul_eq_mul_right prodPos
    calc
      _ = Fintype.card (Shape (Fin n) h) * (ways h M * prodM) := by ac_rfl
      _ = (Fintype.card (Fin n)).factorial := by rw [x,hx]
      _ = Fintype.card (Shape (Fin n) a) * (ways a (transpose M) * prodM) := by rw [y,hy]
      _ = _ := by ac_rfl
  exact_mod_cast eq

noncomputable def uniformEvent (pat : Fin n → R) (a : C → ℕ)
    (good : MatrixCounts n R C → Prop) : ℚ :=
  (∑ z : Shape (Fin n) a, ind (good (actual pat z.val))) /
    (Fintype.card (Shape (Fin n) a) : ℚ)

lemma uniformEvent_bounds (pat : Fin n → R) (a : C → ℕ)
    (good : MatrixCounts n R C → Prop) (h : Nonempty (Shape (Fin n) a)) :
    0 ≤ uniformEvent pat a good ∧ uniformEvent pat a good ≤ 1 := by
  classical
  letI := h
  unfold uniformEvent
  have den : 0 < (Fintype.card (Shape (Fin n) a) : ℚ) := by
    exact_mod_cast Fintype.card_pos
  constructor
  · apply div_nonneg _ den.le
    exact Finset.sum_nonneg fun _ _ => by unfold ind; split <;> norm_num
  · apply (div_le_iff₀ den).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _ : Shape (Fin n) a, (1 : ℚ) :=
        Finset.sum_le_sum (fun z _ => ind_le_one (good (actual pat z.val)))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

lemma uniformEvent_ways (pat : Fin n → R) (a : C → ℕ) (good : MatrixCounts n R C → Prop) :
    uniformEvent pat a good =
      ((∑ M ∈ acceptedTables (frequency pat) a good, ways (frequency pat) M : ℕ) : ℚ) /
         (Fintype.card (Shape (Fin n) a) : ℚ) := by
  unfold uniformEvent
  rw [ind_sum_card, ← Fintype.card_subtype]
  rw [event_card]

lemma both_uniform (pat : Fin n → R) (z : Fin n → C)
    (good : MatrixCounts n R C → Prop) :
    uniformEvent pat (frequency z) good =
      uniformEvent z (frequency pat) (fun M => good (transpose M)) := by
  classical
  rw [uniformEvent_ways,uniformEvent_ways]
  push_cast
  simp only [Finset.sum_div]
  refine Finset.sum_bij (fun M _ => transpose M) ?_ ?_ ?_ ?_
  · intro M hm
    simp only [acceptedTables,Finset.mem_filter,Finset.mem_univ,true_and] at hm ⊢
    exact ⟨transpose_matching hm.1,hm.2⟩
  · intro M hM M' hM' h
    exact congrArg transpose h
  · intro M hm
    refine ⟨transpose M,?_,rfl⟩
    simp only [acceptedTables,Finset.mem_filter,Finset.mem_univ,true_and] at hm ⊢
    exact ⟨transpose_matching hm.1,hm.2⟩
  · intro M hM
    have fit : matching (frequency pat) (frequency z) M := ((Finset.mem_filter.mp hM).2).1
    apply ways_ratio
    · simpa using frequency_sum pat
    · simpa using frequency_sum z
    · exact fit

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

open Finset

lemma compressStrategy {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : I → J → ℚ) (nonneg : ∀ i j, 0 ≤ A i j) (v : ℚ)
    (initial : I → ℚ) (hi : ∀ i, 0 ≤ initial i) (mass : ∑ i, initial i = 1)
    (pay : ∀ j, v ≤ ∑ i, initial i * A i j) :
    ∃ μ : I → ℚ, (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ j, v ≤ ∑ i, μ i * A i j) ∧
      (univ.filter (fun i => 0 < μ i)).card ≤ Fintype.card J := by
  classical
  by_cases vp : 0 < v
  swap
  · let i := Classical.arbitrary I
    refine ⟨fun j => if j=i then 1 else 0, by intro j; by_cases eq : j=i <;> simp [eq], by simp, ?_,?_⟩
    · intro j
      simpa [ite_mul] using (le_trans (le_of_not_gt vp) (nonneg i j))
    · have h : (univ.filter (fun j : I => 0 < (if j=i then (1:ℚ) else 0))) = {i} := by
        ext j
        by_cases eq : j=i <;> simp [eq]
      rw [h,card_singleton]
      exact Fintype.card_pos
  let good (n : ℕ) : Prop := ∃ μ : I → ℚ,
    (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
    (∀ j, v ≤ ∑ i, μ i * A i j) ∧ (univ.filter (fun i => 0 < μ i)).card = n
  have ex : ∃ n, good n := ⟨_,initial,hi,mass,pay,rfl⟩
  obtain ⟨μ,hμ,μmass,μpay,hmin⟩ := Nat.find_spec ex
  let s := univ.filter (fun i => 0 < μ i)
  have zero (i : I) (out : i ∉ s) : μ i = 0 :=
    le_antisymm (le_of_not_gt (by simpa [s] using out)) (hμ i)
  by_cases small : s.card ≤ Fintype.card J
  · exact ⟨μ,hμ,μmass,μpay,small⟩
  have nli : ¬LinearIndepOn ℚ A s := by
    intro li
    have h := li.fintype_card_le_finrank
    have h' : s.card ≤ Fintype.card J := by simpa [Module.finrank_pi] using h
    exact small h'
  rw [linearIndepOn_finset_iff] at nli
  push Not at nli
  obtain ⟨g,hg,i,his,gi⟩ := nli
  have relation : ∃ c : I → ℚ,
      (∑ i ∈ s, c i • A i) = 0 ∧ (∑ i ∈ s, c i) ≤ 0 ∧ ∃ i ∈ s, c i ≠ 0 := by
    by_cases h : (∑ i ∈ s, g i) ≤ 0
    · exact ⟨g,hg,h,i,his,gi⟩
    refine ⟨fun i => -g i, ?_, ?_, i,his, by simpa using gi⟩
    · simpa only [neg_smul,Finset.sum_neg_distrib,hg,neg_zero]
    · simpa only [Finset.sum_neg_distrib,neg_nonpos] using (le_of_lt (lt_of_not_ge h))
  obtain ⟨c,hc,cmass,k,hks,hcnz⟩ := relation
  let down := s.filter (fun i => c i < 0)
  have candidates : down.Nonempty := by
    by_contra no
    have nonneg : ∀ i ∈ s, 0 ≤ c i := by
      intro i hs
      exact le_of_not_gt fun h => no ⟨i,mem_filter.mpr ⟨hs,h⟩⟩
    have pos := Finset.sum_pos' nonneg ⟨k,hks,lt_of_le_of_ne (nonneg k hks) (Ne.symm hcnz)⟩
    exact (not_lt_of_ge cmass) pos
  obtain ⟨i,hi,minRatio⟩ := down.exists_min_image (fun i => μ i / (-c i)) candidates
  have his' : i ∈ s := (mem_filter.mp hi).1
  have hci : c i < 0 := (mem_filter.mp hi).2
  let τ := μ i / (-c i)
  have τpos : 0 < τ := div_pos (by simpa [s] using his') (neg_pos.mpr hci)
  let w (k : I) : ℚ := if k ∈ s then μ k + τ*c k else 0
  have wzero : w i = 0 := by
    simp only [w,if_pos his',τ]
    have z : c i ≠ 0 := hci.ne
    field_simp
    ring
  have wpos (k : I) : 0 ≤ w k := by
    by_cases ks : k ∈ s
    · rw [show w k = μ k + τ*c k by simp [w,ks]]
      by_cases ck : 0 ≤ c k
      · exact add_nonneg (hμ k) (mul_nonneg τpos.le ck)
      · have h := minRatio k (mem_filter.mpr ⟨ks,lt_of_not_ge ck⟩)
        have le : τ * (-c k) ≤ μ k := (le_div_iff₀ (neg_pos.mpr (lt_of_not_ge ck))).mp h
        linarith
    · simp [w,ks]
  have extend_sum (f : I → ℚ) (hf : ∀ k, k ∉ s → f k = 0) :
      ∑ k, f k = ∑ k ∈ s, f k := (Finset.sum_subset (subset_univ _) fun k _ hk => hf k hk).symm
  have outside (k : I) (hk : k ∉ s) : w k = 0 := by simp [w,hk]
  let tot := ∑ k, w k
  have mass_le : tot ≤ 1 := by
    unfold tot
    rw [extend_sum w outside]
    calc
      _ = (∑ k ∈ s, μ k) + τ*(∑ k ∈ s, c k) := by
        simp [w,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ 1 := by
        rw [← extend_sum μ zero,μmass]
        linarith [mul_nonpos_of_nonneg_of_nonpos τpos.le cmass]
  have wpay (j : J) : ∑ k, w k * A k j = ∑ k, μ k * A k j := by
    rw [extend_sum (fun k => w k * A k j) (by intro k hk; simp [outside k hk]),
        extend_sum (fun k => μ k * A k j) (by intro k hk; simp [zero k hk])]
    have zeroPay : ∑ k ∈ s, c k * A k j = 0 := by
      have ev := congrFun hc j
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ev
    simp [w,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,zeroPay]
  have positive : 0 < tot := by
    by_contra! h
    have eq : ∑ k, w k = 0 := le_antisymm h (Finset.sum_nonneg fun k _ => wpos k)
    have allz : ∀ k, w k = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => wpos k).mp eq k (mem_univ _)
    let j := Classical.arbitrary J
    have contra := μpay j
    rw [← wpay j] at contra
    simp [allz] at contra
    exact (not_lt_of_ge contra) vp
  let μ' (k : I) := w k / tot
  have newPay (j : J) : v ≤ ∑ k, μ' k * A k j := by
    simp only [μ',div_mul_eq_mul_div,← Finset.sum_div,wpay]
    apply (le_div_iff₀ positive).mpr
    exact (mul_le_of_le_one_right vp.le mass_le).trans (μpay j)
  have newMass : ∑ k, μ' k = 1 := by
    simp only [μ',← Finset.sum_div]
    exact div_self positive.ne'
  have less : (univ.filter (fun k => 0 < μ' k)).card < s.card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro k hk
      by_contra ks
      have pos := (mem_filter.mp hk).2
      simp [μ',outside k ks] at pos
    · intro e
      have h : i ∈ univ.filter (fun k => 0 < μ' k) := e ▸ his'
      simpa [μ',wzero] using (mem_filter.mp h).2
  exact (Nat.find_min ex (show (univ.filter (fun k => 0 < μ' k)).card < Nat.find ex by
    rw [← hmin]; exact less) ⟨μ',fun k => div_nonneg (wpos k) positive.le,newMass,newPay,rfl⟩).elim

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

lemma rationalCoins {A : Type*} [Fintype A] (μ : A → ℚ)
    (positive : ∀ a, 0 ≤ μ a) (total : ∑ a, μ a = 1) :
    ∃ S : ℕ, 0 < S ∧ ∃ sample : Fin S → A, ∀ p : A → Prop,
      (∑ a, μ a * ind (p a)) * (S : ℚ) =
        (((Finset.univ : Finset (Fin S)).filter (fun s => p (sample s))).card : ℚ) := by
  classical
  let D := ∏ a, (μ a).den
  have Dpos : 0 < D := Finset.prod_pos fun a _ => (μ a).den_pos
  let k (a : A) := (μ a).num.toNat * (D / (μ a).den)
  have castCount (a : A) : (k a : ℚ) = μ a * (D : ℚ) := by
    have dvd : (μ a).den ∣ D := Finset.dvd_prod_of_mem (fun z => (μ z).den) (Finset.mem_univ a)
    have eqN : ((D / (μ a).den : ℕ) : ℚ) * ((μ a).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel dvd
    have eqI : ((μ a).num.toNat : ℚ) = ((μ a).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (positive a))
    have nz : ((μ a).den : ℚ) ≠ 0 := by exact_mod_cast (μ a).den_ne_zero
    calc
      (k a : ℚ) = ((μ a).num : ℚ) * ((D / (μ a).den : ℕ) : ℚ) := by simp [k,eqI]
      _ = (((μ a).num : ℚ) / (μ a).den) *
          (((D / (μ a).den : ℕ) : ℚ) * ((μ a).den : ℚ)) := by field_simp
      _ = _ := by rw [Rat.num_div_den,eqN]
  have natMass : ∑ a, k a = D := by
    have eq : ((∑ a, k a : ℕ) : ℚ) = (D : ℚ) := by
      push_cast
      simp_rw [castCount]
      rw [← Finset.sum_mul,total,one_mul]
    exact_mod_cast eq
  obtain ⟨label⟩ := shape_nonempty (A:=Fin D) k (by simpa using natMass)
  refine ⟨D,Dpos,label.val,?_⟩
  intro p
  rw [← ind_sum_card]
  have distributed := (Equiv.sigmaFiberEquiv label.val).sum_comp
    (fun i : Fin D => ind (p (label.val i)))
  have count : (∑ a, (k a : ℚ) * ind (p a)) = ∑ i : Fin D, ind (p (label.val i)) := by
    rw [← distributed,Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = (frequency label.val a : ℚ) * ind (p a) := by rw [label.property a]
      _ = ∑ i : Fiber label.val a, ind (p (label.val i.val)) := by
        symm
        calc
          _ = ∑ _ : Fiber label.val a, ind (p a) :=
            Finset.sum_congr rfl fun i _ => by rw [i.property]
          _ = _ := by
            change _ = (Fintype.card (Fiber label.val a) : ℚ) * ind (p a)
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← count,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [castCount]
  ring

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

variable {W : Type*}

lemma run_succ (d : ℕ) (ask : History W → W) (ans : History W → W → ℚ) :
    run (d+1) ask ans = record ask ans (run d ask ans) := by
  simp [run,List.range_succ,List.foldl_append]

lemma run_length (d : ℕ) (ask : History W → W) (ans : History W → W → ℚ) :
    (run d ask ans).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [run_succ]; simp [record,ih]

lemma run_member (d : ℕ) (ask : History W → W) (ans : History W → W → ℚ)
    (item : W × ℚ) :
    item ∈ run d ask ans ↔ ∃ i < d,
      item = (ask (run i ask ans), ans (run i ask ans) (ask (run i ask ans))) := by
  induction d with
  | zero => simp [run]
  | succ d ih =>
    rw [run_succ]
    simp only [record,List.mem_append,List.mem_singleton,ih]
    constructor
    · rintro (⟨i,hi,he⟩ | he)
      · exact ⟨i,by omega,he⟩
      · exact ⟨d,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Or.inl ⟨i,h,he⟩
      · exact Or.inr he

noncomputable def detects (e : ℚ) (hist : History W) : Bool :=
  decide (∃ item ∈ hist, e < item.2)

noncomputable def schedule [Nonempty W] {d : ℕ} (queries : Fin d → W) (hist : History W) : W :=
  if h : hist.length < d then queries ⟨hist.length,h⟩ else Classical.arbitrary W

lemma schedule_run [Nonempty W] {d : ℕ} (queries : Fin d → W)
    (ans : History W → W → ℚ) (i : Fin d) :
    schedule queries (run i.val (schedule queries) ans) = queries i := by
  unfold schedule
  rw [dif_pos (by simp [run_length,i.isLt])]
  congr 1
  apply Fin.ext
  exact run_length i.val (schedule queries) ans

lemma detects_signal [Nonempty W] {d : ℕ} (queries : Fin d → W)
    (ans : History W → W → ℚ) (σ : W → ℚ) (e : ℚ)
    (legal : ∀ hist x, |ans hist x - σ x| ≤ e)
    (signal : ∃ i, 2*e < σ (queries i)) :
    detects e (run d (schedule queries) ans) = true := by
  classical
  obtain ⟨i,h⟩ := signal
  let hist := run i.val (schedule queries) ans
  have asked : schedule queries hist = queries i := schedule_run queries ans i
  have answer : e < ans hist (queries i) := by
    have ll := (abs_le.mp (legal hist (queries i))).1
    linarith
  apply decide_eq_true
  refine ⟨(queries i,ans hist (queries i)), ?_, answer⟩
  apply (run_member _ _ _ _).mpr
  refine ⟨i.val,i.isLt,?_⟩
  change (queries i,ans hist (queries i)) =
    (schedule queries hist,ans hist (schedule queries hist))
  rw [asked]

lemma detects_no_signal (d : ℕ) (ask : History W → W)
    (ans : History W → W → ℚ) (e : ℚ) (low : ∀ hist x, ans hist x ≤ e) :
    detects e (run d ask ans) = false := by
  classical
  apply decide_eq_false
  rintro ⟨item,hm,high⟩
  obtain ⟨i,_,rfl⟩ := (run_member _ _ _ _).mp hm
  exact (not_lt_of_ge (low _ _)) high

lemma baseline_signal (d : ℕ) (ask : History W → W) (σ : W → ℚ) (e : ℚ) :
    hit σ e (run d ask (fun _ _ => e)) ↔
      ∃ i : Fin d, 2*e < σ (ask (run i.val ask (fun _ _ => e))) := by
  constructor
  · rintro ⟨item,hm,high⟩
    obtain ⟨i,hi,rfl⟩ := (run_member _ _ _ _).mp hm
    exact ⟨⟨i,hi⟩,high⟩
  · rintro ⟨i,high⟩
    refine ⟨(ask (run i.val ask (fun _ _ => e)),e),?_,high⟩
    exact (run_member _ _ _ _).mpr ⟨i.val,i.isLt,rfl⟩

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

abbrev Pattern (q d : ℕ) := Fin d → Fin q
abbrev Row (n q d : ℕ) := Pattern q d → Fin (n+1)
abbrev Column (n q : ℕ) := Fin q → Fin (n+1)

noncomputable def profile {n : ℕ} {A : Type*} (x : Fin n → A) (c : A) : Fin (n+1) :=
  ⟨frequency x c, Nat.lt_succ_of_le (by
    unfold frequency
    simpa using Fintype.card_le_of_injective
      (fun i : Fiber x c => i.val) Subtype.val_injective)⟩

noncomputable def rows (n q d : ℕ) : Finset (Row n q d) :=
  Finset.univ.filter (fun h => (∑ u, (h u).val) = n)

noncomputable def cols (n q : ℕ) : Finset (Column n q) :=
  Finset.univ.filter (fun a => Monotone a ∧ (∀ c, 0 < (a c).val) ∧ (∑ c, (a c).val) = n)

lemma row_profile {n q d : ℕ} (pat : Fin n → Pattern q d) :
    profile pat ∈ rows n q d := by
  simpa [rows,profile] using frequency_sum pat

lemma rows_nonempty {n q d : ℕ} (hq : 0 < q) : (rows n q d).Nonempty :=
  ⟨profile (fun _ : Fin n => fun _ : Fin d => (⟨0,hq⟩ : Fin q)),row_profile _⟩

lemma frequency_relabel {n q : ℕ} (z : Fin n → Fin q) (g : Equiv.Perm (Fin q)) (c : Fin q) :
    frequency (g.symm ∘ z) c = frequency z (g c) := by
  have equiv : Fiber (g.symm ∘ z) c ≃ Fiber z (g c) :=
    Equiv.subtypeEquivRight (fun i => by simp [Function.comp_apply,Equiv.symm_apply_eq])
  have h := Fintype.card_congr equiv
  unfold frequency
  convert h using 1 <;> exact congrArg (@Fintype.card _) (Subsingleton.elim _ _)

lemma frequency_positive {A B : Type*} [Fintype A] (f : A → B) (b : B) :
    0 < frequency f b ↔ Nonempty (Fiber f b) := by
  unfold frequency
  exact Fintype.card_pos_iff

lemma sorted_completion {n q : ℕ} (z : Fin n → Fin q) (surj : Function.Surjective z) :
    ∃ z' : Fin n → Fin q, completeFor z' = completeFor z ∧ profile z' ∈ cols n q := by
  classical
  let g := Tuple.sort (profile z)
  let z' := g.symm ∘ z
  have hz' : Function.Surjective z' := g.symm.surjective.comp surj
  refine ⟨z',?_,?_⟩
  · ext u v
    change (g.symm (z u) ≠ g.symm (z v)) ↔ (z u ≠ z v)
    exact not_congr g.symm.injective.eq_iff
  · have eq : profile z' = profile z ∘ g := by
      funext c
      exact Fin.ext (frequency_relabel z g c)
    simp only [cols,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨?_,?_,?_⟩
    · rw [eq]
      exact Tuple.monotone_sort _
    · intro c
      obtain ⟨i,hi⟩ := hz' c
      have nonempty : Nonempty (Fiber z' c) := ⟨⟨i,hi⟩⟩
      exact (frequency_positive z' c).mpr nonempty
    · simpa [profile] using frequency_sum z'

lemma cols_nonempty {n q : ℕ} (hq : 0 < q) (qn : q ≤ n) : (cols n q).Nonempty := by
  let z : Fin n → Fin q := fun i => ⟨i.val % q,Nat.mod_lt _ hq⟩
  have surj : Function.Surjective z := by
    intro c
    refine ⟨⟨c.val, lt_of_lt_of_le c.isLt qn⟩,?_⟩
    exact Fin.ext (Nat.mod_eq_of_lt c.isLt)
  obtain ⟨z',_,hz⟩ := sorted_completion z surj
  exact ⟨_,hz⟩

lemma shape_col_surjective {n q : ℕ} {a : Column n q} (ha : a ∈ cols n q)
    (z : Shape (Fin n) (fun c => (a c).val)) : Function.Surjective z.val := by
  intro c
  have ha' : Monotone a ∧ (∀ c, 0 < (a c).val) ∧ (∑ c, (a c).val) = n :=
    (Finset.mem_filter.mp ha).2
  have pos : 0 < frequency z.val c := by rw [z.property c]; exact ha'.2.1 c
  letI : Nonempty (Fiber z.val c) := (frequency_positive z.val c).mp pos
  let v := Classical.arbitrary (Fiber z.val c)
  exact ⟨v.val,v.property⟩

def good {n q d : ℕ} (B e : ℚ) (M : MatrixCounts n (Pattern q d) (Fin q)) : Prop :=
  ∃ i : Fin d, 2*e < ∑ g : Equiv.Perm (Fin q), B^(∑ u, (M u (g (u i))).val)

noncomputable def payoff {n q d : ℕ} (B e : ℚ) (h : Row n q d) (a : Column n q) : ℚ :=
  let hv := fun u => (h u).val
  let av := fun c => (a c).val
  let sum := (acceptedTables hv av (good (n:=n) B e)).sum (ways hv)
  (sum : ℚ) / ((n.factorial / (∏ c, (av c).factorial) : ℕ) : ℚ)

lemma good_iff_signal {n q d : ℕ} {z : Fin n → Fin q} (surj : Function.Surjective z)
    (pat : Fin n → Pattern q d) (B e : ℚ) :
    good B e (actual pat z) ↔
      ∃ i : Fin d, 2*e < score B (completeFor z) (fun j => pat j i) := by
  simp only [good,completion_signal pat surj,actual]
  apply exists_congr
  intro i
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr
  · ext
    simp
  · intro g _
    congr 1

lemma fixed_pattern_payoff {n q d : ℕ} {a : Column n q} (ha : a ∈ cols n q)
    (pat : Fin n → Pattern q d) (B e : ℚ) :
    uniformEvent pat (fun c => (a c).val) (good B e) = payoff B e (profile pat) a := by
  have total : (∑ c, (a c).val) = Fintype.card (Fin n) := by
    simpa using ((Finset.mem_filter.mp ha).2.2.2 : (∑ c, (a c).val) = n)
  rw [uniformEvent_ways, card_shape (fun c => (a c).val) total]
  simp only [Fintype.card_fin,payoff,profile]

lemma rowShape_nonempty {n q d : ℕ} {h : Row n q d} (hh : h ∈ rows n q d) :
    Nonempty (Shape (Fin n) (fun u => (h u).val)) :=
  shape_nonempty _ (by simpa using (Finset.mem_filter.mp hh).2)

lemma colShape_nonempty {n q : ℕ} {a : Column n q} (ha : a ∈ cols n q) :
    Nonempty (Shape (Fin n) (fun c => (a c).val)) :=
  shape_nonempty _ (by simpa using (Finset.mem_filter.mp ha).2.2.2)

lemma shape_profile {n : ℕ} {A : Type*} {h : A → Fin (n+1)}
    (x : Shape (Fin n) (fun a => (h a).val)) :
    profile x.val = h := by
  funext a
  exact Fin.ext (x.property a)

lemma fixed_col_payoff {n q d : ℕ} {h : Row n q d} {a : Column n q}
    (hh : h ∈ rows n q d) (ha : a ∈ cols n q)
    (z : Shape (Fin n) (fun c => (a c).val)) (B e : ℚ) :
    (∑ x : Shape (Fin n) (fun u => (h u).val), ind (good B e (actual x.val z.val))) /
      (Fintype.card (Shape (Fin n) (fun u => (h u).val)) : ℚ) = payoff B e h a := by
  obtain ⟨pat⟩ := rowShape_nonempty hh
  have fpat : frequency pat.val = fun u => (h u).val := funext pat.property
  have fz : frequency z.val = fun c => (a c).val := funext z.property
  have bridge := both_uniform pat.val z.val (good B e)
  rw [fpat,fz] at bridge
  have uniform : uniformEvent z.val (fun u => (h u).val) (fun M => good B e (transpose M)) =
      (∑ x : Shape (Fin n) (fun u => (h u).val), ind (good B e (actual x.val z.val))) /
      (Fintype.card (Shape (Fin n) (fun u => (h u).val)) : ℚ) := by
    unfold uniformEvent
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [← transpose_actual x.val z.val]
    rfl
  rw [← uniform, ← bridge, fixed_pattern_payoff ha,shape_profile pat]

lemma payoff_bounds {n q d : ℕ} {h : Row n q d} {a : Column n q}
    (hh : h ∈ rows n q d) (ha : a ∈ cols n q) (B e : ℚ) :
    0 ≤ payoff B e h a ∧ payoff B e h a ≤ 1 := by
  obtain ⟨pat⟩ := rowShape_nonempty hh
  rw [← shape_profile pat, ← fixed_pattern_payoff ha]
  exact uniformEvent_bounds pat.val _ (good B e) (colShape_nonempty ha)

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

def Wins (n q d : ℕ) (B e p : ℚ) : Prop :=
  ∃ S : ℕ, 0 < S ∧
    ∃ (ask : Fin S → History (Fin n → Fin q) → (Fin n → Fin q))
      (accept : Fin S → History (Fin n → Fin q) → Bool),
      ∀ (G : SimpleGraph (Fin n)) (answer : History (Fin n → Fin q) → (Fin n → Fin q) → ℚ),
        (∀ h x, |answer h x - score B G x| ≤ e) →
        p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter
          (fun s => accept s (run d (ask s) answer) = decide (words (C:=Fin q) G).Nonempty)).card : ℚ)

lemma sum_uniformBlock {I : Type*} {X : I → Type*} [Fintype I] [∀ i, Fintype (X i)]
    (ν : I → ℚ) (f : (Σ i, X i) → ℚ) :
    (∑ x : (Σ i, X i), (ν x.1 / (Fintype.card (X x.1) : ℚ)) * f x) =
      ∑ i, ν i * ((∑ j : X i, f ⟨i,j⟩) / (Fintype.card (X i) : ℚ)) := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ y : X i, (ν i / (Fintype.card (X i) : ℚ)) * f ⟨i,y⟩) =
    ν i * ((∑ y : X i, f ⟨i,y⟩) / (Fintype.card (X i) : ℚ))
  rw [← Finset.mul_sum]
  ring

lemma sum_uniformMass {I : Type*} {X : I → Type*} [Fintype I] [∀ i, Fintype (X i)]
    (ν : I → ℚ) (nonempty : ∀ i, Nonempty (X i)) (mass : ∑ i, ν i = 1) :
    (∑ x : (Σ i, X i), ν x.1 / (Fintype.card (X x.1) : ℚ)) = 1 := by
  classical
  have block := sum_uniformBlock (X:=X) ν (fun _ => 1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at block
  rw [block, ← mass]
  apply Finset.sum_congr rfl
  intro i _
  haveI := nonempty i
  have h : (Fintype.card (X i) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [div_self h, mul_one]

lemma top_words_empty {n q : ℕ} (hqn : q < n) :
    words (C:=Fin q) (⊤ : SimpleGraph (Fin n)) = ∅ := by
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨z,hz⟩
  exact no_proper_top hqn z (Finset.mem_filter.mp hz).2

lemma upperOfColumn {n q d : ℕ} {B e v p : ℚ}
    (hqn : q < n) (hB : 0 ≤ B) (he : 0 ≤ e) (hv : v ≤ 1)
    (ν : ↥(cols n q) → ℚ)
    (νpos : ∀ a, 0 ≤ ν a) (νmass : ∑ a, ν a = 1)
    (νpay : ∀ h : ↥(rows n q d), ∑ a, ν a * payoff B e h.val a.val ≤ v)
    (win : Wins n q d B e p) :
    p * (2-v) ≤ 1 := by
  classical
  obtain ⟨S,hS,ask,accept,hwin⟩ := win
  let H := History (Fin n → Fin q)
  let base : Fin S → H := fun s => run d (ask s) (fun _ _ => e)
  let reject (s : Fin S) := !(accept s (base s))
  let X (a : ↥(cols n q)) := Shape (Fin n) (fun c => (a.val c).val)
  let Y := Σ a, X a
  let weight (y : Y) := ν y.1 / (Fintype.card (X y.1) : ℚ)
  let graph (y : Y) : SimpleGraph (Fin n) := completeFor y.2.val
  let gsignal (s : Fin S) (y : Y) := hit (score B (graph y)) e (base s)
  have hsize : 0 < (Fintype.card (Fin S) : ℚ) := by exact_mod_cast (show 0 < Fintype.card (Fin S) by simpa using hS)
  have nonneg (y : Y) : 0 ≤ weight y := div_nonneg (νpos _) (by positivity)
  have total : (∑ y, weight y) = 1 :=
    sum_uniformMass (X:=X) ν (fun a => colShape_nonempty a.property) νmass
  have hfalse : p*(Fintype.card (Fin S) : ℚ) ≤ ∑ s, ind (reject s = true) := by
    let topG : SimpleGraph (Fin n) := ⊤
    have empty : words (C:=Fin q) topG = ∅ := top_words_empty hqn
    have legal : ∀ (h : H) (x : Fin n → Fin q), |e - score B topG x| ≤ e := by
      intro h x
      simp [score,empty,abs_of_nonneg he]
    have win0 := hwin topG (fun _ _ => e) legal
    convert win0 using 1
    · simp
    · rw [ind_sum_card]
      apply congrArg (fun t : Finset (Fin S) => (t.card : ℚ))
      ext s
      simp [empty, reject, base]
  have htrue (y : Y) : p*(Fintype.card (Fin S) : ℚ) ≤
      ∑ s, (if reject s then ind (gsignal s y) else 1) := by
    have colored : (words (C:=Fin q) (graph y)).Nonempty := by
      refine ⟨y.2.val, ?_⟩
      simp only [words,Finset.mem_filter,Finset.mem_univ,true_and]
      exact proper_completeFor y.2.val
    have legal := lowAnswer_legal (score (C:=Fin q) B (graph y)) e he (score_nonneg hB (graph y))
    have wins := hwin (graph y) (lowAnswer (score B (graph y)) e) legal
    have grow : p*(Fintype.card (Fin S) : ℚ) ≤
        ∑ s, ind (accept s (run d (ask s) (lowAnswer (score B (graph y)) e)) = true) := by
      convert wins using 1
      · simp
      · rw [ind_sum_card]
        apply congrArg (fun t : Finset (Fin S) => (t.card : ℚ))
        ext s
        simp [colored]
    exact grow.trans (Finset.sum_le_sum fun s _ =>
      success_upper_of_signal d (ask s) (accept s) (score B (graph y)) e)
  have signal (s : Fin S) : ∑ y, weight y * ind (gsignal s y) ≤ v := by
    let pat (j : Fin n) (i : Fin d) := ask s (run i.val (ask s) (fun _ _ => e)) j
    let row : ↥(rows n q d) := ⟨profile pat,row_profile pat⟩
    change (∑ y : Y, (ν y.1 / (Fintype.card (X y.1) : ℚ)) * ind (gsignal s y)) ≤ v
    rw [sum_uniformBlock]
    have scoreAgree (a : ↥(cols n q)) :
        (∑ z : X a, ind (gsignal s ⟨a,z⟩)) / (Fintype.card (X a) : ℚ) =
          payoff B e row.val a.val := by
      rw [← fixed_pattern_payoff a.property pat B e]
      unfold uniformEvent
      congr 1
      · apply Finset.sum_congr (fixed_univ _ _)
        intro z _
        apply congrArg ind
        apply propext
        have left := baseline_signal d (ask s) (score B (graph ⟨a,z⟩)) e
        have right := good_iff_signal (shape_col_surjective a.property z) pat B e
        exact left.trans right.symm
      · apply congrArg (fun m : ℕ => (m : ℚ))
        exact congrArg (@Fintype.card (X a)) (Subsingleton.elim _ _)
    simpa only [scoreAgree] using νpay row
  exact upperGame hsize hv weight nonneg total reject gsignal hfalse htrue signal

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind
  split <;> norm_num

set_option maxHeartbeats 2000000 in
lemma lowerOfRow {n q d : ℕ} {B e v p : ℚ}
    (hq : 0 < q) (hqn : q < n) (hB : 0 ≤ B) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (μ : ↥(rows n q d) → ℚ)
    (μpos : ∀ h, 0 ≤ μ h) (μmass : ∑ h, μ h = 1)
    (μpay : ∀ a : ↥(cols n q), v ≤ ∑ h, μ h * payoff B e h.val a.val)
    (bound : p*(2-v) ≤ 1) :
    Wins n q d B e p := by
  classical
  let W := Fin n → Fin q
  let H := History W
  let X (h : ↥(rows n q d)) := Shape (Fin n) (fun u => (h.val u).val)
  let Plans := Σ h, X h
  let Choice := Option Plans
  let rate : ℚ := 1/(2-v)
  have den : 0 < 2-v := by linarith
  have ratePos : 0 ≤ rate := div_nonneg (by norm_num) den.le
  have rateLe : rate ≤ 1 := by apply (div_le_iff₀ den).mpr; linarith
  have pLe : p ≤ rate := (le_div_iff₀ den).mpr bound
  have rateEq : 1-rate+rate*v = rate := by
    dsimp [rate]
    field_simp
    ring
  let weights : Choice → ℚ
    | none => 1-rate
    | some y => rate * (μ y.1 / (Fintype.card (X y.1) : ℚ))
  have nonneg : ∀ y, 0 ≤ weights y := by
    intro y
    cases y with
    | none => exact sub_nonneg.mpr rateLe
    | some y => exact mul_nonneg ratePos (div_nonneg (μpos _) (by positivity))
  have blocks : (∑ y : Plans, μ y.1 / (Fintype.card (X y.1) : ℚ)) = 1 :=
    sum_uniformMass (X:=X) μ (fun h => rowShape_nonempty h.property) μmass
  have total : ∑ y, weights y = 1 := by
    rw [Fintype.sum_option]
    change 1-rate + (∑ y : Plans, rate*(μ y.1 / (Fintype.card (X y.1) : ℚ))) = 1
    rw [← Finset.mul_sum,blocks]
    ring
  let default : W := fun _ => ⟨0,hq⟩
  letI : Nonempty W := ⟨default⟩
  let ask : Choice → H → W
    | none => fun _ => default
    | some y => schedule (fun i j => y.2.val j i)
  let accept : Choice → H → Bool
    | none => fun _ => true
    | some _ => detects e
  obtain ⟨S,hS,sample,distribution⟩ := rationalCoins weights nonneg total
  refine ⟨S,hS,fun s => ask (sample s),fun s => accept (sample s),?_⟩
  intro G answer legal
  let success (y : Choice) :=
    accept y (run d (ask y) answer) = decide (words (C:=Fin q) G).Nonempty
  have coinCalc := distribution success
  change p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter
    (fun s => success (sample s))).card : ℚ)
  suffices estimate : p * (S : ℚ) ≤ (∑ y, weights y * ind (success y)) * (S : ℚ) by
    rw [coinCalc] at estimate
    convert estimate using 1
    apply congrArg (fun t : Finset (Fin S) => (t.card : ℚ))
    ext seed
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pLe.trans
  by_cases yes : (words (C:=Fin q) G).Nonempty
  swap
  · have empty : words (C:=Fin q) G = ∅ := Finset.not_nonempty_iff_eq_empty.mp yes
    have low : ∀ (h : H) (x : W), answer h x ≤ e := by
      intro h x
      have u := (abs_le.mp (legal h x)).2
      simpa [score,empty] using u
    have reject (y : Plans) : success (some y) := by
      have noHit := detects_no_signal d (ask (some y)) answer e low
      simpa [success,accept,yes] using noHit
    have fail : ¬ success none := by simp [success,accept,yes]
    rw [Fintype.sum_option]
    simp only [show ind (success none) = 0 by simp [ind,fail],mul_zero,zero_add]
    have each (y : Plans) : weights (some y) * ind (success (some y)) =
        rate * (μ y.1 / (Fintype.card (X y.1) : ℚ)) := by
      simp [ind,reject y,weights]
    simp_rw [each]
    rw [← Finset.mul_sum, blocks, mul_one]
  have existsProper := yes
  obtain ⟨old,oldProper⟩ := existsProper
  obtain ⟨z,zProper,zSurj⟩ := proper_surjective hqn old (Finset.mem_filter.mp oldProper).2
  obtain ⟨z',same,col⟩ := sorted_completion z zSurj
  let a : ↥(cols n q) := ⟨profile z',col⟩
  let zData : Shape (Fin n) (fun c => (a.val c).val) := ⟨z',fun c => rfl⟩
  have z'Surj : Function.Surjective z' := shape_col_surjective col zData
  have incl : G ≤ completeFor z' := by rw [same]; exact sub_completeFor G z zProper
  let certain : Choice → Prop
    | none => True
    | some y => good B e (actual y.2.val z')
  have enough (y : Choice) : ind (certain y) ≤ ind (success y) := by
    cases y with
    | none => simp [ind,certain,success,accept,yes]
    | some y =>
      by_cases sig : good B e (actual y.2.val z')
      · have hit : ∃ i : Fin d, 2*e < score B G (fun j => y.2.val j i) := by
          obtain ⟨i,hi⟩ := (good_iff_signal z'Surj y.2.val B e).mp sig
          exact ⟨i,hi.trans_le (score_of_completion incl hB _)⟩
        have outcome := detects_signal (fun i j => y.2.val j i) answer (score B G) e legal hit
        have affirmative : success (some y) := by
          simpa [success,accept,ask,yes] using outcome
        simp [ind,certain,sig,affirmative]
      · simpa [ind,certain,sig] using ind_nonneg (success (some y))
  have lowerMass :
      (∑ y, weights y * ind (certain y)) =
      1-rate + rate * ∑ h, μ h * payoff B e h.val a.val := by
    rw [Fintype.sum_option]
    change (1-rate)*ind True +
      (∑ y : Plans, (rate*(μ y.1 / (Fintype.card (X y.1) : ℚ))) *
        ind (good B e (actual y.2.val z'))) = _
    rw [show ind True = 1 by simp [ind], mul_one]
    simp only [mul_assoc,← Finset.mul_sum]
    rw [sum_uniformBlock]
    congr 2
    apply Finset.sum_congr rfl
    intro h _
    rw [fixed_col_payoff h.property a.property zData B e]
  calc
    rate = 1-rate+rate*v := rateEq.symm
    _ ≤ 1-rate + rate * ∑ h, μ h * payoff B e h.val a.val :=
      by exact add_le_add (le_refl (1-rate)) (mul_le_mul_of_nonneg_left (μpay a) ratePos)
    _ = ∑ y, weights y * ind (certain y) := lowerMass.symm
    _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (enough y) (nonneg y)

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

noncomputable def extendWeight {A : Type*} (s : Finset A) (p : ↥s → ℚ) (a : A) : ℚ :=
  if h : a ∈ s then p ⟨a,h⟩ else 0

lemma extend_apply {A : Type*} {s : Finset A} (p : ↥s → ℚ) (a : ↥s) :
    extendWeight s p a.val = p a := by
  simp [extendWeight,a.property]

lemma extend_sum {A : Type*} (s : Finset A) (p : ↥s → ℚ) (f : A → ℚ) :
    (∑ a ∈ s, extendWeight s p a * f a) = ∑ a : ↥s, p a * f a.val := by
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro a _
  rw [extend_apply]

lemma extend_mass {A : Type*} (s : Finset A) (p : ↥s → ℚ) :
    s.sum (extendWeight s p) = ∑ a : ↥s, p a := by
  simpa only [mul_one] using extend_sum s p (fun _ => 1)

lemma extend_card {A : Type*} (s : Finset A) (p : ↥s → ℚ) :
    (s.filter (fun a => 0 < extendWeight s p a)).card =
      ((Finset.univ : Finset ↥s).filter (fun a => 0 < p a)).card := by
  classical
  let embedding : ↥s ↪ A := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : ((Finset.univ : Finset ↥s).filter (fun a => 0 < p a)).map embedding =
      s.filter (fun a => 0 < extendWeight s p a) := by
    ext a
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,h,rfl⟩
      exact ⟨u.property,by change 0 < extendWeight s p u.val; rwa [extend_apply]⟩
    · rintro ⟨ha,hp⟩
      exact ⟨⟨a,ha⟩,by simpa [extendWeight,ha] using hp,rfl⟩
  rw [← eq,Finset.card_map]

set_option maxHeartbeats 2000000 in
lemma fullResult {n q d : ℕ} (hq : 2 ≤ q) (hqn : q < n) {B e : ℚ}
    (hB : 1 < B) (he : 0 ≤ e) :
    ∃ (v : ℚ) (μ : Row n q d → ℚ) (ν : Column n q → ℚ),
      0 ≤ v ∧ v ≤ 1 ∧
      (∀ h ∈ rows n q d, 0 ≤ μ h) ∧ (rows n q d).sum μ = 1 ∧
      (∀ a ∈ cols n q, 0 ≤ ν a) ∧ (cols n q).sum ν = 1 ∧
      ((rows n q d).filter (fun h => 0 < μ h)).card ≤ (cols n q).card ∧
      (∀ a ∈ cols n q, v ≤ (rows n q d).sum (fun h => μ h * payoff B e h a)) ∧
      (∀ h ∈ rows n q d, (cols n q).sum (fun a => ν a * payoff B e h a) ≤ v) ∧
      ∀ p : ℚ, 0 ≤ p → p ≤ 1 → (Wins n q d B e p ↔ p*(2-v) ≤ 1) := by
  classical
  let I := ↥(rows n q d)
  let J := ↥(cols n q)
  have qpos : 0 < q := by omega
  haveI : Nonempty I := (rows_nonempty qpos).to_subtype
  haveI : Nonempty J := (cols_nonempty qpos hqn.le).to_subtype
  let A (h : I) (a : J) := payoff B e h.val a.val
  have ko (h : I) (a : J) : 0 ≤ A h a ∧ A h a ≤ 1 :=
    payoff_bounds h.property a.property B e
  obtain ⟨v,m,ν,mpos,mmass,νpos,νmass,mpay,νpay⟩ := rationalSaddle A
  have v0 : 0 ≤ v := by
    let h := Classical.arbitrary I
    exact le_trans (Finset.sum_nonneg (fun a _ => mul_nonneg (νpos a) (ko h a).1)) (νpay h)
  have v1 : v ≤ 1 := by
    let a := Classical.arbitrary J
    apply (mpay a).trans
    calc
      _ ≤ ∑ h, m h * 1 := Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (ko h a).2 (mpos h)
      _ = _ := by simpa only [mul_one] using mmass
  obtain ⟨μ,μpos,μmass,μpay,support⟩ :=
    compressStrategy A (fun h a => (ko h a).1) v m mpos mmass mpay
  refine ⟨v,extendWeight (rows n q d) μ,extendWeight (cols n q) ν,v0,v1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro h hh
    simpa [extendWeight,hh] using μpos ⟨h,hh⟩
  · rw [extend_mass,μmass]
  · intro a ha
    simpa [extendWeight,ha] using νpos ⟨a,ha⟩
  · rw [extend_mass,νmass]
  · rw [extend_card]
    simpa only [I, J, Fintype.card_coe] using support
  · intro a ha
    rw [extend_sum]
    exact μpay ⟨a,ha⟩
  · intro h hh
    rw [extend_sum]
    exact νpay ⟨h,hh⟩
  · intro p _ _
    constructor
    · exact upperOfColumn hqn (by linarith) he v1 ν νpos νmass νpay
    · exact lowerOfRow qpos hqn (by linarith) v0 v1 μ μpos μmass μpay

end PEqualNP.Outside.L_meta_69724

namespace PEqualNP.Outside.L_meta_69724

open scoped BigOperators Classical

noncomputable def originalRows (n q d : ℕ) : Finset (Row n q d) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Row n q d)).filter (fun h =>
    (Finset.univ : Finset (Pattern q d)).sum (fun u => (h u).val) = n)

noncomputable def originalCols (n q : ℕ) : Finset (Column n q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Column n q)).filter (fun a =>
    Monotone a ∧ (∀ c, 0 < (a c).val) ∧
    (Finset.univ : Finset (Fin q)).sum (fun c => (a c).val) = n)

noncomputable def originalGood {n q d : ℕ} (B e : ℚ)
    (M : MatrixCounts n (Pattern q d) (Fin q)) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ i : Fin d, 2*e <
    (Finset.univ : Finset (Equiv.Perm (Fin q))).sum (fun g =>
      B^((Finset.univ : Finset (Pattern q d)).sum (fun u => (M u (g (u i))).val)))

noncomputable def originalPayoff {n q d : ℕ} (B e : ℚ)
    (h : Row n q d) (a : Column n q) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let colors := (Finset.univ : Finset (Fin q))
  let pats := (Finset.univ : Finset (Pattern q d))
  let tabs := (Finset.univ : Finset (MatrixCounts n (Pattern q d) (Fin q))).filter (fun M =>
      (∀ u, colors.sum (fun c => (M u c).val) = (h u).val) ∧
      ∀ c, pats.sum (fun u => (M u c).val) = (a c).val)
  let mult := fun (M : MatrixCounts n (Pattern q d) (Fin q)) => pats.prod (fun u =>
    (h u).val.factorial / colors.prod (fun c => (M u c).val.factorial))
  let selected := tabs.filter (originalGood B e)
  ((selected.sum mult : ℕ) : ℚ) /
    ((n.factorial / colors.prod (fun c => (a c).val.factorial) : ℕ) : ℚ)

noncomputable def originalWords {n q : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n → Fin q) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (Finset.univ : Finset (Fin n → Fin q)).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)

noncomputable def originalScore {n q : ℕ} (B : ℚ) (G : SimpleGraph (Fin n))
    (x : Fin n → Fin q) : ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (originalWords G).sum (fun z =>
    B^(((Finset.univ : Finset (Fin n)).filter (fun j => x j = z j)).card))

noncomputable def originalWins (n q d : ℕ) (B e p : ℚ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ S : ℕ, 0 < S ∧
    ∃ (ask : Fin S → List ((Fin n → Fin q) × ℚ) → (Fin n → Fin q))
      (accept : Fin S → List ((Fin n → Fin q) × ℚ) → Bool),
      ∀ (G : SimpleGraph (Fin n)) (answer : List ((Fin n → Fin q) × ℚ) → (Fin n → Fin q) → ℚ),
        (∀ hist x, |answer hist x - originalScore B G x| ≤ e) →
        let result := fun s : Fin S => (List.range d).foldl
          (fun hist _ => hist ++ [(ask s hist, answer hist (ask s hist))]) []
        p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
          accept s (result s) = decide (originalWords (q:=q) G).Nonempty)).card : ℚ)

lemma originalRows_eq (n q d : ℕ) : originalRows n q d = rows n q d := by
  ext h
  simp only [originalRows,rows,Finset.mem_filter,Finset.mem_univ,true_and]
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr
  · apply fixed_univ
  · intro u _
    rfl

lemma originalCols_eq (n q : ℕ) : originalCols n q = cols n q := by
  ext h
  simp only [originalCols,cols,Finset.mem_filter,Finset.mem_univ,true_and]

lemma originalGood_iff {n q d : ℕ} (B e : ℚ) (M : MatrixCounts n (Pattern q d) (Fin q)) :
    originalGood B e M ↔ good B e M := by
  simp only [originalGood,good]
  apply exists_congr
  intro i
  apply Iff.of_eq
  congr 1
  apply Finset.sum_congr
  · apply fixed_univ
  · intro g _
    congr 1
    apply Finset.sum_congr
    · apply fixed_univ
    · intro u _
      rfl

lemma accepted_membership {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (h : R → ℕ) (a : C → ℕ) (good : MatrixCounts n R C → Prop) (M : MatrixCounts n R C) :
    M ∈ acceptedTables h a good ↔ matching h a M ∧ good M := by
  unfold acceptedTables
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma originalPayoff_eq {n q d : ℕ} (B e : ℚ) (h : Row n q d) (a : Column n q) :
    originalPayoff B e h a = payoff B e h a := by
  classical
  unfold originalPayoff payoff
  dsimp only
  congr 2
  apply Finset.sum_congr
  · ext M
    simp only [accepted_membership,matching,Finset.mem_filter,Finset.mem_univ,true_and,originalGood_iff]
    constructor
    · rintro ⟨⟨hh,ha⟩,hg⟩
      refine ⟨⟨hh,?_⟩,hg⟩
      intro c
      have hc := ha c
      convert hc using 1
      apply Finset.sum_congr
      · apply fixed_univ
      · intro u _
        rfl
    · rintro ⟨⟨hh,ha⟩,hg⟩
      refine ⟨⟨hh,?_⟩,hg⟩
      intro c
      have hc := ha c
      convert hc using 1
      apply Finset.sum_congr
      · apply fixed_univ
      · intro u _
        rfl
  · intro M _
    unfold ways
    apply Finset.prod_congr
    · apply fixed_univ
    · intro u _
      rfl

lemma words_membership {V C : Type*} [Fintype V] [Fintype C]
    (G : SimpleGraph V) (z : V → C) : z ∈ words G ↔ proper G z := by
  unfold words
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma originalWords_eq {n q : ℕ} (G : SimpleGraph (Fin n)) :
    originalWords (q:=q) G = words (C:=Fin q) G := by
  ext z
  simp only [originalWords,words_membership,proper,Finset.mem_filter,Finset.mem_univ,true_and]

lemma originalScore_eq {n q : ℕ} (B : ℚ) (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    originalScore B G x = score B G x := by
  unfold originalScore score
  refine Finset.sum_congr (originalWords_eq G) ?_
  intro z _
  congr 1

lemma originalWins_iff (n q d : ℕ) (B e p : ℚ) :
    originalWins n q d B e p ↔ Wins n q d B e p := by
  constructor
  · rintro ⟨S,hS,ask,accept,win⟩
    refine ⟨S,hS,ask,accept,?_⟩
    intro G ans legal
    have law : ∀ h x, |ans h x - originalScore B G x| ≤ e := by simpa only [originalScore_eq] using legal
    have proof := win G ans law
    convert proof using 1
    apply congrArg (fun t : Finset (Fin S) => (t.card : ℚ))
    ext s
    by_cases color : (words (C:=Fin q) G).Nonempty <;>
      simp [Finset.mem_filter,Finset.mem_univ,originalWords_eq,color,run,record]
  · rintro ⟨S,hS,ask,accept,win⟩
    refine ⟨S,hS,ask,accept,?_⟩
    intro G ans legal
    have law : ∀ h x, |ans h x - score B G x| ≤ e := by simpa only [originalScore_eq] using legal
    have proof := win G ans law
    convert proof using 1
    apply congrArg (fun t : Finset (Fin S) => (t.card : ℚ))
    ext s
    by_cases color : (words (C:=Fin q) G).Nonempty <;>
      simp [Finset.mem_filter,Finset.mem_univ,originalWords_eq,color,run,record]

end PEqualNP.Outside.L_meta_69724

open PEqualNP.Outside.L_meta_69724 in
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_69724 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q d : Nat), 2 ≤ q → q < n →
  let C := Fin q
  let V := Fin n
  let W := V → C
  let P := Fin d → C
  let colors := (Finset.univ : Finset C)
  let sites := (Finset.univ : Finset V)
  let pats := (Finset.univ : Finset P)
  let T := P → C → Fin (n+1)
  let tabs := fun (h : P → Nat) (a : C → Nat) =>
    (Finset.univ : Finset T).filter (fun M =>
      (∀ u, colors.sum (fun c => (M u c).val) = h u) ∧
      ∀ c, pats.sum (fun u => (M u c).val) = a c)
  let mult := fun (h : P → Nat) (M : T) => pats.prod (fun u =>
    (h u).factorial / colors.prod (fun c => (M u c).val.factorial))
  let sumScore := fun (B : ℚ) (M : T) (i : Fin d) =>
    (Finset.univ : Finset (Equiv.Perm C)).sum (fun g =>
      B^(pats.sum (fun u => (M u (g (u i))).val)))
  let words := fun (G : SimpleGraph V) =>
    (Finset.univ : Finset W).filter (fun z => ∀ u v, G.Adj u v → z u ≠ z v)
  let score := fun (B : ℚ) (G : SimpleGraph V) (x : W) =>
    (words G).sum (fun z => B^((sites.filter (fun j => x j = z j)).card))
  ∀ (B e : ℚ), 1 < B → 0 ≤ e →
    let rows := (Finset.univ : Finset (P → Fin (n+1))).filter
      (fun h => pats.sum (fun u => (h u).val) = n)
    let cols := (Finset.univ : Finset (C → Fin (n+1))).filter (fun a =>
      Monotone a ∧ (∀ c, 0 < (a c).val) ∧ colors.sum (fun c => (a c).val) = n)
    let K := fun (h : P → Fin (n+1)) (a : C → Fin (n+1)) =>
      let hv := fun u => (h u).val
      let av := fun c => (a c).val
      let good := (tabs hv av).filter (fun M => ∃ i, 2*e < sumScore B M i)
      ((good.sum (mult hv) : Nat) : ℚ) /
        ((n.factorial / colors.prod (fun c => (av c).factorial) : Nat) : ℚ)
    let H := List (W × ℚ)
    let win := fun (p : ℚ) =>
      ∃ S : Nat, 0 < S ∧ ∃ (ask : Fin S → H → W) (accept : Fin S → H → Bool),
        ∀ (G : SimpleGraph V) (ans : H → W → ℚ),
          (∀ hist x, |ans hist x - score B G x| ≤ e) →
          let run := fun s : Fin S => (List.range d).foldl
            (fun (hist : H) _ => hist ++ [(ask s hist, ans hist (ask s hist))]) ([] : H)
          p*(S : ℚ) ≤ (((Finset.univ : Finset (Fin S)).filter (fun s =>
            accept s (run s) = decide (words G).Nonempty)).card : ℚ)
    ∃ (v : ℚ) (mu : (P → Fin (n+1)) → ℚ) (nu : (C → Fin (n+1)) → ℚ),
      0 ≤ v ∧ v ≤ 1 ∧ (∀ h ∈ rows, 0 ≤ mu h) ∧ rows.sum mu = 1 ∧
      (∀ a ∈ cols, 0 ≤ nu a) ∧ cols.sum nu = 1 ∧
      (rows.filter (fun h => 0 < mu h)).card ≤ cols.card ∧
      (∀ a ∈ cols, v ≤ rows.sum (fun h => mu h * K h a)) ∧
      (∀ h ∈ rows, cols.sum (fun a => nu a * K h a) ≤ v) ∧
      ∀ p : ℚ, 0 ≤ p → p ≤ 1 → (win p ↔ p*(2-v) ≤ 1)) := by
  intro n q d hq hn
  dsimp only
  intro B e hB he
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  change ∃ (v : ℚ) (μ : Row n q d → ℚ) (ν : Column n q → ℚ),
    0 ≤ v ∧ v ≤ 1 ∧
    (∀ h ∈ originalRows n q d, 0 ≤ μ h) ∧ (originalRows n q d).sum μ = 1 ∧
    (∀ a ∈ originalCols n q, 0 ≤ ν a) ∧ (originalCols n q).sum ν = 1 ∧
    ((originalRows n q d).filter (fun h => 0 < μ h)).card ≤ (originalCols n q).card ∧
    (∀ a ∈ originalCols n q, v ≤ (originalRows n q d).sum (fun h => μ h * originalPayoff B e h a)) ∧
    (∀ h ∈ originalRows n q d, (originalCols n q).sum (fun a => ν a * originalPayoff B e h a) ≤ v) ∧
    ∀ p : ℚ, 0 ≤ p → p ≤ 1 → (originalWins n q d B e p ↔ p*(2-v) ≤ 1)
  simp only [originalRows_eq,originalCols_eq,originalPayoff_eq,originalWins_iff]
  obtain ⟨v,μ,ν,v0,v1,μpos,μmass,νpos,νmass,small,μpay,νpay,game⟩ :=
    fullResult (d:=d) hq hn hB he
  refine ⟨v,μ,ν,v0,v1,μpos,μmass,νpos,νmass,?_,μpay,νpay,game⟩
  convert small using 1
  apply congrArg Finset.card
  ext h
  simp only [Finset.mem_filter]
