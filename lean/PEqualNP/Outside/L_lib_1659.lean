import PEqualNP.Defs
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_lib_1659

private lemma dirs_bound {n : Nat} (T : Finset (Fin n)) (S : Finset (Finset (Fin n)))
    (hne : S.Nonempty) (h : ∀ i ∈ T, ∃ x ∈ S, i ∉ x ∧ insert i x ∈ S) : T.card + 1 ≤ S.card := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty => simpa using Finset.card_pos.mpr hne
  | @insert i T hi ih =>
    let erase := fun x : Finset (Fin n) => x.erase i
    obtain ⟨x,hx,hix,hxi⟩ := h i (by simp)
    have heq : erase (insert i x) = erase x := by simp [erase,hix]
    have hlt : (S.image erase).card < S.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro eq
      have he := (Finset.injOn_of_card_image_eq eq) hxi hx heq
      exact hix (he ▸ Finset.mem_insert_self i x)
    have hh := ih (S.image erase) ⟨erase x, Finset.mem_image_of_mem _ hx⟩ (by
      intro j hj
      obtain ⟨y,hy,hjy,hyj⟩ := h j (Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      refine ⟨erase y,Finset.mem_image_of_mem _ hy, fun hh => hjy (Finset.mem_of_mem_erase hh), ?_⟩
      have eq : insert j (erase y) = erase (insert j y) := by ext a; simp [erase]; aesop
      rw [eq]; exact Finset.mem_image_of_mem _ hyj)
    rw [Finset.card_insert_of_notMem hi]; omega

private def weight (m j : Nat) := m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j)
private def digits (m d : Nat) := (Finset.range d).sum (weight m)

private lemma weight_zero {m j : Nat} (h : m ≤ 2^j) : weight m j = 0 := by
  have p := Nat.two_pow_pos j
  have lt : m < 2^(j+1) := by rw [pow_succ]; omega
  simp [weight, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.sub_eq_zero_of_le h]

private lemma weight_pos {m j : Nat} (h : 2^j < m) : 0 < weight m j := by
  by_cases lt : m < 2^(j+1)
  · simp [weight, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, h]
  · have hd : 0 < m / 2^(j+1) := Nat.div_pos (by omega) (by positivity)
    exact Nat.add_pos_left (Nat.mul_pos hd (by positivity)) _

private lemma digits_stable {m d : Nat} (h : m ≤ 2^d) (t : Nat) (ht : d ≤ t) : digits m t = digits m d := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [digits, Finset.sum_range_succ, weight_zero (h.trans (Nat.pow_le_pow_right (by decide) ht)), Nat.add_zero]; exact ih

private lemma digits_le_total (m d : Nat) : digits m d ≤ digits m m := by
  by_cases hd : d ≤ m
  · exact Finset.sum_le_sum_of_subset (Finset.range_mono hd)
  · exact le_of_eq (digits_stable (Nat.le_of_lt (Nat.lt_two_pow_self)) d (by omega))

private lemma digits_floor (m d : Nat) : min d (digits m m) ≤ digits m d := by
  by_cases hd : m ≤ 2^d
  · by_cases hdm : d ≤ m
    · rw [digits_stable hd m hdm]; exact min_le_right _ _
    · rw [digits_stable (Nat.le_of_lt (Nat.lt_two_pow_self)) d (by omega : m ≤ d)]; exact min_le_right _ _
  · apply le_trans (min_le_left ..)
    calc d = ∑ _j ∈ Finset.range d, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum fun j hj => weight_pos (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Finset.mem_range.mp hj))) (by omega))

private lemma pack {n f : Nat} (E : Fin f → Nat) (hc : n ≤ ∑ h, E h) (J : Finset (Fin f)) :
    ∃ a : Fin n → Fin f, (∀ h, (Finset.univ.filter (fun i => a i = h)).card ≤ E h) ∧
      min n (J.sum E) ≤ (Finset.univ.filter (fun i => a i ∈ J)).card := by
  classical
  let slots (U : Finset (Fin f)) : Finset (Σ _ : Fin f, Nat) := U.sigma (fun h => Finset.range (E h))
  have cs (U) : (slots U).card = U.sum E := by simp [slots, Finset.card_sigma]
  obtain ⟨D,hDJ,hD⟩ := Finset.exists_subset_card_eq (s := slots J) (n := min n (J.sum E)) (by rw [cs]; exact min_le_right ..)
  have DU : D ⊆ slots Finset.univ := by intro x hx; have := Finset.mem_sigma.mp (hDJ hx); exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,this.2⟩
  obtain ⟨S,hDS,hSU,hS⟩ := Finset.exists_subsuperset_card_eq DU (hD.trans_le (min_le_left ..)) (by simpa only [cs] using hc)
  let e := Finset.equivFinOfCardEq hS
  let p := fun i : Fin n => (e.symm i).val
  have pinj : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  refine ⟨fun i => (p i).1, fun h => ?_, ?_⟩
  · have hh := Finset.card_le_card_of_injOn (s := Finset.univ.filter (fun i => (p i).1 = h)) (t := Finset.range (E h)) (fun i => (p i).2) (by
      intro i hi; have hm := (Finset.mem_sigma.mp (hSU (e.symm i).property)).2
      change (p i).2 ∈ Finset.range (E (p i).1) at hm
      rwa [(Finset.mem_filter.mp hi).2] at hm) (by
      intro i hi j hj eq; apply pinj; exact Sigma.ext ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) (heq_of_eq eq))
    simpa using hh
  · rw [← hD]
    let emb : D → Fin n := fun x => e ⟨x.val,hDS x.property⟩
    have he : Function.Injective emb := by intro x y he; exact Subtype.ext (congrArg (fun z : S => z.val) (e.injective he))
    have hh := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset D)) (t := Finset.univ.filter (fun i => (p i).1 ∈ J)) emb (by
      intro x _; apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _, ?_⟩
      simpa [p,emb] using (Finset.mem_sigma.mp (hDJ x.property)).1) he.injOn
    simpa using hh

open Classical in
private def Realized {n f : Nat} (M : Fin f → Nat) (b : Nat) (axes : Fin f → Finset (Fin n)) : Prop :=
  ∃ w : Fin f → Finset (Fin n) → Nat,
    (∀ h, M h ≤ ∑ x, w h x) ∧ (∀ h x, ¬ x ⊆ axes h → w h x = 0) ∧
    (∑ h, ∑ x, w h x) ≤ (∑ h, M h) + b ∧
    ∀ i, 0 < ∑ h, ((Finset.univ : Finset (Finset (Fin n))).filter (fun x => i ∉ x)).sum
      (fun x => min (w h x) (w h (insert i x)))

private lemma necessary {n f b : Nat} (M : Fin f → Nat) (hm : ∀ h, 0 < M h)
    (hc : n ≤ ∑ h, digits (M h) (M h))
    (H : ∀ axes : Fin f → Finset (Fin n), (∀ T : Finset (Fin n), T.card ≤ ∑ h, digits (M h) ((axes h ∩ T).card)) → Realized M b axes)
    (J : Finset (Fin f)) : min n (J.sum fun h => digits (M h) (M h)) ≤ b + J.sum (fun h => M h - 1) := by
  classical
  obtain ⟨a,ha,hJ⟩ := pack _ hc J
  let axes := fun h => Finset.univ.filter (fun i => a i = h)
  have cut (T : Finset (Fin n)) : T.card ≤ ∑ h, digits (M h) ((axes h ∩ T).card) := by
    calc T.card = ∑ h, (axes h ∩ T).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ) (by simp)]
          apply Finset.sum_congr rfl; intro h _; congr 1; ext i; simp [axes,and_comm]
         _ ≤ _ := Finset.sum_le_sum fun h _ => by
          have hh := (Finset.card_le_card (Finset.inter_subset_left : axes h ∩ T ⊆ axes h)).trans (ha h)
          simpa [min_eq_left hh] using digits_floor (M h) ((axes h ∩ T).card)
  obtain ⟨w,hw,hs,budget,flip⟩ := H axes cut
  let mass := fun h => ∑ x, w h x
  have row (h) : (axes h).card + 1 ≤ mass h := by
    let S := Finset.univ.filter (fun x => 0 < w h x)
    have hp : 0 < mass h := (hm h).trans_le (hw h)
    obtain ⟨x,_,hx⟩ := Finset.sum_pos_iff.mp hp
    have bound := dirs_bound (axes h) S ⟨x,by simp [S,hx]⟩ (by
      intro i hi
      obtain ⟨g,_,hg⟩ := Finset.sum_pos_iff.mp (flip i)
      obtain ⟨y,hy,hpos⟩ := Finset.sum_pos_iff.mp hg
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hpos
      have sub : insert i y ⊆ axes g := by by_contra hn; exact (Nat.ne_of_gt h2) (hs _ _ hn)
      have eq : g = h := ((Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))).2.symm).trans (Finset.mem_filter.mp hi).2
      subst g; exact ⟨y,by simp [S,h1],(Finset.mem_filter.mp hy).2,by simp [S,h2]⟩)
    apply bound.trans
    calc S.card = ∑ _x ∈ S, 1 := by simp
         _ ≤ ∑ x ∈ S, w h x := Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2
         _ ≤ mass h := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [← Finset.sum_card_fiberwise_eq_card_filter] at hJ
  have sj := Finset.sum_le_sum (s := J) (fun h _ => show (axes h).card ≤ M h - 1 + (mass h - M h) by have := row h; have := hw h; have := hm h; dsimp [mass] at *; omega)
  rw [Finset.sum_add_distrib] at sj
  have ex := Finset.sum_le_sum_of_subset (f := fun h => mass h - M h) (Finset.subset_univ J)
  have total : (∑ h, (mass h - M h)) + ∑ h, M h = ∑ h, mass h := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun h _ => Nat.sub_add_cancel (hw h)
  change (∑ h, mass h) ≤ _ at budget
  change _ ≤ ∑ h ∈ J, (axes h).card at hJ
  omega

private lemma star {n f b : Nat} (M : Fin f → Nat) (axes : Fin f → Finset (Fin n))
    (a : Fin n → Fin f) (ha : ∀ i, i ∈ axes (a i)) (extra : Fin f → Nat) (he : ∑ h, extra h ≤ b)
    (cnt : ∀ h, (Finset.univ.filter (fun i => a i = h)).card + 1 ≤ M h + extra h) : Realized M b axes := by
  classical
  let I := fun h => Finset.univ.filter (fun i => a i = h)
  let L := fun h => (I h).image (fun i => ({i} : Finset (Fin n)))
  let root := fun h => M h + extra h - (I h).card
  let w := fun h (x : Finset (Fin n)) => (if x = ∅ then root h else 0) + (if x ∈ L h then 1 else 0)
  have mass (h) : ∑ x, w h x = M h + extra h := by
    simp only [w,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
    have hl : (L h).card = (I h).card := Finset.card_image_of_injective _ fun _ _ he => Finset.singleton_injective he
    rw [hl]; exact Nat.sub_add_cancel (by have := cnt h; change (I h).card + 1 ≤ _ at this; omega)
  refine ⟨w,fun h => (mass h) ▸ Nat.le_add_right .., ?_, ?_, ?_⟩
  · intro h x hnot
    have hx : x ≠ ∅ := by rintro rfl; exact hnot (Finset.empty_subset _)
    have hL : x ∉ L h := by
      rintro hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact hnot (Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp hi).2 ▸ ha i))
    simp [w,hx,hL]
  · simpa only [mass,Finset.sum_add_distrib] using Nat.add_le_add_left he (∑ h, M h)
  · intro i; apply Finset.sum_pos_iff.mpr; refine ⟨a i,Finset.mem_univ _,Finset.sum_pos_iff.mpr ⟨∅,by simp,lt_min_iff.mpr ⟨?_,?_⟩⟩⟩
    · have hh := cnt (a i); change (I (a i)).card + 1 ≤ _ at hh; simp [w,root]; omega
    · have hh : ({i} : Finset (Fin n)) ∈ L (a i) := Finset.mem_image_of_mem _ (by simp [I])
      simp [w,hh]

private lemma sufficient {n f b : Nat} (M : Fin f → Nat) (hm : ∀ h, 0 < M h)
    (H : ∀ J : Finset (Fin f), min n (J.sum fun h => digits (M h) (M h)) ≤ b + J.sum (fun h => M h - 1))
    (axes : Fin f → Finset (Fin n)) (cut : ∀ T : Finset (Fin n), T.card ≤ ∑ h, digits (M h) ((axes h ∩ T).card)) : Realized M b axes := by
  classical
  let near := fun i => Finset.univ.filter (fun h => i ∈ axes h)
  let slots := fun (J : Finset (Fin f)) => J.sigma (fun h => Finset.range (M h - 1))
  let bank := fun i => (Finset.range b).disjSum (slots (near i))
  have hall (T : Finset (Fin n)) : T.card ≤ (T.biUnion bank).card := by
    rcases T.eq_empty_or_nonempty with rfl | ⟨i0,hi0⟩
    · simp
    let J := T.biUnion near
    have bound := cut T
    have hd (h) (hj : h ∉ J) : axes h ∩ T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr; intro i hi; obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hi
      exact hj (Finset.mem_biUnion.mpr ⟨i,h2,by simp [near,h1]⟩)
    have restrict : ∑ h, digits (M h) ((axes h ∩ T).card) = J.sum (fun h => digits (M h) ((axes h ∩ T).card)) := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro h _ hj; simp [hd h hj,digits]
    rw [restrict] at bound
    have le := bound.trans (Finset.sum_le_sum (fun h _ => digits_le_total (M h) _))
    have cs := (le_min (by simpa using T.card_le_univ : T.card ≤ n) le).trans (H J)
    have eq : T.biUnion bank = (Finset.range b).disjSum (slots J) := by
      ext x; cases x with
      | inl z => simp [bank,Finset.mem_biUnion]; aesop
      | inr z => simp [bank,slots,J,Finset.mem_biUnion]; aesop
    rw [eq,Finset.card_disjSum,Finset.card_range,Finset.card_sigma]; simpa using cs
  obtain ⟨g,hg,hbank⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' bank).mp hall
  have anyrow (i : Fin n) : ∃ h, i ∈ axes h := by
    by_contra! h
    have eq (k) : axes k ∩ {i} = ∅ := by ext j; simp; aesop
    have key := cut {i}; simp [eq,digits] at key
  choose fallback hfall using anyrow
  let a := fun i => (g i).elim (fun _ => fallback i) (fun z => z.1)
  have ha (i) : i ∈ axes (a i) := by
    have hh := hbank i
    cases eq : g i with
    | inl k => simpa [a,eq] using hfall i
    | inr z => simpa [a,eq] using (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp (eq ▸ hh))).1).2
  let free := Finset.univ.filter (fun i => (g i).isLeft)
  let extra := fun h => (free.filter (fun i => a i = h)).card
  have free_le : free.card ≤ b := by
    have sub : free.image g ⊆ (Finset.range b).map Function.Embedding.inl := by
      intro z hz; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz; have hh := hbank i; have hl := (Finset.mem_filter.mp hi).2
      cases eq : g i with
      | inl k => have hk := Finset.inl_mem_disjSum.mp (eq ▸ hh); simpa using hk
      | inr k => simp [eq] at hl
    simpa [Finset.card_image_of_injective _ hg] using Finset.card_le_card sub
  apply star M axes a ha extra
  · simpa [extra,Finset.sum_card_fiberwise_eq_card_filter] using free_le
  · intro h
    let fiber := Finset.univ.filter (fun i => a i = h)
    have priv : (fiber \ free).card ≤ M h - 1 := by
      let target : Finset (Nat ⊕ (Σ _ : Fin f, Nat)) := (Finset.range (M h - 1)).image (fun k => Sum.inr ⟨h,k⟩)
      have sub : (fiber \ free).image g ⊆ target := by
        intro z hz; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hi,hf⟩ := Finset.mem_sdiff.mp hi; have hh := hbank i; have hh' := (Finset.mem_filter.mp hi).2
        cases eq : g i with
        | inl k => exact False.elim (hf (by simp [free,eq]))
        | inr z => obtain ⟨r,k⟩ := z; have hr : r = h := by simpa [a,eq] using hh'
                   subst r; exact Finset.mem_image.mpr ⟨k,(Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp (eq ▸ hh))).2,rfl⟩
      have bound := (Finset.card_le_card sub).trans (Finset.card_image_le (s := Finset.range (M h - 1)))
      simpa [Finset.card_image_of_injective _ hg] using bound
    have eq : free.filter (fun i => a i = h) = fiber ∩ free := by ext i; simp [fiber,and_comm]
    have cc := Finset.card_sdiff_add_card_inter fiber free
    have pos := hm h; change fiber.card + 1 ≤ M h + (free.filter _).card; rw [eq]; omega

end PEqualNP.Outside.L_lib_1659

theorem PEqualNP.Outside.L_lib_1659 : (∀ (n f b : Nat) (M : Fin f → Nat), (∀ h, 0 < M h) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let digits := fun (m d : Nat) => (Finset.range d).sum (fun j =>
    m / (2^(j+1)) * 2^j + (m % (2^(j+1)) - 2^j))
  let E := fun h : Fin f => digits (M h) (M h)
  n ≤ ∑ h : Fin f, E h →
  ((∀ axes : Fin f → W,
    (∀ T : W, T.card ≤ ∑ h : Fin f, digits (M h) ((axes h ∩ T).card)) →
    ∃ w : Fin f → W → Nat,
      (∀ h, M h ≤ ∑ x : W, w h x) ∧
      (∀ h x, ¬ x ⊆ axes h → w h x = 0) ∧
      (∑ h : Fin f, ∑ x : W, w h x) ≤ (∑ h : Fin f, M h) + b ∧
      ∀ i : Fin n, 0 < ∑ h : Fin f,
        ((Finset.univ : Finset W).filter (fun x => i ∉ x)).sum
          (fun x => min (w h x) (w h (insert i x)))) ↔
  ∀ J : Finset (Fin f), min n (J.sum E) ≤ b + J.sum (fun h => M h - 1))) := by
  classical
  intro n f b M hm
  dsimp only
  intro hc
  constructor
  · intro h
    apply PEqualNP.Outside.L_lib_1659.necessary M hm hc
    convert h using 0
    unfold PEqualNP.Outside.L_lib_1659.Realized PEqualNP.Outside.L_lib_1659.digits PEqualNP.Outside.L_lib_1659.weight
    congr!
  · intro h
    convert PEqualNP.Outside.L_lib_1659.sufficient M hm h using 0
    unfold PEqualNP.Outside.L_lib_1659.Realized PEqualNP.Outside.L_lib_1659.digits PEqualNP.Outside.L_lib_1659.weight
    congr!
