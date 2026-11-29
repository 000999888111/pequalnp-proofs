import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2542

structure CoverMarket (α ι : Type) [DecidableEq ι] where
  word : α → Finset ι
  base : α → ℕ
  join : α → α → α
  meet : α → α → α
  wordJoin : ∀ a b, word (join a b) = word a ∪ word b
  wordMeet : ∀ a b, word (meet a b) = word a ∩ word b
  baseMod : ∀ a b, base (join a b) + base (meet a b) = base a + base b
  lowest : α
  highest : α
  emptyWord : word lowest = ∅
  fullWord : ∀ i, i ∈ word highest

section Market

variable {α ι : Type} [DecidableEq ι] (D : CoverMarket α ι) (w : ι → ℕ)

def rate (X : Finset ι) : ℚ := (X.sum w : ℕ)

def cost (t : ℚ) (a : α) : ℚ := D.base a + t * rate w (D.word a)

def Opt (t : ℚ) (a : α) : Prop := ∀ b, cost D w t a ≤ cost D w t b

theorem rate_cast (X : Finset ι) : rate w X = ∑ i ∈ X, (w i : ℚ) := by
  exact Nat.cast_sum X w

theorem rate_strict (hw : ∀ i, 0 < w i) {X Y : Finset ι} (h : X ⊂ Y) :
    rate w X < rate w Y := by
  classical
  obtain ⟨i, hiY, hiX⟩ := Finset.exists_of_ssubset h
  have hh : ∑ i ∈ X, w i < ∑ i ∈ Y, w i := by
    exact Finset.sum_lt_sum_of_subset h.subset hiY hiX (hw i) (fun j _ _ => Nat.zero_le _)
  unfold rate
  exact_mod_cast hh

theorem cost_mod (s t : ℚ) (a b : α) :
    cost D w s (D.join a b) + cost D w t (D.meet a b) =
      cost D w s a + cost D w t b -
        (t - s) * (rate w (D.word (D.join a b)) - rate w (D.word a)) := by
  classical
  have hb : (D.base (D.join a b) : ℚ) + D.base (D.meet a b) =
      (D.base a : ℚ) + D.base b := by exact_mod_cast D.baseMod a b
  have hr : rate w (D.word (D.join a b)) + rate w (D.word (D.meet a b)) =
      rate w (D.word a) + rate w (D.word b) := by
    rw [D.wordJoin, D.wordMeet]
    unfold rate
    exact_mod_cast Finset.sum_union_inter (s₁ := D.word a) (s₂ := D.word b) (f := w)
  unfold cost
  linarith only [hb, congrArg (fun x : ℚ => t * x) hr]

theorem nested (hw : ∀ i, 0 < w i) {s t : ℚ} (hst : s < t)
    {a b : α} (ha : Opt D w s a) (hb : Opt D w t b) : D.word b ⊆ D.word a := by
  classical
  by_contra hn
  have hsub : D.word a ⊂ D.word (D.join a b) := by
    rw [D.wordJoin, Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_union_left, fun h => hn (h ▸ Finset.subset_union_right)⟩
  have hp := mul_pos (sub_pos.mpr hst) (sub_pos.mpr (rate_strict w hw hsub))
  linarith only [cost_mod D w s t a b, ha (D.join a b), hb (D.meet a b), hp]

theorem opt_lattice {t : ℚ} {a b : α} (ha : Opt D w t a) (hb : Opt D w t b) :
    Opt D w t (D.join a b) ∧ Opt D w t (D.meet a b) := by
  have hm := cost_mod D w t t a b
  simp only [sub_self, zero_mul, sub_zero] at hm
  constructor <;> intro x
  · linarith only [hm, hb (D.meet a b), ha x]
  · linarith only [hm, ha (D.join a b), hb x]

variable [Fintype α]

theorem exists_opt (t : ℚ) : ∃ a, Opt D w t a := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (cost D w t)
    ⟨D.lowest, Finset.mem_univ _⟩
  exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩

theorem full_at_negative (hw : ∀ i, 0 < w i) :
    ∃ t : ℚ, ∃ a, Opt D w t a ∧ ∀ i, i ∈ D.word a := by
  let t : ℚ := -(D.base D.highest : ℚ) - 1
  obtain ⟨a, ha⟩ := exists_opt D w t
  refine ⟨t, a, ha, fun i => ?_⟩
  by_contra hi
  have hsub : D.word a ⊂ D.word D.highest :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun j _ => D.fullWord j, fun h => hi (h ▸ D.fullWord i)⟩
  have hlt := rate_strict w hw hsub
  unfold rate at hlt
  have hnat : (D.word a).sum w + 1 ≤ (D.word D.highest).sum w := by
    apply Nat.succ_le_of_lt
    exact_mod_cast hlt
  have hr : rate w (D.word a) + 1 ≤ rate w (D.word D.highest) := by
    unfold rate
    exact_mod_cast hnat
  have ht : t ≤ 0 := by
    have hh : (0 : ℚ) ≤ D.base D.highest := by positivity
    dsimp [t]
    linarith
  have hm := mul_le_mul_of_nonpos_left hr ht
  have hc := ha D.highest
  unfold cost at hc
  have hb : (0 : ℚ) ≤ D.base a := by positivity
  dsimp [t] at *
  linarith only [hm, hc, hb]

theorem opt_upper {a : α} {t : ℚ} (ha : Opt D w t a)
    (hp : 0 < rate w (D.word a)) :
    ∃ u, Opt D w u a ∧ ∀ v, Opt D w v a → v ≤ u := by
  classical
  let lo := Finset.univ.filter (fun b : α => rate w (D.word b) < rate w (D.word a))
  let cross (b : α) : ℚ :=
    ((D.base b : ℚ) - D.base a) / (rate w (D.word a) - rate w (D.word b))
  have hmem : D.lowest ∈ lo := by simpa [lo, D.emptyWord, rate] using hp
  obtain ⟨b, hb, hm⟩ := Finset.exists_min_image lo cross ⟨D.lowest, hmem⟩
  have criterion (b : α) (hb : b ∈ lo) (v : ℚ) :
      cost D w v a ≤ cost D w v b ↔ v ≤ cross b := by
    have hd : 0 < rate w (D.word a) - rate w (D.word b) :=
      sub_pos.mpr (Finset.mem_filter.mp hb).2
    rw [show cross b = _ from rfl, le_div_iff₀ hd]
    unfold cost
    constructor <;> intro h <;> linarith only [h]
  have htu := (criterion b hb t).mp (ha b)
  refine ⟨cross b, ?_, fun v hv => (criterion b hb v).mp (hv b)⟩
  intro x
  by_cases hx : x ∈ lo
  · exact (criterion x hx _).mpr (hm x hx)
  · have hs : rate w (D.word a) ≤ rate w (D.word x) := by
      simpa [lo, not_lt] using hx
    have hh := mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hs)
    have hax := ha x
    unfold cost at *
    linarith only [hh, hax]

theorem opt_near (t : ℚ) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ u, |u - t| < δ → ∀ a, Opt D w u a → Opt D w t a := by
  classical
  obtain ⟨b, hb⟩ := exists_opt D w t
  let rad (a : α) : ℚ := if Opt D w t a then 1 else
    (cost D w t a - cost D w t b) /
      (|rate w (D.word a) - rate w (D.word b)| + 1)
  have gap (a : α) (ha : ¬ Opt D w t a) : cost D w t b < cost D w t a := by
    refine lt_of_le_of_ne (hb a) (fun he => ha ?_)
    intro x
    rw [← he]
    exact hb x
  have hr (a : α) : 0 < rad a := by
    by_cases ha : Opt D w t a
    · simp [rad, ha]
    · simp only [rad, if_neg ha]
      exact div_pos (sub_pos.mpr (gap a ha)) (by positivity)
  obtain ⟨a, _, hm⟩ := Finset.exists_min_image Finset.univ rad ⟨b, Finset.mem_univ _⟩
  refine ⟨rad a, hr a, fun u hu x hx => ?_⟩
  by_contra hn
  have hh := hu.trans_le (hm x (Finset.mem_univ x))
  simp only [rad, if_neg hn] at hh
  rw [lt_div_iff₀ (by positivity)] at hh
  have hprod : (u-t) * (rate w (D.word x) - rate w (D.word b)) ≥
      -(|u-t| * |rate w (D.word x) - rate w (D.word b)|) := by
    rw [← abs_mul]
    exact neg_abs_le _
  have hhx := hx b
  have hab := abs_nonneg (u-t)
  unfold cost at hh hhx
  linarith only [hh, hhx, hprod, hab]

theorem thresholds (hw : ∀ i, 0 < w i) :
    ∃ β : ι → ℚ,
      (∀ t a, Opt D w t a → ∀ i, t < β i → i ∈ D.word a) ∧
      (∀ t a, Opt D w t a → ∀ i, β i < t → i ∉ D.word a) ∧
      (∀ i, (∃ a, Opt D w (β i) a ∧ i ∈ D.word a) ∧
            (∃ a, Opt D w (β i) a ∧ i ∉ D.word a)) := by
  classical
  obtain ⟨s, a₀, ha₀, hf⟩ := full_at_negative D w hw
  have bound (i : ι) : ∃ t, (∃ a, Opt D w t a ∧ i ∈ D.word a) ∧
      ∀ u b, Opt D w u b → i ∈ D.word b → u ≤ t := by
    let S := Finset.univ.filter (fun a : α => (∃ t, Opt D w t a) ∧ i ∈ D.word a)
    have hb (a : α) (ha : a ∈ S) : ∃ u, Opt D w u a ∧ ∀ v, Opt D w v a → v ≤ u := by
      obtain ⟨⟨t, ht⟩, hi⟩ := (Finset.mem_filter.mp ha).2
      apply opt_upper D w ht
      have hh : w i ≤ (D.word a).sum w := Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) hi
      unfold rate
      exact_mod_cast (hw i).trans_le hh
    let endpoint (a : α) := if h : a ∈ S then Classical.choose (hb a h) else 0
    have he (a : α) (h : a ∈ S) :
        Opt D w (endpoint a) a ∧ ∀ v, Opt D w v a → v ≤ endpoint a := by
      simpa only [endpoint, dif_pos h] using Classical.choose_spec (hb a h)
    have hne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, ha₀⟩, hf i⟩⟩
    obtain ⟨a, ha, hm⟩ := Finset.exists_max_image S endpoint hne
    refine ⟨endpoint a, ⟨a, (he a ha).1, (Finset.mem_filter.mp ha).2.2⟩, fun u b hu hi => ?_⟩
    have hbs : b ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hu⟩, hi⟩
    exact ((he b hbs).2 u hu).trans (hm b hbs)
  choose β hβ hmax using bound
  refine ⟨β, ?_, ?_, fun i => ⟨hβ i, ?_⟩⟩
  · intro t a ha i ht
    obtain ⟨b, hb, hi⟩ := hβ i
    exact nested D w hw ht ha hb hi
  · exact fun t a ha i ht hi => (not_le_of_gt ht) (hmax i t a ha hi)
  · obtain ⟨δ, hδ, hnear⟩ := opt_near D w (β i)
    let u := β i + δ / 2
    have hu : β i < u := by dsimp [u]; linarith
    have hdist : |u - β i| < δ := by rw [abs_of_pos (sub_pos.mpr hu)]; dsimp [u]; linarith
    obtain ⟨a, ha⟩ := exists_opt D w u
    exact ⟨a, hnear u hdist a ha, fun hi => (not_le_of_gt hu) (hmax i u a ha hi)⟩

end Market

section Words

variable {α ι : Type} [DecidableEq ι] [Fintype α] [Fintype ι]
  (D : CoverMarket α ι) (w : ι → ℕ) (β : ι → ℚ)

def Implies (i j : ι) : Prop :=
  β i = β j ∧ ∀ a, Opt D w (β i) a → i ∈ D.word a → j ∈ D.word a

def Menu (t : ℚ) (X : Finset ι) : Prop :=
  (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧
    (∀ i j, Implies D w β i j → i ∈ X → j ∈ X)

variable
  (hin : ∀ t a, Opt D w t a → ∀ i, t < β i → i ∈ D.word a)
  (hout : ∀ t a, Opt D w t a → ∀ i, β i < t → i ∉ D.word a)
  (hboth : ∀ i, (∃ a, Opt D w (β i) a ∧ i ∈ D.word a) ∧
                (∃ a, Opt D w (β i) a ∧ i ∉ D.word a))

theorem rel_trans {i j k : ι} (hij : Implies D w β i j) (hjk : Implies D w β j k) :
    Implies D w β i k := by
  refine ⟨hij.1.trans hjk.1, fun a ha hi => hjk.2 a ?_ (hij.2 a ha hi)⟩
  rwa [← hij.1]

include hin hout in
theorem menu_opt {t : ℚ} {a : α} (ha : Opt D w t a) :
    Menu D w β t (D.word a) := by
  refine ⟨hin t a ha, hout t a ha, fun i j hij hi => ?_⟩
  rcases lt_trichotomy t (β i) with h | h | h
  · exact hin t a ha j (h.trans_eq hij.1)
  · exact hij.2 a (h ▸ ha) hi
  · exact (hout t a ha i h hi).elim

theorem small_word (P : α → Prop) (hne : ∃ a, P a)
    (hmeet : ∀ a b, P a → P b → P (D.meet a b)) :
    ∃ a, P a ∧ ∀ b, P b → D.word a ⊆ D.word b := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  let S := Finset.univ.filter P
  have hS (a : α) : a ∈ S ↔ P a := by simp [S]
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S (fun a => (D.word a).card)
    ⟨a₀, (hS a₀).mpr ha₀⟩
  refine ⟨a, (hS a).mp ha, fun b hb => ?_⟩
  have hc := hmin (D.meet a b) ((hS _).mpr (hmeet a b ((hS a).mp ha) hb))
  rw [D.wordMeet] at hc
  have he := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
  exact he ▸ Finset.inter_subset_right

theorem least_opt (t : ℚ) :
    ∃ a, Opt D w t a ∧ ∀ b, Opt D w t b → D.word a ⊆ D.word b :=
  small_word D (Opt D w t) (exists_opt D w t) fun _ _ ha hb => (opt_lattice D w ha hb).2

theorem least_with (t : ℚ) (i : ι) (he : ∃ a, Opt D w t a ∧ i ∈ D.word a) :
    ∃ a, (Opt D w t a ∧ i ∈ D.word a) ∧
      ∀ b, (Opt D w t b ∧ i ∈ D.word b) → D.word a ⊆ D.word b :=
  small_word D (fun a => Opt D w t a ∧ i ∈ D.word a) he fun a b ha hb =>
    ⟨(opt_lattice D w ha.1 hb.1).2, by rw [D.wordMeet]; exact Finset.mem_inter.mpr ⟨ha.2, hb.2⟩⟩

include hin hout hboth in
theorem opt_menu {t : ℚ} {X : Finset ι} (hX : Menu D w β t X) :
    ∃ a, Opt D w t a ∧ D.word a = X := by
  classical
  obtain ⟨b, hb, hbmin⟩ := least_opt D w t
  have hbX : D.word b ⊆ X := by
    intro i hi
    rcases lt_trichotomy t (β i) with h | h | h
    · exact hX.1 i h
    · obtain ⟨a, ha, hia⟩ := (hboth i).2
      exact (hia (hbmin a (h.symm ▸ ha) hi)).elim
    · exact (hout t b hb i h hi).elim
  have cover (i : ι) (hi : i ∈ X) : ∃ a, Opt D w t a ∧ i ∈ D.word a ∧ D.word a ⊆ X := by
    rcases lt_trichotomy t (β i) with h | h | h
    · exact ⟨b, hb, hin t b hb i h, hbX⟩
    · obtain ⟨a, ha, hmin⟩ := least_with D w (β i) i (hboth i).1
      refine ⟨a, h.symm ▸ ha.1, ha.2, fun j hj => ?_⟩
      rcases lt_trichotomy t (β j) with hlt | heq | hgt
      · exact hX.1 j hlt
      · exact hX.2.2 i j ⟨h.symm.trans heq, fun c hc hc' => hmin c ⟨hc, hc'⟩ hj⟩ hi
      · exact (hout t a (h.symm ▸ ha.1) j hgt hj).elim
    · exact (hX.2.1 i h hi).elim
  let S := Finset.univ.filter (fun a : α => Opt D w t a ∧ D.word a ⊆ X)
  have hS (a : α) : a ∈ S ↔ Opt D w t a ∧ D.word a ⊆ X := by simp [S]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (fun a => (D.word a).card)
    ⟨b, (hS b).mpr ⟨hb, hbX⟩⟩
  obtain ⟨hao, haX⟩ := (hS a).mp ha
  refine ⟨a, hao, Finset.Subset.antisymm haX (fun i hi => ?_)⟩
  obtain ⟨c, hco, hci, hcX⟩ := cover i hi
  have hj := (opt_lattice D w hao hco).1
  have hjX : D.word (D.join a c) ⊆ X := by
    rw [D.wordJoin]
    exact Finset.union_subset haX hcX
  have hcard := hmax (D.join a c) ((hS _).mpr ⟨hj, hjX⟩)
  rw [D.wordJoin] at hcard
  have he := Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard
  exact he ▸ Finset.mem_union_right _ hci

noncomputable def tieClass (i : ι) : Finset ι :=
  @Finset.filter ι (fun j => Implies D w β i j ∧ Implies D w β j i)
    (fun _ => Classical.propDecidable _) Finset.univ

include hin hout hboth in
theorem integral_class (i : ι) :
    ∃ n : ℤ, (n : ℚ) = β i *
      rate w (tieClass D w β i) := by
  classical
  obtain ⟨a, ha, hmin⟩ := least_with D w (β i) i (hboth i).1
  let C := tieClass D w β i
  have hc (j : ι) : j ∈ C ↔ Implies D w β i j ∧ Implies D w β j i := by simp [C, tieClass]
  have hsub : C ⊆ D.word a := fun j hj => ((hc j).mp hj).1.2 a ha.1 ha.2
  have hm := menu_opt D w β hin hout ha.1
  have hm' : Menu D w β (β i) (D.word a \ C) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨hm.1 j hj, fun hjc => hj.ne ((hc j).mp hjc).1.1⟩
    · exact fun j hj hj' => hm.2.1 j hj (Finset.mem_sdiff.mp hj').1
    · intro j k hjk hj
      obtain ⟨hja, hjc⟩ := Finset.mem_sdiff.mp hj
      refine Finset.mem_sdiff.mpr ⟨hm.2.2 j k hjk hja, fun hkc => hjc ((hc j).mpr ?_)⟩
      have hji := rel_trans D w β hjk ((hc k).mp hkc).2
      exact ⟨⟨hji.1.symm, fun b hb hbi => hmin b ⟨hb, hbi⟩ hja⟩, hji⟩
  obtain ⟨b, hb, hbw⟩ := opt_menu D w β hin hout hboth hm'
  have hrate : rate w (D.word b) + rate w C = rate w (D.word a) := by
    rw [hbw]
    unfold rate
    exact_mod_cast Finset.sum_sdiff hsub (f := w)
  have hcost := le_antisymm (ha.1 b) (hb a)
  refine ⟨(D.base b : ℤ) - (D.base a : ℤ), ?_⟩
  push_cast
  change (D.base b : ℚ) - D.base a = β i * rate w C
  unfold cost at hcost
  linarith only [hcost, congrArg (fun q : ℚ => β i * q) hrate]

end Words

section Prices

variable {α ι : Type} [DecidableEq ι] [Fintype α] [Fintype ι]
  (D : CoverMarket α ι) (w : ι → ℕ) (β : ι → ℚ)

def shape (t : ℚ) : ℚ := ∑ i, (w i : ℚ) * min 0 (t - β i)

variable
  (hin : ∀ t a, Opt D w t a → ∀ i, t < β i → i ∈ D.word a)
  (hout : ∀ t a, Opt D w t a → ∀ i, β i < t → i ∉ D.word a)

theorem opt_transfer {s t : ℚ} {a b : α}
    (ha : Opt D w s a) (hb : Opt D w t b) (hab : D.word a = D.word b) :
    Opt D w t a := by
  have h := ha b
  unfold cost at h
  rw [hab] at h
  intro x
  have hx := hb x
  unfold cost at hx ⊢
  rw [hab]
  linarith only [h, hx]

include hin hout in
theorem price_segment {s t : ℚ} (hst : s < t)
    (hbreak : ∀ i, ¬ (s < β i ∧ β i < t)) {a b : α}
    (ha : Opt D w s a) (hb : Opt D w t b) :
    cost D w t b - cost D w s a = shape w β t - shape w β s := by
  classical
  let m := (s+t)/2
  have hm₁ : s < m := by dsimp [m]; linarith
  have hm₂ : m < t := by dsimp [m]; linarith
  obtain ⟨c, hc⟩ := exists_opt D w m
  have classify (u : ℚ) (hsu : s < u) (hut : u < t) (d : α)
      (hd : Opt D w u d) (i : ι) : i ∈ D.word d ↔ s < β i := by
    constructor
    · intro hi
      by_contra hn
      exact hout u d hd i ((le_of_not_gt hn).trans_lt hsu) hi
    · intro hi
      have htβ : t ≤ β i := le_of_not_gt (fun h => hbreak i ⟨hi, h⟩)
      exact hin u d hd i (hut.trans_le htβ)
  have interior (u : ℚ) (hsu : s < u) (hut : u < t) : Opt D w u c := by
    obtain ⟨d, hd⟩ := exists_opt D w u
    apply opt_transfer D w hc hd
    ext i
    exact (classify m hm₁ hm₂ c hc i).trans (classify u hsu hut d hd i).symm
  have hcs : Opt D w s c := by
    obtain ⟨δ, hδ, hn⟩ := opt_near D w s
    obtain ⟨u, hsu, hu⟩ := exists_between (lt_min hst (lt_add_of_pos_right s hδ))
    obtain ⟨hut, hus⟩ := lt_min_iff.mp hu
    apply hn u _ c (interior u hsu hut)
    rw [abs_of_pos (sub_pos.mpr hsu)]
    linarith
  have hct : Opt D w t c := by
    obtain ⟨δ, hδ, hn⟩ := opt_near D w t
    obtain ⟨u, hu, hut⟩ := exists_between (max_lt hst (sub_lt_self t hδ))
    obtain ⟨hsu, htu⟩ := max_lt_iff.mp hu
    apply hn u _ c (interior u hsu hut)
    rw [abs_of_neg (sub_neg.mpr hut)]
    linarith
  rw [le_antisymm (ha c) (hcs a), le_antisymm (hb c) (hct b)]
  calc
    cost D w t c - cost D w s c = (t - s) * rate w (D.word c) := by unfold cost; ring
    _ = shape w β t - shape w β s := by
      rw [rate_cast, Finset.mul_sum, shape, shape, ← Finset.sum_sub_distrib]
      have he : D.word c = Finset.univ.filter (fun i => i ∈ D.word c) := by ext i; simp
      conv_lhs => rw [he, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ D.word c
      · have hsβ := (classify m hm₁ hm₂ c hc i).mp hi
        have htβ : t ≤ β i := le_of_not_gt (fun h => hbreak i ⟨hsβ, h⟩)
        rw [if_pos hi, min_eq_right (sub_nonpos.mpr htβ),
          min_eq_right (sub_nonpos.mpr hsβ.le)]
        ring
      · have hβs : β i ≤ s := le_of_not_gt (fun h => hi ((classify m hm₁ hm₂ c hc i).mpr h))
        rw [if_neg hi, min_eq_left (sub_nonneg.mpr (hβs.trans hst.le)),
          min_eq_left (sub_nonneg.mpr hβs), mul_zero, sub_self]

include hin hout in
theorem price_difference {s t : ℚ} (hst : s ≤ t) {a b : α}
    (ha : Opt D w s a) (hb : Opt D w t b) :
    cost D w t b - cost D w s a = shape w β t - shape w β s := by
  classical
  let inside (s t : ℚ) := Finset.univ.filter (fun i => s < β i ∧ β i < t)
  have hm (s t : ℚ) (i : ι) : i ∈ inside s t ↔ s < β i ∧ β i < t := by simp [inside]
  have aux (n : ℕ) : ∀ s t : ℚ, (inside s t).card = n → s ≤ t →
      ∀ a b, Opt D w s a → Opt D w t b →
      cost D w t b - cost D w s a = shape w β t - shape w β s := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s t hn hst a b ha hb
      rcases hst.eq_or_lt with rfl | hlt
      · rw [le_antisymm (hb a) (ha b), sub_self, sub_self]
      by_cases h : ∃ i, i ∈ inside s t
      · obtain ⟨i, hi⟩ := h
        obtain ⟨hsi, hit⟩ := (hm s t i).mp hi
        obtain ⟨c, hc⟩ := exists_opt D w (β i)
        have hleft : inside s (β i) ⊂ inside s t := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => ?_⟩
          · intro j hj
            obtain ⟨h₁, h₂⟩ := (hm _ _ j).mp hj
            exact (hm _ _ j).mpr ⟨h₁, h₂.trans hit⟩
          · exact (lt_irrefl (β i)) ((hm _ _ i).mp (e.symm ▸ hi)).2
        have hright : inside (β i) t ⊂ inside s t := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => ?_⟩
          · intro j hj
            obtain ⟨h₁, h₂⟩ := (hm _ _ j).mp hj
            exact (hm _ _ j).mpr ⟨hsi.trans h₁, h₂⟩
          · exact (lt_irrefl (β i)) ((hm _ _ i).mp (e.symm ▸ hi)).1
        have h₁ := ih _ ((Finset.card_lt_card hleft).trans_eq hn) s (β i) rfl hsi.le a c ha hc
        have h₂ := ih _ ((Finset.card_lt_card hright).trans_eq hn) (β i) t rfl hit.le c b hc hb
        linarith only [h₁, h₂]
      · exact price_segment D w β hin hout hlt (fun i hi => h ⟨i, (hm _ _ i).mpr hi⟩) ha hb
  exact aux _ s t rfl hst a b ha hb

include hin hout in
theorem price_formula :
    ∃ c : ℕ, ∀ t a, Opt D w t a → cost D w t a = (c : ℚ) + shape w β t := by
  classical
  let T := (0 : ℚ) + ∑ i, max 0 (β i) + 1
  have hT (i : ι) : β i < T := by
    have hle : max 0 (β i) ≤ ∑ j, max 0 (β j) :=
      Finset.single_le_sum (fun j _ => le_max_left _ _) (Finset.mem_univ i)
    have hβ : β i ≤ max 0 (β i) := le_max_right _ _
    dsimp [T]
    linarith only [hle, hβ]
  have empty (s : ℚ) (hs : T ≤ s) (a : α) (ha : Opt D w s a) : D.word a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun i => hout s a ha i ((hT i).trans_le hs)
  have zero (s : ℚ) (hs : T ≤ s) : shape w β s = 0 := by
    unfold shape
    apply Finset.sum_eq_zero
    intro i _
    rw [min_eq_left (sub_nonneg.mpr ((hT i).le.trans hs)), mul_zero]
  obtain ⟨b, hb⟩ := exists_opt D w T
  have hbase : cost D w T b = D.base b := by simp [cost, empty T le_rfl b hb, rate]
  refine ⟨D.base b, fun t a ha => ?_⟩
  rcases le_total t T with ht | ht
  · have h := price_difference D w β hin hout ht ha hb
    rw [hbase, zero T le_rfl] at h
    linarith only [h]
  · have h := price_difference D w β hin hout ht hb ha
    rw [hbase, zero T le_rfl] at h
    linarith only [h]

end Prices

section Bipartite

variable {k l r : ℕ}

def Legal (E : Finset (Fin l × Fin r)) (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ edge ∈ E, edge.1 ∈ A ∨ edge.2 ∈ B

def Cover (E : Finset (Fin l × Fin r)) :=
  { ab : Finset (Fin l) × Finset (Fin r) // Legal E ab.1 ab.2 }

noncomputable def coverWord (p : Fin k → Fin l ⊕ Fin r) (A : Finset (Fin l))
    (B : Finset (Fin r)) : Finset (Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun i => (p i).elim (fun x => x ∉ A) (fun y => y ∈ B))

theorem coverWord_mem (p : Fin k → Fin l ⊕ Fin r) (A : Finset (Fin l))
    (B : Finset (Fin r)) (i : Fin k) :
    i ∈ coverWord p A B ↔ (p i).elim (fun x => x ∉ A) (fun y => y ∈ B) := by
  simp [coverWord]

def coverJoin {E : Finset (Fin l × Fin r)} (a b : Cover E) : Cover E :=
  ⟨(a.1.1 ∩ b.1.1, a.1.2 ∪ b.1.2), by
    intro e he
    have ha := a.2 e he
    have hb := b.2 e he
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto⟩

def coverMeet {E : Finset (Fin l × Fin r)} (a b : Cover E) : Cover E :=
  ⟨(a.1.1 ∪ b.1.1, a.1.2 ∩ b.1.2), by
    intro e he
    have ha := a.2 e he
    have hb := b.2 e he
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto⟩

def leftCover (E : Finset (Fin l × Fin r)) : Cover E :=
  ⟨(Finset.univ, ∅), fun e _ => Or.inl (Finset.mem_univ e.1)⟩

def rightCover (E : Finset (Fin l × Fin r)) : Cover E :=
  ⟨(∅, Finset.univ), fun e _ => Or.inr (Finset.mem_univ e.2)⟩

noncomputable def coverMarket (E : Finset (Fin l × Fin r)) (L : Fin l → ℕ)
    (H : Fin r → ℕ) (p : Fin k → Fin l ⊕ Fin r) : CoverMarket (Cover E) (Fin k) where
  word a := coverWord p a.1.1 a.1.2
  base a := a.1.1.sum L + a.1.2.sum H
  join := coverJoin
  meet := coverMeet
  wordJoin a b := by
    ext i
    simp only [coverJoin, Finset.mem_union, coverWord_mem]
    cases p i <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_union, Finset.mem_inter]
    · tauto
  wordMeet a b := by
    ext i
    simp only [coverMeet, Finset.mem_inter, coverWord_mem]
    cases p i <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_union, Finset.mem_inter]
    · tauto
  baseMod a b := by
    have hl : (a.1.1 ∪ b.1.1).sum L + (a.1.1 ∩ b.1.1).sum L =
        a.1.1.sum L + b.1.1.sum L := Finset.sum_union_inter ..
    have hr : (a.1.2 ∪ b.1.2).sum H + (a.1.2 ∩ b.1.2).sum H =
        a.1.2.sum H + b.1.2.sum H := Finset.sum_union_inter ..
    dsimp [coverJoin, coverMeet]
    omega
  lowest := leftCover E
  highest := rightCover E
  emptyWord := by
    ext i
    rw [coverWord_mem]
    cases p i <;> simp [leftCover]
  fullWord i := by
    rw [coverWord_mem]
    cases p i <;> simp [rightCover]

end Bipartite

end PEqualNP.Outside.L_lib_2542

theorem PEqualNP.Outside.L_lib_2542 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : ℕ) (w : Fin k → ℕ), (∀ i, 0 < w i) →
  let entry := fun (leftSize rightSize : ℕ) (G : Finset (Fin leftSize × Fin rightSize))
      (u : Fin leftSize → ℕ) (v : Fin rightSize → ℕ) (p : Fin k → Fin leftSize ⊕ Fin rightSize)
      (t : ℚ) (X : Finset (Fin k)) (z : ℚ) =>
    let legal := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      ∀ edge ∈ G, edge.1 ∈ A ∨ edge.2 ∈ B
    let word := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      Finset.univ.filter (fun i => (p i).elim (fun l => l ∉ A) (fun r => r ∈ B))
    let price := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      ((A.sum u + B.sum v : ℕ) : ℚ) + t * (((word A B).sum w : ℕ) : ℚ)
    ∃ A B, legal A B ∧ word A B = X ∧ price A B = z ∧
      ∀ A' B', legal A' B' → z ≤ price A' B'
  let ties := fun (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) =>
    (∀ i, R i i) ∧ (∀ i j l, R i j → R j l → R i l) ∧
    (∀ i j, R i j → β i = β j) ∧
    (∀ i, ∃ num : ℤ, (num : ℚ) = β i *
      (((Finset.univ.filter (fun j => R i j ∧ R j i)).sum w : ℕ) : ℚ))
  let menu := fun (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
      (t : ℚ) (X : Finset (Fin k)) =>
    (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧
    (∀ i j, R i j → i ∈ X → j ∈ X)
  let curve := fun (c : ℕ) (β : Fin k → ℚ) (t : ℚ) =>
    (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i)
  ∀ (l r : ℕ) (E : Finset (Fin l × Fin r)) (L : Fin l → ℕ) (H : Fin r → ℕ)
    (port : Fin k → Fin l ⊕ Fin r), Function.Injective port →
    ∃ (c : ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop), ties β R ∧
      ∀ priceLevel mask value, entry l r E L H port priceLevel mask value ↔
        menu β R priceLevel mask ∧ value = curve c β priceLevel := by
  intro k w hw
  dsimp only
  intro l r E L H p _
  let D := PEqualNP.Outside.L_lib_2542.coverMarket E L H p
  letI : Fintype (PEqualNP.Outside.L_lib_2542.Cover E) := by
    unfold PEqualNP.Outside.L_lib_2542.Cover
    exact Fintype.ofFinite _
  obtain ⟨β, hin, hout, hboth⟩ := PEqualNP.Outside.L_lib_2542.thresholds D w hw
  obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_2542.price_formula D w β hin hout
  refine ⟨c, β, PEqualNP.Outside.L_lib_2542.Implies D w β, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i => ⟨rfl, fun _ _ hi => hi⟩
  · exact fun _ _ _ => PEqualNP.Outside.L_lib_2542.rel_trans D w β
  · exact fun _ _ hij => hij.1
  · exact PEqualNP.Outside.L_lib_2542.integral_class D w β hin hout hboth
  intro t X z
  constructor
  · rintro ⟨A, B, hlegal, hword, hz, hmin⟩
    let a : PEqualNP.Outside.L_lib_2542.Cover E := ⟨(A, B), hlegal⟩
    have hwa : D.word a = X := hword
    have hza : PEqualNP.Outside.L_lib_2542.cost D w t a = z := hz
    have ha : PEqualNP.Outside.L_lib_2542.Opt D w t a := by
      intro b
      rw [hza]
      exact hmin b.1.1 b.1.2 b.2
    have hm := PEqualNP.Outside.L_lib_2542.menu_opt D w β hin hout ha
    rw [hwa] at hm
    exact ⟨hm, hza.symm.trans (hc t a ha)⟩
  · rintro ⟨hm, hz⟩
    obtain ⟨a, ha, hword⟩ := PEqualNP.Outside.L_lib_2542.opt_menu D w β hin hout hboth hm
    have hza : PEqualNP.Outside.L_lib_2542.cost D w t a = z := (hc t a ha).trans hz.symm
    refine ⟨a.1.1, a.1.2, a.2, hword, hza, fun A B hlegal => ?_⟩
    let b : PEqualNP.Outside.L_lib_2542.Cover E := ⟨(A, B), hlegal⟩
    exact hza.symm.le.trans (ha b)
