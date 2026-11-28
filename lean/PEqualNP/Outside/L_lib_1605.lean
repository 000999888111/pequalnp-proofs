import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1605_aux

open Classical

section Common

variable {n : Nat}

def branch (tree : Finset (Finset (Fin n))) (U : Finset (Fin n)) : Prop :=
  U ∈ tree ∧ 2 ≤ U.card

def live (W : Fin n → Fin n → Nat) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, 0 < W i (p i))

def splits (W : Fin n → Fin n → Nat) (left right : Finset (Fin n) → Finset (Fin n))
    (U : Finset (Fin n)) : Nat :=
  ((live W).image (fun p => ((left U).image (fun i => p i), (right U).image (fun i => p i)))).card

def auxUnion (A B : Finset (Fin n)) : Finset (Fin n) := A ∪ B

def auxOutVal (W : Fin n → Fin n → Nat) (x : Fin n → Fin n) : Nat :=
  if Function.Injective x then ∏ i, W i (x i) else 0

def auxMulCard {m : Nat} (scope : Fin m → Finset (Fin n)) (op : Fin m → Fin 4)
    (U : Finset (Fin n)) : Nat :=
  (Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)).card

lemma list_map_sum_toList {α : Type*} (s : Finset α) (f : α → Nat) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (Multiset.map f (s.toList : Multiset α)).sum = (s.val.map f).sum
  rw [Finset.coe_toList]

lemma left_card_lt {tree : Finset (Finset (Fin n))} {left right : Finset (Fin n) → Finset (Fin n)}
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    {U : Finset (Fin n)} (hU : branch tree U) :
    (left U).card < U.card := by
  obtain ⟨hL, hR, hdisj, hunion⟩ := hbr U hU
  have hRpos : 0 < (right U).card := Finset.card_pos.mpr (hne _ hR)
  have hcard : (left U).card + (right U).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

lemma right_card_lt {tree : Finset (Finset (Fin n))} {left right : Finset (Fin n) → Finset (Fin n)}
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    {U : Finset (Fin n)} (hU : branch tree U) :
    (right U).card < U.card := by
  obtain ⟨hL, hR, hdisj, hunion⟩ := hbr U hU
  have hLpos : 0 < (left U).card := Finset.card_pos.mpr (hne _ hL)
  have hcard : (left U).card + (right U).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

end Common

section LowerBound

variable {n : Nat} {W : Fin n → Fin n → Nat}
variable {tree : Finset (Finset (Fin n))} {left right : Finset (Fin n) → Finset (Fin n)}
variable {m : Nat} {scope : Fin m → Finset (Fin n)} {op : Fin m → Fin 4}
variable {val : Fin m → (Fin n → Fin n) → Nat} {out : Fin m}

def GateValid (W : Fin n → Fin n → Nat) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n))
    (scope : Fin m → Finset (Fin n)) (op : Fin m → Fin 4)
    (val : Fin m → (Fin n → Fin n) → Nat) (g : Fin m) : Prop :=
  (op g = 0 ∧ ∀ x, val g x = 0) ∨
  (op g = 1 ∧ ∃ i j, scope g = {i} ∧ ∀ x, val g x = if x i = j then W i j else 0) ∨
  (op g = 2 ∧ ∃ a b, a < g ∧ b < g ∧ scope a = scope g ∧ scope b = scope g ∧
    ∀ x, val g x = val a x + val b x) ∨
  (op g = 3 ∧ branch tree (scope g) ∧ ∃ a b, a < g ∧ b < g ∧
    scope a = left (scope g) ∧ scope b = right (scope g) ∧
    ∀ x, val g x = val a x * val b x)

lemma val_congr_on_scope
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hgv : ∀ g, GateValid W tree left right scope op val g) :
    ∀ (k : Nat) (g : Fin m), g.val < k →
      ∀ x y : Fin n → Fin n, (∀ i ∈ scope g, x i = y i) → val g x = val g y := by
  intro k
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg x y hxy
    rcases hgv g with ⟨_, h0⟩ | ⟨_, i, j, hsc, h1⟩ | ⟨_, a, b, ha, hb, hsa, hsb, h2⟩ |
      ⟨_, hbrg, a, b, ha, hb, hsa, hsb, h3⟩
    · rw [h0 x, h0 y]
    · rw [h1 x, h1 y]
      have hi : x i = y i := hxy i (by rw [hsc]; exact Finset.mem_singleton_self i)
      rw [hi]
    · rw [h2 x, h2 y]
      have ha' := ih a (by omega) x y (fun i hi => hxy i (hsa ▸ hi))
      have hb' := ih b (by omega) x y (fun i hi => hxy i (hsb ▸ hi))
      rw [ha', hb']
    · rw [h3 x, h3 y]
      obtain ⟨_, _, _, hunion⟩ := hbr (scope g) hbrg
      have hsubL : scope a ⊆ scope g := by
        intro i hi
        rw [← hunion]
        exact Finset.mem_union_left (right (scope g)) (hsa ▸ hi)
      have hsubR : scope b ⊆ scope g := by
        intro i hi
        rw [← hunion]
        exact Finset.mem_union_right (left (scope g)) (hsb ▸ hi)
      have ha' := ih a (by omega) x y (fun i hi => hxy i (hsubL hi))
      have hb' := ih b (by omega) x y (fun i hi => hxy i (hsubR hi))
      rw [ha', hb']

def Supports (scope : Fin m → Finset (Fin n)) (val : Fin m → (Fin n → Fin n) → Nat)
    (x : Fin n → Fin n) (g h : Fin m) : Prop :=
  0 < val h x ∧ ∀ y : Fin n → Fin n, (∀ i, i ∉ scope h → y i = x i) → 0 < val h y → 0 < val g y

lemma supports_refl {x : Fin n → Fin n} {g : Fin m} (hpos : 0 < val g x) :
    Supports scope val x g g :=
  ⟨hpos, fun _ _ hy => hy⟩

lemma supports_trans {x : Fin n → Fin n} {g h h' : Fin m}
    (h1 : Supports scope val x g h) (h2 : Supports scope val x h h')
    (hsub : scope h' ⊆ scope h) :
    Supports scope val x g h' :=
  ⟨h2.1, fun y hy hpos => h1.2 y (fun i hi => hy i (fun hi' => hi (hsub hi'))) (h2.2 y hy hpos)⟩

lemma descend_to_mul
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hgv : ∀ g, GateValid W tree left right scope op val g)
    {x : Fin n → Fin n} {U : Finset (Fin n)} (hU : branch tree U) :
    ∀ (k : Nat) (g : Fin m), g.val < k → scope g = U → Supports scope val x out g →
      ∃ gm : Fin m, scope gm = U ∧ op gm = 3 ∧ Supports scope val x out gm := by
  intro k
  induction k with
  | zero => intro g hg; omega
  | succ k ih =>
    intro g hg hsc hsup
    rcases hgv g with ⟨_, h0⟩ | ⟨_, i, j, hsc1, _⟩ | ⟨_, a, b, ha, hb, hsa, hsb, h2⟩ |
      ⟨hop3, _, _⟩
    · have := hsup.1; rw [h0 x] at this; omega
    · have hc : U.card = 1 := by rw [← hsc, hsc1, Finset.card_singleton]
      have := hU.2; omega
    · have hpos : 0 < val a x + val b x := by rw [← h2 x]; exact hsup.1
      by_cases ha_pos : 0 < val a x
      · have hsup_a : Supports scope val x g a := by
          refine ⟨ha_pos, fun y _ hy => ?_⟩
          rw [h2 y]; omega
        exact ih a (by omega) (hsa.trans hsc)
          (supports_trans hsup hsup_a (by rw [hsa]))
      · have hb_pos : 0 < val b x := by omega
        have hsup_b : Supports scope val x g b := by
          refine ⟨hb_pos, fun y _ hy => ?_⟩
          rw [h2 y]; omega
        exact ih b (by omega) (hsb.trans hsc)
          (supports_trans hsup hsup_b (by rw [hsb]))
    · exact ⟨g, hsc, hop3, hsup⟩

lemma mul_children_support
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hgv : ∀ g, GateValid W tree left right scope op val g)
    {x : Fin n → Fin n} {gm : Fin m} (hop3 : op gm = 3)
    (hsup : Supports scope val x out gm) :
    ∃ a b : Fin m, scope a = left (scope gm) ∧ scope b = right (scope gm) ∧
      Supports scope val x out a ∧ Supports scope val x out b := by
  rcases hgv gm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hbrg, a, b, ha, hb, hsa, hsb, h3⟩
  · omega
  · omega
  · omega
  · obtain ⟨_, _, hdisj, hunion⟩ := hbr (scope gm) hbrg
    have hprod : 0 < val a x * val b x := by rw [← h3 x]; exact hsup.1
    have ha_pos : 0 < val a x := Nat.pos_of_mul_pos_right hprod
    have hb_pos : 0 < val b x := Nat.pos_of_mul_pos_left hprod
    have hsup_ga : Supports scope val x gm a := by
      refine ⟨ha_pos, fun y hy ha_y => ?_⟩
      have hby : val b y = val b x := by
        apply val_congr_on_scope hbr hgv (b.val + 1) b (Nat.lt_succ_self _)
        intro i hi
        apply hy i
        rw [hsa]
        rw [hsb] at hi
        exact Finset.disjoint_right.mp hdisj hi
      rw [h3 y, hby]
      exact Nat.mul_pos ha_y hb_pos
    have hsup_gb : Supports scope val x gm b := by
      refine ⟨hb_pos, fun y hy hb_y => ?_⟩
      have hay : val a y = val a x := by
        apply val_congr_on_scope hbr hgv (a.val + 1) a (Nat.lt_succ_self _)
        intro i hi
        apply hy i
        rw [hsb]
        rw [hsa] at hi
        exact Finset.disjoint_left.mp hdisj hi
      rw [h3 y, hay]
      exact Nat.mul_pos ha_pos hb_y
    have hsubL : scope a ⊆ scope gm := by
      intro i hi; rw [← hunion]; exact Finset.mem_union_left (right (scope gm)) (hsa ▸ hi)
    have hsubR : scope b ⊆ scope gm := by
      intro i hi; rw [← hunion]; exact Finset.mem_union_right (left (scope gm)) (hsb ▸ hi)
    exact ⟨a, b, hsa, hsb, supports_trans hsup hsup_ga hsubL, supports_trans hsup hsup_gb hsubR⟩

lemma exists_supporting_gate
    (hroot : Finset.univ ∈ tree)
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hpar : ∀ U ∈ tree, U ≠ Finset.univ → ∃! P, branch tree P ∧ (left P = U ∨ right P = U))
    (hout_sc : scope out = Finset.univ)
    (hgv : ∀ g, GateValid W tree left right scope op val g)
    {x : Fin n → Fin n} (hpos : 0 < val out x) :
    ∀ (d : Nat) (U : Finset (Fin n)), U ∈ tree → n - U.card ≤ d →
      ∃ g : Fin m, scope g = U ∧ Supports scope val x out g := by
  intro d
  induction d with
  | zero =>
    intro U hU hcard
    have hUcard : U.card = n := by
      have hle : U.card ≤ n := by simpa using Finset.card_le_univ U
      omega
    have hUeq : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hUcard)
    exact ⟨out, hout_sc.trans hUeq.symm, supports_refl hpos⟩
  | succ d ih =>
    intro U hU hcard
    by_cases hUroot : U = Finset.univ
    · exact ⟨out, hout_sc.trans hUroot.symm, supports_refl hpos⟩
    · obtain ⟨P, ⟨hbrP, hLR⟩, _⟩ := hpar U hU hUroot
      have hUltP : U.card < P.card := by
        rcases hLR with rfl | rfl
        · exact left_card_lt hne hbr hbrP
        · exact right_card_lt hne hbr hbrP
      have hPle : P.card ≤ n := by simpa using Finset.card_le_univ P
      obtain ⟨gP, hscP, hsupP⟩ := ih P hbrP.1 (by omega)
      obtain ⟨gm, hscm, hopm, hsupm⟩ := descend_to_mul hbr hgv hbrP m gP gP.isLt hscP hsupP
      obtain ⟨a, b, hsa, hsb, hsupa, hsupb⟩ := mul_children_support hbr hgv hopm hsupm
      rcases hLR with hL | hR
      · exact ⟨a, hsa.trans (by rw [hscm, hL]), hsupa⟩
      · exact ⟨b, hsb.trans (by rw [hscm, hR]), hsupb⟩

lemma image_eq_of_swap_injective {S : Finset (Fin n)} {p1 p2 : Equiv.Perm (Fin n)}
    (hinj : Function.Injective (fun i : Fin n => if i ∈ S then p2 i else p1 i)) :
    S.image (fun i => p2 i) = S.image (fun i => p1 i) := by
  have hdisj : Disjoint (S.image (fun i => p2 i)) (Sᶜ.image (fun i => p1 i)) := by
    rw [Finset.disjoint_left]
    intro y hy2 hy1
    rcases Finset.mem_image.mp hy2 with ⟨i, hiS, rfl⟩
    rcases Finset.mem_image.mp hy1 with ⟨j, hjSc, hjeq⟩
    have hjnotS : j ∉ S := Finset.mem_compl.mp hjSc
    have hyeq : (if i ∈ S then p2 i else p1 i) = (if j ∈ S then p2 j else p1 j) := by
      rw [if_pos hiS, if_neg hjnotS, hjeq]
    have hij : i = j := hinj hyeq
    exact hjnotS (hij ▸ hiS)
  have hsub : S.image (fun i => p2 i) ⊆ S.image (fun i => p1 i) := by
    intro y hy
    have hnot : y ∉ Sᶜ.image (fun i => p1 i) := Finset.disjoint_left.mp hdisj hy
    obtain ⟨j, hj⟩ := p1.surjective y
    by_cases hjS : j ∈ S
    · exact Finset.mem_image.mpr ⟨j, hjS, hj⟩
    · exfalso; exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_compl.mpr hjS, hj⟩)
  have hcard : (S.image (fun i => p1 i)).card ≤ (S.image (fun i => p2 i)).card := by
    rw [Finset.card_image_of_injective S p1.injective, Finset.card_image_of_injective S p2.injective]
  exact Finset.eq_of_subset_of_card_le hsub hcard

lemma splits_le_mulCount
    (hroot : Finset.univ ∈ tree)
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hpar : ∀ U ∈ tree, U ≠ Finset.univ → ∃! P, branch tree P ∧ (left P = U ∨ right P = U))
    (hout_sc : scope out = Finset.univ)
    (hout_val : ∀ x, val out x = if Function.Injective x then ∏ i, W i (x i) else 0)
    (hgv : ∀ g, GateValid W tree left right scope op val g)
    {U : Finset (Fin n)} (hU : branch tree U) :
    splits W left right U ≤ (Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)).card := by
  let Mset := Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)
  let Sset := (live W).image (fun p => ((left U).image (fun i => p i), (right U).image (fun i => p i)))
  have hex : ∀ p ∈ live W, ∃ gm ∈ Mset, Supports scope val p out gm := by
    intro p hp
    have hWpos : ∀ i, 0 < W i (p i) := (Finset.mem_filter.mp hp).2
    have hpos : 0 < val out p := by
      rw [hout_val p, if_pos p.injective]
      exact Finset.prod_pos (fun i _ => hWpos i)
    obtain ⟨gU, hscU, hsupU⟩ := exists_supporting_gate hroot hne hbr hpar hout_sc hgv hpos
      (n - U.card) U hU.1 (le_refl _)
    obtain ⟨gm, hscm, hopm, hsupm⟩ := descend_to_mul hbr hgv hU m gU gU.isLt hscU hsupU
    exact ⟨gm, Finset.mem_filter.mpr ⟨Finset.mem_univ gm, hscm, hopm⟩, hsupm⟩
  have huniq : ∀ p1 ∈ live W, ∀ p2 ∈ live W, ∀ gm ∈ Mset,
      Supports scope val p1 out gm → Supports scope val p2 out gm →
      ((left U).image (fun i => p1 i), (right U).image (fun i => p1 i)) =
      ((left U).image (fun i => p2 i), (right U).image (fun i => p2 i)) := by
    intro p1 _ p2 _ gm hgm hsup1 hsup2
    have hscm : scope gm = U := (Finset.mem_filter.mp hgm).2.1
    have hopm : op gm = 3 := (Finset.mem_filter.mp hgm).2.2
    rcases hgv gm with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, a', b', _, _, hsa', hsb', h3⟩
    · omega
    · omega
    · omega
    · have hprod2 : 0 < val a' p2 * val b' p2 := by rw [← h3 p2]; exact hsup2.1
      have ha'2 : 0 < val a' p2 := Nat.pos_of_mul_pos_right hprod2
      have hb'2 : 0 < val b' p2 := Nat.pos_of_mul_pos_left hprod2
      have hsup1_a' : Supports scope val p1 out a' := by
        obtain ⟨_, _, hdisj, hunion⟩ := hbr (scope gm) (hscm ▸ hU)
        have hprod1 : 0 < val a' p1 * val b' p1 := by rw [← h3 p1]; exact hsup1.1
        have ha'1 : 0 < val a' p1 := Nat.pos_of_mul_pos_right hprod1
        have hb'1 : 0 < val b' p1 := Nat.pos_of_mul_pos_left hprod1
        have hsup_ga' : Supports scope val p1 gm a' := by
          refine ⟨ha'1, fun y hy hay => ?_⟩
          have hby : val b' y = val b' p1 := by
            apply val_congr_on_scope hbr hgv (b'.val + 1) b' (Nat.lt_succ_self _)
            intro i hi
            apply hy i
            rw [hsa']; rw [hsb'] at hi
            exact Finset.disjoint_right.mp hdisj hi
          rw [h3 y, hby]
          exact Nat.mul_pos hay hb'1
        have hsubL : scope a' ⊆ scope gm := by
          intro i hi; rw [← hunion]; exact Finset.mem_union_left (right (scope gm)) (hsa' ▸ hi)
        exact supports_trans hsup1 hsup_ga' hsubL
      have hsup1_b' : Supports scope val p1 out b' := by
        obtain ⟨_, _, hdisj, hunion⟩ := hbr (scope gm) (hscm ▸ hU)
        have hprod1 : 0 < val a' p1 * val b' p1 := by rw [← h3 p1]; exact hsup1.1
        have ha'1 : 0 < val a' p1 := Nat.pos_of_mul_pos_right hprod1
        have hb'1 : 0 < val b' p1 := Nat.pos_of_mul_pos_left hprod1
        have hsup_gb' : Supports scope val p1 gm b' := by
          refine ⟨hb'1, fun y hy hby => ?_⟩
          have hay : val a' y = val a' p1 := by
            apply val_congr_on_scope hbr hgv (a'.val + 1) a' (Nat.lt_succ_self _)
            intro i hi
            apply hy i
            rw [hsb']; rw [hsa'] at hi
            exact Finset.disjoint_left.mp hdisj hi
          rw [h3 y, hay]
          exact Nat.mul_pos ha'1 hby
        have hsubR : scope b' ⊆ scope gm := by
          intro i hi; rw [← hunion]; exact Finset.mem_union_right (left (scope gm)) (hsb' ▸ hi)
        exact supports_trans hsup1 hsup_gb' hsubR
      have hL : (left U).image (fun i => p2 i) = (left U).image (fun i => p1 i) := by
        apply image_eq_of_swap_injective
        let y : Fin n → Fin n := fun i => if i ∈ left U then p2 i else p1 i
        have hy_a : val a' y = val a' p2 := by
          apply val_congr_on_scope hbr hgv (a'.val + 1) a' (Nat.lt_succ_self _)
          intro i hi
          have hiL : i ∈ left U := by rwa [hsa', hscm] at hi
          simp [y, hiL]
        have hy_out : 0 < val out y := by
          apply hsup1_a'.2 y
          · intro i hi
            have hiL : i ∉ left U := by rwa [hsa', hscm] at hi
            simp [y, hiL]
          · rw [hy_a]; exact ha'2
        rw [hout_val y] at hy_out
        by_contra hninj
        rw [if_neg hninj] at hy_out
        omega
      have hR : (right U).image (fun i => p2 i) = (right U).image (fun i => p1 i) := by
        apply image_eq_of_swap_injective
        let y : Fin n → Fin n := fun i => if i ∈ right U then p2 i else p1 i
        have hy_b : val b' y = val b' p2 := by
          apply val_congr_on_scope hbr hgv (b'.val + 1) b' (Nat.lt_succ_self _)
          intro i hi
          have hiR : i ∈ right U := by rwa [hsb', hscm] at hi
          simp [y, hiR]
        have hy_out : 0 < val out y := by
          apply hsup1_b'.2 y
          · intro i hi
            have hiR : i ∉ right U := by rwa [hsb', hscm] at hi
            simp [y, hiR]
          · rw [hy_b]; exact hb'2
        rw [hout_val y] at hy_out
        by_contra hninj
        rw [if_neg hninj] at hy_out
        omega
      exact Prod.ext hL.symm hR.symm
  let f : Finset (Fin n) × Finset (Fin n) → Fin m := fun s =>
    if hs : s ∈ Sset then
      let p := Classical.choose (Finset.mem_image.mp hs)
      have hp : p ∈ live W := (Classical.choose_spec (Finset.mem_image.mp hs)).1
      Classical.choose (hex p hp)
    else out
  have hf_mem : ∀ s ∈ Sset, f s ∈ Mset := by
    intro s hs
    dsimp only [f]
    split_ifs
    exact (Classical.choose_spec (hex _ (Classical.choose_spec (Finset.mem_image.mp hs)).1)).1
  have hf_inj : Set.InjOn f Sset := by
    intro s1 hs1 s2 hs2 heq
    have hs1' := Classical.choose_spec (Finset.mem_image.mp hs1)
    have hs2' := Classical.choose_spec (Finset.mem_image.mp hs2)
    let p1 := Classical.choose (Finset.mem_image.mp hs1)
    let p2 := Classical.choose (Finset.mem_image.mp hs2)
    have hgm1 := Classical.choose_spec (hex p1 hs1'.1)
    have hgm2 := Classical.choose_spec (hex p2 hs2'.1)
    have hgm_eq : Classical.choose (hex p1 hs1'.1) = Classical.choose (hex p2 hs2'.1) := by
      dsimp only [f] at heq
      split_ifs at heq <;> first | exact heq | contradiction
    have hpeq := huniq p1 hs1'.1 p2 hs2'.1 (Classical.choose (hex p1 hs1'.1)) hgm1.1 hgm1.2
      (hgm_eq ▸ hgm2.2)
    rw [← hs1'.2, ← hs2'.2, hpeq]
  exact Finset.card_le_card_of_injOn f hf_mem hf_inj

end LowerBound

section UpperBound

variable {n : Nat}

structure GateRec (n : Nat) where
  scope : Finset (Fin n)
  op : Fin 4
  val : (Fin n → Fin n) → Nat

def targetVal (W : Fin n → Fin n → Nat) (U S : Finset (Fin n)) (x : Fin n → Fin n) : Nat :=
  if (∀ i ∈ U, ∀ j ∈ U, x i = x j → i = j) ∧ U.image x = S then
    ∏ i ∈ U, W i (x i)
  else 0

def colSets (W : Fin n → Fin n → Nat) (U : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (live W).image (fun p => U.image (fun i => p i))

def livePairs (W : Fin n → Fin n → Nat) (left right : Finset (Fin n) → Finset (Fin n))
    (U S : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  ((live W).image (fun p => ((left U).image (fun i => p i), (right U).image (fun i => p i)))).filter
    (fun pr => pr.1 ∪ pr.2 = S)

lemma livePairs_nonempty {W : Fin n → Fin n → Nat} {left right : Finset (Fin n) → Finset (Fin n)}
    {U S : Finset (Fin n)} (hunion : left U ∪ right U = U) (hS : S ∈ colSets W U) :
    (livePairs W left right U S).Nonempty := by
  rcases Finset.mem_image.mp hS with ⟨p, hp, rfl⟩
  refine ⟨((left U).image p, (right U).image p), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
  · rw [← Finset.image_union, hunion]

lemma targetVal_leaf {W : Fin n → Fin n → Nat} {i j : Fin n} (x : Fin n → Fin n) :
    targetVal W {i} {j} x = if x i = j then W i j else 0 := by
  unfold targetVal
  have hinj : ∀ a ∈ ({i} : Finset (Fin n)), ∀ b ∈ ({i} : Finset (Fin n)), x a = x b → a = b := by
    intro a ha b hb _
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
  have himg : ({i} : Finset (Fin n)).image x = {j} ↔ x i = j := by
    simp [Finset.image_singleton]
  by_cases hx : x i = j
  · rw [if_pos ⟨hinj, himg.mpr hx⟩, if_pos hx, Finset.prod_singleton, hx]
  · rw [if_neg (fun h => hx (himg.mp h.2)), if_neg hx]

lemma targetVal_root {W : Fin n → Fin n → Nat} (x : Fin n → Fin n) :
    targetVal W Finset.univ Finset.univ x =
      if Function.Injective x then ∏ i, W i (x i) else 0 := by
  unfold targetVal
  by_cases hinj : Function.Injective x
  · have h1 : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
        x i = x j → i = j := fun i _ j _ h => hinj h
    have h2 : (Finset.univ : Finset (Fin n)).image x = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rw [if_pos ⟨h1, h2⟩, if_pos hinj]
  · rw [if_neg (fun h => hinj (fun i j hij => h.1 i (Finset.mem_univ i) j (Finset.mem_univ j) hij)),
      if_neg hinj]

lemma targetVal_mul_pair {W : Fin n → Fin n → Nat} {L R A B : Finset (Fin n)}
    (hdisjLR : Disjoint L R) (hdisjAB : Disjoint A B) (x : Fin n → Fin n) :
    targetVal W L A x * targetVal W R B x =
      if (∀ i ∈ L ∪ R, ∀ j ∈ L ∪ R, x i = x j → i = j) ∧ L.image x = A ∧ R.image x = B then
        ∏ i ∈ L ∪ R, W i (x i)
      else 0 := by
  unfold targetVal
  by_cases hL : (∀ i ∈ L, ∀ j ∈ L, x i = x j → i = j) ∧ L.image x = A
  · by_cases hR : (∀ i ∈ R, ∀ j ∈ R, x i = x j → i = j) ∧ R.image x = B
    · have hinjU : ∀ i ∈ L ∪ R, ∀ j ∈ L ∪ R, x i = x j → i = j := by
        intro i hi j hj hij
        rcases Finset.mem_union.mp hi with hiL | hiR <;> rcases Finset.mem_union.mp hj with hjL | hjR
        · exact hL.1 i hiL j hjL hij
        · exfalso
          have hxi : x i ∈ A := hL.2 ▸ Finset.mem_image_of_mem x hiL
          have hxj : x j ∈ B := hR.2 ▸ Finset.mem_image_of_mem x hjR
          exact Finset.disjoint_left.mp hdisjAB hxi (hij ▸ hxj)
        · exfalso
          have hxi : x i ∈ B := hR.2 ▸ Finset.mem_image_of_mem x hiR
          have hxj : x j ∈ A := hL.2 ▸ Finset.mem_image_of_mem x hjL
          exact Finset.disjoint_left.mp hdisjAB hxj (hij ▸ hxi)
        · exact hR.1 i hiR j hjR hij
      rw [if_pos hL, if_pos hR, if_pos ⟨hinjU, hL.2, hR.2⟩, Finset.prod_union hdisjLR]
    · rw [if_pos hL, if_neg hR, mul_zero, if_neg]
      rintro ⟨hinjU, hLA, hRB⟩
      exact hR ⟨fun i hi j hj hij => hinjU i (Finset.mem_union_right L hi) j (Finset.mem_union_right L hj) hij, hRB⟩
  · rw [if_neg hL, zero_mul, if_neg]
    rintro ⟨hinjU, hLA, hRB⟩
    exact hL ⟨fun i hi j hj hij => hinjU i (Finset.mem_union_left R hi) j (Finset.mem_union_left R hj) hij, hLA⟩

lemma sum_targetVal_livePairs {W : Fin n → Fin n → Nat}
    {left right : Finset (Fin n) → Finset (Fin n)}
    {U S : Finset (Fin n)}
    (hdisj : Disjoint (left U) (right U)) (hunion : left U ∪ right U = U)
    (hS : S ∈ colSets W U) (x : Fin n → Fin n) :
    (∑ pr ∈ livePairs W left right U S, targetVal W (left U) pr.1 x * targetVal W (right U) pr.2 x) =
      targetVal W U S x := by
  have hterm : ∀ pr ∈ livePairs W left right U S,
      targetVal W (left U) pr.1 x * targetVal W (right U) pr.2 x =
        if (∀ i ∈ U, ∀ j ∈ U, x i = x j → i = j) ∧ (left U).image x = pr.1 ∧ (right U).image x = pr.2 then
          ∏ i ∈ U, W i (x i)
        else 0 := by
    intro pr hpr
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hpr).1 with ⟨p, _, hp⟩
    have hdisjAB : Disjoint pr.1 pr.2 := by
      rw [← hp]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨i, hiL, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨j, hjR, hij⟩
      exact Finset.disjoint_left.mp hdisj hiL (p.injective hij ▸ hjR)
    rw [targetVal_mul_pair hdisj hdisjAB x, hunion]
  rw [Finset.sum_congr rfl hterm]
  unfold targetVal
  by_cases hx : (∀ i ∈ U, ∀ j ∈ U, x i = x j → i = j) ∧ U.image x = S
  · rw [if_pos hx]
    by_cases hWpos : ∀ i ∈ U, 0 < W i (x i)
    · rcases Finset.mem_image.mp hS with ⟨p, hp, hpS⟩
      have hWlive : ∀ i, 0 < W i (p i) := (Finset.mem_filter.mp hp).2
      let qf : Fin n → Fin n := fun i => if i ∈ U then x i else p i
      have hqinj : Function.Injective qf := by
        intro i j hij
        by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
        · simp only [qf, if_pos hi, if_pos hj] at hij
          exact hx.1 i hi j hj hij
        · exfalso
          simp only [qf, if_pos hi, if_neg hj] at hij
          have hxi : x i ∈ S := hx.2 ▸ Finset.mem_image_of_mem x hi
          rw [← hpS] at hxi
          rcases Finset.mem_image.mp hxi with ⟨k, hkU, hkeq⟩
          have : k = j := p.injective (hkeq.trans hij)
          exact hj (this ▸ hkU)
        · exfalso
          simp only [qf, if_neg hi, if_pos hj] at hij
          have hxj : x j ∈ S := hx.2 ▸ Finset.mem_image_of_mem x hj
          rw [← hpS] at hxj
          rcases Finset.mem_image.mp hxj with ⟨k, hkU, hkeq⟩
          have : k = i := p.injective (hkeq.trans hij.symm)
          exact hi (this ▸ hkU)
        · simp only [qf, if_neg hi, if_neg hj] at hij
          exact p.injective hij
      let q : Equiv.Perm (Fin n) := Equiv.ofBijective qf (Finite.injective_iff_bijective.mp hqinj)
      have hqlive : q ∈ live W := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ q, fun i => ?_⟩
        change 0 < W i (qf i)
        by_cases hi : i ∈ U
        · simp only [qf, if_pos hi]; exact hWpos i hi
        · simp only [qf, if_neg hi]; exact hWlive i
      have hqL : (left U).image (fun i => q i) = (left U).image x := by
        apply Finset.image_congr
        intro i hi
        have hiU : i ∈ U := hunion ▸ Finset.mem_union_left _ hi
        change qf i = x i
        simp [qf, hiU]
      have hqR : (right U).image (fun i => q i) = (right U).image x := by
        apply Finset.image_congr
        intro i hi
        have hiU : i ∈ U := hunion ▸ Finset.mem_union_right _ hi
        change qf i = x i
        simp [qf, hiU]
      have hmem : ((left U).image x, (right U).image x) ∈ livePairs W left right U S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨q, hqlive, Prod.ext hqL hqR⟩, ?_⟩
        rw [← Finset.image_union, hunion, hx.2]
      rw [Finset.sum_eq_single ((left U).image x, (right U).image x)]
      · rw [if_pos ⟨hx.1, rfl, rfl⟩]
      · intro pr _ hne
        rw [if_neg]
        rintro ⟨_, h1, h2⟩
        exact hne (Prod.ext h1.symm h2.symm)
      · intro habs; exact absurd hmem habs
    · push_neg at hWpos
      rcases hWpos with ⟨i0, hi0U, hW0⟩
      have hprod0 : ∏ i ∈ U, W i (x i) = 0 :=
        Finset.prod_eq_zero hi0U (Nat.eq_zero_of_le_zero hW0)
      rw [hprod0]
      apply Finset.sum_eq_zero
      intro pr _
      split_ifs <;> simp [hprod0]
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro pr hpr
    rw [if_neg]
    rintro ⟨hinjU, hLA, hRB⟩
    have hun : pr.1 ∪ pr.2 = S := (Finset.mem_filter.mp hpr).2
    have hUimg : U.image x = S := by
      rw [← hunion, Finset.image_union, hLA, hRB, hun]
    exact hx ⟨hinjU, hUimg⟩

def ValidList (W : Fin n → Fin n → Nat) (tree : Finset (Finset (Fin n)))
    (left right : Finset (Fin n) → Finset (Fin n)) (gs : List (GateRec n)) : Prop :=
  (∀ g : Fin gs.length, (gs.get g).scope ∈ tree) ∧
  (∀ g : Fin gs.length,
    GateValid W tree left right (fun i => (gs.get i).scope) (fun i => (gs.get i).op)
      (fun i => (gs.get i).val) g)

def mulCountL (gs : List (GateRec n)) (U : Finset (Fin n)) : Nat :=
  (gs.filter (fun g => decide (g.scope = U ∧ g.op = 3))).length

lemma mulCountL_eq_card (gs : List (GateRec n)) (U : Finset (Fin n)) :
    mulCountL gs U =
      (Finset.univ.filter (fun g : Fin gs.length => (gs.get g).scope = U ∧ (gs.get g).op = 3)).card := by
  induction gs with
  | nil => simp [mulCountL]
  | cons a gs ih =>
    rw [Finset.card_filter]
    have hsum : (∑ g : Fin (a :: gs).length, if ((a :: gs).get g).scope = U ∧ ((a :: gs).get g).op = 3 then 1 else 0) =
        (if a.scope = U ∧ a.op = 3 then 1 else 0) +
        (∑ g : Fin gs.length, if (gs.get g).scope = U ∧ (gs.get g).op = 3 then 1 else 0) :=
      Fin.sum_univ_succ (fun g : Fin (gs.length + 1) =>
        if ((a :: gs).get g).scope = U ∧ ((a :: gs).get g).op = 3 then 1 else 0)
    rw [hsum, ← Finset.card_filter, ← ih]
    by_cases h : a.scope = U ∧ a.op = 3
    · simp [mulCountL, h]; omega
    · simp [mulCountL, h]

def Extends (gs gs' : List (GateRec n)) : Prop :=
  ∃ suff : List (GateRec n), gs' = gs ++ suff

lemma extends_refl (gs : List (GateRec n)) : Extends gs gs :=
  ⟨[], (List.append_nil gs).symm⟩

lemma extends_trans {gs1 gs2 gs3 : List (GateRec n)}
    (h1 : Extends gs1 gs2) (h2 : Extends gs2 gs3) : Extends gs1 gs3 := by
  rcases h1 with ⟨s1, rfl⟩
  rcases h2 with ⟨s2, rfl⟩
  exact ⟨s1 ++ s2, List.append_assoc gs1 s1 s2⟩

lemma extends_get {gs gs' : List (GateRec n)} (hext : Extends gs gs') (i : Fin gs.length) :
    ∃ (hlt : i.val < gs'.length), gs'.get ⟨i.val, hlt⟩ = gs.get i := by
  rcases hext with ⟨suff, rfl⟩
  have hlt : i.val < (gs ++ suff).length := by simp; omega
  refine ⟨hlt, ?_⟩
  simp [List.get_eq_getElem, List.getElem_append_left i.isLt]

lemma validList_snoc {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)} {gs : List (GateRec n)}
    {gnew : GateRec n} (hval : ValidList W tree left right gs)
    (hsc : gnew.scope ∈ tree)
    (hgnew : GateValid W tree left right (fun i : Fin (gs ++ [gnew]).length => ((gs ++ [gnew]).get i).scope)
      (fun i => ((gs ++ [gnew]).get i).op) (fun i => ((gs ++ [gnew]).get i).val)
      ⟨gs.length, by simp⟩) :
    ValidList W tree left right (gs ++ [gnew]) := by
  have hlt_snoc : ∀ (j : Fin gs.length), j.val < (gs ++ [gnew]).length := by
    intro j; rw [List.length_append]; simp [Nat.lt_succ_of_lt j.isLt]
  constructor
  · intro i
    by_cases hi : i.val < gs.length
    · have hget : (gs ++ [gnew]).get i = gs.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      rw [hget]; exact hval.1 ⟨i.val, hi⟩
    · have hieq : i.val = gs.length := by
        have hlt : i.val < gs.length + 1 := by simpa using i.isLt
        omega
      have hget : (gs ++ [gnew]).get i = gnew := by
        simp [List.get_eq_getElem, hieq]
      rw [hget]; exact hsc
  · intro i
    by_cases hi : i.val < gs.length
    · have hget : ∀ (j : Fin gs.length), (gs ++ [gnew]).get ⟨j.val, hlt_snoc j⟩ = gs.get j := by
        intro j; simp [List.get_eq_getElem, List.getElem_append_left j.isLt]
      have hgeti : (gs ++ [gnew]).get i = gs.get ⟨i.val, hi⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hi]
      rcases hval.2 ⟨i.val, hi⟩ with ⟨h0, hv⟩ | ⟨h1, r, c, hs, hv⟩ |
        ⟨h2, a, b, ha, hb, hsa, hsb, hv⟩ | ⟨h3, hbrg, a, b, ha, hb, hsa, hsb, hv⟩
      · left
        refine ⟨?_, fun x => ?_⟩
        · dsimp only; rw [hgeti]; exact h0
        · dsimp only; rw [hgeti]; exact hv x
      · right; left
        refine ⟨?_, r, c, ?_, fun x => ?_⟩
        · dsimp only; rw [hgeti]; exact h1
        · dsimp only; rw [hgeti]; exact hs
        · dsimp only; rw [hgeti]; exact hv x
      · right; right; left
        refine ⟨?_, ⟨a.val, hlt_snoc a⟩, ⟨b.val, hlt_snoc b⟩,
          ha, hb, ?_, ?_, fun x => ?_⟩
        · dsimp only; rw [hgeti]; exact h2
        · dsimp only; rw [hget a, hgeti]; exact hsa
        · dsimp only; rw [hget b, hgeti]; exact hsb
        · dsimp only; rw [hget a, hget b, hgeti]; exact hv x
      · right; right; right
        refine ⟨?_, ?_, ⟨a.val, hlt_snoc a⟩, ⟨b.val, hlt_snoc b⟩,
          ha, hb, ?_, ?_, fun x => ?_⟩
        · dsimp only; rw [hgeti]; exact h3
        · dsimp only; rw [hgeti]; exact hbrg
        · dsimp only; rw [hget a, hgeti]; exact hsa
        · dsimp only; rw [hget b, hgeti]; exact hsb
        · dsimp only; rw [hget a, hget b, hgeti]; exact hv x
    · have hieq : i = ⟨gs.length, by simp⟩ := by
        apply Fin.ext
        dsimp only
        have hlt : i.val < gs.length + 1 := by simpa using i.isLt
        omega
      rw [hieq]; exact hgnew

lemma append_leaf {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)} {gs : List (GateRec n)}
    (hval : ValidList W tree left right gs) (i j : Fin n) (hsc : ({i} : Finset (Fin n)) ∈ tree) :
    ∃ (gs' : List (GateRec n)) (w : Fin gs'.length),
      ValidList W tree left right gs' ∧ Extends gs gs' ∧
      (∀ U, mulCountL gs' U = mulCountL gs U) ∧
      (gs'.get w).scope = {i} ∧
      (∀ x, (gs'.get w).val x = if x i = j then W i j else 0) := by
  let gnew : GateRec n := ⟨{i}, 1, fun x => if x i = j then W i j else 0⟩
  refine ⟨gs ++ [gnew], ⟨gs.length, by simp⟩, ?_, ⟨[gnew], rfl⟩, ?_, ?_, ?_⟩
  · apply validList_snoc hval hsc
    right; left
    have hget : (gs ++ [gnew]).get ⟨gs.length, by simp⟩ = gnew := by simp [List.get_eq_getElem]
    refine ⟨?_, i, j, ?_, fun x => ?_⟩
    · dsimp only; rw [hget]
    · dsimp only; rw [hget]
    · dsimp only; rw [hget]
  · intro U
    simp [mulCountL, List.filter_append, gnew]
  · simp [List.get_eq_getElem, gnew]
  · intro x; simp [List.get_eq_getElem, gnew]

lemma append_mul {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)} {gs : List (GateRec n)}
    (hval : ValidList W tree left right gs) {U : Finset (Fin n)} (hU : branch tree U)
    (a b : Fin gs.length) (ha : (gs.get a).scope = left U) (hb : (gs.get b).scope = right U) :
    ∃ (gs' : List (GateRec n)) (w : Fin gs'.length),
      ValidList W tree left right gs' ∧ Extends gs gs' ∧
      (∀ V, mulCountL gs' V = mulCountL gs V + if U = V then 1 else 0) ∧
      (gs'.get w).scope = U ∧
      (∀ x, (gs'.get w).val x = (gs.get a).val x * (gs.get b).val x) := by
  let gnew : GateRec n := ⟨U, 3, fun x => (gs.get a).val x * (gs.get b).val x⟩
  have ha_lt : a.val < (gs ++ [gnew]).length := by rw [List.length_append]; simp [Nat.lt_succ_of_lt a.isLt]
  have hb_lt : b.val < (gs ++ [gnew]).length := by rw [List.length_append]; simp [Nat.lt_succ_of_lt b.isLt]
  refine ⟨gs ++ [gnew], ⟨gs.length, by simp⟩, ?_, ⟨[gnew], rfl⟩, ?_, ?_, ?_⟩
  · apply validList_snoc hval hU.1
    right; right; right
    have hget : (gs ++ [gnew]).get ⟨gs.length, by simp⟩ = gnew := by simp [List.get_eq_getElem]
    have hgeta : (gs ++ [gnew]).get ⟨a.val, ha_lt⟩ = gs.get a := by
      simp [List.get_eq_getElem, List.getElem_append_left a.isLt]
    have hgetb : (gs ++ [gnew]).get ⟨b.val, hb_lt⟩ = gs.get b := by
      simp [List.get_eq_getElem, List.getElem_append_left b.isLt]
    refine ⟨?_, ?_, ⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩,
      a.isLt, b.isLt, ?_, ?_, fun x => ?_⟩
    · dsimp only; rw [hget]
    · dsimp only; rw [hget]; exact hU
    · dsimp only; rw [hgeta, hget]; exact ha
    · dsimp only; rw [hgetb, hget]; exact hb
    · dsimp only; rw [hgeta, hgetb, hget]
  · intro V
    by_cases hUV : U = V <;> simp [mulCountL, List.filter_append, gnew, hUV]
  · simp [List.get_eq_getElem, gnew]
  · intro x; simp [List.get_eq_getElem, gnew]

lemma append_add {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)} {gs : List (GateRec n)}
    (hval : ValidList W tree left right gs) {U : Finset (Fin n)} (hU : U ∈ tree)
    (a b : Fin gs.length) (ha : (gs.get a).scope = U) (hb : (gs.get b).scope = U) :
    ∃ (gs' : List (GateRec n)) (w : Fin gs'.length),
      ValidList W tree left right gs' ∧ Extends gs gs' ∧
      (∀ V, mulCountL gs' V = mulCountL gs V) ∧
      (gs'.get w).scope = U ∧
      (∀ x, (gs'.get w).val x = (gs.get a).val x + (gs.get b).val x) := by
  let gnew : GateRec n := ⟨U, 2, fun x => (gs.get a).val x + (gs.get b).val x⟩
  have ha_lt : a.val < (gs ++ [gnew]).length := by rw [List.length_append]; simp [Nat.lt_succ_of_lt a.isLt]
  have hb_lt : b.val < (gs ++ [gnew]).length := by rw [List.length_append]; simp [Nat.lt_succ_of_lt b.isLt]
  refine ⟨gs ++ [gnew], ⟨gs.length, by simp⟩, ?_, ⟨[gnew], rfl⟩, ?_, ?_, ?_⟩
  · apply validList_snoc hval hU
    right; right; left
    have hget : (gs ++ [gnew]).get ⟨gs.length, by simp⟩ = gnew := by simp [List.get_eq_getElem]
    have hgeta : (gs ++ [gnew]).get ⟨a.val, ha_lt⟩ = gs.get a := by
      simp [List.get_eq_getElem, List.getElem_append_left a.isLt]
    have hgetb : (gs ++ [gnew]).get ⟨b.val, hb_lt⟩ = gs.get b := by
      simp [List.get_eq_getElem, List.getElem_append_left b.isLt]
    refine ⟨?_, ⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩,
      a.isLt, b.isLt, ?_, ?_, fun x => ?_⟩
    · dsimp only; rw [hget]
    · dsimp only; rw [hgeta, hget]; exact ha
    · dsimp only; rw [hgetb, hget]; exact hb
    · dsimp only; rw [hgeta, hgetb, hget]
  · intro V
    simp [mulCountL, List.filter_append, gnew]
  · simp [List.get_eq_getElem, gnew]
  · intro x; simp [List.get_eq_getElem, gnew]

lemma build_sum_of_pairs {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)} {U : Finset (Fin n)} (hU : branch tree U) :
    ∀ (prs : List (Finset (Fin n) × Finset (Fin n))), prs ≠ [] →
      ∀ (gs : List (GateRec n)),
        ValidList W tree left right gs →
        (∀ pr ∈ prs,
          (∃ wA : Fin gs.length, (gs.get wA).scope = left U ∧ ∀ x, (gs.get wA).val x = targetVal W (left U) pr.1 x) ∧
          (∃ wB : Fin gs.length, (gs.get wB).scope = right U ∧ ∀ x, (gs.get wB).val x = targetVal W (right U) pr.2 x)) →
        ∃ (gs' : List (GateRec n)) (w : Fin gs'.length),
          ValidList W tree left right gs' ∧ Extends gs gs' ∧
          (∀ V, mulCountL gs' V = mulCountL gs V + if U = V then prs.length else 0) ∧
          (gs'.get w).scope = U ∧
          (∀ x, (gs'.get w).val x =
            (prs.map (fun pr => targetVal W (left U) pr.1 x * targetVal W (right U) pr.2 x)).sum) := by
  intro prs
  induction prs with
  | nil => intro h; exact absurd rfl h
  | cons pr rest ih =>
    intro _ gs hval hhave
    obtain ⟨⟨wA, hscA, hvalA⟩, ⟨wB, hscB, hvalB⟩⟩ := hhave pr List.mem_cons_self
    obtain ⟨gs1, w1, hval1, hext1, hmul1, hsc1, hval_w1⟩ := append_mul hval hU wA wB hscA hscB
    cases rest with
    | nil =>
      refine ⟨gs1, w1, hval1, hext1, fun V => by simpa using hmul1 V, hsc1, fun x => ?_⟩
      rw [hval_w1 x, hvalA x, hvalB x]
      simp
    | cons pr2 rest2 =>
      have hhave1 : ∀ p ∈ (pr2 :: rest2),
          (∃ wA : Fin gs1.length, (gs1.get wA).scope = left U ∧ ∀ x, (gs1.get wA).val x = targetVal W (left U) p.1 x) ∧
          (∃ wB : Fin gs1.length, (gs1.get wB).scope = right U ∧ ∀ x, (gs1.get wB).val x = targetVal W (right U) p.2 x) := by
        intro p hp
        obtain ⟨⟨a, hsa, hva⟩, ⟨b, hsb, hvb⟩⟩ := hhave p (List.mem_cons_of_mem pr hp)
        obtain ⟨ha_lt, ha_eq⟩ := extends_get hext1 a
        obtain ⟨hb_lt, hb_eq⟩ := extends_get hext1 b
        exact ⟨⟨⟨a.val, ha_lt⟩, ha_eq.symm ▸ hsa, fun x => ha_eq.symm ▸ hva x⟩,
          ⟨⟨b.val, hb_lt⟩, hb_eq.symm ▸ hsb, fun x => hb_eq.symm ▸ hvb x⟩⟩
      obtain ⟨gs2, w2, hval2, hext2, hmul2, hsc2, hval_w2⟩ :=
        ih (List.cons_ne_nil pr2 rest2) gs1 hval1 hhave1
      obtain ⟨hw1_lt, hw1_eq⟩ := extends_get hext2 w1
      obtain ⟨gs3, w3, hval3, hext3, hmul3, hsc3, hval_w3⟩ :=
        append_add hval2 hU.1 ⟨w1.val, hw1_lt⟩ w2 (hw1_eq.symm ▸ hsc1) hsc2
      refine ⟨gs3, w3, hval3, extends_trans (extends_trans hext1 hext2) hext3, ?_, hsc3, ?_⟩
      · intro V
        rw [hmul3 V, hmul2 V, hmul1 V]
        by_cases hUV : U = V <;> simp [hUV] <;> omega
      · intro x
        rw [hval_w3 x, hw1_eq, hval_w1 x, hvalA x, hvalB x, hval_w2 x]
        simp

def HasWires (W : Fin n → Fin n → Nat) (gs : List (GateRec n)) (U : Finset (Fin n)) : Prop :=
  ∀ S ∈ colSets W U, ∃ w : Fin gs.length,
    (gs.get w).scope = U ∧ ∀ x, (gs.get w).val x = targetVal W U S x

lemma hasWires_extends {W : Fin n → Fin n → Nat} {gs gs' : List (GateRec n)} {U : Finset (Fin n)}
    (hext : Extends gs gs') (hw : HasWires W gs U) : HasWires W gs' U := by
  intro S hS
  obtain ⟨w, hsc, hv⟩ := hw S hS
  obtain ⟨hlt, heq⟩ := extends_get hext w
  exact ⟨⟨w.val, hlt⟩, heq.symm ▸ hsc, fun x => heq.symm ▸ hv x⟩

lemma build_leaf_node {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)}
    (hne : ∀ U ∈ tree, U.Nonempty)
    {U : Finset (Fin n)} (hU : U ∈ tree) (hnbr : ¬ branch tree U)
    (gs : List (GateRec n)) (hval : ValidList W tree left right gs) :
    ∃ gs' : List (GateRec n),
      ValidList W tree left right gs' ∧ Extends gs gs' ∧
      (∀ V, mulCountL gs' V = mulCountL gs V) ∧
      HasWires W gs' U := by
  have hcard1 : U.card = 1 := by
    have hpos : 0 < U.card := Finset.card_pos.mpr (hne U hU)
    have hlt2 : U.card < 2 := by
      by_contra hge
      exact hnbr ⟨hU, by omega⟩
    omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
  suffices h : ∀ (ss : List (Finset (Fin n))),
      (∀ S ∈ ss, S ∈ colSets W {i}) →
      ∃ gs' : List (GateRec n),
        ValidList W tree left right gs' ∧ Extends gs gs' ∧
        (∀ V, mulCountL gs' V = mulCountL gs V) ∧
        ∀ S ∈ ss, ∃ w : Fin gs'.length,
          (gs'.get w).scope = {i} ∧ ∀ x, (gs'.get w).val x = targetVal W {i} S x by
    obtain ⟨gs', hv', hext', hm', hw'⟩ := h (colSets W {i}).toList (fun S hS => Finset.mem_toList.mp hS)
    exact ⟨gs', hv', hext', hm', fun S hS => hw' S (Finset.mem_toList.mpr hS)⟩
  intro ss
  induction ss with
  | nil => intro _; exact ⟨gs, hval, extends_refl gs, fun _ => rfl, fun _ h => nomatch h⟩
  | cons S rest ih =>
    intro hmem
    obtain ⟨gs1, hval1, hext1, hm1, hw1⟩ := ih (fun T hT => hmem T (List.mem_cons_of_mem S hT))
    have hS : S ∈ colSets W {i} := hmem S List.mem_cons_self
    rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
    have hsing : ({i} : Finset (Fin n)).image (fun k => p k) = {p i} := Finset.image_singleton _ _
    obtain ⟨gs2, w2, hval2, hext2, hm2, hsc2, hval_w2⟩ := append_leaf hval1 i (p i) hU
    refine ⟨gs2, hval2, extends_trans hext1 hext2, fun V => (hm2 V).trans (hm1 V), ?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hTrest
    · refine ⟨w2, hsc2, fun x => ?_⟩
      rw [hval_w2 x, hsing, targetVal_leaf]
    · obtain ⟨w, hsc, hv⟩ := hw1 T hTrest
      obtain ⟨hlt, heq⟩ := extends_get hext2 w
      exact ⟨⟨w.val, hlt⟩, heq.symm ▸ hsc, fun x => heq.symm ▸ hv x⟩

lemma build_branch_node {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)}
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    {U : Finset (Fin n)} (hU : branch tree U)
    (gs : List (GateRec n)) (hval : ValidList W tree left right gs)
    (hwL : HasWires W gs (left U)) (hwR : HasWires W gs (right U)) :
    ∃ gs' : List (GateRec n),
      ValidList W tree left right gs' ∧ Extends gs gs' ∧
      (∀ V, mulCountL gs' V = mulCountL gs V + if U = V then splits W left right U else 0) ∧
      HasWires W gs' U := by
  obtain ⟨_, _, hdisj, hunion⟩ := hbr U hU
  have hsum_splits :
      ((colSets W U).toList.map (fun S => (livePairs W left right U S).card)).sum =
        splits W left right U := by
    rw [list_map_sum_toList]
    have hpw : (colSets W U : Set (Finset (Fin n))).PairwiseDisjoint
        (fun S => livePairs W left right U S) := by
      intro S1 _ S2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pr h1 h2
      have e1 : pr.1 ∪ pr.2 = S1 := (Finset.mem_filter.mp h1).2
      have e2 : pr.1 ∪ pr.2 = S2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    rw [← Finset.card_biUnion hpw]
    congr 1
    ext pr
    simp only [Finset.mem_biUnion, livePairs, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hpr, _⟩; exact hpr
    · intro hpr
      rcases Finset.mem_image.mp hpr with ⟨p, hp, rfl⟩
      refine ⟨U.image p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpr, ?_⟩
      rw [← Finset.image_union, hunion]
  suffices h : ∀ (ss : List (Finset (Fin n))),
      (∀ S ∈ ss, S ∈ colSets W U) →
      ∃ gs' : List (GateRec n),
        ValidList W tree left right gs' ∧ Extends gs gs' ∧
        (∀ V, mulCountL gs' V = mulCountL gs V +
          if U = V then (ss.map (fun S => (livePairs W left right U S).card)).sum else 0) ∧
        ∀ S ∈ ss, ∃ w : Fin gs'.length,
          (gs'.get w).scope = U ∧ ∀ x, (gs'.get w).val x = targetVal W U S x by
    obtain ⟨gs', hv', hext', hm', hw'⟩ := h (colSets W U).toList (fun S hS => Finset.mem_toList.mp hS)
    refine ⟨gs', hv', hext', fun V => ?_, fun S hS => hw' S (Finset.mem_toList.mpr hS)⟩
    rw [hm' V, hsum_splits]
  intro ss
  induction ss with
  | nil =>
    intro _
    exact ⟨gs, hval, extends_refl gs, fun V => by simp, fun _ h => nomatch h⟩
  | cons S rest ih =>
    intro hmem
    obtain ⟨gs1, hval1, hext1, hm1, hw1⟩ := ih (fun T hT => hmem T (List.mem_cons_of_mem S hT))
    have hS : S ∈ colSets W U := hmem S List.mem_cons_self
    have hne_prs : (livePairs W left right U S).toList ≠ [] := by
      intro hemp
      obtain ⟨pr, hpr⟩ := livePairs_nonempty hunion hS
      have := Finset.mem_toList.mpr hpr
      rw [hemp] at this
      exact List.not_mem_nil this
    have hwL1 : HasWires W gs1 (left U) := hasWires_extends hext1 hwL
    have hwR1 : HasWires W gs1 (right U) := hasWires_extends hext1 hwR
    have hhave : ∀ pr ∈ (livePairs W left right U S).toList,
        (∃ wA : Fin gs1.length, (gs1.get wA).scope = left U ∧ ∀ x, (gs1.get wA).val x = targetVal W (left U) pr.1 x) ∧
        (∃ wB : Fin gs1.length, (gs1.get wB).scope = right U ∧ ∀ x, (gs1.get wB).val x = targetVal W (right U) pr.2 x) := by
      intro pr hpr
      have hpr' := Finset.mem_filter.mp (Finset.mem_toList.mp hpr)
      rcases Finset.mem_image.mp hpr'.1 with ⟨p, hp, hpeq⟩
      have hA : pr.1 ∈ colSets W (left U) := by
        rw [← (Prod.mk.inj hpeq).1]
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      have hB : pr.2 ∈ colSets W (right U) := by
        rw [← (Prod.mk.inj hpeq).2]
        exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
      exact ⟨hwL1 pr.1 hA, hwR1 pr.2 hB⟩
    obtain ⟨gs2, w2, hval2, hext2, hm2, hsc2, hval_w2⟩ :=
      build_sum_of_pairs hU (livePairs W left right U S).toList hne_prs gs1 hval1 hhave
    refine ⟨gs2, hval2, extends_trans hext1 hext2, ?_, ?_⟩
    · intro V
      rw [hm2 V, hm1 V, Finset.length_toList]
      by_cases hUV : U = V <;> simp [hUV] <;> omega
    · intro T hT
      rcases List.mem_cons.mp hT with hTS | hTrest
      · subst hTS
        refine ⟨w2, hsc2, fun x => ?_⟩
        rw [hval_w2 x, list_map_sum_toList, sum_targetVal_livePairs hdisj hunion hS x]
      · obtain ⟨w, hsc, hv⟩ := hw1 T hTrest
        obtain ⟨hlt, heq⟩ := extends_get hext2 w
        exact ⟨⟨w.val, hlt⟩, heq.symm ▸ hsc, fun x => heq.symm ▸ hv x⟩

lemma build_layer {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)}
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (k : Nat) :
    ∀ (us : List (Finset (Fin n))),
      us.Nodup →
      (∀ U ∈ us, U ∈ tree ∧ U.card = k) →
      ∀ (gs : List (GateRec n)),
        ValidList W tree left right gs →
        (∀ V ∈ tree, V.card < k → HasWires W gs V) →
        ∃ gs' : List (GateRec n),
          ValidList W tree left right gs' ∧ Extends gs gs' ∧
          (∀ V, mulCountL gs' V = mulCountL gs V +
            if V ∈ us ∧ branch tree V then splits W left right V else 0) ∧
          (∀ U ∈ us, HasWires W gs' U) := by
  intro us
  induction us with
  | nil =>
    intro _ _ gs hval _
    exact ⟨gs, hval, extends_refl gs, fun V => by simp, fun _ h => nomatch h⟩
  | cons U rest ih =>
    intro hnd hmem gs hval hprev
    have hUmem : U ∈ tree ∧ U.card = k := hmem U List.mem_cons_self
    have hnotmem : U ∉ rest := (List.nodup_cons.mp hnd).1
    obtain ⟨gs1, hval1, hext1, hm1, hw1⟩ :=
      ih (List.nodup_cons.mp hnd).2 (fun V hV => hmem V (List.mem_cons_of_mem U hV)) gs hval hprev
    by_cases hbrU : branch tree U
    · have hLlt : (left U).card < k := hUmem.2 ▸ left_card_lt hne hbr hbrU
      have hRlt : (right U).card < k := hUmem.2 ▸ right_card_lt hne hbr hbrU
      obtain ⟨hLtree, hRtree, _, _⟩ := hbr U hbrU
      have hwL : HasWires W gs1 (left U) := hasWires_extends hext1 (hprev (left U) hLtree hLlt)
      have hwR : HasWires W gs1 (right U) := hasWires_extends hext1 (hprev (right U) hRtree hRlt)
      obtain ⟨gs2, hval2, hext2, hm2, hwU⟩ := build_branch_node hbr hbrU gs1 hval1 hwL hwR
      refine ⟨gs2, hval2, extends_trans hext1 hext2, ?_, ?_⟩
      · intro V
        rw [hm2 V, hm1 V]
        by_cases hUV : U = V
        · subst hUV
          simp [hnotmem, hbrU]
        · have hneVU : V ≠ U := fun h => hUV h.symm
          simp [hUV, hneVU]
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hVrest
        · exact hwU
        · exact hasWires_extends hext2 (hw1 V hVrest)
    · obtain ⟨gs2, hval2, hext2, hm2, hwU⟩ := build_leaf_node hne hUmem.1 hbrU gs1 hval1
      refine ⟨gs2, hval2, extends_trans hext1 hext2, ?_, ?_⟩
      · intro V
        rw [hm2 V, hm1 V]
        by_cases hUV : U = V
        · subst hUV; simp [hnotmem, hbrU]
        · have hneVU : V ≠ U := fun h => hUV h.symm
          simp [hneVU]
      · intro V hV
        rcases List.mem_cons.mp hV with rfl | hVrest
        · exact hwU
        · exact hasWires_extends hext2 (hw1 V hVrest)

lemma build_upto {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)}
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U) :
    ∀ k : Nat,
      ∃ gs : List (GateRec n),
        ValidList W tree left right gs ∧
        (∀ V ∈ tree, V.card < k → HasWires W gs V) ∧
        (∀ V, mulCountL gs V = if branch tree V ∧ V.card < k then splits W left right V else 0) := by
  intro k
  induction k with
  | zero =>
    refine ⟨[], ⟨fun g => Fin.elim0 g, fun g => Fin.elim0 g⟩, fun _ _ h => by omega, fun V => ?_⟩
    simp [mulCountL]
  | succ k ih =>
    obtain ⟨gs, hval, hw, hm⟩ := ih
    let layer := (tree.filter (fun U => U.card = k)).toList
    have hnd : layer.Nodup := Finset.nodup_toList _
    have hmem : ∀ U ∈ layer, U ∈ tree ∧ U.card = k := by
      intro U hU
      exact Finset.mem_filter.mp (Finset.mem_toList.mp hU)
    obtain ⟨gs', hval', hext', hm', hw'⟩ := build_layer hne hbr k layer hnd hmem gs hval hw
    refine ⟨gs', hval', ?_, ?_⟩
    · intro V hV hlt
      by_cases hVk : V.card < k
      · exact hasWires_extends hext' (hw V hV hVk)
      · have hVeq : V.card = k := by omega
        exact hw' V (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hV, hVeq⟩))
    · intro V
      rw [hm' V, hm V]
      by_cases hbrV : branch tree V
      · by_cases hVk : V.card < k
        · have hnot : V ∉ layer := by
            intro h
            have := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
            omega
          simp [hbrV, hVk, hnot, Nat.lt_succ_of_lt hVk]
        · by_cases hVeq : V.card = k
          · have hin : V ∈ layer := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hbrV.1, hVeq⟩)
            have hlt : V.card < k + 1 := by omega
            simp [hbrV, hVk, hin, hlt]
          · have hnot : V ∉ layer := by
              intro h
              have := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
              exact hVeq this
            have hnlt : ¬ V.card < k + 1 := by omega
            simp [hbrV, hVk, hnot, hnlt]
      · simp [hbrV]

lemma exists_optimal_circuit {W : Fin n → Fin n → Nat} {tree : Finset (Finset (Fin n))}
    {left right : Finset (Fin n) → Finset (Fin n)}
    (hroot : Finset.univ ∈ tree)
    (hne : ∀ U ∈ tree, U.Nonempty)
    (hbr : ∀ U, branch tree U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U)
    (hlive : (live W).Nonempty) :
    ∃ (m : Nat) (scope : Fin m → Finset (Fin n)) (op : Fin m → Fin 4)
      (val : Fin m → (Fin n → Fin n) → Nat) (out : Fin m),
      (∀ g, scope g ∈ tree) ∧ scope out = Finset.univ ∧
      (∀ x, val out x = if Function.Injective x then ∏ i, W i (x i) else 0) ∧
      (∀ g, GateValid W tree left right scope op val g) ∧
      (∀ U, branch tree U →
        (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card = splits W left right U) := by
  obtain ⟨gs, hval, hw, hm⟩ := build_upto (W := W) hne hbr (n + 1)
  have hroot_lt : (Finset.univ : Finset (Fin n)).card < n + 1 := by simp
  have hroot_col : (Finset.univ : Finset (Fin n)) ∈ colSets W Finset.univ := by
    obtain ⟨p, hp⟩ := hlive
    apply Finset.mem_image.mpr
    refine ⟨p, hp, ?_⟩
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ p.injective, Finset.card_univ]
  obtain ⟨out, hout_sc, hout_val⟩ := hw Finset.univ hroot hroot_lt Finset.univ hroot_col
  refine ⟨gs.length, fun g => (gs.get g).scope, fun g => (gs.get g).op,
    fun g => (gs.get g).val, out, hval.1, hout_sc, ?_, hval.2, ?_⟩
  · intro x
    dsimp only
    rw [hout_val x, targetVal_root]
  · intro U hbrU
    rw [← mulCountL_eq_card gs U, hm U]
    have hUlt : U.card < n + 1 := by
      have : U.card ≤ n := by simpa using Finset.card_le_univ U
      omega
    simp [hbrU, hUlt]

end UpperBound

end PEqualNP.Outside.L_lib_1605_aux

theorem PEqualNP.Outside.L_lib_1605 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (W : Fin n → Fin n → Nat), 0 < n →
  let RowSet := Finset (Fin n)
  ∀ (tree : Finset RowSet) (left right : RowSet → RowSet),
    let root : RowSet := Finset.univ
    let branch := fun U : RowSet => U ∈ tree ∧ 2 ≤ U.card
    root ∈ tree → (∀ U ∈ tree, U.Nonempty) →
    (∀ U, branch U → left U ∈ tree ∧ right U ∈ tree ∧
      Disjoint (left U) (right U) ∧ left U ∪ right U = U) →
    (∀ U ∈ tree, U ≠ root → ∃! P, branch P ∧ (left P = U ∨ right P = U)) →
    let live := Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i, 0 < W i (p i))
    live.Nonempty →
    let splits := fun U : RowSet => (live.image (fun p =>
      ((left U).image (fun i => p i), (right U).image (fun i => p i)))).card
    let realizes := fun (mulCount addCount : RowSet → Nat) =>
      ∃ (m : Nat) (scope : Fin m → RowSet) (op : Fin m → Fin 4)
        (val : Fin m → (Fin n → Fin n) → Nat) (out : Fin m),
        (∀ g, scope g ∈ tree) ∧ scope out = root ∧
        (∀ x, val out x = if Function.Injective x then ∏ i, W i (x i) else 0) ∧
        (∀ g, (op g = 0 ∧ ∀ x, val g x = 0) ∨
          (op g = 1 ∧ ∃ i j, scope g = {i} ∧
            ∀ x, val g x = if x i = j then W i j else 0) ∨
          (op g = 2 ∧ ∃ a b, a < g ∧ b < g ∧ scope a = scope g ∧ scope b = scope g ∧
            ∀ x, val g x = val a x + val b x) ∨
          (op g = 3 ∧ branch (scope g) ∧ ∃ a b, a < g ∧ b < g ∧
            scope a = left (scope g) ∧ scope b = right (scope g) ∧
            ∀ x, val g x = val a x * val b x)) ∧
        ∀ U, mulCount U = (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card ∧
          addCount U = (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card
    ∀ cap : RowSet → Nat,
      (∃ M A, realizes M A ∧ ∀ U, branch U → M U ≤ cap U) ↔
      ∀ U, branch U → splits U ≤ cap U) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n W _ RowSet tree left right root branch hroot hne hbr hpar live hlive splits realizes cap
  have hbr' : ∀ U, PEqualNP.Outside.L_lib_1605_aux.branch tree U →
      left U ∈ tree ∧ right U ∈ tree ∧ Disjoint (left U) (right U) ∧
      PEqualNP.Outside.L_lib_1605_aux.auxUnion (left U) (right U) = U := by
    intro U hU
    obtain ⟨h1, h2, h3, h4⟩ := hbr U hU
    refine ⟨h1, h2, h3, ?_⟩
    trans (left U ∪ right U)
    · ext x
      simp only [PEqualNP.Outside.L_lib_1605_aux.auxUnion, Finset.mem_union]
    · exact h4
  have hlive_eq : live = PEqualNP.Outside.L_lib_1605_aux.live W := by
    ext p
    simp only [live, PEqualNP.Outside.L_lib_1605_aux.live, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsplits_eq : ∀ U, splits U = PEqualNP.Outside.L_lib_1605_aux.splits W left right U := by
    intro U
    dsimp only [splits, PEqualNP.Outside.L_lib_1605_aux.splits]
    congr 1
    ext pr
    simp only [Finset.mem_image, hlive_eq]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      rw [← hpeq]
      refine Prod.ext (Finset.ext fun y => ?_) (Finset.ext fun y => ?_) <;> simp only [Finset.mem_image]
    · rintro ⟨p, hp, hpeq⟩
      refine ⟨p, hp, ?_⟩
      rw [← hpeq]
      refine Prod.ext (Finset.ext fun y => ?_) (Finset.ext fun y => ?_) <;> simp only [Finset.mem_image]
  constructor
  · rintro ⟨M, A, ⟨m, scope, op, val, out, _, hout_sc, hout_val, hgv, hcnt⟩, hcap⟩ U hU
    have hout_val' : ∀ x, val out x = PEqualNP.Outside.L_lib_1605_aux.auxOutVal W x := by
      intro x; rw [hout_val x]; dsimp only [PEqualNP.Outside.L_lib_1605_aux.auxOutVal]; split_ifs <;> rfl
    have hgv' : ∀ g, PEqualNP.Outside.L_lib_1605_aux.GateValid W tree left right scope op val g := by
      intro g
      rcases hgv g with h0 | ⟨h1, i, j, hsc, hv⟩ | h2 | h3
      · left; exact h0
      · right; left; refine ⟨h1, i, j, hsc, fun x => ?_⟩; rw [hv x]; split_ifs <;> rfl
      · right; right; left; exact h2
      · right; right; right; exact h3
    have hle := PEqualNP.Outside.L_lib_1605_aux.splits_le_mulCount hroot hne hbr' hpar hout_sc
      hout_val' hgv' hU
    have hMU : M U = (Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)).card :=
      (hcnt U).1
    have hflt_eq : (Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)).card =
        PEqualNP.Outside.L_lib_1605_aux.auxMulCard scope op U := by
      dsimp only [PEqualNP.Outside.L_lib_1605_aux.auxMulCard]
      congr 1; ext g; simp only [Finset.mem_filter]
    have hcapU : M U ≤ cap U := hcap U hU
    rw [hsplits_eq U]
    change PEqualNP.Outside.L_lib_1605_aux.splits W left right U ≤ PEqualNP.Outside.L_lib_1605_aux.auxMulCard scope op U at hle
    exact le_trans hle (hflt_eq.symm ▸ hMU ▸ hcapU)
  · intro hcap
    have hlive' : (PEqualNP.Outside.L_lib_1605_aux.live W).Nonempty := hlive_eq ▸ hlive
    obtain ⟨m, scope, op, val, out, hsc, hout_sc, hout_val, hgv, hmul⟩ :=
      PEqualNP.Outside.L_lib_1605_aux.exists_optimal_circuit hroot hne hbr' hlive'
    have hout_val' : ∀ x, val out x = if Function.Injective x then ∏ i, W i (x i) else 0 := by
      intro x; rw [hout_val x]; split_ifs <;> rfl
    have hgv' : ∀ g, (op g = 0 ∧ ∀ x, val g x = 0) ∨
        (op g = 1 ∧ ∃ i j, scope g = {i} ∧ ∀ x, val g x = if x i = j then W i j else 0) ∨
        (op g = 2 ∧ ∃ a b, a < g ∧ b < g ∧ scope a = scope g ∧ scope b = scope g ∧
          ∀ x, val g x = val a x + val b x) ∨
        (op g = 3 ∧ branch (scope g) ∧ ∃ a b, a < g ∧ b < g ∧
          scope a = left (scope g) ∧ scope b = right (scope g) ∧
          ∀ x, val g x = val a x * val b x) := by
      intro g
      rcases hgv g with h0 | ⟨h1, i, j, hsc, hv⟩ | h2 | h3
      · left; exact h0
      · right; left; refine ⟨h1, i, j, hsc, fun x => ?_⟩; rw [hv x]; split_ifs <;> rfl
      · right; right; left; exact h2
      · right; right; right; exact h3
    refine ⟨fun U => (Finset.univ.filter (fun g => scope g = U ∧ op g = 3)).card,
      fun U => (Finset.univ.filter (fun g => scope g = U ∧ op g = 2)).card,
      ⟨m, scope, op, val, out, hsc, hout_sc, hout_val', hgv', fun _ => ⟨rfl, rfl⟩⟩, ?_⟩
    intro U hU
    have hflt_eq : (Finset.univ.filter (fun g : Fin m => scope g = U ∧ op g = 3)).card =
        PEqualNP.Outside.L_lib_1605_aux.auxMulCard scope op U := by
      dsimp only [PEqualNP.Outside.L_lib_1605_aux.auxMulCard]
      congr 1; ext g; simp only [Finset.mem_filter]
    have hmulU : PEqualNP.Outside.L_lib_1605_aux.auxMulCard scope op U =
        PEqualNP.Outside.L_lib_1605_aux.splits W left right U := hmul U hU
    dsimp only
    rw [hflt_eq, hmulU, ← hsplits_eq U]
    exact hcap U hU
