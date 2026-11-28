import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17818
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.EdgeOwnership PEqualNP.CleanedNonEdge PEqualNP.TopForm
open Finset (add_sum_erase biUnion_insert biUnion_subset_biUnion_of_subset_left card_biUnion card_biUnion_le card_empty card_eq_two card_erase_add_one card_erase_of_mem card_filter_le card_image_le card_image_of_injective card_insert_le card_insert_of_notMem card_le_card card_le_one card_le_three card_le_two card_pair card_pos card_range card_singleton card_union_add_card_inter card_union_le card_union_of_disjoint disjoint_left empty_subset eq_empty_iff_forall_notMem eq_empty_or_nonempty eq_singleton_iff_unique_mem erase_eq_of_notMem erase_subset filter_eq_empty_iff image_subset_image insert_erase insert_subset_iff inter_comm inter_subset_inter_left inter_subset_left inter_subset_right le_max' max'_mem mem_biUnion mem_erase mem_filter mem_image mem_insert mem_insert_of_mem mem_insert_self mem_inter mem_product mem_range mem_singleton mem_singleton_self mem_union mem_union_left mem_union_right mem_univ nonempty_iff_ne_empty notMem_empty notMem_erase not_nonempty_iff_eq_empty not_subset one_lt_card range singleton_nonempty subset_singleton_iff subset_union_left subset_union_right sum_add_distrib sum_const sum_le_sum univ)
open Or (inl inr)
private def f7 : Finset (Fin 13) := {0, 1, 3, 9}
private def b8 (p l : Fin 13) : List Bool :=
 (List.ofFn λ x : Fin 13 => Decidable.decide (x = p)) ++
  List.ofFn λ x : Fin 13 => Decidable.decide (x = l)
private def a7 (Q : Finset (Fin 13)) : List Bool :=
 (List.ofFn λ x : Fin 13 => Decidable.decide (x ∈ Q)) ++
  List.ofFn λ x : Fin 13 => Decidable.decide (∀ q ∈ Q, q - x ∉ f7)
private abbrev d6 (Q : Finset (Fin 13)) : Prop :=
 Q.card = 4 /\ ∀ l : Fin 13, {q ∈ Q | q - l ∈ f7}.card <= 2
private abbrev j8 (Q : Finset (Fin 13)) (l : Fin 13) : Prop :=
 ∀ q ∈ Q, q - l ∉ f7
private def l5 (t : Fin 13) (Q : Finset (Fin 13)) : Finset (Fin 13) :=
 Q.image (· + t)
private def l8 : Fin 6 -> Finset (Fin 13)
 | 0 => {0, 1, 4, 6}
 | 1 => {0, 1, 2, 5}
 | 2 => {0, 1, 2, 6}
 | 3 => {0, 1, 4, 8}
 | 4 => {0, 2, 3, 4}
 | 5 => {0, 3, 5, 6}
private lemma L9 :
  (univ.filter λ e : Fin 13 × Fin 13 => e.1 - e.2 ∈ f7).card = 52 := by
 decide
private lemma l7 : ∀ b : Fin 6, d6 (l8 b) := by
 decide
private lemma G4 : ∀ b : Fin 6, (0 : Fin 13) ∈ l8 b := by
 decide
private lemma H6 : j8 (l8 0) 2 := by
 decide
private lemma Q5 :
  ∀ d : Fin 13, d ≠ 0 -> ∃ b : Fin 6, ∃ a ∈ l8 b, a + d ∈ l8 b := by
 decide

private def y6 : Fin 13 -> Fin 6 × Fin 13 :=
 ![(0, 0), (1, 7), (0, 7), (3, 6), (1, 3), (0, 2), (0, 9),
  (0, 2), (0, 7), (1, 7), (3, 9), (0, 9), (1, 8)]
private lemma Q6 : ∀ d : Fin 13, d ≠ 0 ->
  j8 (l8 (y6 d).1) (y6 d).2 /\
  j8 (l8 (y6 d).1) ((y6 d).2 + d) := by
 decide
private lemma M7 :
  ∀ d : Fin 13, d ≠ 0 -> ∃ b : Fin 6, ∃ l : Fin 13,
   j8 (l8 b) l /\ j8 (l8 b) (l + d) :=
 λ d hd => ⟨(y6 d).1, (y6 d).2, Q6 d hd⟩
private def M0 : Fin 13 -> Fin 6 :=
 ![0, 5, 0, 1, 0, 4, 3, 0, 1, 0, 0, 4, 0]
private lemma M8 : ∀ d : Fin 13, (0 - d) ∉ f7 ->
  j8 (l8 (M0 d)) d := by
 decide
private lemma S5 :
  ∀ d : Fin 13, (0 - d) ∉ f7 -> ∃ b : Fin 6, j8 (l8 b) d :=
 λ d hd => ⟨M0 d, M8 d hd⟩
private lemma q8 (t : Fin 13) {Q : Finset (Fin 13)} (hQ : d6 Q) :
  d6 (l5 t Q) := by
 refine ⟨?_, ?_⟩
 .unfold l5
  rw [card_image_of_injective Q (λ a b h => add_right_cancel h)]
  exact hQ.1
 .intro l
  have hbij : {q ∈ l5 t Q | q - l ∈ f7} =
    ({q ∈ Q | q - (l - t) ∈ f7}).image (· + t) := by
   ext x
   simp only [l5, mem_filter, mem_image]
   constructor
   .rintro ⟨⟨a, ha, rfl⟩, hmem⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    have heq : a - (l - t) = a + t - l := by abel
    rwa [heq]
   .rintro ⟨a, ⟨ha, hmem⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    have heq : a + t - l = a - (l - t) := by abel
    rwa [heq]
  rw [hbij, card_image_of_injective _ (λ a b h => add_right_cancel h)]
  exact hQ.2 (l - t)
private lemma m7 (t : Fin 13) {Q : Finset (Fin 13)} {l : Fin 13}
  (hm : j8 Q l) : j8 (l5 t Q) (l + t) := by
 intro q hq
 simp only [l5, mem_image] at hq
 rcases hq with ⟨a, ha, rfl⟩
 have heq : a + t - (l + t) = a - l := by abel
 rw [heq]
 exact hm a ha
private lemma O8 (p : Fin 13) : ∃ Q : Finset (Fin 13), d6 Q /\ p ∈ Q := by
 refine ⟨l5 p (l8 0), q8 p (l7 0), ?_⟩
 simp only [l5, mem_image]
 exact ⟨0, G4 0, zero_add p⟩
private lemma H7 (l : Fin 13) :
  ∃ Q : Finset (Fin 13), d6 Q /\ j8 Q l := by
 refine ⟨l5 (l - 2) (l8 0), q8 (l - 2) (l7 0), ?_⟩
 have h := m7 (l - 2) H6
 have heq : (2 : Fin 13) + (l - 2) = l := by abel
 rwa [heq] at h
private lemma Q7 {p1 p2 : Fin 13} (hne : p1 ≠ p2) :
  ∃ Q : Finset (Fin 13), d6 Q /\ p1 ∈ Q /\ p2 ∈ Q := by
 have hd : p2 - p1 ≠ 0 := sub_ne_zero.mpr hne.symm
 rcases Q5 (p2 - p1) hd with ⟨b, a, ha, had⟩
 refine ⟨l5 (p1 - a) (l8 b), q8 (p1 - a) (l7 b), ?_, ?_⟩
 .simp only [l5, mem_image]
  exact ⟨a, ha, by abel⟩
 .simp only [l5, mem_image]
  exact ⟨a + (p2 - p1), had, by abel⟩
private lemma K5 {l1 l2 : Fin 13} (hne : l1 ≠ l2) :
  ∃ Q : Finset (Fin 13), d6 Q /\ j8 Q l1 /\ j8 Q l2 := by
 have hd : l2 - l1 ≠ 0 := sub_ne_zero.mpr hne.symm
 rcases M7 (l2 - l1) hd with ⟨b, l, hm1, hm2⟩
 refine ⟨l5 (l1 - l) (l8 b), q8 (l1 - l) (l7 b), ?_, ?_⟩
 .have h := m7 (l1 - l) hm1
  have heq : l + (l1 - l) = l1 := by abel
  rwa [heq] at h
 .have h := m7 (l1 - l) hm2
  have heq : l + (l2 - l1) + (l1 - l) = l2 := by abel
  rwa [heq] at h
private lemma O9 {p l : Fin 13} (hni : p - l ∉ f7) :
  ∃ Q : Finset (Fin 13), d6 Q /\ p ∈ Q /\ j8 Q l := by
 have hni' : (0 : Fin 13) - (l - p) ∉ f7 := by
  have heq : (0 : Fin 13) - (l - p) = p - l := by abel
  rwa [heq]
 rcases S5 (l - p) hni' with ⟨b, hm⟩
 refine ⟨l5 p (l8 b), q8 p (l7 b), ?_, ?_⟩
 .simp only [l5, mem_image]
  exact ⟨0, G4 b, zero_add p⟩
 .have h := m7 p hm
  have heq : l - p + p = l := by abel
  rwa [heq] at h
private lemma d7 (p l : Fin 13) : (b8 p l).length = 26 := by
 unfold b8
 rw [List.length_append, List.length_ofFn, List.length_ofFn]
private lemma b9 (Q : Finset (Fin 13)) : (a7 Q).length = 26 := by
 unfold a7
 rw [List.length_append, List.length_ofFn, List.length_ofFn]
private lemma E2 (p l x : Fin 13) :
  (b8 p l).getD x.val false = Decidable.decide (x = p) := by
 unfold b8
 have hx : x.val < (List.ofFn λ y : Fin 13 => Decidable.decide (y = p)).length := by
  rw [List.length_ofFn]; exact x.isLt
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
  Option.getD_some, List.getElem_ofFn]
private lemma E3 (p l x : Fin 13) :
  (b8 p l).getD (13 + x.val) false = Decidable.decide (x = l) := by
 unfold b8
 have h1 : (List.ofFn λ y : Fin 13 => Decidable.decide (y = p)).length = 13 :=
  List.length_ofFn
 have hge : (List.ofFn λ y : Fin 13 => Decidable.decide (y = p)).length <= 13 + x.val := by
  omega
 have hx : x.val < (List.ofFn λ y : Fin 13 => Decidable.decide (y = l)).length := by
  rw [List.length_ofFn]; exact x.isLt
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
  List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]
private lemma y8 (Q : Finset (Fin 13)) (x : Fin 13) :
  (a7 Q).getD x.val false = Decidable.decide (x ∈ Q) := by
 unfold a7
 have hx : x.val < (List.ofFn λ y : Fin 13 => Decidable.decide (y ∈ Q)).length := by
  rw [List.length_ofFn]; exact x.isLt
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hx, List.getElem?_eq_getElem hx,
  Option.getD_some, List.getElem_ofFn]
private lemma y9 (Q : Finset (Fin 13)) (x : Fin 13) :
  (a7 Q).getD (13 + x.val) false = Decidable.decide (∀ q ∈ Q, q - x ∉ f7) := by
 unfold a7
 have h1 : (List.ofFn λ y : Fin 13 => Decidable.decide (y ∈ Q)).length = 13 :=
  List.length_ofFn
 have hge : (List.ofFn λ y : Fin 13 => Decidable.decide (y ∈ Q)).length <= 13 + x.val := by
  omega
 have hx : x.val < (List.ofFn λ y : Fin 13 => Decidable.decide (∀ q ∈ Q, q - y ∉ f7)).length := by
  rw [List.length_ofFn]; exact x.isLt
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, h1, Nat.add_sub_cancel_left,
  List.getElem?_eq_getElem hx, Option.getD_some, List.getElem_ofFn]
private lemma P0 (i : Fin 26) :
  ∃ Q : Finset (Fin 13), d6 Q /\ (a7 Q).getD i.val false = true := by
 by_cases hi : i.val < 13
 .rcases O8 ⟨i.val, hi⟩ with ⟨Q, hQ, hp⟩
  refine ⟨Q, hQ, ?_⟩
  have hget := y8 Q ⟨i.val, hi⟩
  simpa [hp] using hget
 .have hl : i.val - 13 < 13 := by omega
  rcases H7 ⟨i.val - 13, hl⟩ with ⟨Q, hQ, hm⟩
  refine ⟨Q, hQ, ?_⟩
  have hget := y9 Q ⟨i.val - 13, hl⟩
  have heq : 13 + (i.val - 13) = i.val := by omega
  rw [heq] at hget
  rw [hget]
  exact decide_eq_true hm
private def J9 (p : Fin 13) : Fin 26 := Fin.castAdd 13 p
private def s6 (l : Fin 13) : Fin 26 := Fin.natAdd 13 l
private lemma Q8 (p : Fin 13) : (J9 p).val = p.val := rfl
private lemma o2 (l : Fin 13) : (s6 l).val = 13 + l.val := by
 simp [s6]
 omega
private def M9 (c u : Fin 26) : Fin 13 × Fin 13 :=
 if h : c.val < 13 then
  (⟨c.val, h⟩, ⟨u.val % 13, Nat.mod_lt _ (by decide)⟩)
 else
  (⟨u.val % 13, Nat.mod_lt _ (by decide)⟩, ⟨c.val % 13, Nat.mod_lt _ (by decide)⟩)
private lemma X2 (p l : Fin 13) : M9 (J9 p) (s6 l) = (p, l) := by
 unfold M9
 have hp : (J9 p).val < 13 := p.isLt
 simp only [hp, ↓reduceDIte]
 apply Prod.ext
 .exact Fin.ext rfl
 .apply Fin.ext
  change (13 + l.val) % 13 = l.val
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt l.isLt
private lemma X3 (l p : Fin 13) : M9 (s6 l) (J9 p) = (p, l) := by
 unfold M9
 have hl : ¬ (s6 l).val < 13 := by rw [o2]; omega
 simp only [hl, ↓reduceDIte]
 apply Prod.ext
 .apply Fin.ext
  change p.val % 13 = p.val
  exact Nat.mod_eq_of_lt p.isLt
 .apply Fin.ext
  change (13 + l.val) % 13 = l.val
  rw [Nat.add_mod_left]
  exact Nat.mod_eq_of_lt l.isLt
private lemma n0 {α β : Type*} (f : List β -> α -> β) (l : List α) (acc : List β) :
  (l.foldl (λ w g => w ++ [f w g]) acc).length = acc.length + l.length := by
 induction l generalizing acc with
 | nil => simp
 | cons a t ih =>
  simp only [List.foldl_cons, List.length_cons]
  rw [ih, List.length_append, List.length_singleton]
  omega
private lemma v9 {α β : Type*} (f : List β -> α -> β) (l : List α) (acc : List β)
  (d : β) (k : ℕ) (hk : k < acc.length) :
  (l.foldl (λ w g => w ++ [f w g]) acc).getD k d = acc.getD k d := by
 induction l generalizing acc with
 | nil => rfl
 | cons a t ih =>
  simp only [List.foldl_cons]
  have hk' : k < (acc ++ [f acc a]).length := by
   rw [List.length_append, List.length_singleton]
   omega
  rw [ih (acc ++ [f acc a]) hk']
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hk]
private lemma q9 {α β : Type*} (f : List β -> α -> β) (l : List α) (acc : List β)
  (d : β) (j : ℕ) (hj : j < l.length) (defaultA : α) :
  (l.foldl (λ w g => w ++ [f w g]) acc).getD (acc.length + j) d =
   f ((l.take j).foldl (λ w g => w ++ [f w g]) acc) (l.getD j defaultA) := by
 have hsplit : l = l.take j ++ l[j] :: l.drop (j + 1) := by
  have h1 := (List.take_append_drop j l).symm
  have h2 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [<- h2]
  exact h1
 have hget : l.getD j defaultA = l[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rfl
 rw [hget]
 conv_lhs => rw [hsplit]
 rw [List.foldl_append, List.foldl_cons]
 set pre := (l.take j).foldl (λ w g => w ++ [f w g]) acc
 have hprelen : pre.length = acc.length + j := by
  rw [n0, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
 have hlt : acc.length + j < (pre ++ [f pre l[j]]).length := by
  rw [List.length_append, List.length_singleton, hprelen]
  omega
 rw [v9 f (l.drop (j + 1)) (pre ++ [f pre l[j]]) d (acc.length + j) hlt]
 rw [List.getD_eq_getElem?_getD, <- hprelen]
 simp
private lemma t9 {α β : Type*} (f : List β -> α -> β) (l : List α) (acc : List β)
  (d : β) (j i : ℕ) (hj : j <= l.length) (hi : i < acc.length + j) :
  ((l.take j).foldl (λ w g => w ++ [f w g]) acc).getD i d =
   (l.foldl (λ w g => w ++ [f w g]) acc).getD i d := by
 have hsplit : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
 conv_rhs => rw [hsplit, List.foldl_append]
 have hprelen : ((l.take j).foldl (λ w g => w ++ [f w g]) acc).length = acc.length + j := by
  rw [n0, List.length_take, Nat.min_eq_left hj]
 rw [v9 f (l.drop j) _ d i (hprelen ▸ hi)]
private lemma S6 {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
  gateAt C j ∈ C.gates := by
 unfold gateAt
 rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
 exact List.getElem_mem hj
private lemma e5 {C : Circuit} {j : ℕ} (hop : (gateAt C j).op = .and) :
  j < C.gates.length := by
 by_contra hge
 push Not at hge
 have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
  unfold gateAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  rfl
 rw [hdef] at hop
 cases hop
private lemma p7 {C : Circuit} (hMono : Monotone2 C) {j : ℕ} (hj : j < C.gates.length) :
  (gateAt C j).op = .and \/ (gateAt C j).op = .or := by
 have h := (hMono (gateAt C j) (S6 hj)).1
 simpa using h
private lemma p8 {C : Circuit} (hMono : Monotone2 C) {j : ℕ}
  (hj : j < C.gates.length) :
  (gateAt C j).inputs.length <= 2 :=
 (hMono (gateAt C j) (S6 hj)).2
private lemma X4 (C : Circuit) (inp : List Bool) :
  (C.wires inp).length = inp.length + C.gates.length := by
 unfold Circuit.wires
 exact n0 _ C.gates inp
private lemma V9 (C : Circuit) (inp : List Bool) {w : ℕ}
  (hw : inp.length + C.gates.length <= w) :
  (C.wires inp).getD w false = false := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
 .rfl
 .rw [X4]; exact hw
private lemma C8 (C : Circuit) (inp : List Bool) {w : ℕ} (hw : w < inp.length) :
  (C.wires inp).getD w false = inp.getD w false := by
 unfold Circuit.wires
 exact v9 _ C.gates inp false w hw
private lemma z0 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  (inp : List Bool) (hlen : inp.length = n) {j : ℕ} (hj : j < C.gates.length) :
  (C.wires inp).getD (n + j) false =
   (gateAt C j).op.eval ((gateAt C j).inputs.map λ w => (C.wires inp).getD w false) := by
 unfold Circuit.wires
 have hgate := q9
  (λ w g => g.op.eval (g.inputs.map λ i => w.getD i false))
  C.gates inp false j hj ⟨GateOp.or, []⟩
 rw [hlen] at hgate
 rw [hgate]
 change (gateAt C j).op.eval
   ((gateAt C j).inputs.map λ i =>
    ((C.gates.take j).foldl (λ w g => w ++ [g.op.eval (g.inputs.map λ i => w.getD i false)])
     inp).getD i false) =
  (gateAt C j).op.eval
   ((gateAt C j).inputs.map λ i =>
    (C.gates.foldl (λ w g => w ++ [g.op.eval (g.inputs.map λ i => w.getD i false)])
     inp).getD i false)
 congr 1
 apply List.map_congr_left
 intro i hi
 have hilt : i < inp.length + j := by
  rw [hlen]
  exact hRB j hj i hi
 exact t9 _ C.gates inp false j i (Nat.le_of_lt hj) hilt
private lemma W0 (n : ℕ) (C : Circuit) :
  (orSets n C).length = C.gates.length := by
 unfold orSets orStep
 rw [n0]
 simp
private lemma U2 (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length <= j) :
  (orSets n C).getD j [] = [] := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
 .rfl
 .rw [W0]; exact hj
private lemma B6 (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
  (hop : (gateAt C j).op = .or) :
  (orSets n C).getD j [] =
   j :: ((gateAt C j).inputs.filter (λ w => decide (n <= w /\ w < n + j))).flatMap
    (λ w => (orSets n C).getD (w - n) []) := by
 let _ : DecidableEq GateOp := gateOpDecEq
 unfold orSets orStep
 have h := q9
  (λ cs (g : Gate) => cs.length :: (if g.op = .or then
   (g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => cs.getD (w - n) [])
   else []))
  C.gates [] [] j hj ⟨GateOp.or, []⟩
 simp only [List.length_nil, Nat.zero_add] at h
 rw [h]
 set pre := (C.gates.take j).foldl
  (λ cs (g : Gate) => cs ++ [cs.length :: (if g.op = .or then
   (g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => cs.getD (w - n) [])
   else [])]) []
 have hprelen : pre.length = j := by
  rw [n0, List.length_nil, Nat.zero_add, List.length_take,
   Nat.min_eq_left (Nat.le_of_lt hj)]
 change pre.length :: (if (gateAt C j).op = .or then
   ((gateAt C j).inputs.filter (λ w => decide (n <= w /\ w < n + pre.length))).flatMap
    (λ w => pre.getD (w - n) [])
   else []) = _
 rw [hprelen, ite_eq_left_of_eq_true _ _ (eq_true hop)]
 congr 1
 apply List.flatMap_congr
 intro w hw
 rw [List.mem_filter, decide_eq_true_eq] at hw
 have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
 exact t9 _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt
private lemma D6 (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length)
  (hop : (gateAt C j).op ≠ .or) :
  (orSets n C).getD j [] = [j] := by
 let _ : DecidableEq GateOp := gateOpDecEq
 unfold orSets orStep
 have h := q9
  (λ cs (g : Gate) => cs.length :: (if g.op = .or then
   (g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => cs.getD (w - n) [])
   else []))
  C.gates [] [] j hj ⟨GateOp.or, []⟩
 simp only [List.length_nil, Nat.zero_add] at h
 rw [h]
 set pre := (C.gates.take j).foldl
  (λ cs (g : Gate) => cs ++ [cs.length :: (if g.op = .or then
   (g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => cs.getD (w - n) [])
   else [])]) []
 have hprelen : pre.length = j := by
  rw [n0, List.length_nil, Nat.zero_add, List.length_take,
   Nat.min_eq_left (Nat.le_of_lt hj)]
 change pre.length :: (if (gateAt C j).op = .or then
   ((gateAt C j).inputs.filter (λ w => decide (n <= w /\ w < n + pre.length))).flatMap
    (λ w => pre.getD (w - n) [])
   else []) = [j]
 rw [hprelen, ite_eq_right_of_eq_false _ _ (eq_false hop)]
private lemma f5 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (w g : ℕ) :
  OrReaches n C w g ↔
   ∃ j < C.gates.length, w = n + j /\
    (g = j \/ ((gateAt C j).op = .or /\ ∃ u ∈ (gateAt C j).inputs, OrReaches n C u g)) := by
 constructor
 .rintro ⟨hnw, hmem⟩
  have hlt : w - n < C.gates.length := by
   by_contra hge
   push Not at hge
   rw [U2 n C hge] at hmem
   simp at hmem
  refine ⟨w - n, hlt, by omega, ?_⟩
  by_cases hop : (gateAt C (w - n)).op = .or
  .rw [B6 n C hlt hop, List.mem_cons] at hmem
   rcases hmem with rfl | hmem
   .exact inl rfl
   .right
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨u, hu, hgu⟩
    rw [List.mem_filter, decide_eq_true_eq] at hu
    exact ⟨hop, u, hu.1, hu.2.1, hgu⟩
  .rw [D6 n C hlt hop, List.mem_singleton] at hmem
   exact inl hmem
 .rintro ⟨j, hj, rfl, hcase⟩
  refine ⟨Nat.le_add_right n j, ?_⟩
  rw [Nat.add_sub_cancel_left]
  rcases hcase with rfl | ⟨hop, u, hu, hnu, hgu⟩
  .by_cases hop : (gateAt C g).op = .or
   .rw [B6 n C hj hop]; exact List.mem_cons_self
   .rw [D6 n C hj hop]; exact List.mem_singleton_self g
  .rw [B6 n C hj hop, List.mem_cons]
   right
   rw [List.mem_flatMap]
   refine ⟨u, ?_, hgu⟩
   rw [List.mem_filter, decide_eq_true_eq]
   exact ⟨hu, hnu, hRB j hj u hu⟩
private lemma j7 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  {j : ℕ} (hj : j < C.gates.length) :
  OrReaches n C (n + j) j :=
 (f5 hRB (n + j) j).mpr ⟨j, hj, rfl, inl rfl⟩
private lemma u8 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ w g : ℕ, OrReaches n C w g -> n + g <= w /\ g < C.gates.length := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro g hwg
  rw [f5 hRB] at hwg
  rcases hwg with ⟨j, hj, rfl, rfl | ⟨_, u, hu, hug⟩⟩
  .exact ⟨le_rfl, hj⟩
  .have hlt : u < n + j := hRB j hj u hu
   have hrec := ih _ hlt g hug
   exact ⟨by omega, hrec.2⟩
private lemma r8 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ w g h : ℕ, OrReaches n C w g -> OrReaches n C (n + g) h -> OrReaches n C w h := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro g h hwg hgh
  rw [f5 hRB] at hwg
  rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
  .exact hgh
  .have hrec := ih _ (hRB j hj u hu) g h hug hgh
   exact (f5 hRB (n + j) h).mpr ⟨j, hj, rfl, inr ⟨hop, u, hu, hrec⟩⟩
private lemma w5 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ w g : ℕ, OrReaches n C w g ->
   w = n + g \/
    ∃ h < C.gates.length, (gateAt C h).op = .or /\ OrReaches n C w h /\
     n + g ∈ (gateAt C h).inputs := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro g hwg
  rw [f5 hRB] at hwg
  rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
  .exact inl rfl
  .right
   rcases ih _ (hRB j hj u hu) g hug with rfl | ⟨h, hh, hhop, hreach, hmem⟩
   .exact ⟨j, hj, hop, j7 hRB hj, hu⟩
   .exact ⟨h, hh, hhop,
     (f5 hRB (n + j) h).mpr ⟨j, hj, rfl, inr ⟨hop, u, hu, hreach⟩⟩, hmem⟩
private lemma o7 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  (inp : List Bool) (hlen : inp.length = n) :
  ∀ w g : ℕ, OrReaches n C w g ->
   (C.wires inp).getD (n + g) false = true -> (C.wires inp).getD w false = true := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro g hwg hg
  rw [f5 hRB] at hwg
  rcases hwg with ⟨j, hj, rfl, rfl | ⟨hop, u, hu, hug⟩⟩
  .exact hg
  .have hut : (C.wires inp).getD u false = true := ih u (hRB j hj u hu) g hug hg
   rw [z0 hRB inp hlen hj, hop]
   simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
   exact ⟨u, hu, hut⟩
private lemma X5 (n : ℕ) (C : Circuit) :
  (cones n C).length = C.gates.length := by
 unfold cones coneStep
 rw [n0]
 simp
private lemma W1 (n : ℕ) (C : Circuit) {j : ℕ} (hj : C.gates.length <= j) :
  (cones n C).getD j [] = [] := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
 .rfl
 .rw [X5]; exact hj
private lemma M1 (n : ℕ) (C : Circuit) {j : ℕ} (hj : j < C.gates.length) :
  (cones n C).getD j [] =
   ((gateAt C j).inputs.filter (λ w => decide (n <= w /\ w < n + j))).flatMap
    (λ w => (w - n) :: (cones n C).getD (w - n) []) := by
 unfold cones coneStep
 have h := q9
  (λ cs (g : Gate) =>
   (g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => (w - n) :: cs.getD (w - n) []))
  C.gates [] [] j hj ⟨GateOp.or, []⟩
 simp only [List.length_nil, Nat.zero_add] at h
 rw [h]
 set pre := (C.gates.take j).foldl
  (λ cs (g : Gate) => cs ++
   [(g.inputs.filter (λ w => decide (n <= w /\ w < n + cs.length))).flatMap
    (λ w => (w - n) :: cs.getD (w - n) [])]) []
 have hprelen : pre.length = j := by
  rw [n0, List.length_nil, Nat.zero_add, List.length_take,
   Nat.min_eq_left (Nat.le_of_lt hj)]
 change (((gateAt C j).inputs.filter (λ w => decide (n <= w /\ w < n + pre.length))).flatMap
   (λ w => (w - n) :: pre.getD (w - n) [])) = _
 rw [hprelen]
 apply List.flatMap_congr
 intro w hw
 rw [List.mem_filter, decide_eq_true_eq] at hw
 congr 1
 have hlt : w - n < ([] : List (List ℕ)).length + j := by simp; omega
 exact t9 _ C.gates [] [] j (w - n) (Nat.le_of_lt hj) hlt
private lemma k5 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) (i j : ℕ) :
  InCone n C i j ↔
   j < C.gates.length /\
    ∃ w ∈ (gateAt C j).inputs, n <= w /\ (i = w - n \/ InCone n C i (w - n)) := by
 unfold InCone
 constructor
 .intro hmem
  have hj : j < C.gates.length := by
   by_contra hge
   push Not at hge
   rw [W1 n C hge] at hmem
   simp at hmem
  refine ⟨hj, ?_⟩
  rw [M1 n C hj, List.mem_flatMap] at hmem
  rcases hmem with ⟨w, hw, hiw⟩
  rw [List.mem_filter, decide_eq_true_eq] at hw
  rw [List.mem_cons] at hiw
  exact ⟨w, hw.1, hw.2.1, hiw⟩
 .rintro ⟨hj, w, hw, hnw, hiw⟩
  rw [M1 n C hj, List.mem_flatMap]
  refine ⟨w, ?_, ?_⟩
  .rw [List.mem_filter, decide_eq_true_eq]
   exact ⟨hw, hnw, hRB j hj w hw⟩
  .rw [List.mem_cons]
   exact hiw
private lemma o9 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ j i : ℕ, InCone n C i j -> i < j /\ j < C.gates.length := by
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih =>
  intro i hij
  rw [k5 hRB] at hij
  rcases hij with ⟨hj, w, hw, hnw, rfl | hrec⟩
  .have hwlt := hRB j hj w hw
   exact ⟨by omega, hj⟩
  .have hwlt := hRB j hj w hw
   have hsub := ih (w - n) (by omega) i hrec
   exact ⟨by omega, hj⟩
private lemma K0 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ j i : ℕ, OrReaches n C (n + j) i -> i ≠ j -> InCone n C i j := by
 intro j
 induction j using Nat.strong_induction_on with
 | ind j ih =>
  intro i hji hne
  rw [f5 hRB] at hji
  rcases hji with ⟨j', hj', heq, rfl | ⟨_, u, hu, hui⟩⟩
  .exact absurd (by omega) hne
  .rcases (by omega : j = j') with rfl
   have hnu : n <= u := hui.1
   have hult : u < n + j := hRB j hj' u hu
   by_cases hiu : i = u - n
   .exact (k5 hRB i j).mpr ⟨hj', u, hu, hnu, inl hiu⟩
   .have hui' : OrReaches n C (n + (u - n)) i := by
     have : n + (u - n) = u := by omega
     rwa [this]
    have hsub := ih (u - n) (by omega) i hui' hiu
    exact (k5 hRB i j).mpr ⟨hj', u, hu, hnu, inr hsub⟩
private lemma s3 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  {j w i : ℕ} (hj : j < C.gates.length) (hw : w ∈ (gateAt C j).inputs)
  (hwi : OrReaches n C w i) :
  InCone n C i j := by
 have hnw : n <= w := hwi.1
 by_cases hiw : i = w - n
 .exact (k5 hRB i j).mpr ⟨hj, w, hw, hnw, inl hiw⟩
 .have hwi' : OrReaches n C (n + (w - n)) i := by
   have : n + (w - n) = w := by omega
   rwa [this]
  exact (k5 hRB i j).mpr ⟨hj, w, hw, hnw, inr (K0 hRB (w - n) i hwi' hiw)⟩
private lemma B0 {n : ℕ} {C : Circuit} (i : Fin n) :
  orIn n C i.val = {i} := by
 ext u
 unfold orIn
 simp only [mem_filter, mem_univ, true_and, mem_singleton]
 constructor
 .rintro (hu | ⟨k, _, ⟨hni, _⟩, _, _⟩)
  .exact Fin.ext hu
  .omega
 .rintro rfl
  exact inl rfl
private lemma B3 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {w : ℕ}
  (hw : n + C.gates.length <= w) :
  orIn n C w = ∅ := by
 ext u
 unfold orIn
 simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
 rintro (hu | ⟨k, _, hwk, _, _⟩)
 .omega
 .rw [f5 hRB] at hwk
  rcases hwk with ⟨j, hj, rfl, _⟩
  omega
private lemma z6 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
  (hj : j < C.gates.length) (hop : (gateAt C j).op = .and) :
  orIn n C (n + j) = ∅ := by
 ext u
 unfold orIn
 simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
 rintro (hu | ⟨k, _, hjk, hkop, _⟩)
 .omega
 .rw [f5 hRB] at hjk
  rcases hjk with ⟨j', _, heq, hcase⟩
  have hjj' : j' = j := by omega
  subst hjj'
  rcases hcase with rfl | ⟨hor, _⟩
  .rw [hop] at hkop; cases hkop
  .rw [hop] at hor; cases hor
private lemma P4 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) {j : ℕ}
  (hj : j < C.gates.length) (hop : (gateAt C j).op = .or) (u : Fin n) :
  u ∈ orIn n C (n + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ orIn n C w := by
 unfold orIn
 simp only [mem_filter, mem_univ, true_and]
 constructor
 .rintro (hu | ⟨k, hk, hjk, hkop, huk⟩)
  .omega
  .rw [f5 hRB] at hjk
   rcases hjk with ⟨j', _, heq, hcase⟩
   have hjj' : j' = j := by omega
   subst hjj'
   rcases hcase with rfl | ⟨_, w, hw, hwk⟩
   .exact ⟨u.val, huk, inl rfl⟩
   .exact ⟨w, hw, inr ⟨k, hk, hwk, hkop, huk⟩⟩
 .rintro ⟨w, hw, hEq | ⟨k, hk, hwk, hkop, huk⟩⟩
  .right
   refine ⟨j, hj, j7 hRB hj, hop, ?_⟩
   rwa [hEq]
  .right
   refine ⟨k, hk, ?_, hkop, huk⟩
   exact (f5 hRB (n + j) k).mpr ⟨j, hj, rfl, inr ⟨hop, w, hw, hwk⟩⟩
private lemma H8 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  {w g : ℕ} (hwg : OrReaches n C w g) :
  orIn n C (n + g) ⊆ orIn n C w := by
 intro u hu
 unfold orIn at hu ⊢
 simp only [mem_filter, mem_univ, true_and] at hu ⊢
 rcases hu with hEq | ⟨k, hk, hgk, hkop, huk⟩
 .omega
 .exact inr ⟨k, hk, r8 hRB w g k hwg hgk, hkop, huk⟩
private lemma r4 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C)
  (inp : List Bool) (hlen : inp.length = n) {w : ℕ} {i : Fin n}
  (hi : i ∈ orIn n C w) (d8 : inp.getD i.val false = true) :
  (C.wires inp).getD w false = true := by
 unfold orIn at hi
 simp only [mem_filter, mem_univ, true_and] at hi
 rcases hi with rfl | ⟨k, hk, hwk, hkop, hik⟩
 .rw [C8 C inp (hlen.symm ▸ i.isLt)]
  exact d8
 .apply o7 hRB inp hlen w k hwk
  rw [z0 hRB inp hlen hk, hkop]
  simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and]
  refine ⟨i.val, hik, ?_⟩
  rw [C8 C inp (hlen.symm ▸ i.isLt)]
  exact d8
private lemma O4 {n : ℕ} {C : Circuit}
  (hMono : Monotone2 C) (hRB : ReadsBack n C)
  (inp : List Bool) (hlen : inp.length = n) :
  ∀ w : ℕ, (C.wires inp).getD w false = true ->
   (∃ i ∈ orIn n C w, inp.getD i.val false = true) \/
   (∃ g : ℕ, (gateAt C g).op = .and /\ OrReaches n C w g /\
    (C.wires inp).getD (n + g) false = true) := by
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hwt
  by_cases hlt : w < n
  .left
   refine ⟨⟨w, hlt⟩, ?_, ?_⟩
   .rw [B0 ⟨w, hlt⟩]; exact mem_singleton_self _
   .rwa [C8 C inp (hlen.symm ▸ hlt)] at hwt
  .by_cases hge : n + C.gates.length <= w
   .exfalso
    have hf : (C.wires inp).getD w false = false :=
     V9 C inp (by omega)
    rw [hf] at hwt
    cases hwt
   .set j := w - n
    have hwj : w = n + j := by omega
    have hj : j < C.gates.length := by omega
    rw [hwj] at hwt ⊢
    rcases p7 hMono hj with hand | hor
    .exact inr ⟨j, hand, j7 hRB hj, hwt⟩
    .rw [z0 hRB inp hlen hj, hor] at hwt
     simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq, exists_exists_and_eq_and] at hwt
     rcases hwt with ⟨u, hu, hut⟩
     have hult : u < w := by
      have := hRB j hj u hu
      omega
     rcases ih u hult hut with ⟨i, hi, d8⟩ | ⟨g, hgop, hug, hgt⟩
     .exact inl ⟨i, (P4 hRB hj hor i).mpr ⟨u, hu, hi⟩, d8⟩
     .exact inr ⟨g, hgop, (f5 hRB (n + j) g).mpr
       ⟨j, hj, rfl, inr ⟨hor, u, hu, hug⟩⟩, hgt⟩
private lemma d9 (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
  (inp ++ [bit]).length = 27 := by simp [h]
private lemma l6 (inp : List Bool) (bit : Bool) {i : ℕ} (hi : i < inp.length) :
  (inp ++ [bit]).getD i false = inp.getD i false := by
 simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
private lemma n6 (inp : List Bool) (bit : Bool) (h : inp.length = 26) :
  (inp ++ [bit]).getD 26 false = bit := by
 rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h]
 rfl
private def pt (p : Fin 13) : Fin 27 := (J9 p).castSucc
private def ln (l : Fin 13) : Fin 27 := (s6 l).castSucc
private def e9 (u v : Fin 27) : Prop :=
 if hu : u.val < 13 then
  if hv : 13 <= v.val /\ v.val < 26 then
   (⟨u.val, hu⟩ : Fin 13) - ⟨v.val - 13, by omega⟩ ∈ f7
  else False
 else if hv : v.val < 13 then
  if hu' : u.val < 26 then
   (⟨v.val, hv⟩ : Fin 13) - ⟨u.val - 13, by omega⟩ ∈ f7
  else False
 else False
private abbrev U3 : DecidableRel e9 := λ u v => by
 unfold e9
 infer_instance
private lemma m8 {u v : Fin 27} :
  e9 u v ↔ ∃ p l : Fin 13, p - l ∈ f7 /\
   ((u = pt p /\ v = ln l) \/ (u = ln l /\ v = pt p)) := by
 constructor
 .intro h
  unfold e9 at h
  split at h
  next hu =>
   split at h
   next hv =>
    exact ⟨⟨u.val, hu⟩, ⟨v.val - 13, by omega⟩, h, inl
     ⟨Fin.ext rfl, Fin.ext (by change v.val = (s6 _).val; rw [o2]; dsimp; omega)⟩⟩
   next => contradiction
  next hu =>
   split at h
   next hv =>
    split at h
    next hu' =>
     exact ⟨⟨v.val, hv⟩, ⟨u.val - 13, by omega⟩, h, inr
      ⟨Fin.ext (by change u.val = (s6 _).val; rw [o2]; dsimp; omega), Fin.ext rfl⟩⟩
    next => contradiction
   next => contradiction
 .rintro ⟨p, l, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals
   have hpl : (pt p).val < 13 := p.isLt
   have hl : (ln l).val = 13 + l.val := o2 l
   have hll : 13 <= (ln l).val /\ (ln l).val < 26 := by omega
   unfold e9
   simp only [dite_eq_left hpl, dite_eq_left hll, dite_eq_right (not_lt.mpr hll.1), dite_eq_left hll.2]
   have heq : (⟨(ln l).val - 13, by omega⟩ : Fin 13) = l := Fin.ext (by dsimp; omega)
   rw [heq]
   exact h
private lemma h9 {u v : Fin 27} (h : e9 u v) : e9 v u := by
 rcases m8.mp h with ⟨p, l, h, h'⟩
 exact m8.mpr ⟨p, l, h, h'.elim (λ h => inr ⟨h.2, h.1⟩)
  (λ h => inl ⟨h.2, h.1⟩)⟩
private lemma m0 : ∀ u v : Fin 27, e9 u v -> (u.val < 13) ≠ (v.val < 13) := by
 let _ := U3
 decide
private lemma o5 (u : Fin 27) : ¬ e9 u u :=
 λ h => m0 u u h rfl
private def e8 (c : Fin 27) : Finset (Fin 27) :=
 letI := U3
 univ.filter (e9 c)
private lemma e7 {c u : Fin 27} : u ∈ e8 c ↔ e9 c u := by simp [e8]
private lemma B8 : ∀ c : Fin 27, (e8 c).card <= 4 := by decide
private lemma m5 : ∀ c d : Fin 27, c ≠ d -> (e8 c ∩ e8 d).card <= 1 := by decide
private lemma n5 {c u v : Fin 27} (hu : e9 c u) (hv : e9 c v) : ¬ e9 u v := by
 have h₁ := m0 _ _ hu
 have h₂ := m0 _ _ hv
 intro h
 have h₃ := m0 _ _ h
 by_cases hc : c.val < 13
 .have hn₁ : ¬ u.val < 13 := λ h => h₁ (propext (by simp [hc, h]))
  have hn₂ : ¬ v.val < 13 := λ h => h₂ (propext (by simp [hc, h]))
  exact h₃ (propext (by simp [hn₁, hn₂]))
 .have hn₁ : u.val < 13 := by
   by_contra h
   exact h₁ (propext (by simp [hc, h]))
  have hn₂ : v.val < 13 := by
   by_contra h
   exact h₂ (propext (by simp [hc, h]))
  exact h₃ (propext (by simp [hn₁, hn₂]))
private def a5 (C : Circuit) (bit : Bool) (w : ℕ) : Finset (Fin 27) :=
 (orIn 27 C w).filter λ i => i.val < 26 \/ bit = true
private def d8 (inp : List Bool) (S : Finset (Fin 27)) : Prop :=
 ∃ i ∈ S, inp.getD i.val false = true
private lemma zam {C : Circuit} {inp : List Bool} {bit : Bool}
  (hlen : inp.length = 26) (w : ℕ) :
  d8 (inp ++ [bit]) (a5 C bit w) ↔ d8 (inp ++ [bit]) (orIn 27 C w) := by
 constructor
 .rintro ⟨i, hi, h⟩
  exact ⟨i, (mem_filter.mp hi).1, h⟩
 .rintro ⟨i, hi, h⟩
  refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩, h⟩
  by_cases hlt : i.val < 26
  .exact inl hlt
  .right
   have hv : i.val = 26 := by omega
   rwa [hv, n6 _ _ hlen] at h
private lemma X6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {j : ℕ}
  (hj : j < C.gates.length) (ho : (gateAt C j).op = .or) (i : Fin 27) :
  i ∈ a5 C bit (27 + j) ↔ ∃ w ∈ (gateAt C j).inputs, i ∈ a5 C bit w := by
 simp only [a5, mem_filter, P4 hr hj ho]
 constructor
 .rintro ⟨⟨w, hw, hi⟩, hbit⟩
  exact ⟨w, hw, hi, hbit⟩
 .rintro ⟨w, hw, hi, hbit⟩
  exact ⟨⟨w, hw, hi⟩, hbit⟩
private lemma j9 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {w j : ℕ}
  (h : OrReaches 27 C w j) : a5 C bit (27 + j) ⊆ a5 C bit w := by
 intro i hi
 exact mem_filter.mpr ⟨H8 hr h (mem_filter.mp hi).1,
  (mem_filter.mp hi).2⟩
private lemma n7 {C : Circuit} {bit : Bool} {w : ℕ} {i : Fin 27}
  (hi : i ∈ a5 C bit w) :
  ∃ Q, d6 Q /\ (a7 Q ++ [bit]).getD i.val false = true := by
 rcases (mem_filter.mp hi).2 with hlt | hb
 .obtain ⟨Q, hQ, hget⟩ := P0 ⟨i.val, hlt⟩
  exact ⟨Q, hQ, (l6 _ _ (by rw [b9]; exact hlt)).trans hget⟩
 .by_cases hlt : i.val < 26
  .obtain ⟨Q, hQ, hget⟩ := P0 ⟨i.val, hlt⟩
   exact ⟨Q, hQ, (l6 _ _ (by rw [b9]; exact hlt)).trans hget⟩
  .have hv : i.val = 26 := by omega
   exact ⟨l8 0, l7 0, by rw [hv, n6 _ _ (b9 _)]; exact hb⟩
private def j3 (bit : Bool) (i : Fin 27) : Prop := i.val < 26 \/ bit = true
private lemma P5 {bit : Bool} {i : Fin 27} (hi : j3 bit i) :
  ∃ Q, d6 Q /\ (a7 Q ++ [bit]).getD i.val false = true := by
 apply n7 (C := ⟨[], 0⟩) (w := i.val)
 exact mem_filter.mpr ⟨by rw [B0]; exact mem_singleton_self _, hi⟩
private lemma o0 {bit : Bool} {i j : Fin 27}
  (hi : j3 bit i) (hj : j3 bit j) (hn : ¬ e9 i j) :
  ∃ Q, d6 Q /\ (a7 Q ++ [bit]).getD i.val false = true /\
   (a7 Q ++ [bit]).getD j.val false = true := by
 have pts (p : Fin 13) (Q : Finset (Fin 13)) (hp : p ∈ Q) :
   (a7 Q ++ [bit]).getD (pt p).val false = true := by
  change (a7 Q ++ [bit]).getD p.val false = true
  rw [l6 _ _ (by rw [b9]; omega), y8]
  exact decide_eq_true hp
 have lns (l : Fin 13) (Q : Finset (Fin 13)) (hl : j8 Q l) :
   (a7 Q ++ [bit]).getD (ln l).val false = true := by
  change (a7 Q ++ [bit]).getD (s6 l).val false = true
  rw [o2, l6 _ _ (by rw [b9]; omega), y9]
  exact decide_eq_true hl
 by_cases d8 : i.val < 26
 .by_cases hjt : j.val < 26
  .by_cases hip : i.val < 13
   .have hei : i = pt ⟨i.val, hip⟩ := Fin.ext rfl
    rw [hei] at hn ⊢
    by_cases hjp : j.val < 13
    .have hej : j = pt ⟨j.val, hjp⟩ := Fin.ext rfl
     rw [hej]
     by_cases e : (⟨i.val, hip⟩ : Fin 13) = ⟨j.val, hjp⟩
     .obtain ⟨Q, hQ, hp⟩ := O8 ⟨i.val, hip⟩
      exact ⟨Q, hQ, pts _ _ hp, pts _ _ (e ▸ hp)⟩
     .obtain ⟨Q, hQ, hp, hp'⟩ := Q7 e
      exact ⟨Q, hQ, pts _ _ hp, pts _ _ hp'⟩
    .let l : Fin 13 := ⟨j.val - 13, by omega⟩
     have hej : j = ln l := Fin.ext (by change j.val = (s6 l).val; rw [o2]; dsimp [l]; omega)
     rw [hej] at hn ⊢
     obtain ⟨Q, hQ, hp, hl⟩ := O9 (p := ⟨i.val, hip⟩) (l := l)
      (λ h => hn (m8.mpr ⟨_, _, h, inl ⟨rfl, rfl⟩⟩))
     exact ⟨Q, hQ, pts _ _ hp, lns _ _ hl⟩
   .let l : Fin 13 := ⟨i.val - 13, by omega⟩
    have hei : i = ln l := Fin.ext (by change i.val = (s6 l).val; rw [o2]; dsimp [l]; omega)
    rw [hei] at hn ⊢
    by_cases hjp : j.val < 13
    .have hej : j = pt ⟨j.val, hjp⟩ := Fin.ext rfl
     rw [hej] at hn ⊢
     obtain ⟨Q, hQ, hp, hl⟩ := O9 (p := ⟨j.val, hjp⟩) (l := l)
      (λ h => hn (m8.mpr ⟨_, _, h, inr ⟨rfl, rfl⟩⟩))
     exact ⟨Q, hQ, lns _ _ hl, pts _ _ hp⟩
    .let l' : Fin 13 := ⟨j.val - 13, by omega⟩
     have hej : j = ln l' := Fin.ext (by change j.val = (s6 l').val; rw [o2]; dsimp [l']; omega)
     rw [hej]
     by_cases e : l = l'
     .obtain ⟨Q, hQ, hl⟩ := H7 l
      exact ⟨Q, hQ, lns _ _ hl, lns _ _ (e ▸ hl)⟩
     .obtain ⟨Q, hQ, hl, hl'⟩ := K5 e
      exact ⟨Q, hQ, lns _ _ hl, lns _ _ hl'⟩
  .obtain ⟨Q, hQ, h⟩ := P5 hi
   have hv : j.val = 26 := by omega
   exact ⟨Q, hQ, h, by rw [hv, n6 _ _ (b9 _)]; exact hj.resolve_left hjt⟩
 .obtain ⟨Q, hQ, h⟩ := P5 hj
  have hv : i.val = 26 := by omega
  exact ⟨Q, hQ, by rw [hv, n6 _ _ (b9 _)]; exact hi.resolve_left d8, h⟩
private abbrev Ed := Fin 13 × Fin 13
private def a9 (C : Circuit) (inp : List Bool) (w : ℕ) : Prop :=
 (C.wires inp).getD w false = true
private lemma t6 {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {inp : List Bool} {bit : Bool} (hl : inp.length = 26) (w : ℕ) :
  a9 C (inp ++ [bit]) w ↔
   d8 (inp ++ [bit]) (a5 C bit w) \/
   ∃ g, (gateAt C g).op = .and /\ OrReaches 27 C w g /\ a9 C (inp ++ [bit]) (27 + g) := by
 have hlen := d9 inp bit hl
 constructor
 .intro h
  rcases O4 hm hr _ hlen w h with h' | h'
  .exact inl ((zam hl w).mpr h')
  .exact inr h'
 .rintro (⟨i, hi, h⟩ | ⟨g, _, hrw, h⟩)
  .exact r4 hr _ hlen (mem_filter.mp hi).1 h
  .exact o7 hr _ hlen w g hrw h
private lemma g9 {C : Circuit} (hr : ReadsBack 27 C) {g : ℕ}
  (hg : (gateAt C g).op = .and)
  {inp : List Bool} (hl : inp.length = 27) :
  a9 C inp (27 + g) ↔ ∀ w ∈ (gateAt C g).inputs, a9 C inp w := by
 unfold a9
 rw [z0 hr inp hl (e5 hg), hg]
 simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index, and_imp,
  forall_apply_eq_imp_iff₂]
private lemma n8 {C : Circuit} (hm : Monotone2 C) {g : ℕ}
  (hg : (gateAt C g).op = .and) :
  (gateAt C g).inputs = [] \/ ∃ a b,
   a ∈ (gateAt C g).inputs /\ b ∈ (gateAt C g).inputs /\
   ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C g).inputs, P w) ↔ P a /\ P b := by
 have h := p8 hm (e5 hg)
 rcases he : (gateAt C g).inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
 .exact inl rfl
 .exact inr ⟨a, a, by simp, by simp, by simp⟩
 .exact inr ⟨a, b, by simp, by simp, by simp⟩
 .simp [he] at h
private def f4 (A B : Finset (Fin 27)) : Prop := ∀ a ∈ A, ∀ b ∈ B, e9 a b
private lemma f4.symm {A B : Finset (Fin 27)} (h : f4 A B) : f4 B A :=
 λ _ hb _ ha => h9 (h _ ha _ hb)
private lemma f4.sub {A B A' B' : Finset (Fin 27)} (h : f4 A B)
  (ha : A' ⊆ A) (hb : B' ⊆ B) : f4 A' B' :=
 λ _ ha' _ hb' => h _ (ha ha') _ (hb hb')
private lemma g7 {a : Fin 27} {B A : Finset (Fin 27)} (h : f4 A B) (ha : a ∈ A) :
  B ⊆ e8 a := λ _ hb => e7.mpr (h a ha _ hb)
private lemma f9 {A B : Finset (Fin 27)} (h : f4 A B) (hb : 1 < B.card) :
  A.card <= 1 := by
 obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp hb
 have hs : A ⊆ e8 u ∩ e8 v := λ _ ha => mem_inter.mpr
  ⟨g7 h.symm hu ha, g7 h.symm hv ha⟩
 exact (card_le_card hs).trans (m5 _ _ hne)
private lemma c6 {A : Finset (Fin 27)} {c : Fin 27}
  (hc : c ∈ A) (h : A.card <= 1) : A = {c} :=
 eq_singleton_iff_unique_mem.mpr ⟨hc, λ _ hx => card_le_one.mp h _ hx _ hc⟩
private lemma U4 {C : Circuit} {bit : Bool} {w : ℕ} (p l : Fin 13) :
  d8 (b8 p l ++ [bit]) (a5 C bit w) ↔
   pt p ∈ a5 C bit w \/ ln l ∈ a5 C bit w \/
    ((26 : Fin 27) ∈ a5 C bit w) := by
 have hpt : (b8 p l ++ [bit]).getD (pt p).val false = true := by
  change (b8 p l ++ [bit]).getD p.val false = true
  rw [l6 _ _ (by rw [d7]; omega), E2]
  simp
 have hln : (b8 p l ++ [bit]).getD (ln l).val false = true := by
  change (b8 p l ++ [bit]).getD (s6 l).val false = true
  rw [o2, l6 _ _ (by rw [d7]; omega), E3]
  simp
 constructor
 .rintro ⟨i, hi, h⟩
  by_cases hp : i.val < 13
  .have heq := E2 p l ⟨i.val, hp⟩
   rw [<- l6 _ bit (by rw [d7]; omega), h] at heq
   have e : (⟨i.val, hp⟩ : Fin 13) = p := of_decide_eq_true heq.symm
   have ei : i = pt p := Fin.ext (congrArg (λ x : Fin 13 => x.val) e)
   exact inl (ei ▸ hi)
  .by_cases hl : i.val < 26
   .let b : Fin 13 := ⟨i.val - 13, by omega⟩
    have ei : i = ln b := Fin.ext (by change i.val = (s6 b).val; rw [o2]; dsimp [b]; omega)
    have heq := E3 p l b
    have hval : 13 + b.val = i.val := by dsimp [b]; omega
    rw [hval, <- l6 _ bit (by rw [d7]; omega), h] at heq
    have e : b = l := of_decide_eq_true heq.symm
    exact inr (inl ((ei.trans (congrArg ln e)) ▸ hi))
   .have e : i = (26 : Fin 27) := Fin.ext (by change i.val = 26; omega)
    exact inr (inr (e ▸ hi))
 .rintro (h | h | h)
  .exact ⟨pt p, h, hpt⟩
  .exact ⟨ln l, h, hln⟩
  .refine ⟨26, h, ?_⟩
   change (b8 p l ++ [bit]).getD 26 false = true
   rw [n6 _ _ (d7 _ _)]
   exact (mem_filter.mp h).2.resolve_left (by decide)
private def a6 (e : Ed) (S : Finset (Fin 27)) : Prop :=
 pt e.1 ∈ S \/ ln e.2 ∈ S \/ (26 : Fin 27) ∈ S
private lemma f8 {C : Circuit} {bit : Bool} {w : ℕ} {e : Ed} :
  d8 (b8 e.1 e.2 ++ [bit]) (a5 C bit w) ↔ a6 e (a5 C bit w) :=
 U4 e.1 e.2
private lemma U9 {A B : Finset (Fin 27)} {e : Ed}
  (h : f4 A B) (ha : a6 e A) (hb : a6 e B) :
  (pt e.1 ∈ A /\ ln e.2 ∈ B) \/ (ln e.2 ∈ A /\ pt e.1 ∈ B) := by
 have hno (u : Fin 27) : ¬ e9 (26 : Fin 27) u := by
  intro h
  obtain ⟨p, l, _, ⟨hp, _⟩ | ⟨hl, _⟩⟩ := m8.mp h
  .have hv := congrArg Fin.val hp
   change 26 = p.val at hv
   omega
  .have hv := congrArg Fin.val hl
   change 26 = (s6 l).val at hv
   rw [o2] at hv
   omega
 rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
 .exact (o5 _ (h _ ha _ hb)).elim
 .exact inl ⟨ha, hb⟩
 .exact (hno _ (h9 (h _ ha _ hb))).elim
 .exact inr ⟨ha, hb⟩
 .exact (o5 _ (h _ ha _ hb)).elim
 .exact (hno _ (h9 (h _ ha _ hb))).elim
 .exact (hno _ (h _ ha _ hb)).elim
 .exact (hno _ (h _ ha _ hb)).elim
 .exact (hno _ (h _ ha _ hb)).elim
private lemma n9 {A B Y : Finset (Fin 27)} {e : Ed}
  (hA : (26 : Fin 27) ∉ A) (hB : (26 : Fin 27) ∉ B) (hY : (26 : Fin 27) ∉ Y)
  (ha : a6 e A) (hb : a6 e B) (hy : a6 e Y) :
  (a6 e (A ∩ B) /\ a6 e Y) \/
   (a6 e (A ∩ Y) /\ a6 e B) \/ (a6 e (B ∩ Y) /\ a6 e A) := by
 have ha' := ha
 have hb' := hb
 have hy' := hy
 simp only [a6, hA, hB, hY, or_false] at ha' hb' hy'
 rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hy' with hy' | hy'
 all_goals first
  | exact inl ⟨inl (mem_inter.mpr ⟨ha', hb'⟩), hy⟩
  | exact inl ⟨inr (inl (mem_inter.mpr ⟨ha', hb'⟩)), hy⟩
  | exact inr (inl ⟨inl (mem_inter.mpr ⟨ha', hy'⟩), hb⟩)
  | exact inr (inl ⟨inr (inl (mem_inter.mpr ⟨ha', hy'⟩)), hb⟩)
  | exact inr (inr ⟨inl (mem_inter.mpr ⟨hb', hy'⟩), ha⟩)
  | exact inr (inr ⟨inr (inl (mem_inter.mpr ⟨hb', hy'⟩)), ha⟩)
private def zah (u : Fin 27) : Fin 26 := ⟨u.val % 26, Nat.mod_lt _ (by decide)⟩
private lemma zad (p : Fin 13) : zah (pt p) = J9 p :=
 Fin.ext (Nat.mod_eq_of_lt (J9 p).isLt)
private lemma zae (l : Fin 13) : zah (ln l) = s6 l :=
 Fin.ext (Nat.mod_eq_of_lt (s6 l).isLt)
private def d0 (c : Fin 27) (L : Finset (Fin 27)) : Finset Ed :=
 L.image (λ u => M9 (zah c) (zah u))
private lemma t7 {c : Fin 27} {L M : Finset (Fin 27)} (h : L ⊆ M) :
  d0 c L ⊆ d0 c M := image_subset_image h
private lemma q5 {e : Ed} {L : Finset (Fin 27)} (h : ln e.2 ∈ L) :
  e ∈ d0 (pt e.1) L :=
 mem_image.mpr ⟨ln e.2, h, by simp [zad, zae, X2]⟩
private lemma r5 {e : Ed} {L : Finset (Fin 27)} (h : pt e.1 ∈ L) :
  e ∈ d0 (ln e.2) L :=
 mem_image.mpr ⟨pt e.1, h, by simp [zad, zae, X3]⟩
private lemma zan {c : Fin 27} {L : Finset (Fin 27)} {e : Ed}
  (h : f4 {c} L) (hc : a6 e {c}) (hl : a6 e L) :
  e ∈ d0 c L := by
 rcases U9 h hc hl with ⟨hc', hl'⟩ | ⟨hc', hl'⟩
 .have he := mem_singleton.mp hc'
  rw [<- he]; exact q5 hl'
 .have he := mem_singleton.mp hc'
  rw [<- he]; exact r5 hl'
private abbrev c8 := Fin 27 × ℕ
private def b7 (C : Circuit) (bit : Bool) (c : Fin 27) (w : ℕ) : Finset (Fin 27) :=
 a5 C bit w ∩ e8 c
private def a8 (C : Circuit) (bit : Bool) (R : Finset c8) : Finset Ed :=
 R.biUnion (λ r => d0 r.1 (b7 C bit r.1 r.2))
private lemma f0 {C : Circuit} {bit : Bool} {R S : Finset c8} (h : R ⊆ S) :
  a8 C bit R ⊆ a8 C bit S := biUnion_subset_biUnion_of_subset_left _ h
private lemma j4 {C : Circuit} {bit : Bool} {r : c8} {R : Finset c8} :
  a8 C bit (insert r R) = d0 r.1 (b7 C bit r.1 r.2) ∪ a8 C bit R := by
 ext e
 simp only [a8, mem_biUnion, mem_insert, mem_union]
 constructor
 .rintro ⟨x, rfl | hx, he⟩
  .exact inl he
  .exact inr ⟨x, hx, he⟩
 .rintro (he | ⟨x, hx, he⟩)
  .exact ⟨r, inl rfl, he⟩
  .exact ⟨x, inr hx, he⟩
private lemma e6 {C : Circuit} {bit : Bool} {r : c8} :
  a8 C bit {r} = d0 r.1 (b7 C bit r.1 r.2) := by
 ext e
 simp [a8]
private lemma G3 (C : Circuit) (bit : Bool) :
  a8 C bit ∅ = ∅ := by simp [a8]
private lemma g5 {C : Circuit} {bit : Bool} {R : Finset c8} :
  (a8 C bit R).card <= 4 * R.card := by
 calc
  _ <= ∑ r ∈ R, (d0 r.1 (b7 C bit r.1 r.2)).card := card_biUnion_le
  _ <= ∑ _r ∈ R, 4 := sum_le_sum λ r _ =>
   card_image_le.trans ((card_le_card inter_subset_right).trans (B8 r.1))
  _ = _ := by simp [Nat.mul_comm]
private lemma W2 {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} {L : Finset (Fin 27)}
  (h1 : L ⊆ a5 C bit w) (h2 : L ⊆ e8 c) : L ⊆ b7 C bit c w :=
 λ _ h => mem_inter.mpr ⟨h1 h, h2 h⟩
private lemma N0 {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} {e : Ed}
  {L : Finset (Fin 27)} (hs : L ⊆ a5 C bit w)
  (h : f4 {c} L) (hc : a6 e {c}) (hl : a6 e L) :
  e ∈ d0 c (b7 C bit c w) :=
 t7 (W2 hs (g7 h (mem_singleton_self c))) (zan h hc hl)
private lemma k6 {C : Circuit} {bit : Bool} {a b : ℕ} (hr : ReadsBack 27 C)
  (h : f4 (a5 C bit a) (a5 C bit b)) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\
   ∀ e : Ed, a6 e (a5 C bit a) -> a6 e (a5 C bit b) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2) := by
 by_cases ha : (a5 C bit a).Nonempty
 .by_cases hb : (a5 C bit b).Nonempty
  .obtain ⟨c, hc⟩ := ha
   obtain ⟨d, hd⟩ := hb
   by_cases hs : (a5 C bit a).card <= 1
   .have he := c6 hc hs
    refine ⟨(c, b), g7 h hc, λ e hea heb => N0 (Finset.Subset.refl _) ?_ ?_ heb⟩
    .rwa [he] at h
    .rwa [he] at hea
   .have he := c6 hd (f9 h.symm (by omega))
    refine ⟨(d, a), g7 h.symm hd, λ e hea heb => N0 (Finset.Subset.refl _) ?_ ?_ hea⟩
    .have h' := h.symm
     rwa [he] at h'
    .rwa [he] at heb
  .refine ⟨(0, 27 + C.gates.length), ?_, ?_⟩
   .intro i hi
    simp [a5, B3 hr (Nat.le_refl _)] at hi
   .intro e _ he
    rw [not_nonempty_iff_eq_empty.mp hb] at he
    simp [a6] at he
 .refine ⟨(0, 27 + C.gates.length), ?_, ?_⟩
  .intro i hi
   simp [a5, B3 hr (Nat.le_refl _)] at hi
  .intro e he
   rw [not_nonempty_iff_eq_empty.mp ha] at he
   simp [a6] at he
private def G7 (C : Circuit) (bit : Bool) (j : ℕ) : Prop :=
 j < C.gates.length /\ (gateAt C j).op = .or /\
  (a5 C bit (27 + j)).Nonempty /\
  ((a5 C bit (27 + j)).card <= 1 \/
   ∃ i ∈ a5 C bit (27 + j), ∃ k ∈ a5 C bit (27 + j), e9 i k)
private lemma K6 {C : Circuit} {bit : Bool}
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {w : ℕ} {i k : Fin 27}
  (hi : i ∈ a5 C bit w) (hk : k ∈ a5 C bit w) (hik : e9 i k) :
  ∃ j, G7 C bit j := by
 have hn : ¬ w < 27 := by
  intro hl
  have hh : orIn 27 C w = {⟨w, hl⟩} := B0 ⟨w, hl⟩
  have hi' := (mem_filter.mp hi).1
  have hk' := (mem_filter.mp hk).1
  rw [hh, mem_singleton] at hi' hk'
  exact o5 i ((hk'.trans hi'.symm) ▸ hik)
 have hu : w < 27 + C.gates.length := by
  by_contra h
  have hi' := (mem_filter.mp hi).1
  rw [B3 hr (by omega)] at hi'
  exact notMem_empty _ hi'
 let j := w - 27
 have he : 27 + j = w := by dsimp [j]; omega
 have hj : j < C.gates.length := by dsimp [j]; omega
 rcases p7 hm hj with h | h
 .have hi' := (mem_filter.mp hi).1
  rw [<- he, z6 hr hj h] at hi'
  exact (notMem_empty _ hi').elim
 .rw [<- he] at hi hk
  exact ⟨j, hj, h, ⟨i, hi⟩, inr ⟨i, hi, k, hk, hik⟩⟩
private lemma s8 {C : Circuit} {bit : Bool}
  (hr : ReadsBack 27 C) {w lo : ℕ} {i : Fin 27}
  (hw : OrReaches 27 C w lo) (hlo : (gateAt C lo).op = .and)
  (h : a5 C bit w = {i}) :
  ∃ j, G7 C bit j := by
 obtain ⟨j, hj, rfl, he | ⟨hor, u, hu, hur⟩⟩ := (f5 hr _ _).mp hw
 .subst lo
  have hn : i ∈ a5 C bit (27 + j) := h ▸ mem_singleton_self i
  have hn' := (mem_filter.mp hn).1
  rw [z6 hr hj hlo] at hn'
  exact (notMem_empty _ hn').elim
 .exact ⟨j, hj, hor, by rw [h]; exact singleton_nonempty _, inl (by rw [h]; simp)⟩
private def d5 (C : Circuit) (bit : Bool) (R : Finset c8) : Prop :=
 ∀ r ∈ R, a5 C bit r.2 ⊆ e8 r.1
private def l4 (C : Circuit) (bit : Bool) (R : Finset c8) : Prop :=
 ∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1
private def zao (C : Circuit) (bit : Bool) (R : Finset c8) : Prop :=
 (a8 C bit R).card <= 4 \/ (d5 C bit R /\ (a8 C bit R).card <= 5) \/
  (d5 C bit R /\ ∃ j, G7 C bit j)
private lemma i7 {C : Circuit} {bit : Bool} {R : Finset c8} (h : d5 C bit R) :
  l4 C bit R := ⟨0, λ r hr _ => h r hr⟩
private lemma p9 (C : Circuit) (bit : Bool) (r : c8) : l4 C bit {r} := by
 refine ⟨r.1, ?_⟩
 intro x hx hn
 rw [mem_singleton.mp hx] at hn
 exact (hn rfl).elim
private lemma l9 {C : Circuit} {bit : Bool} {c : Fin 27} {R : Finset c8}
  (hc : ∀ r ∈ R, r.1 = c) : (a8 C bit R).card <= 4 := by
 have hs : a8 C bit R ⊆ d0 c (e8 c) := by
  intro e he
  obtain ⟨r, hr, he⟩ := mem_biUnion.mp he
  have he' := t7 inter_subset_right he
  rwa [hc r hr] at he'
 exact (card_le_card hs).trans (card_image_le.trans ((B8 c).trans (by decide)))
private def m6 (U V : Finset (Fin 27)) (e : Ed) : Prop := a6 e U /\ a6 e V
private def u9 (C : Circuit) (bit : Bool) (k : ℕ) (Q : Ed -> Prop) : Prop :=
 ∃ R : Finset c8, R.card <= k /\ l4 C bit R /\ zao C bit R /\
  ∀ e, Q e -> e ∈ a8 C bit R
private lemma r9 {C : Circuit} {bit : Bool} {k : ℕ} {P Q : Ed -> Prop}
  (h : u9 C bit k Q) (hPQ : ∀ e, P e -> Q e) : u9 C bit k P := by
 obtain ⟨R, hk, hc, hl, hh⟩ := h
 exact ⟨R, hk, hc, hl, λ e he => hh e (hPQ e he)⟩
private lemma E6 {C : Circuit} {bit : Bool} {Q : Ed -> Prop} {k : ℕ} (hk : 1 <= k)
  (r : c8) (h : ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) : u9 C bit k Q := by
 refine ⟨{r}, by simpa, p9 C bit r, inl ?_, ?_⟩
 .exact (g5 (R := {r})).trans (by simp)
 .intro e he
  rw [e6]
  exact h e he
private lemma F3 {C : Circuit} {bit : Bool} {Q : Ed -> Prop} {k : ℕ}
  (h : ∀ e, ¬ Q e) : u9 C bit k Q := by
 exact ⟨∅, by simp, i7 (by simp [d5]), inl (by simp [G3]),
  λ e he => (h e he).elim⟩
private lemma H9 {C : Circuit} {bit : Bool} {a b k : ℕ} (hr : ReadsBack 27 C) (hk : 1 <= k)
  (h : f4 (a5 C bit a) (a5 C bit b)) :
  u9 C bit k (m6 (a5 C bit a) (a5 C bit b)) := by
 obtain ⟨r, _, hr⟩ := k6 hr h
 exact E6 hk r (λ e he => hr e he.1 he.2)
private lemma I0 {C : Circuit} {bit : Bool} {P : Ed -> Prop} (r s : c8)
  (hc : l4 C bit {r, s}) (hl : zao C bit {r, s})
  (h : ∀ e, P e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/
   e ∈ d0 s.1 (b7 C bit s.1 s.2)) : u9 C bit 2 P := by
 refine ⟨{r, s}, (card_insert_le _ _).trans (by simp), hc, hl, ?_⟩
 intro e he
 rw [j4, e6, mem_union]
 exact h e he
private lemma C9 {C : Circuit} {bit : Bool} {P : Ed -> Prop}
  (c : Fin 27) (a b : ℕ)
  (h : ∀ e, P e -> e ∈ d0 c (b7 C bit c a) \/ e ∈ d0 c (b7 C bit c b)) :
  u9 C bit 2 P := by
 have hc : ∀ r ∈ ({(c, a), (c, b)} : Finset c8), r.1 = c := by
  intro r hr
  rcases mem_insert.mp hr with rfl | h'
  .rfl
  .rw [mem_singleton.mp h']
 exact I0 (c, a) (c, b) ⟨c, λ r hr hn => (hn (hc r hr)).elim⟩
  (inl (l9 hc)) h
private lemma i9 {C : Circuit} {bit : Bool} {p q : c8}
  (hp : a5 C bit p.2 ⊆ e8 p.1) (hq : a5 C bit q.2 ⊆ e8 q.1) :
  d5 C bit {p, q} := by
 intro r hr
 rcases mem_insert.mp hr with rfl | hr
 .exact hp
 .rwa [mem_singleton.mp hr]
private lemma c7 (e : Ed) : ¬ a6 e ∅ := by simp [a6]
private lemma k7 {e : Ed} {A B : Finset (Fin 27)} :
  a6 e (A ∪ B) ↔ a6 e A \/ a6 e B := by
 simp only [a6, mem_union]
 tauto
private lemma d4 {C : Circuit} {bit : Bool} {U V : Finset (Fin 27)}
  {c : Fin 27} {w : ℕ} {e : Ed} (heq : V = {c}) (h : f4 U V)
  (hs : U ⊆ a5 C bit w) (he : m6 U V e) : e ∈ d0 c (b7 C bit c w) := by
 have h' := h.symm
 rw [heq] at h'
 exact N0 hs h' (heq ▸ he.2) he.1
private lemma c9 {C : Circuit} {bit : Bool} {U V : Finset (Fin 27)}
  {c : Fin 27} {w : ℕ} {e : Ed} (heq : U = {c}) (h : f4 U V)
  (hs : V ⊆ a5 C bit w) (he : m6 U V e) : e ∈ d0 c (b7 C bit c w) :=
 d4 heq h.symm hs ⟨he.2, he.1⟩
private lemma v4 {C : Circuit} {bit : Bool} {u : Fin 27} (ha : j3 bit u) :
  a5 C bit u.val = {u} := by
 unfold a5
 rw [B0]
 ext v
 simp only [mem_filter, mem_singleton]
 exact ⟨And.left, λ h => ⟨h, h.symm ▸ ha⟩⟩
private lemma F5 {C : Circuit} {bit : Bool} {x b y : ℕ}
  (h : f4 (a5 C bit x ∪ a5 C bit b) (a5 C bit y)) :
  u9 C bit 2 (m6 (a5 C bit x ∪ a5 C bit b) (a5 C bit y)) := by
 by_cases hY : (a5 C bit y).Nonempty
 .obtain ⟨c, hc⟩ := hY
  by_cases hSmall : (a5 C bit y).card <= 1
  .have heq := c6 hc hSmall
   apply C9 c x b
   intro e he
   rcases k7.mp he.1 with hx | hb
   .exact inl (d4 heq (h.sub subset_union_left (Finset.Subset.refl _))
     (Finset.Subset.refl _) ⟨hx, he.2⟩)
   .exact inr (d4 heq (h.sub subset_union_right (Finset.Subset.refl _))
     (Finset.Subset.refl _) ⟨hb, he.2⟩)
  .by_cases hX : (a5 C bit x ∪ a5 C bit b).Nonempty
   .obtain ⟨u, hu⟩ := hX
    have heq := c6 hu (f9 h (by omega))
    exact E6 (by decide) (u, y) (λ _ he =>
     c9 heq h (Finset.Subset.refl _) he)
   .exact F3 (λ e he => c7 e
     (not_nonempty_iff_eq_empty.mp hX ▸ he.1))
 .exact F3 (λ e he => c7 e
   (not_nonempty_iff_eq_empty.mp hY ▸ he.2))
private lemma N4 {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
  (hlo : (gateAt C lo).op = .and) (hr : ReadsBack 27 C)
  (hx : OrReaches 27 C x lo) (hy : OrReaches 27 C y lo)
  (h₁ : f4 (a5 C bit a) (a5 C bit b))
  (h₂ : f4 (a5 C bit x) (a5 C bit y)) :
  u9 C bit 2 (λ e => m6 (a5 C bit a) (a5 C bit b) e \/
   m6 (a5 C bit x) (a5 C bit y) e) := by
 by_cases hX : (a5 C bit x).Nonempty
 .by_cases hY : (a5 C bit y).Nonempty
  .obtain ⟨r, hrp, hrc⟩ := k6 hr h₁
   obtain ⟨s, hsp, hsc⟩ := k6 hr h₂
   have hs : ∃ j, G7 C bit j := by
    by_cases h : (a5 C bit x).card <= 1
    .obtain ⟨i, hi⟩ := hX
     exact s8 hr hx hlo (c6 hi h)
    .obtain ⟨i, hi⟩ := hY
     exact s8 hr hy hlo
      (c6 hi (f9 h₂.symm (by omega)))
   exact I0 r s (i7 (i9 hrp hsp)) (inr (inr ⟨i9 hrp hsp, hs⟩))
    (λ e h => h.elim (λ h => inl (hrc e h.1 h.2)) (λ h => inr (hsc e h.1 h.2)))
  .apply r9 (H9 hr (by decide : 1 <= 2) h₁)
   rintro e (he | he)
   .exact he
   .exact (c7 e (not_nonempty_iff_eq_empty.mp hY ▸ he.2)).elim
 .apply r9 (H9 hr (by decide : 1 <= 2) h₁)
  rintro e (he | he)
  .exact he
  .exact (c7 e (not_nonempty_iff_eq_empty.mp hX ▸ he.1)).elim
private lemma Q9 {C : Circuit} {bit : Bool} {a b x y : ℕ} {c : Fin 27}
  (hy : a5 C bit y = {c})
  (hD : f4 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a)) :
  u9 C bit 2 (λ e =>
   m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e \/
   m6 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) e) := by
 have hd (e : Ed) (he : m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e) :
   e ∈ d0 c (b7 C bit c x) \/ a6 e (a5 C bit a ∩ a5 C bit b) := by
  rcases k7.mp he.1 with hx | hab
  .exact inl (d4 hy
    (hD.sub subset_union_left (Finset.Subset.refl _)) (Finset.Subset.refl _) ⟨hx, he.2⟩)
  .exact inr hab
 have hfin : c ∈ a5 C bit y := hy ▸ mem_singleton_self c
 by_cases ha : c ∈ a5 C bit a
 .have hb : c ∉ a5 C bit b :=
   λ h => o5 _ (hE _ (mem_inter.mpr ⟨ha, hfin⟩) _ h)
  apply C9 c x b
  rintro e (he | he | he)
  .rcases hd e he with h | h
   .exact inl h
   .exact inr (d4 hy
     (hD.sub subset_union_right (Finset.Subset.refl _)) inter_subset_right ⟨h, he.2⟩)
  .have heq := c6 (mem_inter.mpr ⟨ha, hfin⟩)
     ((card_le_card (inter_subset_right : _ ⊆ a5 C bit y)).trans (by simp [hy]))
   exact inr (c9 heq hE (Finset.Subset.refl _) he)
  .exfalso
   have hzero : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hy, hb]
   exact c7 e (hzero ▸ he.1)
 .apply C9 c x a
  rintro e (he | he | he)
  .rcases hd e he with h | h
   .exact inl h
   .exact inr (d4 hy
     (hD.sub subset_union_right (Finset.Subset.refl _)) inter_subset_left ⟨h, he.2⟩)
  .exfalso
   have hzero : a5 C bit a ∩ a5 C bit y = ∅ := by simp [hy, ha]
   exact c7 e (hzero ▸ he.1)
  .have hb : c ∈ a5 C bit b := by
    by_contra hn
    have hzero : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hy, hn]
    exact c7 e (hzero ▸ he.1)
   have heq := c6 (mem_inter.mpr ⟨hb, hfin⟩)
     ((card_le_card (inter_subset_right : _ ⊆ a5 C bit y)).trans (by simp [hy]))
   exact inr (c9 heq hF (Finset.Subset.refl _) he)
private lemma K1 {C : Circuit} {bit : Bool} {a b x y : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hD : f4 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a))
  {p l : Fin 27} (hp : p ∈ a5 C bit a ∩ a5 C bit y)
  (hl : l ∈ a5 C bit b ∩ a5 C bit y) :
  u9 C bit 2 (λ e =>
   m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e \/
   m6 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) e) := by
 have hp' := mem_inter.mp hp
 have hl' := mem_inter.mp hl
 have hpl := hE _ hp _ hl'.1
 have hD0 : a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  exact n5 (hD _ hq _ hp'.2) (hD _ hq _ hl'.2) hpl
 have h₁ := g7 hE hp
 have h₂ := g7 hF hl
 have hpr : d5 C bit {(p, b), (l, a)} := i9 h₁ h₂
 have hrE {u v : ℕ} {s t : Fin 27} (he : f4 (a5 C bit u ∩ a5 C bit y) (a5 C bit v))
   (hs : s ∈ a5 C bit u ∩ a5 C bit y) (ht : t ∈ a5 C bit v)
   (e : Ed) (h : m6 (a5 C bit u ∩ a5 C bit y) (a5 C bit v) e) :
   e ∈ d0 s (b7 C bit s v) \/ e ∈ d0 t (b7 C bit t u) := by
  by_cases hcard : (a5 C bit v).card <= 1
  .exact inr (d4 (c6 ht hcard) he inter_subset_left h)
  .exact inl (c9 (c6 hs (f9 he (by omega)))
    he (Finset.Subset.refl _) h)
 apply I0 (p, b) (l, a) (i7 hpr)
  (inr (inr ⟨hpr, K6 hm hr hp'.2 hl'.2 hpl⟩))
 rintro e (he | he | he)
 .exact (c7 e (hD0 ▸ he.1)).elim
 .exact hrE hE hp hl'.1 e he
 .exact (hrE hF hl hp'.1 e he).symm
private lemma D7 {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hlo : (gateAt C lo).op = .and)
  (hx : OrReaches 27 C x lo)
  (hD : f4 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b)) (hy : 1 < (a5 C bit y).card) :
  u9 C bit 2 (λ e =>
   m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e) := by
 have noneD : ¬(a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)).Nonempty ->
   ∀ e, ¬ m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e :=
  λ h e he => c7 e (not_nonempty_iff_eq_empty.mp h ▸ he.1)
 by_cases hE' : (a5 C bit a ∩ a5 C bit y).Nonempty /\ (a5 C bit b).Nonempty
 .obtain ⟨⟨p, hp⟩, ⟨l, hl⟩⟩ := hE'
  by_cases hD' : (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)).Nonempty
  .obtain ⟨q, hq⟩ := hD'
   have heq := c6 hq (f9 hD hy)
   have hyq := g7 hD hq
   have d (e : Ed) (he : m6 (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)) (a5 C bit y) e) :
     e ∈ d0 q (b7 C bit q y) :=
    c9 heq hD (Finset.Subset.refl _) he
   by_cases hb : (a5 C bit b).card <= 1
   .have hB := c6 hl hb
    by_cases hql : q = l
    .subst l
     exact E6 (by decide) (q, y) (λ e he => he.elim (d e)
      (d4 hB hE inter_subset_right))
    .have hsub : a5 C bit a ∩ a5 C bit y ⊆ e8 q ∩ e8 l :=
      λ _ hu => mem_inter.mpr ⟨hyq (mem_inter.mp hu).2, g7 hE.symm hl hu⟩
     have hAp := c6 hp ((card_le_card hsub).trans (m5 _ _ hql))
     have hat : a5 C bit p.val = {p} := v4 (mem_filter.mp (mem_inter.mp hp).1).2
     have hpr : d5 C bit {(q, y), (l, p.val)} := i9 hyq (by
      rw [hat, <- hAp]
      exact g7 hE.symm hl)
     refine I0 (q, y) (l, p.val) (i7 hpr) (inr (inl ⟨hpr, ?_⟩)) ?_
     .rw [j4, e6]
      have h₁ : (d0 q (b7 C bit q y)).card <= 4 :=
       card_image_le.trans ((card_le_card inter_subset_right).trans (B8 q))
      have h₂ : (d0 l (b7 C bit l p.val)).card <= 1 := by
       apply card_image_le.trans
       exact (card_le_card inter_subset_left).trans (by simp [hat])
      exact (card_union_le _ _).trans (Nat.add_le_add h₁ h₂)
     .rintro e (he | he)
      .exact inl (d e he)
      .exact inr (d4 hB hE (by rw [hat, hAp]) he)
   .have hAp := c6 hp (f9 hE (by omega))
    have hpr : d5 C bit {(q, y), (p, b)} := i9 hyq (g7 hE hp)
    have hex : ∃ j, G7 C bit j := by
     rcases mem_union.mp hq with hq | hq
     .have hX : a5 C bit x = {q} := by
       apply c6 hq
       exact (card_le_card (subset_union_left :
        a5 C bit x ⊆ a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b))).trans (by simp [heq])
      exact s8 hr hx hlo hX
     .exact K6 hm hr (mem_inter.mp hp).1 (mem_inter.mp hq).1
       (hD _ (mem_union_right _ hq) _ (mem_inter.mp hp).2 |> h9)
    exact I0 (q, y) (p, b) (i7 hpr) (inr (inr ⟨hpr, hex⟩)) (λ e he =>
     he.elim (λ h => inl (d e h)) (λ h =>
      inr (c9 hAp hE (Finset.Subset.refl _) h)))
  .by_cases hb : (a5 C bit b).card <= 1
   .exact E6 (by decide) (l, y) (λ e he => he.elim
     (λ h => (noneD hD' e h).elim)
     (d4 (c6 hl hb) hE inter_subset_right))
   .exact E6 (by decide) (p, b) (λ e he => he.elim
     (λ h => (noneD hD' e h).elim)
     (c9 (c6 hp (f9 hE (by omega)))
      hE (Finset.Subset.refl _)))
 .by_cases hD' : (a5 C bit x ∪ (a5 C bit a ∩ a5 C bit b)).Nonempty
  .obtain ⟨q, hq⟩ := hD'
   have heq := c6 hq (f9 hD hy)
   apply E6 (by decide) (q, y)
   rintro e (he | he)
   .exact c9 heq hD (Finset.Subset.refl _) he
   .exfalso
    apply hE'
    constructor
    .by_contra h
     exact c7 e (not_nonempty_iff_eq_empty.mp h ▸ he.1)
    .by_contra h
     exact c7 e (not_nonempty_iff_eq_empty.mp h ▸ he.2)
  .apply F3
   rintro e (he | he)
   .exact noneD hD' e he
   .apply hE'
    constructor
    .by_contra h
     exact c7 e (not_nonempty_iff_eq_empty.mp h ▸ he.1)
    .by_contra h
     exact c7 e (not_nonempty_iff_eq_empty.mp h ▸ he.2)
private lemma i4 {bit : Bool} {U V : Finset (Fin 27)}
  (hu : ∀ u ∈ U, j3 bit u) (hv : ∀ v ∈ V, j3 bit v)
  (h : ∀ Q, d6 Q -> d8 (a7 Q ++ [bit]) U -> ¬ d8 (a7 Q ++ [bit]) V) :
  f4 U V := by
 intro u hum v hvm
 by_contra hn
 obtain ⟨Q, hQ, hqu, hqv⟩ := o0 (hu _ hum) (hv _ hvm) hn
 exact h Q hQ ⟨u, hum, hqu⟩ ⟨v, hvm, hqv⟩
private lemma c5 {C : Circuit} {bit : Bool} {w : ℕ} : ∀ u ∈ a5 C bit w, j3 bit u :=
 λ _ h => (mem_filter.mp h).2
private lemma j0 {inp : List Bool} {U V : Finset (Fin 27)} (h : U ⊆ V) : d8 inp U -> d8 inp V :=
 λ ⟨i, hi, hv⟩ => ⟨i, h hi, hv⟩
private lemma F6 {inp : List Bool} {U V : Finset (Fin 27)} :
  d8 inp (U ∪ V) ↔ d8 inp U \/ d8 inp V := by
 constructor
 .rintro ⟨i, hi, hv⟩
  exact (mem_union.mp hi).elim (λ h => inl ⟨i, h, hv⟩) (λ h => inr ⟨i, h, hv⟩)
 .exact λ h => h.elim (j0 subset_union_left) (j0 subset_union_right)
private lemma k9 {C : Circuit} {bit : Bool} {w : ℕ} {inp : List Bool}
  (hlen : inp.length = 26) (h : (26 : Fin 27) ∈ a5 C bit w) :
  d8 (inp ++ [bit]) (a5 C bit w) := by
 refine ⟨26, h, ?_⟩
 change (inp ++ [bit]).getD 26 false = true
 rw [n6 _ _ hlen]
 exact (mem_filter.mp h).2.resolve_left (by decide)
private lemma U5 {C : Circuit} {bit : Bool} {lo a b x y : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hlo : (gateAt C lo).op = .and)
  (hx : OrReaches 27 C x lo)
  (hs : ∀ Q, d6 Q -> let inp := a7 Q ++ [bit];
   ¬ ((d8 inp (a5 C bit x) \/ (d8 inp (a5 C bit a) /\ d8 inp (a5 C bit b))) /\
    d8 inp (a5 C bit y))) :
  u9 C bit 2 (λ e => (a6 e (a5 C bit x) \/
   (a6 e (a5 C bit a) /\ a6 e (a5 C bit b))) /\ a6 e (a5 C bit y)) := by
 let A := a5 C bit a
 let B := a5 C bit b
 let X := a5 C bit x
 let Y := a5 C bit y
 let f : Fin 27 := 26
 by_cases hYf : f ∈ Y
 .have hYQ (Q : Finset (Fin 13)) : d8 (a7 Q ++ [bit]) Y :=
   k9 (b9 Q) hYf
  have hX : X = ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro u hu
   obtain ⟨Q, hQ, hqu⟩ := n7 hu
   exact hs Q hQ ⟨inl ⟨u, hu, hqu⟩, hYQ Q⟩
  have hab : f4 A B := i4 c5 c5
   (λ Q hQ ha hb => hs Q hQ ⟨inr ⟨ha, hb⟩, hYQ Q⟩)
  apply r9 (H9 hr (by decide : 1 <= 2) hab)
  rintro e ⟨he | he, _⟩
  .exact (c7 e (hX ▸ he)).elim
  .exact he
 .by_cases hAf : f ∈ A
  .have h : f4 (X ∪ B) Y := by
    apply i4 (λ i hi => (mem_union.mp hi).elim (c5 i) (c5 i))
     c5
    intro Q hQ hxb hy'
    exact hs Q hQ ⟨(F6.mp hxb).imp id (λ hb =>
     ⟨k9 (b9 Q) hAf, hb⟩), hy'⟩
   exact r9 (F5 h) (λ e he =>
    ⟨k7.mpr (he.1.imp id And.right), he.2⟩)
  .by_cases hBf : f ∈ B
   .have h : f4 (X ∪ A) Y := by
     apply i4 (λ i hi => (mem_union.mp hi).elim (c5 i) (c5 i))
      c5
     intro Q hQ hxa hy'
     exact hs Q hQ ⟨(F6.mp hxa).imp id (λ ha =>
      ⟨ha, k9 (b9 Q) hBf⟩), hy'⟩
    exact r9 (F5 h) (λ e he =>
     ⟨k7.mpr (he.1.imp id And.left), he.2⟩)
   .have hD : f4 (X ∪ (A ∩ B)) Y := by
     apply i4
      (λ i hi => (mem_union.mp hi).elim (c5 i)
       (λ hi => c5 i (mem_inter.mp hi).1))
      c5
     intro Q hQ hxy hy'
     exact hs Q hQ ⟨(F6.mp hxy).imp id (λ h =>
      ⟨j0 inter_subset_left h, j0 inter_subset_right h⟩), hy'⟩
    have hE : f4 (A ∩ Y) B := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hay hb
     exact hs Q hQ ⟨inr ⟨j0 inter_subset_left hay, hb⟩, j0 inter_subset_right hay⟩
    have hF : f4 (B ∩ Y) A := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hby ha
     exact hs Q hQ ⟨inr ⟨ha, j0 inter_subset_left hby⟩, j0 inter_subset_right hby⟩
    have hpart (e : Ed) (he : (a6 e X \/ (a6 e A /\ a6 e B)) /\ a6 e Y) :
      m6 (X ∪ (A ∩ B)) Y e \/ m6 (A ∩ Y) B e \/ m6 (B ∩ Y) A e := by
     rcases he with ⟨hx' | ⟨ha, hb⟩, hy'⟩
     .exact inl ⟨k7.mpr (inl hx'), hy'⟩
     .rcases n9 hAf hBf hYf ha hb hy' with h | h | h
      .exact inl ⟨k7.mpr (inr h.1), h.2⟩
      .exact inr (inl h)
      .exact inr (inr h)
    apply r9 ?_ hpart
    by_cases hYn : Y.Nonempty
    .by_cases hy : Y.card <= 1
     .obtain ⟨c, hc⟩ := hYn
      exact Q9 (c6 hc hy) hD hE hF
     .have hy' : 1 < (a5 C bit y).card := Nat.lt_of_not_ge hy
      by_cases hE' : (A ∩ Y).Nonempty
      .by_cases hF' : (B ∩ Y).Nonempty
       .exact K1 hm hr hD hE hF hE'.choose_spec hF'.choose_spec
       .refine r9 (D7 hm hr hlo hx hD hE hy') ?_
        rintro e (h | h | h)
        .exact inl h
        .exact inr h
        .exact (c7 e (not_nonempty_iff_eq_empty.mp hF' ▸ h.1)).elim
      .have hD' : f4 (X ∪ (B ∩ A)) Y := by simpa [inter_comm] using hD
       refine r9 (D7 hm hr hlo hx hD' hF hy') ?_
       rintro e (h | h | h)
       .simpa [inter_comm] using (inl h : m6 (X ∪ (A ∩ B)) Y e \/ m6 (B ∩ Y) A e)
       .exact (c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ h.1)).elim
       .exact inr h
    .apply F3
     have he := not_nonempty_iff_eq_empty.mp hYn
     rintro e (h | h | h)
     .exact c7 e (he ▸ h.2)
     .exact c7 e (by simpa [he] using h.1)
     .exact c7 e (by simpa [he] using h.1)
private lemma o3 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ k i j : ℕ, InCone n C i j -> InCone n C j k -> InCone n C i k := by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro i j hij hjk
  rw [k5 hRB] at hjk
  obtain ⟨hk, w, hw, hnw, hcase⟩ := hjk
  have hwlt := hRB k hk w hw
  rcases hcase with hjw | hrec
  .rw [hjw] at hij
   exact (k5 hRB i k).mpr ⟨hk, w, hw, hnw, inr hij⟩
  .exact (k5 hRB i k).mpr
    ⟨hk, w, hw, hnw, inr (ih (w - n) (by omega) i j hij hrec)⟩
private def u6 (C : Circuit) (i j : ℕ) : Prop :=
 (gateAt C i).op = .and /\ (gateAt C j).op = .and /\ InCone 27 C i j
private lemma x5 {C : Circuit} (h : andPairs 27 C = 2) :
  ∃ p q : ℕ × ℕ, p ≠ q /\ u6 C p.1 p.2 /\ u6 C q.1 q.2 /\
   ∀ i j, u6 C i j -> (i, j) = p \/ (i, j) = q := by
 let _ : DecidableEq GateOp := gateOpDecEq
 unfold andPairs at h
 obtain ⟨p, q, hpq, he⟩ := card_eq_two.mp h
 have hp : p ∈ ((range C.gates.length ×ˢ range C.gates.length).filter
   λ (p : ℕ × ℕ) => (gateAt C p.1).op = .and /\ (gateAt C p.2).op = .and /\ InCone 27 C p.1 p.2) := by
  rw [he]
  exact mem_insert_self _ _
 have hq : q ∈ ((range C.gates.length ×ˢ range C.gates.length).filter
   λ (p : ℕ × ℕ) => (gateAt C p.1).op = .and /\ (gateAt C p.2).op = .and /\ InCone 27 C p.1 p.2) := by
  rw [he]
  exact mem_insert_of_mem (mem_singleton_self _)
 refine ⟨p, q, hpq, (mem_filter.mp hp).2, (mem_filter.mp hq).2, ?_⟩
 intro i j hij
 have hm' : (i, j) ∈ ((range C.gates.length ×ˢ range C.gates.length).filter
   λ (p : ℕ × ℕ) => (gateAt C p.1).op = .and /\ (gateAt C p.2).op = .and /\ InCone 27 C p.1 p.2) :=
  mem_filter.mpr ⟨mem_product.mpr
   ⟨mem_range.mpr (e5 hij.1), mem_range.mpr (e5 hij.2.1)⟩,
   hij.1, hij.2.1, hij.2.2⟩
 rw [he, mem_insert, mem_singleton] at hm'
 exact hm'
private lemma j5 {i j : ℕ} {p : ℕ × ℕ} (h : (i, j) = p) : i = p.1 /\ j = p.2 :=
 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
private lemma R3 {C : Circuit} (hr : ReadsBack 27 C) {p q : ℕ × ℕ}
  (hall : ∀ i j, u6 C i j -> (i, j) = p \/ (i, j) = q)
  {i j k : ℕ} (hij : u6 C i j) (hjk : u6 C j k) : False := by
 have hik : u6 C i k := ⟨hij.1, hjk.2.1, o3 hr k i j hij.2.2 hjk.2.2⟩
 have h1 := (o9 hr j i hij.2.2).1
 have h2 := (o9 hr k j hjk.2.2).1
 have a1 := (hall i j hij).imp j5 j5
 have a2 := (hall j k hjk).imp j5 j5
 have a3 := (hall i k hik).imp j5 j5
 omega
private lemma o1 {C : Circuit} {bit : Bool} {g w : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hg : (gateAt C g).op = .and)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (hw : w ∈ (gateAt C g).inputs)
  {inp : List Bool} (hl : inp.length = 26) :
  a9 C (inp ++ [bit]) w ↔ d8 (inp ++ [bit]) (a5 C bit w) := by
 rw [t6 hm hr hl]
 exact or_iff_left_of_imp (λ ⟨j, hj, hjr, _⟩ =>
  (hp j hj (s3 hr (e5 hg) hw hjr)).elim)
private lemma w6 {C : Circuit} {bit : Bool} {lo hi w : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hlo : (gateAt C lo).op = .and)
  (hhi : (gateAt C hi).op = .and) (hw : w ∈ (gateAt C hi).inputs)
  {inp : List Bool} (hl : inp.length = 26) :
  a9 C (inp ++ [bit]) w ↔ d8 (inp ++ [bit]) (a5 C bit w) \/
   (OrReaches 27 C w lo /\ a9 C (inp ++ [bit]) (27 + lo)) := by
 rw [t6 hm hr hl]
 apply or_congr Iff.rfl
 constructor
 .rintro ⟨j, hj, hjr, h⟩
  have he := hu j hj (s3 hr (e5 hhi) hw hjr)
  subst j
  exact ⟨hjr, h⟩
 .exact λ ⟨h, he⟩ => ⟨lo, hlo, h, he⟩
private lemma q6 {C : Circuit} {bit : Bool} {l1 l2 hi w : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = l1 \/ i = l2)
  (h1 : (gateAt C l1).op = .and) (h2 : (gateAt C l2).op = .and)
  (hhi : (gateAt C hi).op = .and) (hw : w ∈ (gateAt C hi).inputs)
  {inp : List Bool} (hl : inp.length = 26) :
  a9 C (inp ++ [bit]) w ↔ d8 (inp ++ [bit]) (a5 C bit w) \/
   (OrReaches 27 C w l1 /\ a9 C (inp ++ [bit]) (27 + l1)) \/
   (OrReaches 27 C w l2 /\ a9 C (inp ++ [bit]) (27 + l2)) := by
 rw [t6 hm hr hl]
 apply or_congr Iff.rfl
 constructor
 .rintro ⟨j, hj, hjr, h⟩
  rcases hu j hj (s3 hr (e5 hhi) hw hjr) with he | he
  .rw [he] at hjr h
   exact inl ⟨hjr, h⟩
  .rw [he] at hjr h
   exact inr ⟨hjr, h⟩
 .rintro (⟨h, he⟩ | ⟨h, he⟩)
  .exact ⟨l1, h1, h, he⟩
  .exact ⟨l2, h2, h, he⟩
private lemma x7 {C : Circuit} {bit : Bool} {g : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hg : (gateAt C g).op = .and)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + g)) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + g) -> e ∈ d0 r.1 (b7 C bit r.1 r.2) := by
 rcases n8 hm hg with hz | ⟨a, b, ha, hb, hab⟩
 .exfalso
  apply hs (l8 0) (l7 0)
  apply (g9 hr hg (d9 _ _ (b9 _))).mpr
  simp [hz]
 .have hcalc (s : List Bool) (hs : s.length = 26) :
    a9 C (s ++ [bit]) (27 + g) ↔
     d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b) := by
    rw [g9 hr hg (d9 _ _ hs), hab,
     o1 hm hr hg hp ha hs, o1 hm hr hg hp hb hs]
  have hrect : f4 (a5 C bit a) (a5 C bit b) :=
   i4 c5 c5 (λ Q hQ h₁ h₂ =>
    hs Q hQ ((hcalc _ (b9 Q)).mpr ⟨h₁, h₂⟩))
  obtain ⟨r, hp', hc⟩ := k6 hr hrect
  refine ⟨r, hp', λ e he => ?_⟩
  have h := (hcalc _ (d7 e.1 e.2)).mp he
  exact hc e (f8.mp h.1) (f8.mp h.2)
private lemma N5 {C : Circuit} {bit : Bool} {lo x y : ℕ} (V : List Bool -> Prop)
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hlo : (gateAt C lo).op = .and)
  (hcalc : ∀ s : List Bool, s.length = 26 ->
    let inp := s ++ [bit]
    V inp ↔
     (d8 inp (a5 C bit x) \/ (OrReaches 27 C x lo /\ a9 C inp (27 + lo))) /\
     (d8 inp (a5 C bit y) \/ (OrReaches 27 C y lo /\ a9 C inp (27 + lo))))
  (hs : ∀ Q, d6 Q -> ¬ V (a7 Q ++ [bit])) :
  let exposed := OrReaches 27 C C.output lo
  u9 C bit (if exposed then 1 else 2) (λ e =>
   let inp := b8 e.1 e.2 ++ [bit]
   V inp /\ (exposed -> ¬ a9 C inp (27 + lo))) := by
 classical
 dsimp only
 have hrect : f4 (a5 C bit x) (a5 C bit y) :=
  i4 c5 c5 (λ Q hQ h₁ h₂ =>
   hs Q hQ ((hcalc _ (b9 Q)).mpr ⟨inl h₁, inl h₂⟩))
 by_cases he : OrReaches 27 C C.output lo
 .rw [ite_eq_left he]
  refine r9 (H9 hr (by decide : 1 <= 1) hrect) ?_
  intro e h
  have hs' := (hcalc _ (d7 e.1 e.2)).mp h.1
  exact ⟨f8.mp (hs'.1.resolve_right (λ h' => h.2 he h'.2)),
   f8.mp (hs'.2.resolve_right (λ h' => h.2 he h'.2))⟩
 .rw [ite_eq_right he]
  have hStep (u v : ℕ) (hu' : OrReaches 27 C u lo) (_hv' : ¬ OrReaches 27 C v lo)
    (hUV : ∀ s : List Bool, s.length = 26 ->
     let inp := s ++ [bit];
     V inp ↔ (d8 inp (a5 C bit u) \/ a9 C inp (27 + lo)) /\
      d8 inp (a5 C bit v)) :
    u9 C bit 2 (λ e => let inp := b8 e.1 e.2 ++ [bit];
     V inp /\ (OrReaches 27 C C.output lo -> ¬ a9 C inp (27 + lo))) := by
   rcases n8 hm hlo with hz | ⟨a, b, ha, hb, hab⟩
   .have hconst (s : List Bool) (hlen : s.length = 26) : a9 C (s ++ [bit]) (27 + lo) := by
     apply (g9 hr hlo (d9 _ _ hlen)).mpr
     simp [hz]
    apply F3
    intro e h
    obtain ⟨i, him, _⟩ := ((hUV _ (d7 e.1 e.2)).mp h.1).2
    obtain ⟨Q, hQ, hqi⟩ := n7 him
    exact hs Q hQ ((hUV _ (b9 Q)).mpr ⟨inr (hconst _ (b9 Q)),
     i, him, hqi⟩)
   .have hlow (s : List Bool) (hlen : s.length = 26) :
      a9 C (s ++ [bit]) (27 + lo) ↔
       d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b) := by
      rw [g9 hr hlo (d9 _ _ hlen), hab, o1 hm hr hlo hp ha hlen,
       o1 hm hr hlo hp hb hlen]
    refine r9 (U5 (a := a) (b := b) (y := v) hm hr hlo hu' ?_) ?_
    .intro Q hQ
     dsimp only
     intro hq
     exact hs Q hQ ((hUV _ (b9 Q)).mpr
      ⟨hq.1.imp id (hlow _ (b9 Q)).mpr, hq.2⟩)
    .intro e h
     have hp := (hUV _ (d7 e.1 e.2)).mp h.1
     exact ⟨hp.1.imp f8.mp (λ ht =>
      let h' := (hlow _ (d7 e.1 e.2)).mp ht
      ⟨f8.mp h'.1, f8.mp h'.2⟩), f8.mp hp.2⟩
  by_cases hx' : OrReaches 27 C x lo
  .by_cases hy' : OrReaches 27 C y lo
   .rcases n8 hm hlo with hz | ⟨a, b, ha, hb, hab⟩
    .exfalso
     let Q := l8 0
     have hf : a9 C (a7 Q ++ [bit]) (27 + lo) := by
      apply (g9 hr hlo (d9 _ _ (b9 Q))).mpr
      simp [hz]
     exact hs Q (l7 0) ((hcalc _ (b9 Q)).mpr
      ⟨inr ⟨hx', hf⟩, inr ⟨hy', hf⟩⟩)
    .have hlow (s : List Bool) (hlen : s.length = 26) :
       a9 C (s ++ [bit]) (27 + lo) ↔
        d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b) := by
       rw [g9 hr hlo (d9 _ _ hlen), hab, o1 hm hr hlo hp ha hlen,
        o1 hm hr hlo hp hb hlen]
     have habr : f4 (a5 C bit a) (a5 C bit b) := by
      apply i4 c5 c5
      intro Q hQ ha' hb'
      have ht := (hlow _ (b9 Q)).mpr ⟨ha', hb'⟩
      exact hs Q hQ ((hcalc _ (b9 Q)).mpr ⟨inr ⟨hx', ht⟩, inr ⟨hy', ht⟩⟩)
     refine r9 (N4 hlo hr hx' hy' habr hrect) ?_
     intro e ht
     have h := (hcalc _ (d7 e.1 e.2)).mp ht.1
     by_cases hl : a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo)
     .have hs' := (hlow _ (d7 e.1 e.2)).mp hl
      exact inl ⟨f8.mp hs'.1, f8.mp hs'.2⟩
     .exact inr ⟨f8.mp (h.1.resolve_right (λ h' => hl h'.2)),
       f8.mp (h.2.resolve_right (λ h' => hl h'.2))⟩
   .apply hStep x y hx' hy'
    intro s hlen
    simpa only [hx', hy', true_and, false_and, or_false] using hcalc s hlen
  .by_cases hy' : OrReaches 27 C y lo
   .apply hStep y x hy' hx'
    intro s hlen
    simpa only [hx', hy', true_and, false_and, or_false, and_comm] using hcalc s hlen
   .refine r9 (H9 hr (by decide : 1 <= 2) hrect) ?_
    intro e h
    have hs' := (hcalc _ (d7 e.1 e.2)).mp h.1
    exact ⟨f8.mp (hs'.1.resolve_right (λ h' => hx' h'.1)),
     f8.mp (hs'.2.resolve_right (λ h' => hy' h'.1))⟩
private lemma v5 {C : Circuit} {bit : Bool} {lo hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  u9 C bit (if OrReaches 27 C C.output lo then 1 else 2) (λ e =>
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) /\
    (OrReaches 27 C C.output lo -> ¬ a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo))) := by
 rcases n8 hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
 .exfalso
  apply hs (l8 0) (l7 0)
  apply (g9 hr hhi (d9 _ _ (b9 _))).mpr
  simp [hz]
 .have hcalc (s : List Bool) (hlen : s.length = 26) :
    let inp := s ++ [bit]
    a9 C inp (27 + hi) ↔
     (d8 inp (a5 C bit x) \/ (OrReaches 27 C x lo /\ a9 C inp (27 + lo))) /\
     (d8 inp (a5 C bit y) \/ (OrReaches 27 C y lo /\ a9 C inp (27 + lo))) := by
    dsimp only
    rw [g9 hr hhi (d9 _ _ hlen), hxy, w6 hm hr hu hlo hhi hx hlen,
     w6 hm hr hu hlo hhi hy hlen]
  exact N5 (λ inp => a9 C inp (27 + hi)) hm hr hp hlo hcalc hs
private lemma D8 {C : Circuit} {bit : Bool} {lo hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2) \/
     a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo) := by
 rcases n8 hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
 .exfalso
  apply hs (l8 0) (l7 0)
  apply (g9 hr hhi (d9 _ _ (b9 _))).mpr
  simp [hz]
 .have hcalc (s : List Bool) (hlen : s.length = 26) :
    a9 C (s ++ [bit]) (27 + hi) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (OrReaches 27 C x lo /\ a9 C (s ++ [bit]) (27 + lo))) /\
     (d8 (s ++ [bit]) (a5 C bit y) \/
      (OrReaches 27 C y lo /\ a9 C (s ++ [bit]) (27 + lo))) := by
    rw [g9 hr hhi (d9 _ _ hlen), hxy, w6 hm hr hu hlo hhi hx hlen,
     w6 hm hr hu hlo hhi hy hlen]
  have hrect : f4 (a5 C bit x) (a5 C bit y) :=
   i4 c5 c5 (λ Q hQ h₁ h₂ =>
    hs Q hQ ((hcalc _ (b9 Q)).mpr ⟨inl h₁, inl h₂⟩))
  obtain ⟨r, hp, hc⟩ := k6 hr hrect
  refine ⟨r, hp, λ e he => ?_⟩
  have h := (hcalc _ (d7 e.1 e.2)).mp he
  by_cases hl : a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo)
  .exact inr hl
  .exact inl (hc e (f8.mp (h.1.resolve_right (λ h' => hl h'.2)))
    (f8.mp (h.2.resolve_right (λ h' => hl h'.2))))
private def zai (C : Circuit) (bit : Bool) (lo x y : ℕ) (inp : List Bool) : Prop :=
 (d8 inp (a5 C bit x) \/ (OrReaches 27 C x lo /\ a9 C inp (27 + lo))) /\
 (d8 inp (a5 C bit y) \/ (OrReaches 27 C y lo /\ a9 C inp (27 + lo)))
private lemma I1 {C : Circuit} {bit : Bool} {l1 l2 hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = l1 \/ i = l2)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (h1 : (gateAt C l1).op = .and) (h2 : (gateAt C l2).op = .and)
  (hhi : (gateAt C hi).op = .and)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  ∃ P : Ed -> Prop, u9 C bit (if OrReaches 27 C C.output l1 then 1 else 2) P /\
   ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) ->
    P e \/ a9 C (b8 e.1 e.2 ++ [bit]) (27 + l2) \/
     (OrReaches 27 C C.output l1 /\ a9 C (b8 e.1 e.2 ++ [bit]) (27 + l1)) := by
 rcases n8 hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
 .exfalso
  apply hs (l8 0) (l7 0)
  apply (g9 hr hhi (d9 _ _ (b9 _))).mpr
  simp [hz]
 .have hfull (s : List Bool) (hlen : s.length = 26) :
    a9 C (s ++ [bit]) (27 + hi) ↔
     a9 C (s ++ [bit]) x /\ a9 C (s ++ [bit]) y := by
   rw [g9 hr hhi (d9 _ _ hlen), hxy]
  have hsV : ∀ Q, d6 Q -> ¬ zai C bit l1 x y (a7 Q ++ [bit]) := by
   intro Q hQ hv
   apply hs Q hQ
   apply (hfull _ (b9 Q)).mpr
   exact ⟨(q6 hm hr hu h1 h2 hhi hx (b9 Q)).mpr (hv.1.imp id inl),
    (q6 hm hr hu h1 h2 hhi hy (b9 Q)).mpr (hv.2.imp id inl)⟩
  have hplan : u9 C bit (if OrReaches 27 C C.output l1 then 1 else 2) (λ e =>
    zai C bit l1 x y (b8 e.1 e.2 ++ [bit]) /\
     (OrReaches 27 C C.output l1 -> ¬ a9 C (b8 e.1 e.2 ++ [bit]) (27 + l1))) :=
   N5 (zai C bit l1 x y) hm hr hp h1 (λ s _ => Iff.rfl) hsV
  refine ⟨_, hplan, ?_⟩
  intro e he
  have hxy' := (hfull _ (d7 e.1 e.2)).mp he
  have hx' := (q6 hm hr hu h1 h2 hhi hx (d7 e.1 e.2)).mp hxy'.1
  have hy' := (q6 hm hr hu h1 h2 hhi hy (d7 e.1 e.2)).mp hxy'.2
  by_cases hl2 : a9 C (b8 e.1 e.2 ++ [bit]) (27 + l2)
  .exact inr (inl hl2)
  .have hv : zai C bit l1 x y (b8 e.1 e.2 ++ [bit]) :=
    ⟨hx'.imp id (λ h => h.resolve_right (λ h' => hl2 h'.2)),
     hy'.imp id (λ h => h.resolve_right (λ h' => hl2 h'.2))⟩
   by_cases hl1 : OrReaches 27 C C.output l1 /\
     a9 C (b8 e.1 e.2 ++ [bit]) (27 + l1)
   .exact inr (inr hl1)
   .exact inl ⟨hv, λ hexp hev => hl1 ⟨hexp, hev⟩⟩
private lemma N6 {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
  {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = .or) (u : Fin 27) :
  u ∈ b7 C bit c (27 + j) ↔ ∃ w ∈ (gateAt C j).inputs, u ∈ b7 C bit c w := by
 simp only [b7, mem_inter, X6 hr hj hop]
 constructor
 .rintro ⟨⟨w, hw, hu⟩, hn⟩
  exact ⟨w, hw, hu, hn⟩
 .rintro ⟨w, hw, hu, hn⟩
  exact ⟨⟨w, hw, hu⟩, hn⟩
private lemma I2 {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
  {w j : ℕ} (h : OrReaches 27 C w j) : b7 C bit c (27 + j) ⊆ b7 C bit c w := by
 intro i hi
 obtain ⟨ha, hb⟩ := mem_inter.mp hi
 exact mem_inter.mpr ⟨j9 hr h ha, hb⟩
private lemma N7 {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
  {w : ℕ} (h : 27 + C.gates.length <= w) : b7 C bit c w = ∅ := by
 simp [b7, a5, B3 hr h]
private lemma G8 {C : Circuit} {bit : Bool} {c : Fin 27} (hr : ReadsBack 27 C)
  {j : ℕ} (hj : j < C.gates.length) (hop : (gateAt C j).op = .and) :
  b7 C bit c (27 + j) = ∅ := by
 simp [b7, a5, z6 hr hj hop]
private lemma z7 {C : Circuit} {bit : Bool} {c : Fin 27} {w : ℕ} (hw : w < 27) :
  (b7 C bit c w).card <= 1 := by
 have h : orIn 27 C w = {⟨w, hw⟩} := B0 ⟨w, hw⟩
 have hs : b7 C bit c w ⊆ orIn 27 C w :=
  λ _ h => (mem_filter.mp (mem_inter.mp h).1).1
 exact (card_le_card hs).trans (by simp [h])
open Classical in
private noncomputable def f6 (C : Circuit) (bit : Bool) (c : Fin 27) (W : Finset ℕ) : Finset ℕ :=
 (range C.gates.length).filter λ g =>
  (gateAt C g).op = .or /\ 2 <= (b7 C bit c (27 + g)).card /\ ∃ w ∈ W, OrReaches 27 C w g
private lemma R4 {C : Circuit} {bit : Bool} {c : Fin 27} (hMono : Monotone2 C) (hRB : ReadsBack 27 C) :
  ∀ k : ℕ, ∀ W : Finset ℕ, (f6 C bit c W).card = k ->
   (W.biUnion (b7 C bit c)).card <= W.card + k := by
 classical
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro W hk
  by_cases hne : (f6 C bit c W).Nonempty
  .set M := f6 C bit c W
   set m := M.max' hne
   have hmM : m ∈ M := max'_mem M hne
   have hm_props : m < C.gates.length /\ (gateAt C m).op = .or /\
     2 <= (b7 C bit c (27 + m)).card /\ ∃ w ∈ W, OrReaches 27 C w m := by
    simpa [M, f6, mem_filter, mem_range] using hmM
   have hmax_unique : ∀ w ∈ W, OrReaches 27 C w m -> w = 27 + m := by
    intro w hw hwm
    have hle := u8 hRB w m hwm
    rw [f5 hRB] at hwm
    rcases hwm with ⟨j, hj, rfl, hcase⟩
    by_contra hne_w
    have hmj : m ≠ j := λ h => hne_w (by omega)
    rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
    .exact hmj hEq
    .have hjM : j ∈ M := by
      simp only [M, f6, mem_filter, mem_range]
      refine ⟨hj, hjop, ?_, 27 + j, hw, j7 hRB hj⟩
      have hsub : b7 C bit c (27 + m) ⊆ b7 C bit c (27 + j) :=
       I2 hRB
        ((f5 hRB (27 + j) m).mpr ⟨j, hj, rfl, inr ⟨hjop, u, hu, hug⟩⟩)
      exact le_trans hm_props.2.2.1 (card_le_card hsub)
     have hjle : j <= m := le_max' M j hjM
     omega
   have hnmW : 27 + m ∈ W := by
    rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
    rwa [hmax_unique w hw hwm] at hw
   set W' : Finset ℕ := (gateAt C m).inputs.toFinset ∪ (W.erase (27 + m))
   have hbi : W.biUnion (b7 C bit c) ⊆ W'.biUnion (b7 C bit c) := by
    intro u hu
    rw [mem_biUnion] at hu ⊢
    rcases hu with ⟨w, hw, huw⟩
    by_cases hwm : w = 27 + m
    .subst hwm
     rcases (N6 hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
     exact ⟨v, mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
    .exact ⟨w, mem_union_right _ (mem_erase.mpr ⟨hwm, hw⟩), huw⟩
   have hW'card : W'.card <= W.card + 1 := by
    have h1 : W'.card <= (gateAt C m).inputs.toFinset.card + (W.erase (27 + m)).card :=
     card_union_le _ _
    have h2 : (gateAt C m).inputs.toFinset.card <= (gateAt C m).inputs.length :=
     List.toFinset_card_le _
    have h3 : (gateAt C m).inputs.length <= 2 := p8 hMono hm_props.1
    have h4 : (W.erase (27 + m)).card + 1 = W.card := card_erase_add_one hnmW
    omega
   have hM'sub : f6 C bit c W' ⊆ M.erase m := by
    intro g hg
    simp only [f6, mem_filter, mem_range] at hg
    rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
    rw [mem_erase]
    have hgM : g ∈ M := by
     simp only [M, f6, mem_filter, mem_range]
     refine ⟨hglt, hgop, hgcard, ?_⟩
     rw [mem_union] at hw'
     rcases hw' with hmem | herase
     .rw [List.mem_toFinset] at hmem
      exact ⟨27 + m, hnmW,
       (f5 hRB (27 + m) g).mpr ⟨m, hm_props.1, rfl, inr ⟨hm_props.2.1, w', hmem, hw'g⟩⟩⟩
     .exact ⟨w', (mem_erase.mp herase).2, hw'g⟩
    refine ⟨?_, hgM⟩
    intro hgm
    subst hgm
    rw [mem_union] at hw'
    rcases hw' with hmem | herase
    .rw [List.mem_toFinset] at hmem
     have hle := (u8 hRB _ _ hw'g).1
     have hlt := hRB m hm_props.1 w' hmem
     omega
    .rcases mem_erase.mp herase with ⟨hne', hw'W⟩
     exact hne' (hmax_unique w' hw'W hw'g)
   have hM'card_le : (f6 C bit c W').card <= (M.erase m).card :=
    card_le_card hM'sub
   have hMerase : (M.erase m).card + 1 = k := by
    rw [card_erase_add_one hmM, hk]
   have hM'lt : (f6 C bit c W').card < k := by omega
   have hrec := ih _ hM'lt W' rfl
   have hbi_card : (W.biUnion (b7 C bit c)).card <= (W'.biUnion (b7 C bit c)).card :=
    card_le_card hbi
   omega
  .rw [not_nonempty_iff_eq_empty] at hne
   have hle1 : ∀ w ∈ W, (b7 C bit c w).card <= 1 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have hge2 : 2 <= (b7 C bit c w).card := hgt
    by_cases hlt : w < 27
    .have hle := z7 (C := C) (bit := bit) (c := c) (w := w) hlt
     omega
    .by_cases hge : 27 + C.gates.length <= w
     .rw [N7 hRB hge, card_empty] at hge2
      omega
     .set j := w - 27
      have hwEq : w = 27 + j := by omega
      have hj : j < C.gates.length := by omega
      rw [hwEq] at hge2 hw
      rcases p7 hMono hj with hop | hop
      .rw [G8 hRB hj hop, card_empty] at hge2
       omega
      .have hjM : j ∈ f6 C bit c W := by
        simp only [f6, mem_filter, mem_range]
        exact ⟨hj, hop, hge2, 27 + j, hw, j7 hRB hj⟩
       rw [hne] at hjM
       simp at hjM
   have hbi : (W.biUnion (b7 C bit c)).card <= ∑ w ∈ W, (b7 C bit c w).card :=
    card_biUnion_le
   have hsum : ∑ w ∈ W, (b7 C bit c w).card <= ∑ _w ∈ W, 1 :=
    sum_le_sum hle1
   simp only [sum_const, smul_eq_mul, mul_one] at hsum
   omega
open Classical in
private noncomputable def j6 (C : Circuit) : Finset ℕ :=
 (range C.gates.length).filter λ j =>
  (gateAt C j).op = .or /\ OrReaches 27 C C.output j
private lemma z8 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  {j : ℕ} (hj : j ∈ j6 C) : a5 C bit (27 + j) = ∅ := by
 classical
 apply eq_empty_iff_forall_notMem.mpr
 intro i hi
 have hreach := (mem_filter.mp hj).2.2
 obtain ⟨Q, hQ, hqi⟩ := n7 hi
 have hi' := (mem_filter.mp (j9 hr hreach hi)).1
 exact hs Q hQ (r4 hr _ (d9 _ _ (b9 Q)) hi' hqi)
private lemma F8 {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (T : Finset ℕ) (hT : ∀ j ∈ T, (gateAt C j).op = .and /\ OrReaches 27 C C.output j) :
  T.card <= (j6 C).card + 1 := by
 classical
 have hd : Disjoint T (j6 C) := by
  rw [disjoint_left]
  intro j hj hj'
  have ht := (mem_filter.mp hj').2.1
  rw [(hT j hj).1] at ht
  cases ht
 let U : Finset ℕ := (T ∪ j6 C).image (λ j => 27 + j)
 let V : Finset ℕ := U.erase C.output
 have hu : U.card = T.card + (j6 C).card := by
  rw [card_image_of_injective _ (λ a b h => by omega), card_union_of_disjoint hd]
 have hv : U.card <= V.card + 1 := by
  by_cases hmem : C.output ∈ U
  .exact (card_erase_add_one hmem).ge
  .simp [V, erase_eq_of_notMem hmem]
 have hsub : V ⊆ (j6 C).biUnion (λ j => (gateAt C j).inputs.toFinset) := by
  intro w hw
  obtain ⟨hneq, hw⟩ := mem_erase.mp hw
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  have hreach : OrReaches 27 C C.output j :=
   (mem_union.mp hj).elim (λ h => (hT j h).2) (λ h => (mem_filter.mp h).2.2)
  rcases w5 hr C.output j hreach with h | ⟨k, hk, hko, hkr, hkm⟩
  .exact (hneq h.symm).elim
  .exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, hko, hkr⟩,
    List.mem_toFinset.mpr hkm⟩
 have hv' : V.card <= 2 * (j6 C).card := by
  calc
   _ <= ((j6 C).biUnion (λ j => (gateAt C j).inputs.toFinset)).card := card_le_card hsub
   _ <= ∑ j ∈ j6 C, (gateAt C j).inputs.toFinset.card := card_biUnion_le
   _ <= ∑ j ∈ j6 C, 2 := sum_le_sum (λ j hj =>
    (List.toFinset_card_le _).trans (p8 hm (mem_range.mp (mem_filter.mp hj).1)))
   _ = _ := by simp [Nat.mul_comm]
 omega
open Classical in
private noncomputable def F9 (C : Circuit) (bit : Bool) (R : Finset c8) : Finset ℕ :=
 (univ : Finset (Fin 27)).biUnion λ c =>
  f6 C bit c ((R.filter λ r => r.1 = c).image Prod.snd)
private lemma S7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (R : Finset c8) (hcoh : l4 C bit R) :
  (a8 C bit R).card <= R.card + (F9 C bit R).card := by
 classical
 let K := λ c : Fin 27 => R.filter (λ r => r.1 = c)
 let W := λ c => (K c).image Prod.snd
 let L := λ c => (W c).biUnion (b7 C bit c)
 let M := λ c => f6 C bit c (W c)
 have he : a8 C bit R ⊆ (univ : Finset (Fin 27)).biUnion (λ c => d0 c (L c)) := by
  intro e he
  obtain ⟨⟨c, w⟩, hr, he⟩ := mem_biUnion.mp he
  apply mem_biUnion.mpr
  refine ⟨c, mem_univ _, t7 ?_ he⟩
  intro u hu
  exact mem_biUnion.mpr ⟨w, mem_image.mpr
   ⟨(c, w), mem_filter.mpr ⟨hr, rfl⟩, rfl⟩, hu⟩
 have hK : ∑ c : Fin 27, (K c).card <= R.card := by
  rw [<- card_biUnion]
  .apply card_le_card
   rintro r hr
   obtain ⟨c, _, hc⟩ := mem_biUnion.mp hr
   exact (mem_filter.mp hc).1
  .intro c _ d _ hne
   change Disjoint (K c) (K d)
   rw [disjoint_left]
   intro r hc hd
   exact hne ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)
 have hM : ∑ c : Fin 27, (M c).card = (F9 C bit R).card := by
  unfold F9
  apply Eq.symm
  apply card_biUnion
  intro c _ d _ hne
  change Disjoint (M c) (M d)
  rw [disjoint_left]
  intro j hc hd
  simp only [M, f6, mem_filter, mem_range] at hc hd
  obtain ⟨c0, hc0⟩ := hcoh
  have hbad {u v : Fin 27} (hn : u ≠ v) (hv : v ≠ c0)
    (huC : 2 <= (b7 C bit u (27 + j)).card)
    (hvC : ∃ w ∈ W v, OrReaches 27 C w j) : False := by
   obtain ⟨w, hw, hwj⟩ := hvC
   obtain ⟨r, hkr, rfl⟩ := mem_image.mp hw
   obtain ⟨hrr, hr'⟩ := mem_filter.mp hkr
   have hsup : a5 C bit r.2 ⊆ e8 v := by
    rw [<- hr']
    exact hc0 r hrr (λ h => hv (hr'.symm.trans h))
   have hsub : b7 C bit u (27 + j) ⊆ e8 u ∩ e8 v := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hb, hsup (j9 hr hwj ha)⟩
   have hcard := (card_le_card hsub).trans (m5 _ _ hn)
   omega
  by_cases h : d = c0
  .exact hbad hne.symm (λ h' => hne (h'.trans h.symm)) hd.2.2.1 hc.2.2.2
  .exact hbad hne h hc.2.2.1 hd.2.2.2
 have hL : ∑ c : Fin 27, (L c).card <=
   (∑ c : Fin 27, (K c).card) + ∑ c : Fin 27, (M c).card := by
  rw [<- sum_add_distrib]
  exact sum_le_sum (λ c _ =>
   (R4 hm hr (M c).card (W c) rfl).trans
    (Nat.add_le_add_right card_image_le _))
 have hc' : (a8 C bit R).card <= ∑ c : Fin 27, (L c).card :=
  (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum (λ _ _ => card_image_le)))
 omega
private lemma I3 {C : Circuit} {bit : Bool} {R : Finset c8} {j : ℕ}
  (hr : ReadsBack 27 C) (hp : d5 C bit R) (he : G7 C bit j) :
  j ∉ F9 C bit R := by
 intro hj
 obtain ⟨c, _, hc⟩ := mem_biUnion.mp hj
 simp only [f6, mem_filter, mem_range] at hc
 rcases he.2.2.2 with h | ⟨i, hi, k, hk, hik⟩
 .have hl : (b7 C bit c (27 + j)).card <= 1 :=
   (card_le_card inter_subset_left).trans h
  omega
 .obtain ⟨w, hw, hwj⟩ := hc.2.2.2
  obtain ⟨r, hr', rfl⟩ := mem_image.mp hw
  obtain ⟨hm, heq⟩ := mem_filter.mp hr'
  have hsub := (j9 hr hwj).trans (hp r hm)
  exact n5 (e7.mp (hsub hi)) (e7.mp (hsub hk)) hik
open Classical in
private noncomputable def k4 (C : Circuit) : Finset ℕ :=
 (range C.gates.length).filter λ j => (gateAt C j).op = .and
private lemma P6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  (R : Finset c8) :
  (k4 C).card + (j6 C).card + (F9 C bit R).card <= C.gates.length /\
  (d5 C bit R -> (∃ j, G7 C bit j) ->
   (k4 C).card + (j6 C).card + (F9 C bit R).card + 1 <= C.gates.length) := by
 classical
 let N := k4 C
 let T := j6 C
 let B := F9 C bit R
 have hd₁ : Disjoint N T := by
  rw [disjoint_left]
  intro j hj ht
  have hand := (mem_filter.mp hj).2
  have hor := (mem_filter.mp ht).2.1
  rw [hand] at hor
  cases hor
 have hB (j : ℕ) (hj : j ∈ B) :
   j < C.gates.length /\ (gateAt C j).op = .or /\ (a5 C bit (27 + j)).Nonempty := by
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hj
  simp only [f6, mem_filter, mem_range] at hc
  refine ⟨hc.1, hc.2.1, ?_⟩
  have hpos : 0 < (b7 C bit c (27 + j)).card := by have := hc.2.2.1; omega
  obtain ⟨i, hi⟩ := card_pos.mp hpos
  exact ⟨i, (mem_inter.mp hi).1⟩
 have hd₂ : Disjoint (N ∪ T) B := by
  rw [disjoint_left]
  intro j hj hb
  obtain ⟨_, ho, hn⟩ := hB j hb
  rcases mem_union.mp hj with hj | hj
  .rw [(mem_filter.mp hj).2] at ho
   cases ho
  .rw [z8 hr hs hj] at hn
   exact Finset.not_nonempty_empty hn
 have heq : (N ∪ T ∪ B).card = N.card + T.card + B.card := by
  rw [card_union_of_disjoint hd₂, card_union_of_disjoint hd₁]
 have hsub : N ∪ T ∪ B ⊆ range C.gates.length := by
  intro j hj
  rcases mem_union.mp hj with ht | hb
  .rcases mem_union.mp ht with hn | ht
   .exact (mem_filter.mp hn).1
   .exact (mem_filter.mp ht).1
  .exact mem_range.mpr (hB j hb).1
 constructor
 .rw [<- heq, <- card_range C.gates.length]
  exact card_le_card hsub
 .rintro hp ⟨j, hj⟩
  have hnot : j ∉ N ∪ T ∪ B := by
   intro hm
   rcases mem_union.mp hm with ht | hb
   .rcases mem_union.mp ht with hn | ht
    .have ho := hj.2.1
     rw [(mem_filter.mp hn).2] at ho
     cases ho
    .have he := z8 hr hs ht
     exact Finset.not_nonempty_empty (he ▸ hj.2.2.1)
   .exact I3 hr hp hj hb
  have hsub' : insert j (N ∪ T ∪ B) ⊆ range C.gates.length := by
   intro k hk
   rcases mem_insert.mp hk with rfl | hk
   .exact mem_range.mpr hj.1
   .exact hsub hk
  rw [<- heq, <- card_insert_of_notMem hnot, <- card_range C.gates.length]
  exact card_le_card hsub'
private lemma f3 {C : Circuit} {bit : Bool} {A R : Finset c8} :
  a8 C bit (A ∪ R) = a8 C bit A ∪ a8 C bit R := by
 ext e
 simp only [a8, mem_biUnion, mem_union]
 constructor
 .rintro ⟨r, hr | hr, he⟩
  .exact inl ⟨r, hr, he⟩
  .exact inr ⟨r, hr, he⟩
 .rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
  .exact ⟨r, inl hr, he⟩
  .exact ⟨r, inr hr, he⟩
open Classical in
private noncomputable def i5 (C : Circuit) : Finset ℕ :=
 (k4 C).filter λ j => OrReaches 27 C C.output j
private lemma g3 {C : Circuit} {j : ℕ} :
  j ∈ i5 C ↔ (gateAt C j).op = .and /\ OrReaches 27 C C.output j := by
 classical
 unfold i5 k4
 simp only [mem_filter, mem_range]
 constructor
 .rintro ⟨⟨_, h1⟩, h2⟩
  exact ⟨h1, h2⟩
 .rintro ⟨h1, h2⟩
  exact ⟨⟨e5 h1, h1⟩, h2⟩
private lemma i6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  {g : ℕ} (hg : OrReaches 27 C C.output g) :
  ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + g) := by
 intro Q hQ he
 have hh : a9 C (a7 Q ++ [bit]) C.output :=
  o7 hr _ (d9 _ _ (b9 Q)) C.output g hg he
 change C.eval _ = true at hh
 rw [hQuad Q hQ] at hh
 cases hh
private lemma K2 {C : Circuit} {bit : Bool} (A : Finset ℕ) (Acc Alt : ℕ -> Ed -> Prop)
  (h : ∀ j ∈ A, ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\
   ∀ e : Ed, Acc j e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ Alt j e) :
  ∃ S : Finset c8, S.card <= A.card /\ d5 C bit S /\
   ∀ j ∈ A, ∀ e : Ed, Acc j e -> e ∈ a8 C bit S \/ Alt j e := by
 classical
 let f : ℕ -> c8 := λ j => if hj : j ∈ A then (h j hj).choose else (0, 0)
 refine ⟨A.image f, card_image_le, ?_, ?_⟩
 .rintro r hr'
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hr'
  simpa [f, hj] using (h j hj).choose_spec.1
 .intro j hj e he
  rcases (h j hj).choose_spec.2 e he with h1 | h2
  .left
   refine mem_biUnion.mpr ⟨f j, mem_image.mpr ⟨j, hj, rfl⟩, ?_⟩
   simpa [f, hj] using h1
  .exact inr h2
private lemma S8 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and) (hne : lo ≠ hi)
  (S : Finset c8) (hS : d5 C bit S)
  (hSc0 : S.card <= ((i5 C).erase hi).card)
  (hScover : ∀ j, (gateAt C j).op = .and -> OrReaches 27 C C.output j -> j ≠ hi ->
   ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + j) -> e ∈ a8 C bit S)
  (P : Ed -> Prop)
  (hplan : OrReaches 27 C C.output hi ->
   u9 C bit (if OrReaches 27 C C.output lo then 1 else 2) P)
  (hhiE : OrReaches 27 C C.output hi -> ∀ e : Ed,
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) -> P e \/ e ∈ a8 C bit S)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 let T : Finset ℕ := i5 C
 let A := T.erase hi
 have hSc : S.card <= A.card := hSc0
 have ht (j : ℕ) (hj : j ∈ T) : (gateAt C j).op = .and /\ OrReaches 27 C C.output j :=
  g3.mp hj
 have ha (j : ℕ) (hj : j ∈ A) : (gateAt C j).op = .and /\ OrReaches 27 C C.output j :=
  ht j (mem_erase.mp hj).2
 have hloN : lo ∈ k4 C := mem_filter.mpr ⟨mem_range.mpr (e5 hlo), hlo⟩
 have hhiN : hi ∈ k4 C := mem_filter.mpr ⟨mem_range.mpr (e5 hhi), hhi⟩
 have hAt : A ⊆ k4 C := λ j h => mem_filter.mpr
  ⟨mem_range.mpr (e5 (ha j h).1), (ha j h).1⟩
 let E0 : Finset Ed := univ.filter λ e => e.1 - e.2 ∈ f7
 let E : Finset Ed := E0.erase (p0, l0)
 have hEc : 51 <= E.card := by
  have hE0 : E0.card = 52 := L9
  by_cases hmem : (p0, l0) ∈ E0
  .have heq := card_erase_add_one hmem
   change E.card + 1 = E0.card at heq
   omega
  .simp [E, erase_eq_of_notMem hmem, hE0]
 have hE (e : Ed) (he : e ∈ E) :
   ∃ j ∈ T, a9 C (b8 e.1 e.2 ++ [bit]) (27 + j) := by
  obtain ⟨hne', he0⟩ := mem_erase.mp he
  have hn : e.1 ≠ p0 \/ e.2 ≠ l0 := by
   by_contra h
   push Not at h
   exact hne' (Prod.ext h.1 h.2)
  have hpos : a9 C (b8 e.1 e.2 ++ [bit]) C.output :=
   hPos e.1 e.2 (mem_filter.mp he0).2 hn
  rcases (t6 hm hr (d7 e.1 e.2) C.output).mp hpos with
   ⟨i, hi', _⟩ | ⟨j, hj, hjr, hv⟩
  .obtain ⟨Q, hQ, hqi⟩ := n7 hi'
   exact (houtQ Q hQ (r4 hr _ (d9 _ _ (b9 Q))
    (mem_filter.mp hi').1 hqi)).elim
  .exact ⟨j, g3.mpr ⟨hj, hjr⟩, hv⟩
 have hTop := F8 hm hr T ht
 change 63 <= C.gates.length
 by_cases hOut : OrReaches 27 C C.output hi
 .have hhiT : hi ∈ T := g3.mpr ⟨hhi, hOut⟩
  have hTA : A.card + 1 = T.card := card_erase_add_one hhiT
  obtain ⟨R, hRc, hcoh, hlim, hcov⟩ := hplan hOut
  let U := S ∪ R
  have hsU : S ⊆ U := subset_union_left
  have hrU : R ⊆ U := subset_union_right
  have hE' : E ⊆ a8 C bit U := by
   intro e he
   obtain ⟨j, hj, hv⟩ := hE e he
   by_cases h : j = hi
   .subst j
    rcases hhiE hOut e hv with hP | hSe
    .exact f0 hrU (hcov e hP)
    .exact f0 hsU hSe
   .exact f0 hsU (hScover j (ht j hj).1 (ht j hj).2 h e hv)
  obtain ⟨c, hc⟩ := hcoh
  have hUC : l4 C bit U := by
   refine ⟨c, ?_⟩
   intro r hr' hn
   exact (mem_union.mp hr').elim (λ h => hS r h) (λ h => hc r h hn)
  have hUcard : U.card <= (k4 C).card := by
   have hcard : U.card <= S.card + R.card := card_union_le _ _
   have hAhi : hi ∉ A := notMem_erase _ _
   by_cases hlo' : OrReaches 27 C C.output lo
   .rw [ite_eq_left hlo'] at hRc
    have ha' : insert hi A ⊆ k4 C := insert_subset_iff.mpr ⟨hhiN, hAt⟩
    have hle := card_le_card ha'
    rw [card_insert_of_notMem hAhi] at hle
    omega
   .rw [ite_eq_right hlo'] at hRc
    have ha' : insert lo (insert hi A) ⊆ k4 C :=
     insert_subset_iff.mpr ⟨hloN, insert_subset_iff.mpr ⟨hhiN, hAt⟩⟩
    have hn : lo ∉ insert hi A := by
     intro hj
     rcases mem_insert.mp hj with h | h
     .exact hne h
     .exact hlo' (ha lo h).2
    have hle := card_le_card ha'
    rw [card_insert_of_notMem hn, card_insert_of_notMem hAhi] at hle
    omega
  have hEcost := (card_le_card hE').trans (S7 hm hr U hUC)
  have hG := P6 hr houtQ U
  have hEdgeCap (k : ℕ) (hk : (a8 C bit R).card <= k) : 51 <= 4 * A.card + k := by
   have hle := card_le_card hE'
   rw [show U = S ∪ R by rfl, f3] at hle
   have hUnion := card_union_le (a8 C bit S) (a8 C bit R)
   have hS4 := g5 (C := C) (bit := bit) (R := S)
   omega
  have hSmallCase : (a8 C bit R).card <= 5 -> 63 <= C.gates.length := by
   intro hSmall
   have h51 := hEdgeCap 5 hSmall
   have hG' := hG.1
   omega
  rcases hlim with hSmall4 | ⟨_, hSmall5⟩ | ⟨hP, hExtra⟩
  .exact hSmallCase (by omega)
  .exact hSmallCase hSmall5
  .have hr2 : R.card <= 2 := by
    by_cases h : OrReaches 27 C C.output lo
    .rw [ite_eq_left h] at hRc
     omega
    .rwa [ite_eq_right h] at hRc
   have hR8 := g5 (C := C) (bit := bit) (R := R)
   have h51 := hEdgeCap 8 (by omega)
   have hPU : d5 C bit U := λ r hr' =>
    (mem_union.mp hr').elim (hS r) (hP r)
   have hG' := hG.2 hPU hExtra
   omega
 .have heq : A = T := erase_eq_of_notMem (λ h => hOut (ht hi h).2)
  have hE' : E ⊆ a8 C bit S := by
   intro e he
   obtain ⟨j, hj, hv⟩ := hE e he
   exact hScover j (ht j hj).1 (ht j hj).2 (λ h => hOut (h ▸ (ht j hj).2)) e hv
  have hEdge := card_le_card hE'
  have hS4 := g5 (C := C) (bit := bit) (R := S)
  have hCost := hEdge.trans (S7 hm hr S (i7 hS))
  have hG := (P6 hr houtQ S).1
  have hN := card_le_card hAt
  rw [heq] at hSc hN
  omega
private lemma G9 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and) (hne : lo ≠ hi)
  (hroot : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ hi ->
   ¬ (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) ->
   ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + g) ->
     e ∈ d0 r.1 (b7 C bit r.1 r.2) \/
     ∃ g', (gateAt C g').op = .and /\ OrReaches 27 C C.output g' /\ g' ≠ hi /\
      (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g') /\
      a9 C (b8 e.1 e.2 ++ [bit]) (27 + g'))
  (P : Ed -> Prop)
  (hplan : OrReaches 27 C C.output hi ->
   u9 C bit (if OrReaches 27 C C.output lo then 1 else 2) P)
  (hhiE : OrReaches 27 C C.output hi -> ∀ e : Ed,
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) -> P e \/
    ∃ g', (gateAt C g').op = .and /\ OrReaches 27 C C.output g' /\ g' ≠ hi /\
     a9 C (b8 e.1 e.2 ++ [bit]) (27 + g'))
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 obtain ⟨S, hSc, hS, hcovS⟩ := K2 (C := C) (bit := bit) ((i5 C).erase hi)
  (λ j e => a9 C (b8 e.1 e.2 ++ [bit]) (27 + j))
  (λ j e => ¬ (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i j) /\
   ∃ g', (gateAt C g').op = .and /\ OrReaches 27 C C.output g' /\ g' ≠ hi /\
    (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g') /\
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + g'))
  (by
   intro j hj
   obtain ⟨hjne, hjT⟩ := mem_erase.mp hj
   obtain ⟨hjand, hjtop⟩ := g3.mp hjT
   by_cases hpure : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i j
   .obtain ⟨r, hrp, hrc⟩ := x7 hm hr hjand hpure (i6 hr hQuad hjtop)
    exact ⟨r, hrp, λ e he => inl (hrc e he)⟩
   .obtain ⟨r, hrp, hrc⟩ := hroot j hjand hjtop hjne hpure
    exact ⟨r, hrp, λ e he => (hrc e he).imp id (λ h => ⟨hpure, h⟩)⟩)
 have hScover : ∀ j, (gateAt C j).op = .and -> OrReaches 27 C C.output j -> j ≠ hi ->
   ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + j) -> e ∈ a8 C bit S := by
  intro j hjand hjtop hjne e he
  have hjA : j ∈ (i5 C).erase hi :=
   mem_erase.mpr ⟨hjne, g3.mpr ⟨hjand, hjtop⟩⟩
  rcases hcovS j hjA e he with h | ⟨_, g', hgand, hgtop, hgne, hgpure, hge⟩
  .exact h
  .have hgA : g' ∈ (i5 C).erase hi :=
    mem_erase.mpr ⟨hgne, g3.mpr ⟨hgand, hgtop⟩⟩
   rcases hcovS g' hgA e hge with h | ⟨hnp, _⟩
   .exact h
   .exact (hnp hgpure).elim
 apply S8 p0 l0 C bit hm hr hlo hhi hne S hS hSc hScover P hplan ?_ hPos hQuad
 intro hOut e he
 rcases hhiE hOut e he with h | ⟨g', hgand, hgtop, hgne, hge⟩
 .exact inl h
 .exact inr (hScover g' hgand hgtop hgne e hge)
private lemma D9 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and) (hne : lo ≠ hi)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hroot : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ hi ->
   ¬ (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) ->
   ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + g) ->
     e ∈ d0 r.1 (b7 C bit r.1 r.2) \/
     ∃ g', (gateAt C g').op = .and /\ OrReaches 27 C C.output g' /\ g' ≠ hi /\
      (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g') /\
      a9 C (b8 e.1 e.2 ++ [bit]) (27 + g'))
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 apply G9 p0 l0 C bit hm hr hlo hhi hne hroot
  (λ e => a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) /\
   (OrReaches 27 C C.output lo -> ¬ a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo)))
  (λ hOut => v5 hm hr hu hp hlo hhi (i6 hr hQuad hOut)) ?_ hPos hQuad
 intro _ e he
 by_cases hl : OrReaches 27 C C.output lo /\ a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo)
 .exact inr ⟨lo, hlo, hl.1, hne, hl.2⟩
 .exact inl ⟨he, λ h1 h2 => hl ⟨h1, h2⟩⟩
private def R5 (C : Circuit) (g : ℕ) : Prop :=
 ∃ l, (gateAt C l).op = .and /\ 27 + l ∈ (gateAt C g).inputs
open Classical in
private noncomputable def r6 (C : Circuit) (bit : Bool) (c : Fin 27) (W : Finset ℕ) :
  Finset ℕ :=
 (f6 C bit c W).filter λ g => ¬ R5 C g
private lemma S9 {C : Circuit} {bit : Bool} {c : Fin 27} (hRB : ReadsBack 27 C)
  {W I : Finset ℕ} {m : ℕ} (hm : m < C.gates.length) (hmo : (gateAt C m).op = .or)
  (hI : I ⊆ (gateAt C m).inputs.toFinset) (hnmW : 27 + m ∈ W)
  (hmax_unique : ∀ w ∈ W, OrReaches 27 C w m -> w = 27 + m) :
  f6 C bit c (I ∪ W.erase (27 + m)) ⊆ (f6 C bit c W).erase m := by
 classical
 intro g hg
 simp only [f6, mem_filter, mem_range] at hg
 rcases hg with ⟨hglt, hgop, hgcard, w', hw', hw'g⟩
 rw [mem_erase]
 have hgM : g ∈ f6 C bit c W := by
  simp only [f6, mem_filter, mem_range]
  refine ⟨hglt, hgop, hgcard, ?_⟩
  rw [mem_union] at hw'
  rcases hw' with hmem | herase
  .have hmem' := List.mem_toFinset.mp (hI hmem)
   exact ⟨27 + m, hnmW,
    (f5 hRB (27 + m) g).mpr ⟨m, hm, rfl, inr ⟨hmo, w', hmem', hw'g⟩⟩⟩
  .exact ⟨w', (mem_erase.mp herase).2, hw'g⟩
 refine ⟨?_, hgM⟩
 intro hgm
 rw [hgm] at hw'g
 rw [mem_union] at hw'
 rcases hw' with hmem | herase
 .have hmem' := List.mem_toFinset.mp (hI hmem)
  have hle := (u8 hRB _ _ hw'g).1
  have hlt := hRB m hm w' hmem'
  omega
 .rcases mem_erase.mp herase with ⟨hne', hw'W⟩
  exact hne' (hmax_unique w' hw'W hw'g)
private lemma G5 {C : Circuit} {bit : Bool} {c : Fin 27} (hMono : Monotone2 C)
  (hRB : ReadsBack 27 C) :
  ∀ k : ℕ, ∀ W : Finset ℕ, (f6 C bit c W).card = k ->
   (W.biUnion (b7 C bit c)).card <= W.card + (r6 C bit c W).card := by
 classical
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro W hk
  by_cases hne : (f6 C bit c W).Nonempty
  .set M := f6 C bit c W
   set m := M.max' hne
   have hmM : m ∈ M := max'_mem M hne
   have hm_props : m < C.gates.length /\ (gateAt C m).op = .or /\
     2 <= (b7 C bit c (27 + m)).card /\ ∃ w ∈ W, OrReaches 27 C w m := by
    simpa [M, f6, mem_filter, mem_range] using hmM
   have hmax_unique : ∀ w ∈ W, OrReaches 27 C w m -> w = 27 + m := by
    intro w hw hwm
    have hle := u8 hRB w m hwm
    rw [f5 hRB] at hwm
    rcases hwm with ⟨j, hj, rfl, hcase⟩
    by_contra hne_w
    have hmj : m ≠ j := λ h => hne_w (by omega)
    rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
    .exact hmj hEq
    .have hjM : j ∈ M := by
      simp only [M, f6, mem_filter, mem_range]
      refine ⟨hj, hjop, ?_, 27 + j, hw, j7 hRB hj⟩
      have hsub : b7 C bit c (27 + m) ⊆ b7 C bit c (27 + j) :=
       I2 hRB
        ((f5 hRB (27 + j) m).mpr ⟨j, hj, rfl, inr ⟨hjop, u, hu, hug⟩⟩)
      exact le_trans hm_props.2.2.1 (card_le_card hsub)
     have hjle : j <= m := le_max' M j hjM
     omega
   have hnmW : 27 + m ∈ W := by
    rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
    rwa [hmax_unique w hw hwm] at hw
   have hstep : ∀ I : Finset ℕ, I ⊆ (gateAt C m).inputs.toFinset ->
     f6 C bit c (I ∪ W.erase (27 + m)) ⊆ M.erase m :=
    λ I hI => S9 hRB hm_props.1 hm_props.2.1 hI hnmW hmax_unique
   have hMerase : (M.erase m).card + 1 = k := by
    rw [card_erase_add_one hmM, hk]
   have hlvs : ∀ I : Finset ℕ,
     (∀ u v, v ∈ (gateAt C m).inputs -> u ∈ b7 C bit c v -> v ∈ I) ->
     W.biUnion (b7 C bit c) ⊆ (I ∪ W.erase (27 + m)).biUnion (b7 C bit c) := by
    intro I hI u hu
    rw [mem_biUnion] at hu ⊢
    rcases hu with ⟨w, hw, huw⟩
    by_cases hwm : w = 27 + m
    .rw [hwm] at huw
     rcases (N6 hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
     exact ⟨v, mem_union_left _ (hI u v hv huv), huv⟩
    .exact ⟨w, mem_union_right _ (mem_erase.mpr ⟨hwm, hw⟩), huw⟩
   have h2 : (gateAt C m).inputs.toFinset.card <= (gateAt C m).inputs.length :=
    List.toFinset_card_le _
   have h3 : (gateAt C m).inputs.length <= 2 := p8 hMono hm_props.1
   have h4 : (W.erase (27 + m)).card + 1 = W.card := card_erase_add_one hnmW
   by_cases hread : R5 C m
   .obtain ⟨l, hl, hlm⟩ := hread
    have hsub := hstep ((gateAt C m).inputs.toFinset.erase (27 + l)) (erase_subset _ _)
    have hlt : (f6 C bit c
      ((gateAt C m).inputs.toFinset.erase (27 + l) ∪ W.erase (27 + m))).card < k := by
     have := card_le_card hsub
     omega
    have hrec := ih _ hlt _ rfl
    have hbi := card_le_card (hlvs ((gateAt C m).inputs.toFinset.erase (27 + l)) (by
     intro u v hv huv
     refine mem_erase.mpr ⟨?_, List.mem_toFinset.mpr hv⟩
     intro h
     rw [h, G8 hRB (e5 hl) hl] at huv
     exact notMem_empty _ huv))
    have h1 := card_union_le ((gateAt C m).inputs.toFinset.erase (27 + l))
     (W.erase (27 + m))
    have h5 : ((gateAt C m).inputs.toFinset.erase (27 + l)).card + 1 =
      (gateAt C m).inputs.toFinset.card :=
     card_erase_add_one (List.mem_toFinset.mpr hlm)
    have hM' : r6 C bit c
      ((gateAt C m).inputs.toFinset.erase (27 + l) ∪ W.erase (27 + m)) ⊆
      r6 C bit c W := by
     intro g hg
     have hg' := mem_filter.mp hg
     exact mem_filter.mpr ⟨(mem_erase.mp (hsub hg'.1)).2, hg'.2⟩
    have h6 := card_le_card hM'
    omega
   .have hsub := hstep (gateAt C m).inputs.toFinset (Finset.Subset.refl _)
    have hlt : (f6 C bit c
      ((gateAt C m).inputs.toFinset ∪ W.erase (27 + m))).card < k := by
     have := card_le_card hsub
     omega
    have hrec := ih _ hlt _ rfl
    have hbi := card_le_card (hlvs (gateAt C m).inputs.toFinset
     (λ u v hv _ => List.mem_toFinset.mpr hv))
    have h1 := card_union_le (gateAt C m).inputs.toFinset (W.erase (27 + m))
    have hmM' : m ∈ r6 C bit c W := mem_filter.mpr ⟨hmM, hread⟩
    have hM' : r6 C bit c
      ((gateAt C m).inputs.toFinset ∪ W.erase (27 + m)) ⊆
      (r6 C bit c W).erase m := by
     intro g hg
     have hg' := mem_filter.mp hg
     have hge := mem_erase.mp (hsub hg'.1)
     exact mem_erase.mpr ⟨hge.1, mem_filter.mpr ⟨hge.2, hg'.2⟩⟩
    have h6 := card_le_card hM'
    have h7 := card_erase_add_one hmM'
    omega
  .rw [not_nonempty_iff_eq_empty] at hne
   have hle1 : ∀ w ∈ W, (b7 C bit c w).card <= 1 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    have hge2 : 2 <= (b7 C bit c w).card := hgt
    by_cases hlt : w < 27
    .have hle := z7 (C := C) (bit := bit) (c := c) (w := w) hlt
     omega
    .by_cases hge : 27 + C.gates.length <= w
     .rw [N7 hRB hge, card_empty] at hge2
      omega
     .set j := w - 27
      have hwEq : w = 27 + j := by omega
      have hj : j < C.gates.length := by omega
      rw [hwEq] at hge2 hw
      rcases p7 hMono hj with hop | hop
      .rw [G8 hRB hj hop, card_empty] at hge2
       omega
      .have hjM : j ∈ f6 C bit c W := by
        simp only [f6, mem_filter, mem_range]
        exact ⟨hj, hop, hge2, 27 + j, hw, j7 hRB hj⟩
       rw [hne] at hjM
       simp at hjM
   have hbi : (W.biUnion (b7 C bit c)).card <= ∑ w ∈ W, (b7 C bit c w).card :=
    card_biUnion_le
   have hsum : ∑ w ∈ W, (b7 C bit c w).card <= ∑ _w ∈ W, 1 :=
    sum_le_sum hle1
   simp only [sum_const, smul_eq_mul, mul_one] at hsum
   omega
open Classical in
private noncomputable def i0 (C : Circuit) (bit : Bool) (R : Finset c8) : Finset ℕ :=
 (univ : Finset (Fin 27)).biUnion λ c =>
  r6 C bit c ((R.filter λ r => r.1 = c).image Prod.snd)
private lemma K3 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (R : Finset c8) (hcoh : l4 C bit R) :
  (a8 C bit R).card <= R.card + (i0 C bit R).card := by
 classical
 let K := λ c : Fin 27 => R.filter (λ r => r.1 = c)
 let W := λ c => (K c).image Prod.snd
 let L := λ c => (W c).biUnion (b7 C bit c)
 let M := λ c => r6 C bit c (W c)
 have he : a8 C bit R ⊆ (univ : Finset (Fin 27)).biUnion (λ c => d0 c (L c)) := by
  intro e he
  obtain ⟨⟨c, w⟩, hr, he⟩ := mem_biUnion.mp he
  apply mem_biUnion.mpr
  refine ⟨c, mem_univ _, t7 ?_ he⟩
  intro u hu
  exact mem_biUnion.mpr ⟨w, mem_image.mpr
   ⟨(c, w), mem_filter.mpr ⟨hr, rfl⟩, rfl⟩, hu⟩
 have hK : ∑ c : Fin 27, (K c).card <= R.card := by
  rw [<- card_biUnion]
  .apply card_le_card
   rintro r hr
   obtain ⟨c, _, hc⟩ := mem_biUnion.mp hr
   exact (mem_filter.mp hc).1
  .intro c _ d _ hne
   change Disjoint (K c) (K d)
   rw [disjoint_left]
   intro r hc hd
   exact hne ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)
 have hM : ∑ c : Fin 27, (M c).card = (i0 C bit R).card := by
  unfold i0
  apply Eq.symm
  apply card_biUnion
  intro c _ d _ hne
  change Disjoint (M c) (M d)
  rw [disjoint_left]
  intro j hc hd
  have hc := (mem_filter.mp hc).1
  have hd := (mem_filter.mp hd).1
  simp only [f6, mem_filter, mem_range] at hc hd
  obtain ⟨c0, hc0⟩ := hcoh
  have hbad {u v : Fin 27} (hn : u ≠ v) (hv : v ≠ c0)
    (huC : 2 <= (b7 C bit u (27 + j)).card)
    (hvC : ∃ w ∈ W v, OrReaches 27 C w j) : False := by
   obtain ⟨w, hw, hwj⟩ := hvC
   obtain ⟨r, hkr, rfl⟩ := mem_image.mp hw
   obtain ⟨hrr, hr'⟩ := mem_filter.mp hkr
   have hsup : a5 C bit r.2 ⊆ e8 v := by
    rw [<- hr']
    exact hc0 r hrr (λ h => hv (hr'.symm.trans h))
   have hsub : b7 C bit u (27 + j) ⊆ e8 u ∩ e8 v := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hb, hsup (j9 hr hwj ha)⟩
   have hcard := (card_le_card hsub).trans (m5 _ _ hn)
   omega
  by_cases h : d = c0
  .exact hbad hne.symm (λ h' => hne (h'.trans h.symm)) hd.2.2.1 hc.2.2.2
  .exact hbad hne h hc.2.2.1 hd.2.2.2
 have hL : ∑ c : Fin 27, (L c).card <=
   (∑ c : Fin 27, (K c).card) + ∑ c : Fin 27, (M c).card := by
  rw [<- sum_add_distrib]
  exact sum_le_sum (λ c _ =>
   (G5 hm hr _ (W c) rfl).trans
    (Nat.add_le_add_right card_image_le _))
 have hc' : (a8 C bit R).card <= ∑ c : Fin 27, (L c).card :=
  (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum (λ _ _ => card_image_le)))
 omega
private lemma t3 {C : Circuit} {bit : Bool} {R : Finset c8} {j : ℕ}
  (hj : j ∈ i0 C bit R) :
  j < C.gates.length /\ (gateAt C j).op = .or /\ (a5 C bit (27 + j)).Nonempty /\
   ¬ R5 C j := by
 classical
 obtain ⟨c, _, hc⟩ := mem_biUnion.mp hj
 obtain ⟨hc1, hnr⟩ := mem_filter.mp hc
 simp only [f6, mem_filter, mem_range] at hc1
 refine ⟨hc1.1, hc1.2.1, ?_, hnr⟩
 have hpos : 0 < (b7 C bit c (27 + j)).card := by
  have := hc1.2.2.1
  omega
 obtain ⟨i, hi⟩ := card_pos.mp hpos
 exact ⟨i, (mem_inter.mp hi).1⟩
open Classical in
private noncomputable def g8 (C : Circuit) : Finset ℕ :=
 (range C.gates.length).filter λ g =>
  (gateAt C g).op = .or /\ ∃ l, (gateAt C l).op = .and /\
   27 + l ∈ (gateAt C g).inputs /\ ¬ OrReaches 27 C C.output l
private lemma P7 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  (R : Finset c8) :
  k4 C ∪ j6 C ∪ i0 C bit R ∪ g8 C ⊆ range C.gates.length /\
  (k4 C ∪ j6 C ∪ i0 C bit R ∪ g8 C).card =
   (k4 C).card + (j6 C).card + (i0 C bit R).card + (g8 C).card := by
 classical
 have hd₁ : Disjoint (k4 C) (j6 C) := by
  rw [disjoint_left]
  intro j hj ht
  have hand := (mem_filter.mp hj).2
  have hor := (mem_filter.mp ht).2.1
  rw [hand] at hor
  cases hor
 have hd₂ : Disjoint (k4 C ∪ j6 C) (i0 C bit R) := by
  rw [disjoint_left]
  intro j hj hb
  obtain ⟨_, ho, hn, _⟩ := t3 hb
  rcases mem_union.mp hj with hj | hj
  .rw [(mem_filter.mp hj).2] at ho
   cases ho
  .rw [z8 hr hs hj] at hn
   exact Finset.not_nonempty_empty hn
 have hd₃ : Disjoint (k4 C ∪ j6 C ∪ i0 C bit R) (g8 C) := by
  rw [disjoint_left]
  intro j hj hd
  have hjlt := mem_range.mp (mem_filter.mp hd).1
  obtain ⟨hjo, l, hl, hlm, hnl⟩ := (mem_filter.mp hd).2
  rcases mem_union.mp hj with hj | hb
  .rcases mem_union.mp hj with hj | hj
   .have ho := (mem_filter.mp hj).2
    rw [ho] at hjo
    cases hjo
   .apply hnl
    have hreach := (mem_filter.mp hj).2.2
    exact r8 hr C.output j l hreach
     ((f5 hr (27 + j) l).mpr ⟨j, hjlt, rfl,
      inr ⟨hjo, 27 + l, hlm, j7 hr (e5 hl)⟩⟩)
  .exact (t3 hb).2.2.2 ⟨l, hl, hlm⟩
 have hsub : k4 C ∪ j6 C ∪ i0 C bit R ∪ g8 C ⊆
   range C.gates.length := by
  intro j hj
  rcases mem_union.mp hj with hj | hj
  .rcases mem_union.mp hj with hj | hj
   .rcases mem_union.mp hj with hj | hj
    .exact (mem_filter.mp hj).1
    .exact (mem_filter.mp hj).1
   .exact mem_range.mpr (t3 hj).1
  .exact (mem_filter.mp hj).1
 refine ⟨hsub, ?_⟩
 rw [card_union_of_disjoint hd₃, card_union_of_disjoint hd₂,
  card_union_of_disjoint hd₁]
private lemma X7 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  (R : Finset c8) :
  (k4 C).card + (j6 C).card + (i0 C bit R).card + (g8 C).card <=
   C.gates.length := by
 obtain ⟨hsub, hcard⟩ := P7 (bit := bit) hr hs R
 have hle := card_le_card hsub
 rw [hcard, card_range] at hle
 exact hle
private lemma Z8 {C : Circuit} {bit : Bool} {R : Finset c8} :
  i0 C bit R ⊆ F9 C bit R := by
 classical
 intro j hj
 obtain ⟨c, hc, hjc⟩ := mem_biUnion.mp hj
 exact mem_biUnion.mpr ⟨c, hc, (mem_filter.mp hjc).1⟩
private lemma W3 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  (R : Finset c8) (hp : d5 C bit R) {j : ℕ} (hj : G7 C bit j)
  (hjr : j ∉ g8 C) :
  (k4 C).card + (j6 C).card + (i0 C bit R).card + (g8 C).card + 1 <=
   C.gates.length := by
 classical
 obtain ⟨hsub, hcard⟩ := P7 (bit := bit) hr hs R
 have hnot : j ∉ k4 C ∪ j6 C ∪ i0 C bit R ∪ g8 C := by
  intro hmem
  rcases mem_union.mp hmem with hmem | hmem
  .rcases mem_union.mp hmem with hmem | hmem
   .rcases mem_union.mp hmem with hmem | hmem
    .have ho := hj.2.1
     rw [(mem_filter.mp hmem).2] at ho
     cases ho
    .have he := z8 hr hs hmem
     exact Finset.not_nonempty_empty (he ▸ hj.2.2.1)
   .exact I3 hr hp hj (Z8 hmem)
  .exact hjr hmem
 have hsub' : insert j (k4 C ∪ j6 C ∪ i0 C bit R ∪ g8 C) ⊆
   range C.gates.length := by
  intro k hk
  rcases mem_insert.mp hk with hk | hk
  .rw [hk]
   exact mem_range.mpr hj.1
  .exact hsub hk
 have hle := card_le_card hsub'
 rw [card_insert_of_notMem hnot, hcard, card_range] at hle
 exact hle
private lemma R6 (p0 l0 : Fin 13) :
  51 <= ((univ.filter λ e : Ed => e.1 - e.2 ∈ f7).erase (p0, l0)).card := by
 have hE0 : (univ.filter λ e : Ed => e.1 - e.2 ∈ f7).card = 52 := L9
 by_cases hmem : (p0, l0) ∈ (univ.filter λ e : Ed => e.1 - e.2 ∈ f7)
 .have heq := card_erase_add_one hmem
  omega
 .rw [erase_eq_of_notMem hmem, hE0]
  omega
private lemma o4 (p0 l0 : Fin 13) {C : Circuit} {bit : Bool} (U : Finset c8)
  (hcov : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit U) :
  51 <= (a8 C bit U).card := by
 have hEc := R6 p0 l0
 have hE' : ((univ.filter λ e : Ed => e.1 - e.2 ∈ f7).erase (p0, l0)) ⊆
   a8 C bit U := by
  intro e he
  obtain ⟨hne', he0⟩ := mem_erase.mp he
  have hn : e.1 ≠ p0 \/ e.2 ≠ l0 := by
   by_contra h
   push Not at h
   exact hne' (Prod.ext h.1 h.2)
  exact hcov e.1 e.2 (mem_filter.mp he0).2 hn
 exact hEc.trans (card_le_card hE')
private lemma X8 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  (U : Finset c8) (hpure : d5 C bit U)
  (hcov : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit U)
  {j : ℕ} (hj : G7 C bit j) (hjr : j ∉ g8 C) :
  (k4 C).card + (i5 C).card + 51 + (g8 C).card <= C.gates.length + U.card := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 have hcap := o4 p0 l0 U hcov
 have hTop := F8 hm hr (i5 C) (λ j hj => g3.mp hj)
 have hEcost := K3 hm hr U (i7 hpure)
 have hG := W3 (bit := bit) hr houtQ U hpure hj hjr
 omega
private lemma y0 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  (U : Finset c8) (hcoh : l4 C bit U)
  (hcov : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit U) :
  (k4 C).card + (i5 C).card + 50 + (g8 C).card <= C.gates.length + U.card := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 have hEc := R6 p0 l0
 have hE' : ((univ.filter λ e : Ed => e.1 - e.2 ∈ f7).erase (p0, l0)) ⊆
   a8 C bit U := by
  intro e he
  obtain ⟨hne', he0⟩ := mem_erase.mp he
  have hn : e.1 ≠ p0 \/ e.2 ≠ l0 := by
   by_contra h
   push Not at h
   exact hne' (Prod.ext h.1 h.2)
  exact hcov e.1 e.2 (mem_filter.mp he0).2 hn
 have hTop := F8 hm hr (i5 C) (λ j hj => g3.mp hj)
 have hEcost := (card_le_card hE').trans (K3 hm hr U hcoh)
 have hG := X7 (bit := bit) hr houtQ U
 omega
private lemma u5 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  {e : Ed} (hpos : C.eval (b8 e.1 e.2 ++ [bit]) = true) :
  ∃ j, (gateAt C j).op = .and /\ OrReaches 27 C C.output j /\
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + j) := by
 have hpos' : a9 C (b8 e.1 e.2 ++ [bit]) C.output := hpos
 rcases (t6 hm hr (d7 e.1 e.2) C.output).mp hpos' with
  ⟨i, hi', _⟩ | ⟨j, hj, hjr, hv⟩
 .exfalso
  obtain ⟨Q, hQ, hqi⟩ := n7 hi'
  have hh : a9 C (a7 Q ++ [bit]) C.output :=
   r4 hr _ (d9 _ _ (b9 Q))
    (mem_filter.mp hi').1 hqi
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 .exact ⟨j, hj, hjr, hv⟩
private lemma M2 {n : ℕ} {C : Circuit} (hRB : ReadsBack n C) :
  ∀ k l : ℕ, InCone n C l k ->
   ∃ g, (g = k \/ InCone n C g k) /\ g < C.gates.length /\ n + l ∈ (gateAt C g).inputs := by
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro l hlk
  have hlk' := hlk
  rw [k5 hRB] at hlk'
  obtain ⟨hk, w, hw, hnw, hcase⟩ := hlk'
  have hwlt := hRB k hk w hw
  rcases hcase with hl | hrec
  .refine ⟨k, inl rfl, hk, ?_⟩
   have hwl : n + l = w := by omega
   rw [hwl]
   exact hw
  .obtain ⟨g, hg, hglt, hgm⟩ := ih (w - n) (by omega) l hrec
   refine ⟨g, inr ?_, hglt, hgm⟩
   rcases hg with hg | hg
   .exact (k5 hRB g k).mpr ⟨hk, w, hw, hnw, inl hg⟩
   .exact (k5 hRB g k).mpr ⟨hk, w, hw, hnw, inr hg⟩
private lemma C4 {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hlo : (gateAt C lo).op = .and)
  (hc : InCone 27 C lo hi)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hd : 27 + lo ∉ (gateAt C hi).inputs)
  (he : ¬ OrReaches 27 C C.output lo) :
  ∃ g, g ∈ g8 C /\ InCone 27 C g hi /\ 27 + lo ∈ (gateAt C g).inputs := by
 classical
 obtain ⟨g, hg, hglt, hgm⟩ := M2 hr hi lo hc
 rcases hg with hg | hg
 .rw [hg] at hgm
  exact (hd hgm).elim
 .have hgo : (gateAt C g).op = .or := by
   rcases p7 hm hglt with h | h
   .exfalso
    have h1 := hu g h hg
    rw [h1] at hgm
    have h2 := hr lo (e5 hlo) (27 + lo) hgm
    omega
   .exact h
  exact ⟨g, mem_filter.mpr ⟨mem_range.mpr hglt, hgo, lo, hlo, hgm, he⟩, hg, hgm⟩
private lemma T0 {C : Circuit} {bit : Bool} (K : Finset Ed) :
  ∃ R' : Finset c8, R'.card <= K.card /\ d5 C bit R' /\
   ∀ e ∈ K, e.1 - e.2 ∈ f7 -> e ∈ a8 C bit R' := by
 classical
 have hat (l : Fin 13) : a5 C bit (ln l).val = {ln l} := by
  apply v4
  left
  have hv := o2 l
  change (s6 l).val < 26
  omega
 have hnear (e : Ed) (hinc : e.1 - e.2 ∈ f7) : ln e.2 ∈ e8 (pt e.1) :=
  e7.mpr (m8.mpr ⟨e.1, e.2, hinc, inl ⟨rfl, rfl⟩⟩)
 refine ⟨(K.filter λ e => e.1 - e.2 ∈ f7).image (λ e => (pt e.1, (ln e.2).val)),
  card_image_le.trans (card_filter_le _ _), ?_, ?_⟩
 .intro r hr'
  obtain ⟨e, he, rfl⟩ := mem_image.mp hr'
  have hinc := (mem_filter.mp he).2
  change a5 C bit (ln e.2).val ⊆ e8 (pt e.1)
  rw [hat e.2]
  intro u hu
  rw [mem_singleton.mp hu]
  exact hnear e hinc
 .intro e he hinc
  refine mem_biUnion.mpr ⟨(pt e.1, (ln e.2).val),
   mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hinc⟩, rfl⟩, ?_⟩
  change e ∈ d0 (pt e.1) (b7 C bit (pt e.1) (ln e.2).val)
  apply q5
  refine mem_inter.mpr ⟨?_, hnear e hinc⟩
  rw [hat e.2]
  exact mem_singleton_self _
private lemma O5 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 h1 l2 h2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hl2 : (gateAt C l2).op = .and) (hh2 : (gateAt C h2).op = .and)
  (hc1 : InCone 27 C l1 h1) (hc2 : InCone 27 C l2 h2)
  (hh : h1 ≠ h2) (hl : l1 ≠ l2)
  (hu1 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h1 -> i = l1)
  (hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (d1 : 27 + l1 ∉ (gateAt C h1).inputs) (d2 : 27 + l2 ∉ (gateAt C h2).inputs)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 obtain ⟨g1, hg1R, hg1c, hg1m⟩ := C4 hm hr hl1 hc1 hu1 d1 e1
 obtain ⟨g2, hg2R, hg2c, hg2m⟩ := C4 hm hr hl2 hc2 hu2 d2 e2
 have hg12 : g1 ≠ g2 := by
  intro h
  rw [<- h] at hg2m
  have hg1lt := mem_range.mp (mem_filter.mp hg1R).1
  have hin : InCone 27 C l2 g1 :=
   (k5 hr l2 g1).mpr ⟨hg1lt, 27 + l2, hg2m, Nat.le_add_right 27 l2, inl (by omega)⟩
  exact hl (hu1 l2 hl2 (o3 hr h1 l2 g1 hin hg1c)).symm
 have hrho : 2 <= (g8 C).card := one_lt_card.mpr ⟨g1, hg1R, g2, hg2R, hg12⟩
 obtain ⟨R1, hR1c, ⟨c1, hcoh1⟩, hlim1, hcov1⟩ :=
  v5 hm hr hu1 hp1 hl1 hh1 (i6 (bit := bit) hr hQuad t1)
 obtain ⟨R2, hR2c, ⟨c2, hcoh2⟩, hlim2, hcov2⟩ :=
  v5 hm hr hu2 hp2 hl2 hh2 (i6 (bit := bit) hr hQuad t2)
 rw [ite_eq_right e1] at hR1c
 rw [ite_eq_right e2] at hR2c
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := K2 (C := C) (bit := bit)
  (((i5 C).erase h1).erase h2)
  (λ j e => a9 C (b8 e.1 e.2 ++ [bit]) (27 + j)) (λ _ _ => False)
  (by
   intro j hj
   obtain ⟨hj2, hj'⟩ := mem_erase.mp hj
   obtain ⟨hj1, hjT⟩ := mem_erase.mp hj'
   obtain ⟨hjand, hjtop⟩ := g3.mp hjT
   obtain ⟨r, hrp, hrc⟩ := x7 hm hr hjand (hrest j hjand hjtop hj1 hj2)
    (i6 hr hQuad hjtop)
   exact ⟨r, hrp, λ e he => inl (hrc e he)⟩)
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN : (i5 C).card + 2 <= (k4 C).card := by
  have hsub : insert l1 (insert l2 (i5 C)) ⊆ k4 C := by
   intro j hj
   rcases mem_insert.mp hj with hj | hj
   .rw [hj]
    exact mem_filter.mpr ⟨mem_range.mpr (e5 hl1), hl1⟩
   .rcases mem_insert.mp hj with hj | hj
    .rw [hj]
     exact mem_filter.mpr ⟨mem_range.mpr (e5 hl2), hl2⟩
    .exact mem_filter.mpr
      ⟨mem_range.mpr (e5 (g3.mp hj).1), (g3.mp hj).1⟩
  have hn2 : l2 ∉ i5 C := λ h => e2 (g3.mp h).2
  have hn1 : l1 ∉ insert l2 (i5 C) := by
   intro h
   rcases mem_insert.mp h with h | h
   .exact hl h
   .exact e1 (g3.mp h).2
  have hle := card_le_card hsub
  rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2] at hle
  omega
 have hEdge : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit S0 \/ (p, l) ∈ a8 C bit R1 \/ (p, l) ∈ a8 C bit R2 := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj1 : j = h1
  .right
   left
   rw [hj1] at hv
   exact hcov1 (p, l) ⟨hv, λ h => (e1 h).elim⟩
  .by_cases hj2 : j = h2
   .right
    right
    rw [hj2] at hv
    exact hcov2 (p, l) ⟨hv, λ h => (e2 h).elim⟩
   .left
    have hjA : j ∈ ((i5 C).erase h1).erase h2 :=
     mem_erase.mpr ⟨hj2, mem_erase.mpr ⟨hj1, g3.mpr ⟨hjand, hjtop⟩⟩⟩
    exact (hS0cov j hjA (p, l) hv).resolve_right id
 have hEc := R6 p0 l0
 have hE3 : ((univ.filter λ e : Ed => e.1 - e.2 ∈ f7).erase (p0, l0)) ⊆
   a8 C bit S0 ∪ a8 C bit R1 ∪ a8 C bit R2 := by
  intro e he
  obtain ⟨hne', he0⟩ := mem_erase.mp he
  have hn : e.1 ≠ p0 \/ e.2 ≠ l0 := by
   by_contra h
   push Not at h
   exact hne' (Prod.ext h.1 h.2)
  rcases hEdge e.1 e.2 (mem_filter.mp he0).2 hn with h | h | h
  .exact mem_union_left _ (mem_union_left _ h)
  .exact mem_union_left _ (mem_union_right _ h)
  .exact mem_union_right _ h
 have hcap : 51 <= 4 * S0.card + (a8 C bit R1).card + (a8 C bit R2).card := by
  have h1 := card_le_card hE3
  have h2 := card_union_le (a8 C bit S0 ∪ a8 C bit R1) (a8 C bit R2)
  have h3 := card_union_le (a8 C bit S0) (a8 C bit R1)
  have h4 := g5 (C := C) (bit := bit) (R := S0)
  omega
 have finish : ∀ (Ra Rb : Finset c8) (cb : Fin 27), d5 C bit Ra ->
   (∀ r ∈ Rb, r.1 ≠ cb -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
    (p, l) ∈ a8 C bit S0 \/ (p, l) ∈ a8 C bit Ra \/ (p, l) ∈ a8 C bit Rb) ->
   (k4 C).card + (i5 C).card + 50 + (g8 C).card <=
    C.gates.length + (S0.card + Ra.card + Rb.card) := by
  intro Ra Rb cb hRa hRb hcv
  have hU : l4 C bit (S0 ∪ Ra ∪ Rb) := by
   refine ⟨cb, ?_⟩
   intro r hr' hn
   rcases mem_union.mp hr' with h | h
   .rcases mem_union.mp h with h | h
    .exact hS0p r h
    .exact hRa r h
   .exact hRb r h hn
  have hmc := y0 p0 l0 C bit hm hr hQuad (S0 ∪ Ra ∪ Rb) hU (by
   intro p l hinc hne
   rcases hcv p l hinc hne with h | h | h
   .exact f0 (subset_union_left.trans subset_union_left) h
   .exact f0 (subset_union_right.trans subset_union_left) h
   .exact f0 subset_union_right h)
  have hcu1 := card_union_le (S0 ∪ Ra) Rb
  have hcu2 := card_union_le S0 Ra
  omega
 change 63 <= C.gates.length
 have hk1 := g5 (C := C) (bit := bit) (R := R1)
 have hk2 := g5 (C := C) (bit := bit) (R := R2)
 have pure1 : d5 C bit R1 \/ (a8 C bit R1).card <= 4 := by
  rcases hlim1 with h | h | h
  .exact inr h
  .exact inl h.1
  .exact inl h.1
 have pure2 : d5 C bit R2 \/ (a8 C bit R2).card <= 4 := by
  rcases hlim2 with h | h | h
  .exact inr h
  .exact inl h.1
  .exact inl h.1
 rcases pure1 with hP1 | hK1
 .have hfin := finish R1 R2 c2 hP1 hcoh2 hEdge
  omega
 .rcases pure2 with hP2 | hK2
  .have hfin := finish R2 R1 c1 hP2 hcoh1 (λ p l a b => (hEdge p l a b).imp id Or.symm)
   omega
  .obtain ⟨R1', hR1'c, hR1'p, hR1'cov⟩ := T0 (C := C) (bit := bit) (a8 C bit R1)
   have hfin := finish R1' R2 c2 hR1'p hcoh2 (by
    intro p l hinc hne
    rcases hEdge p l hinc hne with h | h | h
    .exact inl h
    .exact inr (inl (hR1'cov (p, l) h hinc))
    .exact inr (inr h))
   omega
private def s9 (C : Circuit) (lo hi : ℕ) : Prop :=
 ∀ w ∈ (gateAt C hi).inputs, OrReaches 27 C w lo
private lemma zap {C : Circuit} (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hhi : (gateAt C hi).op = .and) (hb : s9 C lo hi)
  {inp : List Bool} (hl : inp.length = 27) (he : a9 C inp (27 + lo)) :
  a9 C inp (27 + hi) :=
 (g9 hr hhi hl).mpr
  (λ w hw => o7 hr inp hl w lo (hb w hw) he)
private lemma N8 {C : Circuit} {bit : Bool} {lo hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hb : s9 C lo hi)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + lo) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2) :=
 x7 hm hr hlo hp (λ Q hQ he =>
  hs Q hQ (zap hr hhi hb (d9 _ _ (b9 Q)) he))
private lemma P8 {C : Circuit} (hr : ReadsBack 27 C) {lo hi : ℕ}
  (hhi : (gateAt C hi).op = .and) (hd : 27 + lo ∈ (gateAt C hi).inputs)
  {inp : List Bool} (hl : inp.length = 27) (he : a9 C inp (27 + hi)) :
  a9 C inp (27 + lo) :=
 (g9 hr hhi hl).mp he (27 + lo) hd
private lemma g6 {C : Circuit} {bit : Bool} {U : Finset c8} {e : Ed} (r : c8)
  (hr : r ∈ U) (he : e ∈ d0 r.1 (b7 C bit r.1 r.2)) : e ∈ a8 C bit U :=
 mem_biUnion.mpr ⟨r, hr, he⟩
private lemma M3 {C : Circuit} {lo : ℕ} (hlo : (gateAt C lo).op = .and)
  (e : ¬ OrReaches 27 C C.output lo) : (i5 C).card + 1 <= (k4 C).card := by
 classical
 have hsub : insert lo (i5 C) ⊆ k4 C := by
  intro j hj
  rcases mem_insert.mp hj with hj | hj
  .rw [hj]
   exact mem_filter.mpr ⟨mem_range.mpr (e5 hlo), hlo⟩
  .exact mem_filter.mpr
    ⟨mem_range.mpr (e5 (g3.mp hj).1), (g3.mp hj).1⟩
 have hn : lo ∉ i5 C := λ h => e (g3.mp h).2
 have hle := card_le_card hsub
 rw [card_insert_of_notMem hn] at hle
 exact hle
private lemma t4 {C : Circuit} {l1 l2 : ℕ} (hl1 : (gateAt C l1).op = .and)
  (hl2 : (gateAt C l2).op = .and) (hl : l1 ≠ l2)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2) :
  (i5 C).card + 2 <= (k4 C).card := by
 classical
 have hsub : insert l1 (insert l2 (i5 C)) ⊆ k4 C := by
  intro j hj
  rcases mem_insert.mp hj with hj | hj
  .rw [hj]
   exact mem_filter.mpr ⟨mem_range.mpr (e5 hl1), hl1⟩
  .rcases mem_insert.mp hj with hj | hj
   .rw [hj]
    exact mem_filter.mpr ⟨mem_range.mpr (e5 hl2), hl2⟩
   .exact mem_filter.mpr
     ⟨mem_range.mpr (e5 (g3.mp hj).1), (g3.mp hj).1⟩
 have hn2 : l2 ∉ i5 C := λ h => e2 (g3.mp h).2
 have hn1 : l1 ∉ insert l2 (i5 C) := by
  intro h
  rcases mem_insert.mp h with h | h
  .exact hl h
  .exact e1 (g3.mp h).2
 have hle := card_le_card hsub
 rw [card_insert_of_notMem hn1, card_insert_of_notMem hn2] at hle
 omega
private lemma v7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  {h1 h2 : ℕ}
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) :
  ∃ S0 : Finset c8, S0.card <= (((i5 C).erase h1).erase h2).card /\ d5 C bit S0 /\
   ∀ j, (gateAt C j).op = .and -> OrReaches 27 C C.output j -> j ≠ h1 -> j ≠ h2 ->
    ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + j) ->
     e ∈ a8 C bit S0 := by
 classical
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := K2 (C := C) (bit := bit)
  (((i5 C).erase h1).erase h2)
  (λ j e => a9 C (b8 e.1 e.2 ++ [bit]) (27 + j)) (λ _ _ => False)
  (by
   intro j hj
   obtain ⟨hj2, hj'⟩ := mem_erase.mp hj
   obtain ⟨hj1, hjT⟩ := mem_erase.mp hj'
   obtain ⟨hjand, hjtop⟩ := g3.mp hjT
   obtain ⟨r, hrp, hrc⟩ := x7 hm hr hjand (hrest j hjand hjtop hj1 hj2)
    (i6 hr hQuad hjtop)
   exact ⟨r, hrp, λ e he => inl (hrc e he)⟩)
 refine ⟨S0, hS0c, hS0p, ?_⟩
 intro j hjand hjtop hj1 hj2 e he
 have hjA : j ∈ ((i5 C).erase h1).erase h2 :=
  mem_erase.mpr ⟨hj2, mem_erase.mpr ⟨hj1, g3.mpr ⟨hjand, hjtop⟩⟩⟩
 exact (hS0cov j hjA e he).resolve_right id
private lemma G6 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo h1 h2 : ℕ}
  (hlo : (gateAt C lo).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hh2 : (gateAt C h2).op = .and)
  (hc1 : InCone 27 C lo h1) (hh : h1 ≠ h2)
  (hu1 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h1 -> i = lo)
  (hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = lo)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e : ¬ OrReaches 27 C C.output lo) (hb : s9 C lo h1)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 obtain ⟨rl, hrlp, hrlc⟩ := N8 hm hr hlo hh1 hp hb (i6 (bit := bit) hr hQuad t1)
 obtain ⟨r1, hr1p, hr1c⟩ :=
  D8 hm hr hu1 hlo hh1 (i6 (bit := bit) hr hQuad t1)
 obtain ⟨r2, hr2p, hr2c⟩ :=
  D8 hm hr hu2 hlo hh2 (i6 (bit := bit) hr hQuad t2)
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad hrest
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN := M3 hlo e
 change 63 <= C.gates.length
 have fin : ∀ X : Finset c8, d5 C bit X ->
   (∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit (S0 ∪ X)) ->
   (k4 C).card + (i5 C).card + 50 + (g8 C).card <=
    C.gates.length + (S0.card + X.card) /\ 51 <= 4 * (S0.card + X.card) := by
  intro X hX hcv
  have hpu : d5 C bit (S0 ∪ X) := λ r hr' =>
   (mem_union.mp hr').elim (hS0p r) (hX r)
  have hmc := y0 p0 l0 C bit hm hr hQuad (S0 ∪ X) (i7 hpu) hcv
  have hcap := o4 p0 l0 (S0 ∪ X) hcv
  have hcc := g5 (C := C) (bit := bit) (R := S0 ∪ X)
  have hcu := card_union_le S0 X
  constructor <;> omega
 by_cases hd : 27 + lo ∈ (gateAt C h1).inputs
 .have hX : d5 C bit ({r2, rl} : Finset c8) := by
   intro r hr'
   rcases mem_insert.mp hr' with h | h
   .rw [h]
    exact hr2p
   .rw [mem_singleton.mp h]
    exact hrlp
  have hm2 : r2 ∈ S0 ∪ ({r2, rl} : Finset c8) :=
   mem_union_right _ (mem_insert_self _ _)
  have hml : rl ∈ S0 ∪ ({r2, rl} : Finset c8) :=
   mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hf1, hf2⟩ := fin {r2, rl} hX (by
   intro p l hinc hne
   obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
   by_cases hj1 : j = h1
   .rw [hj1] at hv
    exact g6 rl hml (hrlc (p, l)
     (P8 hr hh1 hd (d9 _ _ (d7 p l)) hv))
   .by_cases hj2 : j = h2
    .rw [hj2] at hv
     rcases hr2c (p, l) hv with h | h
     .exact g6 r2 hm2 h
     .exact g6 rl hml (hrlc (p, l) h)
    .exact f0 subset_union_left (hS0cov j hjand hjtop hj1 hj2 (p, l) hv))
  have hX2 : ({r2, rl} : Finset c8).card <= 2 := card_le_two
  omega
 .obtain ⟨g, hgR, _, _⟩ := C4 hm hr hlo hc1 hu1 hd e
  have hrho : 1 <= (g8 C).card := card_pos.mpr ⟨g, hgR⟩
  have hX : d5 C bit ({r1, r2, rl} : Finset c8) := by
   intro r hr'
   rcases mem_insert.mp hr' with h | h
   .rw [h]
    exact hr1p
   .rcases mem_insert.mp h with h | h
    .rw [h]
     exact hr2p
    .rw [mem_singleton.mp h]
     exact hrlp
  have hm1 : r1 ∈ S0 ∪ ({r1, r2, rl} : Finset c8) :=
   mem_union_right _ (mem_insert_self _ _)
  have hm2 : r2 ∈ S0 ∪ ({r1, r2, rl} : Finset c8) :=
   mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
  have hml : rl ∈ S0 ∪ ({r1, r2, rl} : Finset c8) :=
   mem_union_right _ (mem_insert_of_mem
    (mem_insert_of_mem (mem_singleton_self _)))
  obtain ⟨hf1, hf2⟩ := fin {r1, r2, rl} hX (by
   intro p l hinc hne
   obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
   by_cases hj1 : j = h1
   .rw [hj1] at hv
    rcases hr1c (p, l) hv with h | h
    .exact g6 r1 hm1 h
    .exact g6 rl hml (hrlc (p, l) h)
   .by_cases hj2 : j = h2
    .rw [hj2] at hv
     rcases hr2c (p, l) hv with h | h
     .exact g6 r2 hm2 h
     .exact g6 rl hml (hrlc (p, l) h)
    .exact f0 subset_union_left (hS0cov j hjand hjtop hj1 hj2 (p, l) hv))
  have hX3 : ({r1, r2, rl} : Finset c8).card <= 3 := card_le_three
  omega
private lemma B7 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 h1 l2 h2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hl2 : (gateAt C l2).op = .and) (hh2 : (gateAt C h2).op = .and)
  (hh : h1 ≠ h2) (hl : l1 ≠ l2)
  (hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hd : 27 + l1 ∈ (gateAt C h1).inputs) (hb : s9 C l1 h1)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 obtain ⟨rl, hrlp, hrlc⟩ := N8 hm hr hl1 hh1 hp1 hb (i6 (bit := bit) hr hQuad t1)
 obtain ⟨R2, hR2c, ⟨c2, hcoh2⟩, hlim2, hcov2⟩ :=
  v5 hm hr hu2 hp2 hl2 hh2 (i6 (bit := bit) hr hQuad t2)
 rw [ite_eq_right e2] at hR2c
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad hrest
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN := t4 hl1 hl2 hl e1 e2
 have hEdge : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit ((S0 ∪ {rl}) ∪ R2) := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj1 : j = h1
  .rw [hj1] at hv
   exact g6 rl
    (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
    (hrlc (p, l) (P8 hr hh1 hd (d9 _ _ (d7 p l)) hv))
  .by_cases hj2 : j = h2
   .rw [hj2] at hv
    exact f0 subset_union_right
     (hcov2 (p, l) ⟨hv, λ h => (e2 h).elim⟩)
   .exact f0 (subset_union_left.trans subset_union_left)
     (hS0cov j hjand hjtop hj1 hj2 (p, l) hv)
 have hS1p : d5 C bit (S0 ∪ {rl}) := by
  intro r hr'
  rcases mem_union.mp hr' with h' | h'
  .exact hS0p r h'
  .rw [mem_singleton.mp h']
   exact hrlp
 have hU : l4 C bit ((S0 ∪ {rl}) ∪ R2) := by
  refine ⟨c2, ?_⟩
  intro r hr' hn
  rcases mem_union.mp hr' with h' | h'
  .exact hS1p r h'
  .exact hcoh2 r h' hn
 have hmc := y0 p0 l0 C bit hm hr hQuad _ hU hEdge
 have hcap := o4 p0 l0 _ hEdge
 rw [f3] at hcap
 have hq1 := card_union_le (a8 C bit (S0 ∪ {rl})) (a8 C bit R2)
 have hq2 := g5 (C := C) (bit := bit) (R := S0 ∪ {rl})
 have hq3 := g5 (C := C) (bit := bit) (R := R2)
 have hq4 := card_union_le S0 {rl}
 have hq5 : ({rl} : Finset c8).card = 1 := card_singleton rl
 have hq6 := card_union_le (S0 ∪ {rl}) R2
 change 63 <= C.gates.length
 omega
private lemma zau {l : List ℕ} {a b : ℕ} (hlen : l.length <= 2) (ha : a ∈ l) (hb : b ∈ l)
  (hab : a ≠ b) : ∀ w ∈ l, w = a \/ w = b := by
 intro w hw
 rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
 .simp at ha
 .simp at ha hb
  omega
 .simp at ha hb hw
  omega
 .simp only [List.length_cons] at hlen
  omega
private lemma E4 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hm : Monotone2 C) {g l1 l2 : ℕ}
  (hg : g < C.gates.length) (hgo : (gateAt C g).op = .or)
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and) (hl : l1 ≠ l2)
  (h1 : 27 + l1 ∈ (gateAt C g).inputs) (h2 : 27 + l2 ∈ (gateAt C g).inputs) :
  a5 C bit (27 + g) = ∅ := by
 apply eq_empty_iff_forall_notMem.mpr
 intro i hi
 obtain ⟨w, hw, hiw⟩ := (X6 hr hg hgo i).mp hi
 have hat : ∀ l, (gateAt C l).op = .and -> a5 C bit (27 + l) = ∅ := by
  intro l hl'
  simp [a5, z6 hr (e5 hl') hl']
 rcases zau (p8 hm hg) h1 h2 (by omega) w hw with h | h
 .rw [h, hat l1 hl1] at hiw
  exact notMem_empty _ hiw
 .rw [h, hat l2 hl2] at hiw
  exact notMem_empty _ hiw
private lemma N9 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and)
  (hc1 : InCone 27 C l1 h) (hl : l1 ≠ l2)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hb : s9 C l2 h)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 obtain ⟨r2, hr2p, hr2c⟩ := N8 hm hr hl2 hh hp2 hb hsq
 obtain ⟨P, hplan, hE⟩ := I1 hm hr hu hp1 hl1 hl2 hh hsq
 rw [ite_eq_right e1] at hplan
 obtain ⟨R, hRc, ⟨c, hcoh⟩, hlim, hcov⟩ := hplan
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad (h1 := h) (h2 := h)
  (λ g hg ht hg1 _ => hrest g hg ht hg1)
 have herase : ((i5 C).erase h).erase h = (i5 C).erase h :=
  erase_eq_of_notMem (notMem_erase _ _)
 rw [herase] at hS0c
 have hT : h ∈ i5 C := g3.mpr ⟨hh, t⟩
 have hcT := card_erase_add_one hT
 have hN := t4 hl1 hl2 hl e1 e2
 have hg1 : ∃ g1, g1 ∈ g8 C /\ 27 + l1 ∈ (gateAt C g1).inputs := by
  obtain ⟨g, hg, hglt, hgm⟩ := M2 hr h l1 hc1
  have hgo : (gateAt C g).op = .or := by
   rcases p7 hm hglt with ha | ho
   .exfalso
    rcases hg with hg | hg
    .rw [hg] at hgm
     have hreach := hb (27 + l1) hgm
     rw [f5 hr] at hreach
     obtain ⟨j, _, hj, hcase⟩ := hreach
     have hjl : j = l1 := by omega
     rw [hjl] at hcase
     rcases hcase with h' | ⟨h', _⟩
     .exact hl h'.symm
     .rw [hl1] at h'
      cases h'
    .rcases hu g ha hg with h' | h'
     .rw [h'] at hgm
      have hlt := hr l1 (e5 hl1) (27 + l1) hgm
      omega
     .rw [h'] at hgm
      exact hp2 l1 hl1 ((k5 hr l1 l2).mpr
       ⟨e5 hl2, 27 + l1, hgm, Nat.le_add_right 27 l1, inl (by omega)⟩)
   .exact ho
  exact ⟨g, mem_filter.mpr ⟨mem_range.mpr hglt, hgo, l1, hl1, hgm, e1⟩, hgm⟩
 have hg2 : ∃ g2, g2 ∈ g8 C /\ 27 + l2 ∈ (gateAt C g2).inputs := by
  have hc1' := hc1
  rw [k5 hr] at hc1'
  obtain ⟨_, w, hw, hnw, hcase⟩ := hc1'
  have hw2 := hb w hw
  rcases w5 hr w l2 hw2 with hwl | ⟨g, hglt, hgo, _, hgm⟩
  .exfalso
   rcases hcase with h' | h'
   .exact hl (by omega)
   .have hwl' : w - 27 = l2 := by omega
    rw [hwl'] at h'
    exact hp2 l1 hl1 h'
  .exact ⟨g, mem_filter.mpr ⟨mem_range.mpr hglt, hgo, l2, hl2, hgm, e2⟩, hgm⟩
 have hEdge : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit ((S0 ∪ {r2}) ∪ R) := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj : j = h
  .rw [hj] at hv
   rcases hE (p, l) hv with hP | h2 | h3
   .exact f0 subset_union_right (hcov (p, l) hP)
   .exact g6 r2
     (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))
     (hr2c (p, l) h2)
   .exact (e1 h3.1).elim
  .exact f0 (subset_union_left.trans subset_union_left)
    (hS0cov j hjand hjtop hj hj (p, l) hv)
 have hS1p : d5 C bit (S0 ∪ {r2}) := by
  intro r hr'
  rcases mem_union.mp hr' with h' | h'
  .exact hS0p r h'
  .rw [mem_singleton.mp h']
   exact hr2p
 have hU : l4 C bit ((S0 ∪ {r2}) ∪ R) := by
  refine ⟨c, ?_⟩
  intro r hr' hn
  rcases mem_union.mp hr' with h' | h'
  .exact hS1p r h'
  .exact hcoh r h' hn
 have hmc := y0 p0 l0 C bit hm hr hQuad _ hU hEdge
 have hcap := o4 p0 l0 _ hEdge
 rw [f3] at hcap
 have hq1 := card_union_le (a8 C bit (S0 ∪ {r2})) (a8 C bit R)
 have hq2 := g5 (C := C) (bit := bit) (R := S0 ∪ {r2})
 have hq3 := g5 (C := C) (bit := bit) (R := R)
 have hq4 := card_union_le S0 {r2}
 have hq5 : ({r2} : Finset c8).card = 1 := card_singleton r2
 have hq6 := card_union_le (S0 ∪ {r2}) R
 obtain ⟨g1, hg1R, hg1m⟩ := hg1
 obtain ⟨g2, hg2R, hg2m⟩ := hg2
 have hrho1 : 1 <= (g8 C).card := card_pos.mpr ⟨g1, hg1R⟩
 change 63 <= C.gates.length
 rcases hlim with hk4 | ⟨_, hk5⟩ | ⟨hP, j, hj⟩
 .omega
 .omega
 .by_cases hrho2 : 2 <= (g8 C).card
  .omega
  .have hjr : j ∉ g8 C := by
    intro hjR
    have hjg : j = g1 := by
     by_contra hne'
     exact hrho2 (one_lt_card.mpr ⟨j, hjR, g1, hg1R, hne'⟩)
    have hgg : g2 = g1 := by
     by_contra hne'
     exact hrho2 (one_lt_card.mpr ⟨g2, hg2R, g1, hg1R, hne'⟩)
    rw [hgg] at hg2m
    have hg1lt := mem_range.mp (mem_filter.mp hg1R).1
    have hg1o := (mem_filter.mp hg1R).2.1
    have hempty := E4 (bit := bit) hr hm hg1lt hg1o hl1 hl2 hl hg1m hg2m
    have hne := hj.2.2.1
    rw [hjg, hempty] at hne
    exact Finset.not_nonempty_empty hne
   have hPU : d5 C bit ((S0 ∪ {r2}) ∪ R) := λ r hr' =>
    (mem_union.mp hr').elim (hS1p r) (hP r)
   have hms := X8 p0 l0 C bit hm hr hQuad _ hPU hEdge hj hjr
   omega
private lemma T2 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  (R : Finset c8) (F : Finset ℕ)
  (hF : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   g ∉ i0 C bit R) :
  (k4 C).card + (j6 C).card + (i0 C bit R).card + F.card <= C.gates.length := by
 classical
 have hd₁ : Disjoint (k4 C) (j6 C) := by
  rw [disjoint_left]
  intro j hj ht
  have hand := (mem_filter.mp hj).2
  have hor := (mem_filter.mp ht).2.1
  rw [hand] at hor
  cases hor
 have hd₂ : Disjoint (k4 C ∪ j6 C) (i0 C bit R) := by
  rw [disjoint_left]
  intro j hj hb
  obtain ⟨_, ho, hn, _⟩ := t3 hb
  rcases mem_union.mp hj with hj | hj
  .rw [(mem_filter.mp hj).2] at ho
   cases ho
  .rw [z8 hr hs hj] at hn
   exact Finset.not_nonempty_empty hn
 have hd₃ : Disjoint (k4 C ∪ j6 C ∪ i0 C bit R) F := by
  rw [disjoint_left]
  intro j hj hjF
  obtain ⟨_, hjo, hjt, hjr⟩ := hF j hjF
  rcases mem_union.mp hj with hj | hj
  .rcases mem_union.mp hj with hj | hj
   .rw [(mem_filter.mp hj).2] at hjo
    cases hjo
   .exact hjt hj
  .exact hjr hj
 have hsub : k4 C ∪ j6 C ∪ i0 C bit R ∪ F ⊆ range C.gates.length := by
  intro j hj
  rcases mem_union.mp hj with hj | hj
  .rcases mem_union.mp hj with hj | hj
   .rcases mem_union.mp hj with hj | hj
    .exact (mem_filter.mp hj).1
    .exact (mem_filter.mp hj).1
   .exact mem_range.mpr (t3 hj).1
  .exact mem_range.mpr (hF j hj).1
 have hle := card_le_card hsub
 rw [card_union_of_disjoint hd₃, card_union_of_disjoint hd₂,
  card_union_of_disjoint hd₁, card_range] at hle
 exact hle
private lemma F1 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  (U : Finset c8) (hcoh : l4 C bit U)
  (hcov : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit U)
  (F : Finset ℕ)
  (hF : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   g ∉ i0 C bit U) :
  (k4 C).card + (i5 C).card + 50 + F.card <= C.gates.length + U.card := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 have hcap := o4 p0 l0 U hcov
 have hTop := F8 hm hr (i5 C) (λ j hj => g3.mp hj)
 have hEcost := K3 hm hr U hcoh
 have hG := T2 (bit := bit) hr houtQ U F hF
 omega
private def n4 (C : Circuit) (bit : Bool) (g : ℕ) : Prop :=
 g < C.gates.length /\ (gateAt C g).op = .or /\ (a5 C bit (27 + g)).Nonempty /\
  ∀ d : Fin 27, ¬ a5 C bit (27 + g) ⊆ e8 d
private lemma m9 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  {U : Finset c8} (hp : d5 C bit U) {g : ℕ} (hg : n4 C bit g) :
  g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\ g ∉ i0 C bit U := by
 classical
 refine ⟨hg.1, hg.2.1, ?_, ?_⟩
 .intro ht
  have he := z8 hr hs ht
  exact Finset.not_nonempty_empty (he ▸ hg.2.2.1)
 .intro hroot
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hroot
  have hc1 := (mem_filter.mp hc).1
  simp only [f6, mem_filter, mem_range] at hc1
  obtain ⟨w, hw, hwg⟩ := hc1.2.2.2
  obtain ⟨r, hr', rfl⟩ := mem_image.mp hw
  obtain ⟨hrU, heq⟩ := mem_filter.mp hr'
  exact hg.2.2.2 r.1 ((j9 hr hwg).trans (hp r hrU))
open Classical in
private noncomputable def i8 (C : Circuit) (bit : Bool) (c : Fin 27) (W : Finset ℕ) :
  Finset ℕ :=
 (f6 C bit c W).filter λ g => ¬ a5 C bit (27 + g) ⊆ e8 c
private lemma X9 {C : Circuit} {bit : Bool} {c : Fin 27} (hMono : Monotone2 C)
  (hRB : ReadsBack 27 C) :
  ∀ k : ℕ, ∀ W : Finset ℕ, (i8 C bit c W).card = k ->
   ∃ Z : Finset ℕ, (∀ z ∈ Z, a5 C bit z ⊆ e8 c) /\ Z.card <= W.card + k /\
    W.biUnion (b7 C bit c) ⊆ Z.biUnion (b7 C bit c) := by
 classical
 intro k
 induction k using Nat.strong_induction_on with
 | ind k ih =>
  intro W hk
  by_cases hne : (i8 C bit c W).Nonempty
  .set M := i8 C bit c W
   set m := M.max' hne
   have hmM : m ∈ M := max'_mem M hne
   have hmB : m ∈ f6 C bit c W := (mem_filter.mp hmM).1
   have hmnp : ¬ a5 C bit (27 + m) ⊆ e8 c := (mem_filter.mp hmM).2
   have hm_props : m < C.gates.length /\ (gateAt C m).op = .or /\
     2 <= (b7 C bit c (27 + m)).card /\ ∃ w ∈ W, OrReaches 27 C w m := by
    simpa [f6, mem_filter, mem_range] using hmB
   have hmax_unique : ∀ w ∈ W, OrReaches 27 C w m -> w = 27 + m := by
    intro w hw hwm
    have hle := u8 hRB w m hwm
    rw [f5 hRB] at hwm
    rcases hwm with ⟨j, hj, hwj, hcase⟩
    by_contra hne_w
    have hmj : m ≠ j := λ h => hne_w (by omega)
    rcases hcase with hEq | ⟨hjop, u, hu, hug⟩
    .exact hmj hEq
    .have hjm : OrReaches 27 C (27 + j) m :=
      (f5 hRB (27 + j) m).mpr ⟨j, hj, rfl, inr ⟨hjop, u, hu, hug⟩⟩
     have hjM : j ∈ M := by
      refine mem_filter.mpr ⟨?_, ?_⟩
      .simp only [f6, mem_filter, mem_range]
       refine ⟨hj, hjop, ?_, 27 + j, ?_, j7 hRB hj⟩
       .exact le_trans hm_props.2.2.1 (card_le_card (I2 hRB hjm))
       .rw [<- hwj]
        exact hw
      .intro hpure
       exact hmnp ((j9 hRB hjm).trans hpure)
     have hjle : j <= m := le_max' M j hjM
     omega
   have hnmW : 27 + m ∈ W := by
    rcases hm_props.2.2.2 with ⟨w, hw, hwm⟩
    rwa [hmax_unique w hw hwm] at hw
   have hsubB := S9 (bit := bit) (c := c) hRB hm_props.1 hm_props.2.1
    (Finset.Subset.refl (gateAt C m).inputs.toFinset) hnmW hmax_unique
   have hsub : i8 C bit c ((gateAt C m).inputs.toFinset ∪ W.erase (27 + m)) ⊆
     M.erase m := by
    intro g hg
    have hg' := mem_filter.mp hg
    have hge := mem_erase.mp (hsubB hg'.1)
    exact mem_erase.mpr ⟨hge.1, mem_filter.mpr ⟨hge.2, hg'.2⟩⟩
   have hMerase : (M.erase m).card + 1 = k := by
    rw [card_erase_add_one hmM, hk]
   have hlt : (i8 C bit c
     ((gateAt C m).inputs.toFinset ∪ W.erase (27 + m))).card < k := by
    have := card_le_card hsub
    omega
   have hcs := card_le_card hsub
   obtain ⟨Z, hZp, hZc, hZl⟩ := ih _ hlt _ rfl
   refine ⟨Z, hZp, ?_, ?_⟩
   .have h1 := card_union_le (gateAt C m).inputs.toFinset (W.erase (27 + m))
    have h2 : (gateAt C m).inputs.toFinset.card <= (gateAt C m).inputs.length :=
     List.toFinset_card_le _
    have h3 : (gateAt C m).inputs.length <= 2 := p8 hMono hm_props.1
    have h4 : (W.erase (27 + m)).card + 1 = W.card := card_erase_add_one hnmW
    omega
   .intro u hu
    apply hZl
    rw [mem_biUnion] at hu ⊢
    rcases hu with ⟨w, hw, huw⟩
    by_cases hwm : w = 27 + m
    .rw [hwm] at huw
     rcases (N6 hRB hm_props.1 hm_props.2.1 u).mp huw with ⟨v, hv, huv⟩
     exact ⟨v, mem_union_left _ (List.mem_toFinset.mpr hv), huv⟩
    .exact ⟨w, mem_union_right _ (mem_erase.mpr ⟨hwm, hw⟩), huw⟩
  .rw [not_nonempty_iff_eq_empty] at hne
   have hle1 : ∀ w ∈ W, ¬ a5 C bit w ⊆ e8 c -> (b7 C bit c w).card <= 1 := by
    intro w hw hnp
    by_contra hgt
    push Not at hgt
    have hge2 : 2 <= (b7 C bit c w).card := hgt
    by_cases hlt : w < 27
    .have hle := z7 (C := C) (bit := bit) (c := c) (w := w) hlt
     omega
    .by_cases hge : 27 + C.gates.length <= w
     .rw [N7 hRB hge, card_empty] at hge2
      omega
     .have hwEq : w = 27 + (w - 27) := by omega
      have hj : w - 27 < C.gates.length := by omega
      rw [hwEq] at hge2 hw hnp
      rcases p7 hMono hj with hop | hop
      .rw [G8 hRB hj hop, card_empty] at hge2
       omega
      .have hjM : w - 27 ∈ i8 C bit c W := by
        refine mem_filter.mpr ⟨?_, hnp⟩
        simp only [f6, mem_filter, mem_range]
        exact ⟨hj, hop, hge2, 27 + (w - 27), hw, j7 hRB hj⟩
       rw [hne] at hjM
       simp at hjM
   let f : ℕ -> ℕ := λ w =>
    if a5 C bit w ⊆ e8 c then w
    else if h : (b7 C bit c w).Nonempty then h.choose.val
    else 27 + C.gates.length
   refine ⟨W.image f, ?_, card_image_le.trans (Nat.le_add_right _ _), ?_⟩
   .intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    by_cases hp : a5 C bit w ⊆ e8 c
    .have hfw : f w = w := by simp [f, hp]
     rw [hfw]
     exact hp
    .by_cases hl : (b7 C bit c w).Nonempty
     .have hmem := hl.choose_spec
      have hact : j3 bit hl.choose :=
       c5 _ (mem_inter.mp hmem).1
      have hfw : f w = hl.choose.val := by simp [f, hp, hl]
      rw [hfw, v4 hact]
      intro x hx
      rw [mem_singleton.mp hx]
      exact (mem_inter.mp hmem).2
     .have hfw : f w = 27 + C.gates.length := by simp [f, hp, hl]
      rw [hfw]
      intro x hx
      simp [a5, B3 hRB (Nat.le_refl _)] at hx
   .intro u hu
    rw [mem_biUnion] at hu ⊢
    rcases hu with ⟨w, hw, huw⟩
    refine ⟨f w, mem_image.mpr ⟨w, hw, rfl⟩, ?_⟩
    by_cases hp : a5 C bit w ⊆ e8 c
    .have hfw : f w = w := by simp [f, hp]
     rw [hfw]
     exact huw
    .have hl : (b7 C bit c w).Nonempty := ⟨u, huw⟩
     have hmem := hl.choose_spec
     have hfw : f w = hl.choose.val := by simp [f, hp, hl]
     have hone := hle1 w hw hp
     have hu_eq : u = hl.choose := card_le_one.mp hone u huw _ hmem
     have hact : j3 bit hl.choose :=
      c5 _ (mem_inter.mp hmem).1
     rw [hfw, hu_eq]
     refine mem_inter.mpr ⟨?_, (mem_inter.mp hmem).2⟩
     rw [v4 hact]
     exact mem_singleton_self _
private lemma t8 {C : Circuit} {bit : Bool}
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {w : ℕ} {i k : Fin 27}
  (hi : i ∈ a5 C bit w) (hk : k ∈ a5 C bit w) (hik : e9 i k) :
  ∃ j, 27 + j = w /\ n4 C bit j := by
 have hn : ¬ w < 27 := by
  intro hl
  have hh : orIn 27 C w = {⟨w, hl⟩} := B0 ⟨w, hl⟩
  have hi' := (mem_filter.mp hi).1
  have hk' := (mem_filter.mp hk).1
  rw [hh, mem_singleton] at hi' hk'
  exact o5 i ((hk'.trans hi'.symm) ▸ hik)
 have hu : w < 27 + C.gates.length := by
  by_contra h
  have hi' := (mem_filter.mp hi).1
  rw [B3 hr (by omega)] at hi'
  exact notMem_empty _ hi'
 have he : 27 + (w - 27) = w := by omega
 have hj : w - 27 < C.gates.length := by omega
 rcases p7 hm hj with h | h
 .have hi' := (mem_filter.mp hi).1
  rw [<- he, z6 hr hj h] at hi'
  exact (notMem_empty _ hi').elim
 .have hi2 : i ∈ a5 C bit (27 + (w - 27)) := by
   rw [he]
   exact hi
  have hk2 : k ∈ a5 C bit (27 + (w - 27)) := by
   rw [he]
   exact hk
  exact ⟨w - 27, he, hj, h, ⟨i, hi2⟩, λ d hsub =>
   n5 (e7.mp (hsub hi2)) (e7.mp (hsub hk2)) hik⟩
private lemma y5 {C : Circuit} {bit : Bool} {u v : Fin 27} {w w' : ℕ}
  (huv : e9 u v) (hv : v ∈ a5 C bit w) (hu : u ∈ a5 C bit w') :
  (a8 C bit {(u, w), (v, w')}).card <= 7 := by
 classical
 have h1 : (d0 u (b7 C bit u w)).card <= 4 :=
  card_image_le.trans ((card_le_card inter_subset_right).trans (B8 u))
 have h2 : (d0 v (b7 C bit v w')).card <= 4 :=
  card_image_le.trans ((card_le_card inter_subset_right).trans (B8 v))
 have hvl : v ∈ b7 C bit u w := mem_inter.mpr ⟨hv, e7.mpr huv⟩
 have hul : u ∈ b7 C bit v w' := mem_inter.mpr ⟨hu, e7.mpr (h9 huv)⟩
 have hex : ∃ e0 : Ed, e0 ∈ d0 u (b7 C bit u w) /\ e0 ∈ d0 v (b7 C bit v w') := by
  obtain ⟨P, L, _, hcase⟩ := m8.mp huv
  rcases hcase with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  .subst hu'
   subst hv'
   exact ⟨(P, L), q5 (e := (P, L)) hvl, r5 (e := (P, L)) hul⟩
  .subst hu'
   subst hv'
   exact ⟨(P, L), r5 (e := (P, L)) hvl, q5 (e := (P, L)) hul⟩
 obtain ⟨e0, he1, he2⟩ := hex
 rw [j4, e6]
 show (d0 u (b7 C bit u w) ∪ d0 v (b7 C bit v w')).card <= 7
 have h3 := card_union_add_card_inter (d0 u (b7 C bit u w))
  (d0 v (b7 C bit v w'))
 have h4 : 0 < (d0 u (b7 C bit u w) ∩ d0 v (b7 C bit v w')).card :=
  card_pos.mpr ⟨e0, mem_inter.mpr ⟨he1, he2⟩⟩
 omega
private def K4 (C : Circuit) (bit : Bool) (J : ℕ -> Prop) (Q : Ed -> Prop) : Prop :=
 (∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) \/
 (∃ (c : Fin 27) (w w' : ℕ), a5 C bit w ∩ a5 C bit w' ⊆ e8 c /\
  (∀ e, Q e -> e ∈ d0 c (b7 C bit c w)) /\ (∀ e, Q e -> e ∈ d0 c (b7 C bit c w'))) \/
 (∃ r s : c8, a5 C bit r.2 ⊆ e8 r.1 /\ a5 C bit s.2 ⊆ e8 s.1 /\
  (∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ e ∈ d0 s.1 (b7 C bit s.1 s.2)) /\
  (a8 C bit {r, s}).card <= 7 /\ ∃ j, n4 C bit j /\ J j)
private def Jw (a b y : ℕ) (j : ℕ) : Prop := 27 + j = a \/ 27 + j = b \/ 27 + j = y
private lemma v8 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop} (r : c8)
  (hp : a5 C bit r.2 ⊆ e8 r.1)
  (h : ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) : K4 C bit J Q :=
 inl ⟨r, hp, h⟩
private lemma J0 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop}
  (hr : ReadsBack 27 C) (h : ∀ e, ¬ Q e) : K4 C bit J Q := by
 refine inl ⟨(0, 27 + C.gates.length), ?_, λ e he => (h e he).elim⟩
 intro i hi
 simp [a5, B3 hr (Nat.le_refl _)] at hi
private lemma zaf {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop}
  (c : Fin 27) (w w' : ℕ) (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 c)
  (h1 : ∀ e, Q e -> e ∈ d0 c (b7 C bit c w))
  (h2 : ∀ e, Q e -> e ∈ d0 c (b7 C bit c w')) : K4 C bit J Q :=
 inr (inl ⟨c, w, w', hsub, h1, h2⟩)
private lemma Y0 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop} (r s : c8)
  (hr : a5 C bit r.2 ⊆ e8 r.1) (hs : a5 C bit s.2 ⊆ e8 s.1)
  (h : ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ e ∈ d0 s.1 (b7 C bit s.1 s.2))
  (hcard : (a8 C bit {r, s}).card <= 7)
  (hj : ∃ j, n4 C bit j /\ J j) : K4 C bit J Q :=
 inr (inr ⟨r, s, hr, hs, h, hcard, hj⟩)
private lemma J2 {C : Circuit} {bit : Bool} {J J' : ℕ -> Prop} {P Q : Ed -> Prop}
  (h : K4 C bit J Q) (hJ : ∀ j, J j -> J' j) (hPQ : ∀ e, P e -> Q e) : K4 C bit J' P := by
 rcases h with ⟨r, hp, hc⟩ | ⟨c, w, w', hsub, h1, h2⟩ | ⟨r, s, hr, hs, hc, hcard, j, hjI, hjJ⟩
 .exact inl ⟨r, hp, λ e he => hc e (hPQ e he)⟩
 .exact inr (inl ⟨c, w, w', hsub, λ e he => h1 e (hPQ e he),
   λ e he => h2 e (hPQ e he)⟩)
 .exact inr (inr ⟨r, s, hr, hs, λ e he => hc e (hPQ e he), hcard, j, hjI, hJ j hjJ⟩)
private lemma P9 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hy : 1 < (a5 C bit y).card) :
  K4 C bit (Jw a b y) (λ e =>
   m6 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e) := by
 by_cases hE' : (a5 C bit a ∩ a5 C bit y).Nonempty
 .obtain ⟨p, hp⟩ := hE'
  have hp' := mem_inter.mp hp
  by_cases hDn : (a5 C bit a ∩ a5 C bit b).Nonempty
  .obtain ⟨q, hq⟩ := hDn
   have hq' := mem_inter.mp hq
   have heqD := c6 hq (f9 hD hy)
   have hyq := g7 hD hq
   by_cases hb1 : (a5 C bit b).card <= 1
   .have hB := c6 hq'.2 hb1
    apply v8 (q, y) hyq
    rintro e (he | he)
    .exact c9 heqD hD (Finset.Subset.refl _) he
    .exact d4 hB hE inter_subset_right he
   .have hAp := c6 hp (f9 hE (by omega))
    apply Y0 (q, y) (p, b) hyq (g7 hE hp)
    .rintro e (he | he)
     .exact inl (c9 heqD hD (Finset.Subset.refl _) he)
     .exact inr (c9 hAp hE (Finset.Subset.refl _) he)
    .exact y5 (hD q hq p hp'.2) hp'.2 hq'.2
    .obtain ⟨j, hj, hjI⟩ := t8 hm hr hq'.1 hp'.1 (hD q hq p hp'.2)
     exact ⟨j, hjI, inl hj⟩
  .by_cases hBn : (a5 C bit b).Nonempty
   .obtain ⟨l, hl⟩ := hBn
    by_cases hb1 : (a5 C bit b).card <= 1
    .have hB := c6 hl hb1
     apply zaf l y a
     .intro u hu
      have hu' := mem_inter.mp hu
      exact g7 hE.symm hl (mem_inter.mpr ⟨hu'.2, hu'.1⟩)
     .rintro e (he | he)
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
      .exact d4 hB hE inter_subset_right he
     .rintro e (he | he)
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
      .exact d4 hB hE inter_subset_left he
    .have hAp := c6 hp (f9 hE (by omega))
     apply v8 (p, b) (g7 hE hp)
     rintro e (he | he)
     .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
     .exact c9 hAp hE (Finset.Subset.refl _) he
   .apply J0 hr
    rintro e (he | he)
    .exact c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)
    .exact c7 e (not_nonempty_iff_eq_empty.mp hBn ▸ he.2)
 .by_cases hDn : (a5 C bit a ∩ a5 C bit b).Nonempty
  .obtain ⟨q, hq⟩ := hDn
   have heqD := c6 hq (f9 hD hy)
   apply v8 (q, y) (g7 hD hq)
   rintro e (he | he)
   .exact c9 heqD hD (Finset.Subset.refl _) he
   .exact (c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)).elim
  .apply J0 hr
   rintro e (he | he)
   .exact c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)
   .exact c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)
private lemma Y1 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a)) :
  K4 C bit (Jw a b y) (λ e =>
   m6 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e \/
   m6 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) e) := by
 by_cases hYn : (a5 C bit y).Nonempty
 .obtain ⟨c, hc⟩ := hYn
  by_cases hy1 : (a5 C bit y).card <= 1
  .have hY := c6 hc hy1
   have hsmall : ∀ U : Finset (Fin 27), (U ∩ a5 C bit y).card <= 1 := λ U =>
    (card_le_card inter_subset_right).trans hy1
   by_cases hcA : c ∈ a5 C bit a
   .have hcB : c ∉ a5 C bit b := λ h =>
     o5 _ (hE _ (mem_inter.mpr ⟨hcA, hc⟩) _ h)
    apply v8 (c, b) (g7 hE (mem_inter.mpr ⟨hcA, hc⟩))
    rintro e (he | he | he)
    .exact d4 hY hD inter_subset_right he
    .exact c9
      (c6 (mem_inter.mpr ⟨hcA, hc⟩) (hsmall _)) hE
      (Finset.Subset.refl _) he
    .exfalso
     have hzero : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hY, hcB]
     exact c7 e (hzero ▸ he.1)
   .have hzeroA : a5 C bit a ∩ a5 C bit y = ∅ := by simp [hY, hcA]
    by_cases hcB : c ∈ a5 C bit b
    .apply v8 (c, a) (g7 hF (mem_inter.mpr ⟨hcB, hc⟩))
     rintro e (he | he | he)
     .exact d4 hY hD inter_subset_left he
     .exact (c7 e (hzeroA ▸ he.1)).elim
     .exact c9
       (c6 (mem_inter.mpr ⟨hcB, hc⟩) (hsmall _)) hF
       (Finset.Subset.refl _) he
    .have hzeroB : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hY, hcB]
     apply zaf c a b (g7 hD.symm hc)
     .rintro e (he | he | he)
      .exact d4 hY hD inter_subset_left he
      .exact (c7 e (hzeroA ▸ he.1)).elim
      .exact (c7 e (hzeroB ▸ he.1)).elim
     .rintro e (he | he | he)
      .exact d4 hY hD inter_subset_right he
      .exact (c7 e (hzeroA ▸ he.1)).elim
      .exact (c7 e (hzeroB ▸ he.1)).elim
  .have hy : 1 < (a5 C bit y).card := Nat.lt_of_not_ge hy1
   by_cases hF' : (a5 C bit b ∩ a5 C bit y).Nonempty
   .by_cases hE' : (a5 C bit a ∩ a5 C bit y).Nonempty
    .obtain ⟨p, hp⟩ := hE'
     obtain ⟨l, hl⟩ := hF'
     have hp' := mem_inter.mp hp
     have hl' := mem_inter.mp hl
     have hpl := hE _ hp _ hl'.1
     have hD0 : a5 C bit a ∩ a5 C bit b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact n5 (hD _ hq _ hp'.2) (hD _ hq _ hl'.2) hpl
     have hrE {u v : ℕ} {s t : Fin 27}
       (he : f4 (a5 C bit u ∩ a5 C bit y) (a5 C bit v))
       (hs : s ∈ a5 C bit u ∩ a5 C bit y) (ht : t ∈ a5 C bit v)
       (e : Ed) (h : m6 (a5 C bit u ∩ a5 C bit y) (a5 C bit v) e) :
       e ∈ d0 s (b7 C bit s v) \/ e ∈ d0 t (b7 C bit t u) := by
      by_cases hcard : (a5 C bit v).card <= 1
      .exact inr (d4 (c6 ht hcard) he
        inter_subset_left h)
      .exact inl (c9
        (c6 hs (f9 he (by omega)))
        he (Finset.Subset.refl _) h)
     apply Y0 (p, b) (l, a) (g7 hE hp) (g7 hF hl)
     .rintro e (he | he | he)
      .exact (c7 e (hD0 ▸ he.1)).elim
      .exact hrE hE hp hl'.1 e he
      .exact (hrE hF hl hp'.1 e he).symm
     .exact y5 hpl hl'.1 hp'.1
     .obtain ⟨j, hj, hjI⟩ := t8 hm hr hp'.2 hl'.2 hpl
      exact ⟨j, hjI, inr (inr hj)⟩
    .have hD' : f4 (a5 C bit b ∩ a5 C bit a) (a5 C bit y) := by
      rw [inter_comm]
      exact hD
     apply J2 (P9 hm hr hD' hF hy)
     .intro j hj
      rcases hj with h | h | h
      .exact inr (inl h)
      .exact inl h
      .exact inr (inr h)
     .rintro e (he | he | he)
      .left
       rw [inter_comm]
       exact he
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)).elim
      .exact inr he
   .apply J2 (P9 hm hr hD hE hy) (λ j hj => hj)
    rintro e (he | he | he)
    .exact inl he
    .exact inr he
    .exact (c7 e (not_nonempty_iff_eq_empty.mp hF' ▸ he.1)).elim
 .apply J0 hr
  have he0 := not_nonempty_iff_eq_empty.mp hYn
  rintro e (h | h | h)
  .exact c7 e (he0 ▸ h.2)
  .exact c7 e (by simpa [he0] using h.1)
  .exact c7 e (by simpa [he0] using h.1)
private lemma Z9 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b) /\
    d8 (a7 Q ++ [bit]) (a5 C bit y))) :
  K4 C bit (Jw a b y) (λ e => a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
   a6 e (a5 C bit y)) := by
 by_cases hYf : (26 : Fin 27) ∈ a5 C bit y
 .have hab : f4 (a5 C bit a) (a5 C bit b) :=
   i4 c5 c5 (λ Q hQ ha hb =>
    hs Q hQ ⟨ha, hb, k9 (b9 Q) hYf⟩)
  obtain ⟨r, hrp, hrc⟩ := k6 hr hab
  exact v8 r hrp (λ e he => hrc e he.1 he.2.1)
 .by_cases hAf : (26 : Fin 27) ∈ a5 C bit a
  .have hby : f4 (a5 C bit b) (a5 C bit y) :=
    i4 c5 c5 (λ Q hQ hb hy =>
     hs Q hQ ⟨k9 (b9 Q) hAf, hb, hy⟩)
   obtain ⟨r, hrp, hrc⟩ := k6 hr hby
   exact v8 r hrp (λ e he => hrc e he.2.1 he.2.2)
  .by_cases hBf : (26 : Fin 27) ∈ a5 C bit b
   .have hay : f4 (a5 C bit a) (a5 C bit y) :=
     i4 c5 c5 (λ Q hQ ha hy =>
      hs Q hQ ⟨ha, k9 (b9 Q) hBf, hy⟩)
    obtain ⟨r, hrp, hrc⟩ := k6 hr hay
    exact v8 r hrp (λ e he => hrc e he.1 he.2.2)
   .have hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hab hy
     exact hs Q hQ ⟨j0 inter_subset_left hab,
      j0 inter_subset_right hab, hy⟩
    have hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hay hb
     exact hs Q hQ ⟨j0 inter_subset_left hay, hb,
      j0 inter_subset_right hay⟩
    have hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hby ha
     exact hs Q hQ ⟨ha, j0 inter_subset_left hby,
      j0 inter_subset_right hby⟩
    apply J2 (Y1 hm hr hD hE hF) (λ j hj => hj)
    rintro e ⟨ha, hb, hy⟩
    rcases n9 hAf hBf hYf ha hb hy with h | h | h
    .exact inl h
    .exact inr (inl h)
    .exact inr (inr h)
private lemma I4 {C : Circuit} {bit : Bool} {lo hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hc : InCone 27 C lo hi)
  (hd : 27 + lo ∈ (gateAt C hi).inputs) (hnb : ¬ s9 C lo hi)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  K4 C bit (λ j => ∀ l, 27 + l ∈ (gateAt C j).inputs -> InCone 27 C l hi)
   (λ e => a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi)) := by
 rcases n8 hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
 .rw [hz] at hd
  simp at hd
 .have hdir : x = 27 + lo \/ y = 27 + lo := by
   by_contra hcon
   have hcon' := not_or.mp hcon
   have hall := (hxy (λ w => w ≠ 27 + lo)).mpr hcon'
   exact hall (27 + lo) hd rfl
  have hnb' : ¬ (OrReaches 27 C x lo /\ OrReaches 27 C y lo) := λ h =>
   hnb ((hxy (λ w => OrReaches 27 C w lo)).mpr h)
  have hself : OrReaches 27 C (27 + lo) lo := j7 hr (e5 hlo)
  have key : ∃ y', y' ∈ (gateAt C hi).inputs /\ ¬ OrReaches 27 C y' lo /\
    ∀ s : List Bool, s.length = 26 ->
     (a9 C (s ++ [bit]) (27 + hi) ↔
      a9 C (s ++ [bit]) (27 + lo) /\ a9 C (s ++ [bit]) y') := by
   rcases hdir with h | h
   .refine ⟨y, hy, λ hry => hnb' ⟨?_, hry⟩, λ s hlen => ?_⟩
    .rw [h]
     exact hself
    .rw [g9 hr hhi (d9 _ _ hlen), hxy, h]
   .refine ⟨x, hx, λ hrx => hnb' ⟨hrx, ?_⟩, λ s hlen => ?_⟩
    .rw [h]
     exact hself
    .rw [g9 hr hhi (d9 _ _ hlen), hxy, h]
     exact and_comm
  obtain ⟨y', hy'm, hy'n, hcalc⟩ := key
  have hyY : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) y' ↔ d8 (s ++ [bit]) (a5 C bit y')) := by
   intro s hlen
   rw [w6 hm hr hu hlo hhi hy'm hlen]
   exact or_iff_left_of_imp (λ h => (hy'n h.1).elim)
  rcases n8 hm hlo with hz | ⟨a, b, ha, hb, hab⟩
  .apply J0 hr
   intro e he
   have hlo_true : ∀ s : List Bool, s.length = 26 -> a9 C (s ++ [bit]) (27 + lo) := by
    intro s hlen
    apply (g9 hr hlo (d9 _ _ hlen)).mpr
    simp [hz]
   have h1 := ((hcalc _ (d7 e.1 e.2)).mp he).2
   obtain ⟨i, him, _⟩ := (hyY _ (d7 e.1 e.2)).mp h1
   obtain ⟨Q, hQ, hqi⟩ := n7 him
   exact hs Q hQ ((hcalc _ (b9 Q)).mpr
    ⟨hlo_true _ (b9 Q), (hyY _ (b9 Q)).mpr ⟨i, him, hqi⟩⟩)
  .have hlow : ∀ s : List Bool, s.length = 26 ->
     (a9 C (s ++ [bit]) (27 + lo) ↔
      d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b)) := by
    intro s hlen
    rw [g9 hr hlo (d9 _ _ hlen), hab,
     o1 hm hr hlo hp ha hlen, o1 hm hr hlo hp hb hlen]
   have hcore := Z9 (bit := bit) (a := a) (b := b) (y := y') hm hr
    (by
     intro Q hQ hq
     exact hs Q hQ ((hcalc _ (b9 Q)).mpr
      ⟨(hlow _ (b9 Q)).mpr ⟨hq.1, hq.2.1⟩,
       (hyY _ (b9 Q)).mpr hq.2.2⟩))
   apply J2 hcore
   .intro j hjw l hlj
    have hjlt : j < C.gates.length := by
     by_contra hge
     have hdef : gateAt C j = ⟨GateOp.or, []⟩ := by
      unfold gateAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
     rw [hdef] at hlj
     simp at hlj
    have hlin : InCone 27 C l j := (k5 hr l j).mpr
     ⟨hjlt, 27 + l, hlj, Nat.le_add_right 27 l, inl (by omega)⟩
    rcases hjw with h | h | h
    .have hjlo : InCone 27 C j lo := (k5 hr j lo).mpr
      ⟨e5 hlo, a, ha, by omega, inl (by omega)⟩
     exact o3 hr hi l lo (o3 hr lo l j hlin hjlo) hc
    .have hjlo : InCone 27 C j lo := (k5 hr j lo).mpr
      ⟨e5 hlo, b, hb, by omega, inl (by omega)⟩
     exact o3 hr hi l lo (o3 hr lo l j hlin hjlo) hc
    .have hjhi : InCone 27 C j hi := (k5 hr j hi).mpr
      ⟨e5 hhi, y', hy'm, by omega, inl (by omega)⟩
     exact o3 hr hi l j hlin hjhi
   .intro e he
    have h1 := (hcalc _ (d7 e.1 e.2)).mp he
    have h2 := (hlow _ (d7 e.1 e.2)).mp h1.1
    have h3 := (hyY _ (d7 e.1 e.2)).mp h1.2
    exact ⟨f8.mp h2.1, f8.mp h2.2, f8.mp h3⟩
private lemma zaa {C : Circuit} {bit : Bool} {lo hi : ℕ}
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (hp : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hc : InCone 27 C lo hi)
  (hd : 27 + lo ∈ (gateAt C hi).inputs) (hnb : ¬ s9 C lo hi)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + hi)) :
  ∃ R : Finset c8, l4 C bit R /\
   (∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) -> e ∈ a8 C bit R) /\
   (R.card <= 1 \/ (R.card <= 2 /\ d5 C bit R /\
    ∃ j, n4 C bit j /\ ∀ l, 27 + l ∈ (gateAt C j).inputs -> InCone 27 C l hi)) := by
 rcases I4 hm hr hu hp hlo hhi hc hd hnb hs with
  ⟨r, _, hcv⟩ | ⟨c, w, w', _, h1, _⟩ | ⟨r, s, hrp, hsp, hcv, _, hj⟩
 .refine ⟨{r}, p9 C bit r, ?_, inl (by simp)⟩
  intro e he
  rw [e6]
  exact hcv e he
 .refine ⟨{(c, w)}, p9 C bit (c, w), ?_, inl (by simp)⟩
  intro e he
  rw [e6]
  exact h1 e he
 .refine ⟨{r, s}, i7 (i9 hrp hsp), ?_,
   inr ⟨(card_insert_le _ _).trans (by simp), i9 hrp hsp, hj⟩⟩
  intro e he
  rw [j4, e6, mem_union]
  exact hcv e he
private lemma k3 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  {U : Finset c8} {g : ℕ} (hg : g ∈ g8 C) :
  g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\ g ∉ i0 C bit U := by
 classical
 have hjlt := mem_range.mp (mem_filter.mp hg).1
 obtain ⟨hjo, l, hl, hlm, hnl⟩ := (mem_filter.mp hg).2
 refine ⟨hjlt, hjo, ?_, ?_⟩
 .intro ht
  apply hnl
  have hreach := (mem_filter.mp ht).2.2
  exact r8 hr C.output g l hreach
   ((f5 hr (27 + g) l).mpr ⟨g, hjlt, rfl,
    inr ⟨hjo, 27 + l, hlm, j7 hr (e5 hl)⟩⟩)
 .intro hb
  exact (t3 hb).2.2.2 ⟨l, hl, hlm⟩
private lemma E5 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 h1 l2 h2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hl2 : (gateAt C l2).op = .and) (hh2 : (gateAt C h2).op = .and)
  (hc1 : InCone 27 C l1 h1) (hc2 : InCone 27 C l2 h2)
  (hh : h1 ≠ h2) (hl : l1 ≠ l2)
  (hu1 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h1 -> i = l1)
  (hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (d1 : 27 + l1 ∈ (gateAt C h1).inputs) (nb1 : ¬ s9 C l1 h1)
  (d2 : 27 + l2 ∉ (gateAt C h2).inputs)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh'
  change C.eval _ = true at hh'
  rw [hQuad Q hQ] at hh'
  cases hh'
 obtain ⟨g2, hg2R, hg2c, hg2m⟩ := C4 hm hr hl2 hc2 hu2 d2 e2
 have hrho : 1 <= (g8 C).card := card_pos.mpr ⟨g2, hg2R⟩
 obtain ⟨R1, ⟨c1, hcoh1⟩, hcov1, hlim1⟩ :=
  zaa hm hr hu1 hp1 hl1 hh1 hc1 d1 nb1 (i6 (bit := bit) hr hQuad t1)
 obtain ⟨R2, hR2c, ⟨c2, hcoh2⟩, hlim2, hcov2⟩ :=
  v5 hm hr hu2 hp2 hl2 hh2 (i6 (bit := bit) hr hQuad t2)
 rw [ite_eq_right e2] at hR2c
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad hrest
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN := t4 hl1 hl2 hl e1 e2
 have hEdge : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit S0 \/ (p, l) ∈ a8 C bit R1 \/ (p, l) ∈ a8 C bit R2 := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj1 : j = h1
  .right
   left
   rw [hj1] at hv
   exact hcov1 (p, l) hv
  .by_cases hj2 : j = h2
   .right
    right
    rw [hj2] at hv
    exact hcov2 (p, l) ⟨hv, λ h => (e2 h).elim⟩
   .exact inl (hS0cov j hjand hjtop hj1 hj2 (p, l) hv)
 have hcap : 51 <= 4 * S0.card + (a8 C bit R1).card + (a8 C bit R2).card := by
  have hc := o4 p0 l0 ((S0 ∪ R1) ∪ R2) (by
   intro p l hinc hne
   rcases hEdge p l hinc hne with h | h | h
   .exact f0 (subset_union_left.trans subset_union_left) h
   .exact f0 (subset_union_right.trans subset_union_left) h
   .exact f0 subset_union_right h)
  rw [f3, f3] at hc
  have h2 := card_union_le (a8 C bit S0 ∪ a8 C bit R1) (a8 C bit R2)
  have h3 := card_union_le (a8 C bit S0) (a8 C bit R1)
  have h4 := g5 (C := C) (bit := bit) (R := S0)
  omega
 have finish : ∀ (Ra Rb : Finset c8) (cb : Fin 27), d5 C bit Ra ->
   (∀ r ∈ Rb, r.1 ≠ cb -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
    (p, l) ∈ a8 C bit S0 \/ (p, l) ∈ a8 C bit Ra \/ (p, l) ∈ a8 C bit Rb) ->
   (k4 C).card + (i5 C).card + 50 + (g8 C).card <=
    C.gates.length + (S0.card + Ra.card + Rb.card) := by
  intro Ra Rb cb hRa hRb hcv
  have hU : l4 C bit (S0 ∪ Ra ∪ Rb) := by
   refine ⟨cb, ?_⟩
   intro r hr' hn
   rcases mem_union.mp hr' with h | h
   .rcases mem_union.mp h with h | h
    .exact hS0p r h
    .exact hRa r h
   .exact hRb r h hn
  have hmc := y0 p0 l0 C bit hm hr hQuad (S0 ∪ Ra ∪ Rb) hU (by
   intro p l hinc hne
   rcases hcv p l hinc hne with h | h | h
   .exact f0 (subset_union_left.trans subset_union_left) h
   .exact f0 (subset_union_right.trans subset_union_left) h
   .exact f0 subset_union_right h)
  have hcu1 := card_union_le (S0 ∪ Ra) Rb
  have hcu2 := card_union_le S0 Ra
  omega
 change 63 <= C.gates.length
 have hk1 := g5 (C := C) (bit := bit) (R := R1)
 have hk2 := g5 (C := C) (bit := bit) (R := R2)
 have hswap : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit S0 \/ (p, l) ∈ a8 C bit R2 \/ (p, l) ∈ a8 C bit R1 :=
  λ p l a b => (hEdge p l a b).imp id Or.symm
 rcases hlim1 with hR1c | ⟨hR1c, hP1, j1, hj1I, hj1w⟩
 .by_cases hP2 : d5 C bit R2
  .have hfin := finish R2 R1 c1 hP2 hcoh1 hswap
   omega
  .have hK2 : (a8 C bit R2).card <= 4 := by
    rcases hlim2 with h | h | h
    .exact h
    .exact (hP2 h.1).elim
    .exact (hP2 h.1).elim
   obtain ⟨R2', hR2'c, hR2'p, hR2'cov⟩ := T0 (C := C) (bit := bit) (a8 C bit R2)
   have hfin := finish R2' R1 c1 hR2'p hcoh1 (by
    intro p l hinc hne
    rcases hEdge p l hinc hne with h | h | h
    .exact inl h
    .exact inr (inr h)
    .exact inr (inl (hR2'cov (p, l) h hinc)))
   omega
 .by_cases hP2 : d5 C bit R2
  .have hPU : d5 C bit ((S0 ∪ R1) ∪ R2) := by
    intro r hr'
    rcases mem_union.mp hr' with h | h
    .rcases mem_union.mp h with h | h
     .exact hS0p r h
     .exact hP1 r h
    .exact hP2 r h
   have hj1g : j1 ≠ g2 := by
    intro h
    rw [<- h] at hg2m
    exact hl (hu1 l2 hl2 (hj1w l2 hg2m)).symm
   have hmf := F1 p0 l0 C bit hm hr hQuad ((S0 ∪ R1) ∪ R2) (i7 hPU) (by
    intro p l hinc hne
    rcases hEdge p l hinc hne with h | h | h
    .exact f0 (subset_union_left.trans subset_union_left) h
    .exact f0 (subset_union_right.trans subset_union_left) h
    .exact f0 subset_union_right h) {g2, j1} (by
    intro g hg
    rcases mem_insert.mp hg with h | h
    .rw [h]
     exact k3 hr hg2R
    .rw [mem_singleton.mp h]
     exact m9 hr houtQ hPU hj1I)
   have hF2 : ({g2, j1} : Finset ℕ).card = 2 := card_pair (Ne.symm hj1g)
   have hcu1 := card_union_le (S0 ∪ R1) R2
   have hcu2 := card_union_le S0 R1
   omega
  .have hK2 : (a8 C bit R2).card <= 4 := by
    rcases hlim2 with h | h | h
    .exact h
    .exact (hP2 h.1).elim
    .exact (hP2 h.1).elim
   have hfin := finish R1 R2 c2 hP1 hcoh2 hEdge
   omega
private lemma s4 {C : Circuit} {bit : Bool} {c : Fin 27} {W : Finset ℕ} {g : ℕ}
  (hg : g ∈ i8 C bit c W) : n4 C bit g := by
 classical
 obtain ⟨hgB, hnp⟩ := mem_filter.mp hg
 simp only [f6, mem_filter, mem_range] at hgB
 obtain ⟨hglt, hgo, hg2, _⟩ := hgB
 have hpos : 0 < (b7 C bit c (27 + g)).card := by omega
 obtain ⟨i, hi⟩ := card_pos.mp hpos
 refine ⟨hglt, hgo, ⟨i, (mem_inter.mp hi).1⟩, ?_⟩
 intro d hsub
 by_cases hdc : d = c
 .rw [hdc] at hsub
  exact hnp hsub
 .have hs : b7 C bit c (27 + g) ⊆ e8 c ∩ e8 d := by
   intro x hx
   obtain ⟨hxa, hxn⟩ := mem_inter.mp hx
   exact mem_inter.mpr ⟨hxn, hsub hxa⟩
  have hcard := (card_le_card hs).trans (m5 c d (Ne.symm hdc))
  omega
private lemma s5 {C : Circuit} {bit : Bool} {c : Fin 27} {w g : ℕ}
  (hg : g ∈ i8 C bit c {w}) : OrReaches 27 C w g := by
 classical
 have hgB := (mem_filter.mp hg).1
 simp only [f6, mem_filter, mem_range, mem_singleton] at hgB
 obtain ⟨_, _, _, w0, hw0, hreach⟩ := hgB
 rw [hw0] at hreach
 exact hreach
private lemma E7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {c : Fin 27} {w w' : ℕ} (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 c) :
  ∃ (v : ℕ) (Zr : Finset c8) (G : Finset ℕ) (n : ℕ),
   (v = w \/ v = w') /\ d5 C bit Zr /\ Zr.card <= 1 + n /\ 2 * n <= G.card /\
   (∀ g ∈ G, n4 C bit g) /\ (a8 C bit Zr).card <= 4 /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) := by
 classical
 have hdisj : Disjoint (i8 C bit c {w}) (i8 C bit c {w'}) := by
  rw [disjoint_left]
  intro g hg hg'
  have h1 := j9 (bit := bit) hr (s5 hg)
  have h2 := j9 (bit := bit) hr (s5 hg')
  exact (mem_filter.mp hg).2
   (λ x hx => hsub (mem_inter.mpr ⟨h1 hx, h2 hx⟩))
 have hcardG := card_union_of_disjoint hdisj
 have hG : ∀ g ∈ i8 C bit c {w} ∪ i8 C bit c {w'}, n4 C bit g := by
  intro g hg
  rcases mem_union.mp hg with h | h
  .exact s4 h
  .exact s4 h
 have side : ∀ v : ℕ, ∃ Zr : Finset c8, d5 C bit Zr /\
   Zr.card <= 1 + (i8 C bit c {v}).card /\ (a8 C bit Zr).card <= 4 /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) := by
  intro v
  obtain ⟨Z, hZp, hZc, hZl⟩ := X9 (bit := bit) (c := c) hm hr _ {v} rfl
  refine ⟨Z.image (λ z => (c, z)), ?_, ?_, ?_, ?_⟩
  .intro r hr'
   obtain ⟨z, hz, rfl⟩ := mem_image.mp hr'
   exact hZp z hz
  .have h1 := card_image_le (s := Z) (f := λ z => ((c, z) : c8))
   have h2 : ({v} : Finset ℕ).card = 1 := card_singleton v
   omega
  .apply l9 (c := c)
   intro r hr'
   obtain ⟨z, _, rfl⟩ := mem_image.mp hr'
   rfl
  .intro e he
   obtain ⟨u, hu, rfl⟩ := mem_image.mp he
   have hu' : u ∈ ({v} : Finset ℕ).biUnion (b7 C bit c) :=
    mem_biUnion.mpr ⟨v, mem_singleton_self v, hu⟩
   obtain ⟨z, hz, huz⟩ := mem_biUnion.mp (hZl hu')
   exact mem_biUnion.mpr ⟨(c, z), mem_image.mpr ⟨z, hz, rfl⟩,
    mem_image.mpr ⟨u, huz, rfl⟩⟩
 by_cases hle : (i8 C bit c {w}).card <= (i8 C bit c {w'}).card
 .obtain ⟨Zr, hp, hc, hk, hcov⟩ := side w
  exact ⟨w, Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w}).card,
   inl rfl, hp, hc, by omega, hG, hk, hcov⟩
 .obtain ⟨Zr, hp, hc, hk, hcov⟩ := side w'
  exact ⟨w', Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w'}).card,
   inr rfl, hp, hc, by omega, hG, hk, hcov⟩
private lemma M5 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 h1 l2 h2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hl2 : (gateAt C l2).op = .and) (hh2 : (gateAt C h2).op = .and)
  (hc1 : InCone 27 C l1 h1) (hc2 : InCone 27 C l2 h2)
  (hh : h1 ≠ h2) (hl : l1 ≠ l2)
  (hu1 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h1 -> i = l1)
  (hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (d1 : 27 + l1 ∈ (gateAt C h1).inputs) (nb1 : ¬ s9 C l1 h1)
  (d2 : 27 + l2 ∈ (gateAt C h2).inputs) (nb2 : ¬ s9 C l2 h2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh'
  change C.eval _ = true at hh'
  rw [hQuad Q hQ] at hh'
  cases hh'
 have C1 := I4 hm hr hu1 hp1 hl1 hh1 hc1 d1 nb1 (i6 (bit := bit) hr hQuad t1)
 have C2 := I4 hm hr hu2 hp2 hl2 hh2 hc2 d2 nb2 (i6 (bit := bit) hr hQuad t2)
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad hrest
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN := t4 hl1 hl2 hl e1 e2
 change 63 <= C.gates.length
 have fin : ∀ (Ra Rb : Finset c8) (F : Finset ℕ), l4 C bit ((S0 ∪ Ra) ∪ Rb) ->
   (∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h1) -> e ∈ a8 C bit Ra) ->
   (∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h2) -> e ∈ a8 C bit Rb) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    g ∉ i0 C bit ((S0 ∪ Ra) ∪ Rb)) ->
   (k4 C).card + (i5 C).card + 50 + F.card <=
    C.gates.length + (S0.card + Ra.card + Rb.card) /\
   51 <= 4 * S0.card + (a8 C bit Ra).card + (a8 C bit Rb).card := by
  intro Ra Rb F hcoh ha hb hF
  have hcv : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
    (p, l) ∈ a8 C bit ((S0 ∪ Ra) ∪ Rb) := by
   intro p l hinc hne
   obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
   by_cases hj1 : j = h1
   .rw [hj1] at hv
    exact f0 (subset_union_right.trans subset_union_left)
     (ha (p, l) hv)
   .by_cases hj2 : j = h2
    .rw [hj2] at hv
     exact f0 subset_union_right (hb (p, l) hv)
    .exact f0 (subset_union_left.trans subset_union_left)
      (hS0cov j hjand hjtop hj1 hj2 (p, l) hv)
  have hmf := F1 p0 l0 C bit hm hr hQuad _ hcoh hcv F hF
  have hcap := o4 p0 l0 _ hcv
  rw [f3, f3] at hcap
  have h2 := card_union_le (a8 C bit S0 ∪ a8 C bit Ra) (a8 C bit Rb)
  have h3 := card_union_le (a8 C bit S0) (a8 C bit Ra)
  have h4 := g5 (C := C) (bit := bit) (R := S0)
  have hcu1 := card_union_le (S0 ∪ Ra) Rb
  have hcu2 := card_union_le S0 Ra
  constructor <;> omega
 have hF0 : ∀ U : Finset c8, ∀ g ∈ (∅ : Finset ℕ), g < C.gates.length /\
   (gateAt C g).op = .or /\ g ∉ j6 C /\ g ∉ i0 C bit U := by
  intro U g hg
  exact (notMem_empty g hg).elim
 have pureU : ∀ Ra Rb : Finset c8, d5 C bit Ra -> d5 C bit Rb ->
   d5 C bit ((S0 ∪ Ra) ∪ Rb) := by
  intro Ra Rb hRa hRb r hr'
  rcases mem_union.mp hr' with h | h
  .rcases mem_union.mp h with h | h
   .exact hS0p r h
   .exact hRa r h
  .exact hRb r h
 have cohL : ∀ (c : Fin 27) (w : ℕ) (Rb : Finset c8), d5 C bit Rb ->
   l4 C bit ((S0 ∪ {(c, w)}) ∪ Rb) := by
  intro c w Rb hRb
  refine ⟨c, ?_⟩
  intro r hr' hn
  rcases mem_union.mp hr' with h | h
  .rcases mem_union.mp h with h | h
   .exact hS0p r h
   .rw [mem_singleton.mp h] at hn
    exact (hn rfl).elim
  .exact hRb r h
 have cohR : ∀ (c : Fin 27) (w : ℕ) (Ra : Finset c8), d5 C bit Ra ->
   l4 C bit ((S0 ∪ Ra) ∪ {(c, w)}) := by
  intro c w Ra hRa
  refine ⟨c, ?_⟩
  intro r hr' hn
  rcases mem_union.mp hr' with h | h
  .rcases mem_union.mp h with h | h
   .exact hS0p r h
   .exact hRa r h
  .rw [mem_singleton.mp h] at hn
   exact (hn rfl).elim
 have one : ∀ r : c8, ({r} : Finset c8).card = 1 := λ r => card_singleton r
 have two : ∀ r s : c8, ({r, s} : Finset c8).card <= 2 := λ r s =>
  (card_insert_le _ _).trans (by simp)
 have cov1 : ∀ (r : c8) (hi : ℕ),
   (∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2)) ->
   ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) -> e ∈ a8 C bit {r} := by
  intro r hi h e he
  rw [e6]
  exact h e he
 have cov2 : ∀ (r s : c8) (hi : ℕ),
   (∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ e ∈ d0 s.1 (b7 C bit s.1 s.2)) ->
   ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + hi) ->
    e ∈ a8 C bit {r, s} := by
  intro r s hi h e he
  rw [j4, e6, mem_union]
  exact h e he
 have pure1 : ∀ r : c8, a5 C bit r.2 ⊆ e8 r.1 -> d5 C bit {r} := by
  intro r hp x hx
  rw [mem_singleton.mp hx]
  exact hp
 have k1 : ∀ r : c8, (a8 C bit {r}).card <= 4 := λ r =>
  (g5 (C := C) (bit := bit) (R := {r})).trans (by simp)
 rcases C1 with ⟨r1, hr1p, hc1v⟩ | ⟨c1, w1, w1', hsub1, hc1a, hc1b⟩ |
   ⟨r1, s1, hr1p, hs1p, hc1v, hk1, j1, hj1I, _⟩
 .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
    ⟨r2, s2, hr2p, hs2p, hc2v, hk2, j2, hj2I, _⟩
  .obtain ⟨hf, hcap⟩ := fin {r1} {r2} ∅
    (i7 (pureU _ _ (pure1 r1 hr1p) (pure1 r2 hr2p)))
    (cov1 r1 h1 hc1v) (cov1 r2 h2 hc2v) (hF0 _)
   have ha := one r1
   have hb := one r2
   have hka := k1 r1
   have hkb := k1 r2
   simp only [card_empty] at hf
   omega
  .obtain ⟨hf, hcap⟩ := fin {r1} {(c2, w2)} ∅ (cohR c2 w2 _ (pure1 r1 hr1p))
    (cov1 r1 h1 hc1v) (cov1 (c2, w2) h2 hc2a) (hF0 _)
   have ha := one r1
   have hb := one (c2, w2)
   have hka := k1 r1
   have hkb := k1 (c2, w2)
   simp only [card_empty] at hf
   omega
  .obtain ⟨hf, hcap⟩ := fin {r1} {r2, s2} ∅
    (i7 (pureU _ _ (pure1 r1 hr1p) (i9 hr2p hs2p)))
    (cov1 r1 h1 hc1v) (cov2 r2 s2 h2 hc2v) (hF0 _)
   have ha := one r1
   have hb := two r2 s2
   have hka := k1 r1
   simp only [card_empty] at hf
   omega
 .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
    ⟨r2, s2, hr2p, hs2p, hc2v, hk2, j2, hj2I, _⟩
  .obtain ⟨hf, hcap⟩ := fin {(c1, w1)} {r2} ∅ (cohL c1 w1 _ (pure1 r2 hr2p))
    (cov1 (c1, w1) h1 hc1a) (cov1 r2 h2 hc2v) (hF0 _)
   have ha := one (c1, w1)
   have hb := one r2
   have hka := k1 (c1, w1)
   have hkb := k1 r2
   simp only [card_empty] at hf
   omega
  .by_cases hcc : c1 = c2
   .have hcoh : l4 C bit ((S0 ∪ {(c1, w1)}) ∪ {(c2, w2)}) := by
     refine ⟨c1, ?_⟩
     intro r hr' hn
     rcases mem_union.mp hr' with h | h
     .rcases mem_union.mp h with h | h
      .exact hS0p r h
      .rw [mem_singleton.mp h] at hn
       exact (hn rfl).elim
     .rw [mem_singleton.mp h] at hn
      exact (hn hcc.symm).elim
    obtain ⟨hf, hcap⟩ := fin {(c1, w1)} {(c2, w2)} ∅ hcoh
     (cov1 (c1, w1) h1 hc1a) (cov1 (c2, w2) h2 hc2a) (hF0 _)
    have ha := one (c1, w1)
    have hb := one (c2, w2)
    have hka := k1 (c1, w1)
    have hkb := k1 (c2, w2)
    simp only [card_empty] at hf
    omega
   .obtain ⟨v1, Z1, G1, n1, hv1, hZ1p, hZ1c, hG1c, hG1I, hZ1k, hZ1cov⟩ :=
     E7 hm hr hsub1
    obtain ⟨v2, Z2, G2, n2, hv2, hZ2p, hZ2c, hG2c, hG2I, hZ2k, hZ2cov⟩ :=
     E7 hm hr hsub2
    have hPU := pureU Z1 Z2 hZ1p hZ2p
    obtain ⟨hf, hcap⟩ := fin Z1 Z2 (G1 ∪ G2) (i7 hPU)
     (by
      intro e he
      rcases hv1 with h | h
      .rw [h] at hZ1cov
       exact hZ1cov e (hc1a e he)
      .rw [h] at hZ1cov
       exact hZ1cov e (hc1b e he))
     (by
      intro e he
      rcases hv2 with h | h
      .rw [h] at hZ2cov
       exact hZ2cov e (hc2a e he)
      .rw [h] at hZ2cov
       exact hZ2cov e (hc2b e he))
     (by
      intro g hg
      rcases mem_union.mp hg with h | h
      .exact m9 hr houtQ hPU (hG1I g h)
      .exact m9 hr houtQ hPU (hG2I g h))
    have hg1 := card_le_card (subset_union_left : G1 ⊆ G1 ∪ G2)
    have hg2 := card_le_card (subset_union_right : G2 ⊆ G1 ∪ G2)
    omega
  .obtain ⟨hf, hcap⟩ := fin {(c1, w1)} {r2, s2} ∅ (cohL c1 w1 _ (i9 hr2p hs2p))
    (cov1 (c1, w1) h1 hc1a) (cov2 r2 s2 h2 hc2v) (hF0 _)
   have ha := one (c1, w1)
   have hb := two r2 s2
   have hka := k1 (c1, w1)
   simp only [card_empty] at hf
   omega
 .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
    ⟨r2, s2, hr2p, hs2p, hc2v, hk2, j2, hj2I, _⟩
  .obtain ⟨hf, hcap⟩ := fin {r1, s1} {r2} ∅
    (i7 (pureU _ _ (i9 hr1p hs1p) (pure1 r2 hr2p)))
    (cov2 r1 s1 h1 hc1v) (cov1 r2 h2 hc2v) (hF0 _)
   have ha := two r1 s1
   have hb := one r2
   have hkb := k1 r2
   simp only [card_empty] at hf
   omega
  .obtain ⟨hf, hcap⟩ := fin {r1, s1} {(c2, w2)} ∅ (cohR c2 w2 _ (i9 hr1p hs1p))
    (cov2 r1 s1 h1 hc1v) (cov1 (c2, w2) h2 hc2a) (hF0 _)
   have ha := two r1 s1
   have hb := one (c2, w2)
   have hkb := k1 (c2, w2)
   simp only [card_empty] at hf
   omega
  .have hPU := pureU _ _ (i9 hr1p hs1p) (i9 hr2p hs2p)
   obtain ⟨hf, hcap⟩ := fin {r1, s1} {r2, s2} {j1} (i7 hPU)
    (cov2 r1 s1 h1 hc1v) (cov2 r2 s2 h2 hc2v)
    (by
     intro g hg
     rw [mem_singleton.mp hg]
     exact m9 hr houtQ hPU hj1I)
   have ha := two r1 s1
   have hb := two r2 s2
   have hF1 : ({j1} : Finset ℕ).card = 1 := card_singleton j1
   omega
private def V0 (C : Circuit) : Prop :=
 ∃ h l1 l2 : ℕ, l1 ≠ l2 /\ u6 C l1 h /\ u6 C l2 h /\ OrReaches 27 C C.output h /\
  ¬ OrReaches 27 C C.output l1 /\ ¬ OrReaches 27 C C.output l2 /\
  ¬ s9 C l1 h /\ ¬ s9 C l2 h
private def T3 (C : Circuit) : Prop :=
 ∃ h1 h2 l1 l2 : ℕ, h1 ≠ h2 /\ u6 C l1 h1 /\ u6 C l2 h2 /\
  OrReaches 27 C C.output h1 /\ OrReaches 27 C C.output h2 /\
  ¬ OrReaches 27 C C.output l1 /\ ¬ OrReaches 27 C C.output l2 /\
  l1 = l2 /\ ¬ s9 C l1 h1 /\ ¬ s9 C l2 h2
private lemma zaj (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size \/ V0 C \/ T3 C := by
 classical
 obtain ⟨⟨i1, j1⟩, ⟨i2, j2⟩, hpq, hp0, hq0, hall⟩ := x5 hPairs
 have hp : u6 C i1 j1 := hp0
 have hq : u6 C i2 j2 := hq0
 have hallp : ∀ i g, (gateAt C i).op = .and -> (gateAt C g).op = .and ->
   InCone 27 C i g -> (i = i1 /\ g = j1) \/ (i = i2 /\ g = j2) := λ i g hi hg hc =>
  (hall i g ⟨hi, hg, hc⟩).imp Prod.mk.inj Prod.mk.inj
 have lowPure : ∀ {i j : ℕ}, u6 C i j ->
   ∀ k, (gateAt C k).op = .and -> ¬ InCone 27 C k i :=
  λ hij k hk hc => R3 hr hall ⟨hk, hij.1, hc⟩ hij
 have notPure : ∀ g, (gateAt C g).op = .and ->
   ¬ (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) -> g = j1 \/ g = j2 := by
  intro g hg hnp
  by_contra hcon
  apply hnp
  intro i hi hc
  rcases hallp i g hi hg hc with h | h
  .exact hcon (inl h.2)
  .exact hcon (inr h.2)
 have hlt1 := (o9 hr j1 i1 hp.2.2).1
 have hlt2 := (o9 hr j2 i2 hq.2.2).1
 by_cases hj : j1 = j2
 .subst hj
  have hi12 : i1 ≠ i2 := λ h => hpq (by rw [h])
  have hu12 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i j1 -> i = i1 \/ i = i2 :=
   λ i hi hc => (hallp i j1 hi hp.2.1 hc).imp And.left And.left
  have hrootA : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ j1 ->
    ¬ (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) ->
    ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e : Ed,
     a9 C (b8 e.1 e.2 ++ [bit]) (27 + g) ->
      e ∈ d0 r.1 (b7 C bit r.1 r.2) \/
      ∃ g', (gateAt C g').op = .and /\ OrReaches 27 C C.output g' /\ g' ≠ j1 /\
       (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g') /\
       a9 C (b8 e.1 e.2 ++ [bit]) (27 + g') := by
   intro g hg _ hgne hnp
   rcases notPure g hg hnp with h | h
   .exact (hgne h).elim
   .exact (hgne h).elim
  by_cases htop : OrReaches 27 C C.output j1
  .by_cases e2 : OrReaches 27 C C.output i2
   .left
    obtain ⟨P, hplan, hE⟩ := I1 hm hr hu12 (lowPure hp) hp.1 hq.1 hp.2.1
     (i6 (bit := bit) hr hQuad htop)
    apply G9 p0 l0 C bit hm hr hp.1 hp.2.1 (Nat.ne_of_lt hlt1) hrootA P
     (λ _ => hplan) ?_ hPos hQuad
    intro _ e he
    rcases hE e he with h | h | h
    .exact inl h
    .exact inr ⟨i2, hq.1, e2, Nat.ne_of_lt hlt2, h⟩
    .exact inr ⟨i1, hp.1, h.1, Nat.ne_of_lt hlt1, h.2⟩
   .by_cases e1 : OrReaches 27 C C.output i1
    .left
     obtain ⟨P, hplan, hE⟩ := I1 hm hr
      (λ i hi hc => (hu12 i hi hc).symm) (lowPure hq) hq.1 hp.1 hp.2.1
      (i6 (bit := bit) hr hQuad htop)
     apply G9 p0 l0 C bit hm hr hq.1 hp.2.1 (Nat.ne_of_lt hlt2) hrootA P
      (λ _ => hplan) ?_ hPos hQuad
     intro _ e he
     rcases hE e he with h | h | h
     .exact inl h
     .exact inr ⟨i1, hp.1, e1, Nat.ne_of_lt hlt1, h⟩
     .exact inr ⟨i2, hq.1, h.1, Nat.ne_of_lt hlt2, h.2⟩
    .have hrestA : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g ->
       g ≠ j1 -> ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g := by
      intro g hg _ hg1
      by_contra hnp
      rcases notPure g hg hnp with h | h
      .exact hg1 h
      .exact hg1 h
     by_cases b2 : s9 C i2 j1
     .left
      exact N9 p0 l0 C bit hm hr hp.1 hq.1 hp.2.1 hp.2.2 hi12 hu12
       (lowPure hp) (lowPure hq) hrestA htop e1 e2 b2 hPos hQuad
     .by_cases b1 : s9 C i1 j1
      .left
       exact N9 p0 l0 C bit hm hr hq.1 hp.1 hp.2.1 hq.2.2 (Ne.symm hi12)
        (λ i hi hc => (hu12 i hi hc).symm) (lowPure hq) (lowPure hp) hrestA htop
        e2 e1 b1 hPos hQuad
      .exact inr (inl ⟨j1, i1, i2, hi12, hp, hq, htop, e1, e2, b1, b2⟩)
  .left
   exact G9 p0 l0 C bit hm hr hp.1 hp.2.1 (Nat.ne_of_lt hlt1) hrootA (λ _ => False)
    (λ h => (htop h).elim) (λ h => (htop h).elim) hPos hQuad
 .have hu1 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i j1 -> i = i1 := by
   intro i hi hc
   rcases hallp i j1 hi hp.2.1 hc with h | h
   .exact h.1
   .exact (hj h.2).elim
  have hu2 : ∀ i, (gateAt C i).op = .and -> InCone 27 C i j2 -> i = i2 := by
   intro i hi hc
   rcases hallp i j2 hi hq.2.1 hc with h | h
   .exact (hj h.2.symm).elim
   .exact h.1
  have hi1j2 : i1 ≠ j2 := by
   intro h
   subst h
   exact R3 hr hall hq hp
  have hi2j1 : i2 ≠ j1 := by
   intro h
   subst h
   exact R3 hr hall hp hq
  by_cases t1 : OrReaches 27 C C.output j1
  .by_cases t2 : OrReaches 27 C C.output j2
   .by_cases e1 : OrReaches 27 C C.output i1
    .left
     apply D9 p0 l0 C bit hm hr hq.1 hq.2.1 (Nat.ne_of_lt hlt2) hu2 (lowPure hq)
      ?_ hPos hQuad
     intro g hg _ hgne hnp
     rcases notPure g hg hnp with h | h
     .subst h
      obtain ⟨r, hrp, hrc⟩ := D8 hm hr hu1 hp.1 hp.2.1
       (i6 (bit := bit) hr hQuad t1)
      exact ⟨r, hrp, λ e he => (hrc e he).imp id
       (λ h => ⟨i1, hp.1, e1, hi1j2, lowPure hp, h⟩)⟩
     .exact (hgne h).elim
    .by_cases e2 : OrReaches 27 C C.output i2
     .left
      apply D9 p0 l0 C bit hm hr hp.1 hp.2.1 (Nat.ne_of_lt hlt1) hu1 (lowPure hp)
       ?_ hPos hQuad
      intro g hg _ hgne hnp
      rcases notPure g hg hnp with h | h
      .exact (hgne h).elim
      .subst h
       obtain ⟨r, hrp, hrc⟩ := D8 hm hr hu2 hq.1 hq.2.1
        (i6 (bit := bit) hr hQuad t2)
       exact ⟨r, hrp, λ e he => (hrc e he).imp id
        (λ h => ⟨i2, hq.1, e2, hi2j1, lowPure hq, h⟩)⟩
     .have hrestBC : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g ->
        g ≠ j1 -> g ≠ j2 ->
        ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g := by
       intro g hg _ hg1 hg2
       by_contra hnp
       rcases notPure g hg hnp with h | h
       .exact hg1 h
       .exact hg2 h
      by_cases hl12 : i1 = i2
      .by_cases b1 : s9 C i1 j1
       .left
        exact G6 p0 l0 C bit hm hr hp.1 hp.2.1 hq.2.1 hp.2.2 hj hu1
         (λ i hi hc => (hu2 i hi hc).trans hl12.symm) (lowPure hp) hrestBC t1 t2 e1 b1
         hPos hQuad
       .by_cases b2 : s9 C i2 j2
        .left
         exact G6 p0 l0 C bit hm hr hq.1 hq.2.1 hp.2.1 hq.2.2 (Ne.symm hj)
          hu2 (λ i hi hc => (hu1 i hi hc).trans hl12) (lowPure hq)
          (λ g hg ht h2 h1 => hrestBC g hg ht h1 h2) t2 t1 e2 b2 hPos hQuad
        .exact inr (inr ⟨j1, j2, i1, i2, hj, hp, hq, t1, t2, e1, e2,
          hl12, b1, b2⟩)
      .have hrestCB : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g ->
         g ≠ j2 -> g ≠ j1 ->
         ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g :=
        λ g hg ht h2 h1 => hrestBC g hg ht h1 h2
       by_cases d1 : 27 + i1 ∈ (gateAt C j1).inputs
       .by_cases b1 : s9 C i1 j1
        .left
         exact B7 p0 l0 C bit hm hr hp.1 hp.2.1 hq.1 hq.2.1 hj hl12 hu2
          (lowPure hp) (lowPure hq) hrestBC t1 t2 e1 e2 d1 b1 hPos hQuad
        .by_cases d2 : 27 + i2 ∈ (gateAt C j2).inputs
         .by_cases b2 : s9 C i2 j2
          .left
           exact B7 p0 l0 C bit hm hr hq.1 hq.2.1 hp.1 hp.2.1
            (Ne.symm hj) (Ne.symm hl12) hu1 (lowPure hq) (lowPure hp) hrestCB
            t2 t1 e2 e1 d2 b2 hPos hQuad
          .left
           exact M5 p0 l0 C bit hm hr hp.1 hp.2.1 hq.1 hq.2.1
            hp.2.2 hq.2.2 hj hl12 hu1 hu2 (lowPure hp) (lowPure hq) hrestBC
            t1 t2 e1 e2 d1 b1 d2 b2 hPos hQuad
         .left
          exact E5 p0 l0 C bit hm hr hp.1 hp.2.1 hq.1 hq.2.1
           hp.2.2 hq.2.2 hj hl12 hu1 hu2 (lowPure hp) (lowPure hq) hrestBC
           t1 t2 e1 e2 d1 b1 d2 hPos hQuad
       .by_cases d2 : 27 + i2 ∈ (gateAt C j2).inputs
        .by_cases b2 : s9 C i2 j2
         .left
          exact B7 p0 l0 C bit hm hr hq.1 hq.2.1 hp.1 hp.2.1 (Ne.symm hj)
           (Ne.symm hl12) hu1 (lowPure hq) (lowPure hp) hrestCB
           t2 t1 e2 e1 d2 b2 hPos hQuad
         .left
          exact E5 p0 l0 C bit hm hr hq.1 hq.2.1 hp.1 hp.2.1
           hq.2.2 hp.2.2 (Ne.symm hj) (Ne.symm hl12) hu2 hu1 (lowPure hq) (lowPure hp)
           hrestCB t2 t1 e2 e1 d2 b2 d1 hPos hQuad
        .left
         exact O5 p0 l0 C bit hm hr hp.1 hp.2.1 hq.1 hq.2.1 hp.2.2 hq.2.2
          hj hl12 hu1 hu2 (lowPure hp) (lowPure hq) hrestBC t1 t2 e1 e2 d1 d2 hPos hQuad
   .left
    apply D9 p0 l0 C bit hm hr hp.1 hp.2.1 (Nat.ne_of_lt hlt1) hu1 (lowPure hp)
     ?_ hPos hQuad
    intro g hg hgtop hgne hnp
    rcases notPure g hg hnp with h | h
    .exact (hgne h).elim
    .exact (t2 (h ▸ hgtop)).elim
  .left
   apply D9 p0 l0 C bit hm hr hq.1 hq.2.1 (Nat.ne_of_lt hlt2) hu2 (lowPure hq)
    ?_ hPos hQuad
   intro g hg hgtop hgne hnp
   rcases notPure g hg hnp with h | h
   .exact (t1 (h ▸ hgtop)).elim
   .exact (hgne h).elim
private lemma J3 : ∀ q : Fin 27, (26 : Fin 27) ∉ e8 q := by decide
private lemma t5 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) :
  a5 C bit (27 + C.gates.length) ⊆ e8 (0 : Fin 27) := by
 intro i hi
 simp [a5, B3 hr (Nat.le_refl _)] at hi
private lemma E8 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (R : Finset c8) (F : Finset ℕ)
  (hcoh : ∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1)
  (hcov : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R)
  (hF : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
    g ∉ i0 C bit U) :
  ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
   51 <= 4 * a + (a8 C bit R).card := by
 classical
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad (h1 := h) (h2 := h)
  (λ g hg ht hg1 _ => hrest g hg ht hg1)
 have herase : ((i5 C).erase h).erase h = (i5 C).erase h :=
  erase_eq_of_notMem (notMem_erase _ _)
 rw [herase] at hS0c
 have hT : h ∈ i5 C := g3.mpr ⟨hh, t⟩
 have hcT := card_erase_add_one hT
 have hN := t4 hl1 hl2 hl e1 e2
 have hcv : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit (S0 ∪ R) := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj : j = h
  .rw [hj] at hv
   exact f0 subset_union_right (hcov (p, l) hinc hv)
  .exact f0 subset_union_left (hS0cov j hjand hjtop hj hj (p, l) hv)
 obtain ⟨c, hc⟩ := hcoh
 have hU : l4 C bit (S0 ∪ R) :=
  ⟨c, λ r hr' hn => (mem_union.mp hr').elim (hS0p r) (λ h' => hc r h' hn)⟩
 have hmf := F1 p0 l0 C bit hm hr hQuad (S0 ∪ R) hU hcv F (λ g hg =>
  ⟨(hF g hg).1, (hF g hg).2.1, (hF g hg).2.2.1, (hF g hg).2.2.2 (S0 ∪ R)
   (λ r hr' hnR => (mem_union.mp hr').elim (hS0p r) (λ h' => (hnR h').elim))⟩)
 have hcap := o4 p0 l0 (S0 ∪ R) hcv
 rw [f3] at hcap
 have h1 := card_union_le (a8 C bit S0) (a8 C bit R)
 have h2 := g5 (C := C) (bit := bit) (R := S0)
 have h3 := card_union_le S0 R
 refine ⟨((i5 C).erase h).card, ?_, ?_⟩ <;> omega
private lemma O0 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {x g l : ℕ}
  (hglt : g < C.gates.length) (hgo : (gateAt C g).op = .or)
  (hxg : OrReaches 27 C x g) (hgl : OrReaches 27 C (27 + g) l)
  (el : ¬ OrReaches 27 C C.output l)
  (hX1 : (a5 C bit x).card <= 1) :
  g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   ∀ U : Finset c8, g ∉ i0 C bit U := by
 classical
 refine ⟨hglt, hgo, ?_, ?_⟩
 .intro ht
  exact el (r8 hr C.output g l (mem_filter.mp ht).2.2 hgl)
 .intro U hroot
  obtain ⟨c, _, hc⟩ := mem_biUnion.mp hroot
  have hc1 := (mem_filter.mp hc).1
  simp only [f6, mem_filter, mem_range] at hc1
  have h2 := hc1.2.2.1
  have hsub : b7 C bit c (27 + g) ⊆ a5 C bit x := λ u hu =>
   j9 hr hxg (mem_inter.mp hu).1
  have h3 := card_le_card hsub
  omega
private lemma W4 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {x l1 l2 : ℕ} (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hl : l1 ≠ l2) (rx1 : OrReaches 27 C x l1) (rx2 : OrReaches 27 C x l2)
  (hXn : (a5 C bit x).Nonempty) :
  ∃ g g' : ℕ, g ≠ g' /\
   (g < C.gates.length /\ (gateAt C g).op = .or /\ OrReaches 27 C x g /\
    (OrReaches 27 C (27 + g) l1 \/ OrReaches 27 C (27 + g) l2)) /\
   (g' < C.gates.length /\ (gateAt C g').op = .or /\ OrReaches 27 C x g' /\
    (OrReaches 27 C (27 + g') l1 \/ OrReaches 27 C (27 + g') l2)) := by
 have rx1' := rx1
 have rx2' := rx2
 rw [f5 hr] at rx1' rx2'
 obtain ⟨j, hj, hxj, c1⟩ := rx1'
 obtain ⟨j', hj', hxj', c2⟩ := rx2'
 have hjj : j' = j := by omega
 rw [hjj] at c2
 have hor : (gateAt C j).op = .or := by
  rcases c1 with h1 | ⟨h1, _⟩
  .rcases c2 with h2 | ⟨h2, _⟩
   .exact (hl (h1.trans h2.symm)).elim
   .rw [<- h1, hl1] at h2
    cases h2
  .exact h1
 obtain ⟨u1, hu1, hu1r⟩ : ∃ u ∈ (gateAt C j).inputs, OrReaches 27 C u l1 := by
  rcases c1 with h1 | ⟨_, h1⟩
  .rw [<- h1, hl1] at hor
   cases hor
  .exact h1
 obtain ⟨u2, hu2, hu2r⟩ : ∃ u ∈ (gateAt C j).inputs, OrReaches 27 C u l2 := by
  rcases c2 with h2 | ⟨_, h2⟩
  .rw [<- h2, hl2] at hor
   cases hor
  .exact h2
 have hxself : OrReaches 27 C x j := by
  rw [hxj]
  exact j7 hr hj
 have hgood : ∀ (u l : ℕ), u ∈ (gateAt C j).inputs -> OrReaches 27 C u l -> u ≠ 27 + l ->
   (gateAt C l).op = .and ->
   ∃ g', j ≠ g' /\ g' < C.gates.length /\ (gateAt C g').op = .or /\
    OrReaches 27 C x g' /\ OrReaches 27 C (27 + g') l := by
  intro u l hu hur hne hland
  rcases w5 hr u l hur with h' | ⟨g2, hg2lt, hg2o, hug2, hg2m⟩
  .exact (hne h').elim
  .have h1 := (u8 hr u g2 hug2).1
   have h2 := hr j hj u hu
   refine ⟨g2, by omega, hg2lt, hg2o, ?_, ?_⟩
   .rw [hxj]
    exact (f5 hr (27 + j) g2).mpr ⟨j, hj, rfl, inr ⟨hor, u, hu, hug2⟩⟩
   .exact (f5 hr (27 + g2) l).mpr ⟨g2, hg2lt, rfl,
     inr ⟨hg2o, 27 + l, hg2m, j7 hr (e5 hland)⟩⟩
 have hj1 : OrReaches 27 C (27 + j) l1 := by
  rw [<- hxj]
  exact rx1
 have hjP : j < C.gates.length /\ (gateAt C j).op = .or /\ OrReaches 27 C x j /\
   (OrReaches 27 C (27 + j) l1 \/ OrReaches 27 C (27 + j) l2) :=
  ⟨hj, hor, hxself, inl hj1⟩
 by_cases hd1 : u1 = 27 + l1
 .by_cases hd2 : u2 = 27 + l2
  .exfalso
   rw [hd1] at hu1
   rw [hd2] at hu2
   have hempty := E4 (bit := bit) hr hm hj hor hl1 hl2 hl hu1 hu2
   rw [hxj, hempty] at hXn
   exact Finset.not_nonempty_empty hXn
  .obtain ⟨g', hne, h1, h2, h3, h4⟩ := hgood u2 l2 hu2 hu2r hd2 hl2
   exact ⟨j, g', hne, hjP, h1, h2, h3, inr h4⟩
 .obtain ⟨g', hne, h1, h2, h3, h4⟩ := hgood u1 l1 hu1 hu1r hd1 hl1
  exact ⟨j, g', hne, hjP, h1, h2, h3, inl h4⟩
private lemma zag {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {u v y : ℕ} {q : Fin 27}
  (hYq : a5 C bit y ⊆ e8 q)
  (hE : f4 (a5 C bit u ∩ a5 C bit y) (a5 C bit v)) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\
   ∀ e : Ed, m6 (a5 C bit u ∩ a5 C bit y) (a5 C bit v) e ->
    e ∈ d0 q (b7 C bit q y) \/ e ∈ d0 r.1 (b7 C bit r.1 r.2) := by
 by_cases hE1 : (a5 C bit u ∩ a5 C bit y).card <= 1
 .by_cases hEn : (a5 C bit u ∩ a5 C bit y).Nonempty
  .obtain ⟨p, hp⟩ := hEn
   have heq := c6 hp hE1
   exact ⟨(p, v), g7 hE hp, λ e he =>
    inr (c9 heq hE (Finset.Subset.refl _) he)⟩
  .refine ⟨(0, 27 + C.gates.length), t5 hr, λ e he => ?_⟩
   exact (c7 e (not_nonempty_iff_eq_empty.mp hEn ▸ he.1)).elim
 .refine ⟨(0, 27 + C.gates.length), t5 hr, λ e he => ?_⟩
  have hB1 : (a5 C bit v).card <= 1 := f9 hE.symm (by omega)
  by_cases hBn : (a5 C bit v).Nonempty
  .obtain ⟨l, hl⟩ := hBn
   have heqB := c6 hl hB1
   have hEl : a5 C bit u ∩ a5 C bit y ⊆ e8 l := g7 hE.symm hl
   have hlq : l = q := by
    by_contra hne
    have hsub : a5 C bit u ∩ a5 C bit y ⊆ e8 l ∩ e8 q := λ z hz =>
     mem_inter.mpr ⟨hEl hz, hYq (mem_inter.mp hz).2⟩
    have hc := (card_le_card hsub).trans (m5 l q hne)
    omega
   rw [hlq] at heqB
   exact inl (d4 heqB hE inter_subset_right he)
  .exact (c7 e (not_nonempty_iff_eq_empty.mp hBn ▸ he.2)).elim
private lemma K7 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {a b y : ℕ}
  {q : Fin 27} (hYq : a5 C bit y ⊆ e8 q) (hy : 1 < (a5 C bit y).card)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b) /\
    d8 (a7 Q ++ [bit]) (a5 C bit y))) :
  ∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\
   ∀ e : Ed, a6 e (a5 C bit a) -> a6 e (a5 C bit b) ->
    a6 e (a5 C bit y) ->
    e ∈ d0 q (b7 C bit q y) \/ e ∈ d0 r.1 (b7 C bit r.1 r.2) := by
 have hYf : (26 : Fin 27) ∉ a5 C bit y := λ h => J3 q (hYq h)
 by_cases hAf : (26 : Fin 27) ∈ a5 C bit a
 .have hby : f4 (a5 C bit b) (a5 C bit y) :=
   i4 c5 c5 (λ Q hQ hb hy' =>
    hs Q hQ ⟨k9 (b9 Q) hAf, hb, hy'⟩)
  obtain ⟨r, hrp, hrc⟩ := k6 hr hby
  exact ⟨r, hrp, λ e _ hb hy' => inr (hrc e hb hy')⟩
 .by_cases hBf : (26 : Fin 27) ∈ a5 C bit b
  .have hay : f4 (a5 C bit a) (a5 C bit y) :=
    i4 c5 c5 (λ Q hQ ha hy' =>
     hs Q hQ ⟨ha, k9 (b9 Q) hBf, hy'⟩)
   obtain ⟨r, hrp, hrc⟩ := k6 hr hay
   exact ⟨r, hrp, λ e ha _ hy' => inr (hrc e ha hy')⟩
  .have hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) := by
    apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
    intro Q hQ hab hy'
    exact hs Q hQ ⟨j0 inter_subset_left hab,
     j0 inter_subset_right hab, hy'⟩
   have hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) := by
    apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
    intro Q hQ hay hb
    exact hs Q hQ ⟨j0 inter_subset_left hay, hb,
     j0 inter_subset_right hay⟩
   have hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) := by
    apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
    intro Q hQ hby ha
    exact hs Q hQ ⟨ha, j0 inter_subset_left hby,
     j0 inter_subset_right hby⟩
   obtain ⟨r1, hr1p, hr1c⟩ := zag hr (u := a) (v := b) hYq hE
   obtain ⟨r2, hr2p, hr2c⟩ := zag hr (u := b) (v := a) hYq hF
   have hDbox : ∀ e : Ed, m6 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) e ->
     e ∈ d0 q (b7 C bit q y) := by
    intro e he
    have hD1 : (a5 C bit a ∩ a5 C bit b).card <= 1 := f9 hD hy
    by_cases hDn : (a5 C bit a ∩ a5 C bit b).Nonempty
    .obtain ⟨q', hq'⟩ := hDn
     have heq := c6 hq' hD1
     have hYq' : a5 C bit y ⊆ e8 q' := g7 hD hq'
     have hqq : q' = q := by
      by_contra hne
      have hsub : a5 C bit y ⊆ e8 q' ∩ e8 q := λ z hz =>
       mem_inter.mpr ⟨hYq' hz, hYq hz⟩
      have hc := (card_le_card hsub).trans (m5 q' q hne)
      omega
     rw [hqq] at heq
     exact c9 heq hD (Finset.Subset.refl _) he
    .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
   by_cases hEn : (a5 C bit a ∩ a5 C bit y).Nonempty
   .obtain ⟨p, hp⟩ := hEn
    have hp' := mem_inter.mp hp
    refine ⟨r1, hr1p, λ e ha hb hy' => ?_⟩
    rcases n9 hAf hBf hYf ha hb hy' with h | h | h
    .exact inl (hDbox e h)
    .exact hr1c e h
    .exfalso
     have hGn : (a5 C bit b ∩ a5 C bit y).Nonempty := by
      rcases h.1 with h' | h' | h'
      .exact ⟨_, h'⟩
      .exact ⟨_, h'⟩
      .exact ⟨_, h'⟩
     obtain ⟨l, hl⟩ := hGn
     have hl' := mem_inter.mp hl
     exact n5 (e7.mp (hYq hp'.2)) (e7.mp (hYq hl'.2)) (hE p hp l hl'.1)
   .refine ⟨r2, hr2p, λ e ha hb hy' => ?_⟩
    rcases n9 hAf hBf hYf ha hb hy' with h | h | h
    .exact inl (hDbox e h)
    .exact (c7 e (not_nonempty_iff_eq_empty.mp hEn ▸ h.1)).elim
    .exact hr2c e h
private lemma E1 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hx : x ∈ (gateAt C h).inputs) (hy : y ∈ (gateAt C h).inputs)
  (hxy : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P x /\ P y)
  (nx2 : ¬ OrReaches 27 C x l2) (ny2 : ¬ OrReaches 27 C y l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 have hcalc : ∀ s : List Bool, s.length = 26 ->
   let inp := s ++ [bit]
   a9 C inp (27 + h) ↔
    (d8 inp (a5 C bit x) \/ (OrReaches 27 C x l1 /\ a9 C inp (27 + l1))) /\
    (d8 inp (a5 C bit y) \/ (OrReaches 27 C y l1 /\ a9 C inp (27 + l1))) := by
  intro s hlen
  dsimp only
  rw [g9 hr hh (d9 _ _ hlen), hxy,
   q6 hm hr hu hl1 hl2 hh hx hlen, q6 hm hr hu hl1 hl2 hh hy hlen]
  constructor
  .rintro ⟨hx', hy'⟩
   refine ⟨?_, ?_⟩
   .rcases hx' with h' | h' | h'
    .exact inl h'
    .exact inr h'
    .exact (nx2 h'.1).elim
   .rcases hy' with h' | h' | h'
    .exact inl h'
    .exact inr h'
    .exact (ny2 h'.1).elim
  .rintro ⟨hx', hy'⟩
   exact ⟨hx'.imp id inl, hy'.imp id inl⟩
 have hplan := N5 (λ inp => a9 C inp (27 + h)) hm hr hp1 hl1 hcalc hsq
 dsimp only at hplan
 rw [ite_eq_right e1] at hplan
 obtain ⟨R, hRc, hcohR, _, hcovR⟩ := hplan
 obtain ⟨a, h1, h2⟩ := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad R ∅
  hcohR (λ e _ he => hcovR e ⟨he, λ hexp => (e1 hexp).elim⟩)
  (λ g hg => (notMem_empty g hg).elim)
 have hk := g5 (C := C) (bit := bit) (R := R)
 simp only [card_empty] at h1
 change 63 <= C.gates.length
 omega
private lemma R7 {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
  (f : ι -> Finset α) (e0 : α) (c d : ι) (hcd : c ≠ d) (hc : c ∈ s) (hd : d ∈ s)
  (h1 : e0 ∈ f c) (h2 : e0 ∈ f d) :
  (s.biUnion f).card + 1 <= ∑ i ∈ s, (f i).card := by
 have hdt : d ∈ s.erase c := mem_erase.mpr ⟨hcd.symm, hd⟩
 have hB : e0 ∈ (s.erase c).biUnion f := mem_biUnion.mpr ⟨d, hdt, h2⟩
 have hunion : (insert c (s.erase c)).biUnion f = f c ∪ (s.erase c).biUnion f :=
  biUnion_insert
 rw [insert_erase hc] at hunion
 have hcard := card_union_add_card_inter (f c) ((s.erase c).biUnion f)
 have hpos : 0 < (f c ∩ (s.erase c).biUnion f).card :=
  card_pos.mpr ⟨e0, mem_inter.mpr ⟨h1, hB⟩⟩
 have hle : ((s.erase c).biUnion f).card <= ∑ i ∈ s.erase c, (f i).card :=
  card_biUnion_le
 have hsum : (f c).card + ∑ i ∈ s.erase c, (f i).card = ∑ i ∈ s, (f i).card := add_sum_erase s (λ i => (f i).card) hc
 rw [hunion]
 omega
private lemma M4 {u v : Fin 27} (h : e9 u v) : u ≠ v :=
 λ h' => o5 v (h' ▸ h)
private lemma T4 {C : Circuit} {bit : Bool} {u v : Fin 27} {w w' : ℕ}
  (huv : e9 u v) (hv : v ∈ a5 C bit w) (hu : u ∈ a5 C bit w') :
  ∃ e0 : Ed, e0 ∈ d0 u (b7 C bit u w) /\ e0 ∈ d0 v (b7 C bit v w') := by
 have hvl : v ∈ b7 C bit u w := mem_inter.mpr ⟨hv, e7.mpr huv⟩
 have hul : u ∈ b7 C bit v w' := mem_inter.mpr ⟨hu, e7.mpr (h9 huv)⟩
 obtain ⟨P, L, _, hcase⟩ := m8.mp huv
 rcases hcase with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
 .subst hu'
  subst hv'
  exact ⟨(P, L), q5 (e := (P, L)) hvl, r5 (e := (P, L)) hul⟩
 .subst hu'
  subst hv'
  exact ⟨(P, L), r5 (e := (P, L)) hvl, q5 (e := (P, L)) hul⟩
private lemma W5 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (R : Finset c8) (hcoh : l4 C bit R) {e0 : Ed} {r0 s0 : c8}
  (hrR : r0 ∈ R) (hsR : s0 ∈ R) (hne0 : r0.1 ≠ s0.1)
  (h10 : e0 ∈ d0 r0.1 (b7 C bit r0.1 r0.2))
  (h20 : e0 ∈ d0 s0.1 (b7 C bit s0.1 s0.2)) :
  (a8 C bit R).card + 1 <= R.card + (i0 C bit R).card := by
 classical
 let K := λ c : Fin 27 => R.filter (λ r => r.1 = c)
 let W := λ c => (K c).image Prod.snd
 let L := λ c => (W c).biUnion (b7 C bit c)
 let M := λ c => r6 C bit c (W c)
 have he : a8 C bit R ⊆ (univ : Finset (Fin 27)).biUnion (λ c => d0 c (L c)) := by
  intro e he
  obtain ⟨⟨c, w⟩, hr, he⟩ := mem_biUnion.mp he
  apply mem_biUnion.mpr
  refine ⟨c, mem_univ _, t7 ?_ he⟩
  intro u hu
  exact mem_biUnion.mpr ⟨w, mem_image.mpr
   ⟨(c, w), mem_filter.mpr ⟨hr, rfl⟩, rfl⟩, hu⟩
 have hK : ∑ c : Fin 27, (K c).card <= R.card := by
  rw [<- card_biUnion]
  .apply card_le_card
   rintro r hr
   obtain ⟨c, _, hc⟩ := mem_biUnion.mp hr
   exact (mem_filter.mp hc).1
  .intro c _ d _ hne
   change Disjoint (K c) (K d)
   rw [disjoint_left]
   intro r hc hd
   exact hne ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)
 have hM : ∑ c : Fin 27, (M c).card = (i0 C bit R).card := by
  unfold i0
  apply Eq.symm
  apply card_biUnion
  intro c _ d _ hne
  change Disjoint (M c) (M d)
  rw [disjoint_left]
  intro j hc hd
  have hc := (mem_filter.mp hc).1
  have hd := (mem_filter.mp hd).1
  simp only [f6, mem_filter, mem_range] at hc hd
  obtain ⟨c0, hc0⟩ := hcoh
  have hbad {u v : Fin 27} (hn : u ≠ v) (hv : v ≠ c0)
    (huC : 2 <= (b7 C bit u (27 + j)).card)
    (hvC : ∃ w ∈ W v, OrReaches 27 C w j) : False := by
   obtain ⟨w, hw, hwj⟩ := hvC
   obtain ⟨r, hkr, rfl⟩ := mem_image.mp hw
   obtain ⟨hrr, hr'⟩ := mem_filter.mp hkr
   have hsup : a5 C bit r.2 ⊆ e8 v := by
    rw [<- hr']
    exact hc0 r hrr (λ h => hv (hr'.symm.trans h))
   have hsub : b7 C bit u (27 + j) ⊆ e8 u ∩ e8 v := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hb, hsup (j9 hr hwj ha)⟩
   have hcard := (card_le_card hsub).trans (m5 _ _ hn)
   omega
  by_cases h : d = c0
  .exact hbad hne.symm (λ h' => hne (h'.trans h.symm)) hd.2.2.1 hc.2.2.2
  .exact hbad hne h hc.2.2.1 hd.2.2.2
 have hL : ∑ c : Fin 27, (L c).card <=
   (∑ c : Fin 27, (K c).card) + ∑ c : Fin 27, (M c).card := by
  rw [<- sum_add_distrib]
  exact sum_le_sum (λ c _ =>
   (G5 hm hr _ (W c) rfl).trans
    (Nat.add_le_add_right card_image_le _))
 have hin : ∀ r ∈ R, b7 C bit r.1 r.2 ⊆ L r.1 := by
  intro r hrr u hu
  exact mem_biUnion.mpr ⟨r.2, mem_image.mpr
   ⟨r, mem_filter.mpr ⟨hrr, rfl⟩, rfl⟩, hu⟩
 have key : ((univ : Finset (Fin 27)).biUnion (λ c => d0 c (L c))).card + 1 <=
   ∑ c : Fin 27, (d0 c (L c)).card :=
  R7 (univ : Finset (Fin 27)) (λ c => d0 c (L c)) e0
   r0.1 s0.1 hne0 (mem_univ _) (mem_univ _)
   (t7 (hin r0 hrR) h10) (t7 (hin s0 hsR) h20)
 have hc1 := card_le_card he
 have hc2 : ∑ c : Fin 27, (d0 c (L c)).card <= ∑ c : Fin 27, (L c).card :=
  sum_le_sum (λ _ _ => card_image_le)
 omega
private lemma zaq (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q -> C.eval (a7 Q ++ [bit]) = false)
  (U : Finset c8) (hcoh : l4 C bit U)
  (hcov : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 -> (p, l) ∈ a8 C bit U)
  (F : Finset ℕ)
  (hF : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   g ∉ i0 C bit U)
  {e0 : Ed} {r0 s0 : c8} (hrR : r0 ∈ U) (hsR : s0 ∈ U) (hne0 : r0.1 ≠ s0.1)
  (h10 : e0 ∈ d0 r0.1 (b7 C bit r0.1 r0.2))
  (h20 : e0 ∈ d0 s0.1 (b7 C bit s0.1 s0.2)) :
  (k4 C).card + (i5 C).card + 51 + F.card <= C.gates.length + U.card := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh
  change C.eval _ = true at hh
  rw [hQuad Q hQ] at hh
  cases hh
 have hcap := o4 p0 l0 U hcov
 have hTop := F8 hm hr (i5 C) (λ j hj => g3.mp hj)
 have hEcost := W5 hm hr U hcoh hrR hsR hne0 h10 h20
 have hG := T2 (bit := bit) hr houtQ U F hF
 omega
private lemma zaw (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (R : Finset c8) (F : Finset ℕ)
  (hcoh : ∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1)
  (hcov : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R)
  (hF : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
    g ∉ i0 C bit U)
  {e0 : Ed} {r0 s0 : c8} (hrR : r0 ∈ R) (hsR : s0 ∈ R) (hne0 : r0.1 ≠ s0.1)
  (h10 : e0 ∈ d0 r0.1 (b7 C bit r0.1 r0.2))
  (h20 : e0 ∈ d0 s0.1 (b7 C bit s0.1 s0.2)) :
  ∃ a : ℕ, a + 55 + F.card <= C.gates.length + R.card /\
   51 <= 4 * a + (a8 C bit R).card := by
 classical
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad (h1 := h) (h2 := h)
  (λ g hg ht hg1 _ => hrest g hg ht hg1)
 have herase : ((i5 C).erase h).erase h = (i5 C).erase h :=
  erase_eq_of_notMem (notMem_erase _ _)
 rw [herase] at hS0c
 have hT : h ∈ i5 C := g3.mpr ⟨hh, t⟩
 have hcT := card_erase_add_one hT
 have hN := t4 hl1 hl2 hl e1 e2
 have hcv : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit (S0 ∪ R) := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj : j = h
  .rw [hj] at hv
   exact f0 subset_union_right (hcov (p, l) hinc hv)
  .exact f0 subset_union_left (hS0cov j hjand hjtop hj hj (p, l) hv)
 obtain ⟨c, hc⟩ := hcoh
 have hU : l4 C bit (S0 ∪ R) :=
  ⟨c, λ r hr' hn => (mem_union.mp hr').elim (hS0p r) (λ h' => hc r h' hn)⟩
 have hmf := zaq p0 l0 C bit hm hr hQuad (S0 ∪ R) hU hcv F (λ g hg =>
  ⟨(hF g hg).1, (hF g hg).2.1, (hF g hg).2.2.1, (hF g hg).2.2.2 (S0 ∪ R)
   (λ r hr' hnR => (mem_union.mp hr').elim (hS0p r) (λ h' => (hnR h').elim))⟩)
  (mem_union_right _ hrR) (mem_union_right _ hsR) hne0 h10 h20
 have hcap := o4 p0 l0 (S0 ∪ R) hcv
 rw [f3] at hcap
 have h1 := card_union_le (a8 C bit S0) (a8 C bit R)
 have h2 := g5 (C := C) (bit := bit) (R := S0)
 have h3 := card_union_le S0 R
 refine ⟨((i5 C).erase h).card, ?_, ?_⟩ <;> omega
private def B4 (C : Circuit) (bit : Bool) (J : ℕ -> Prop) (Q : Ed -> Prop) : Prop :=
 (∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) \/
 (∃ (c : Fin 27) (w w' : ℕ), a5 C bit w ∩ a5 C bit w' ⊆ e8 c /\
  (∀ e, Q e -> e ∈ d0 c (b7 C bit c w)) /\ (∀ e, Q e -> e ∈ d0 c (b7 C bit c w'))) \/
 (∃ r s : c8, a5 C bit r.2 ⊆ e8 r.1 /\ a5 C bit s.2 ⊆ e8 s.1 /\
  (∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ e ∈ d0 s.1 (b7 C bit s.1 s.2)) /\
  (a8 C bit {r, s}).card <= 7 /\ r.1 ≠ s.1 /\
  (∃ e0 : Ed, e0 ∈ d0 r.1 (b7 C bit r.1 r.2) /\ e0 ∈ d0 s.1 (b7 C bit s.1 s.2)) /\
  ∃ j, n4 C bit j /\ J j)
private lemma r7 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop} (r : c8)
  (hp : a5 C bit r.2 ⊆ e8 r.1)
  (h : ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) : B4 C bit J Q :=
 inl ⟨r, hp, h⟩
private lemma I5 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop}
  (hr : ReadsBack 27 C) (h : ∀ e, ¬ Q e) : B4 C bit J Q := by
 refine inl ⟨(0, 27 + C.gates.length), ?_, λ e he => (h e he).elim⟩
 intro i hi
 simp [a5, B3 hr (Nat.le_refl _)] at hi
private lemma T5 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop}
  (c : Fin 27) (w w' : ℕ) (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 c)
  (h1 : ∀ e, Q e -> e ∈ d0 c (b7 C bit c w))
  (h2 : ∀ e, Q e -> e ∈ d0 c (b7 C bit c w')) : B4 C bit J Q :=
 inr (inl ⟨c, w, w', hsub, h1, h2⟩)
private lemma Q0 {C : Circuit} {bit : Bool} {J : ℕ -> Prop} {Q : Ed -> Prop} (r s : c8)
  (hr : a5 C bit r.2 ⊆ e8 r.1) (hs : a5 C bit s.2 ⊆ e8 s.1)
  (h : ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2) \/ e ∈ d0 s.1 (b7 C bit s.1 s.2))
  (hcard : (a8 C bit {r, s}).card <= 7) (hne : r.1 ≠ s.1)
  (hov : ∃ e0 : Ed, e0 ∈ d0 r.1 (b7 C bit r.1 r.2) /\
   e0 ∈ d0 s.1 (b7 C bit s.1 s.2))
  (hj : ∃ j, n4 C bit j /\ J j) : B4 C bit J Q :=
 inr (inr ⟨r, s, hr, hs, h, hcard, hne, hov, hj⟩)
private lemma I6 {C : Circuit} {bit : Bool} {J J' : ℕ -> Prop} {P Q : Ed -> Prop}
  (h : B4 C bit J Q) (hJ : ∀ j, J j -> J' j) (hPQ : ∀ e, P e -> Q e) :
  B4 C bit J' P := by
 rcases h with ⟨r, hp, hc⟩ | ⟨c, w, w', hsub, h1, h2⟩ |
  ⟨r, s, hr, hs, hc, hcard, hne, hov, j, hjI, hjJ⟩
 .exact inl ⟨r, hp, λ e he => hc e (hPQ e he)⟩
 .exact inr (inl ⟨c, w, w', hsub, λ e he => h1 e (hPQ e he),
   λ e he => h2 e (hPQ e he)⟩)
 .exact inr (inr ⟨r, s, hr, hs, λ e he => hc e (hPQ e he), hcard, hne, hov,
   j, hjI, hJ j hjJ⟩)
private lemma K8 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hy : 1 < (a5 C bit y).card) :
  B4 C bit (Jw a b y) (λ e =>
   m6 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e) := by
 by_cases hE' : (a5 C bit a ∩ a5 C bit y).Nonempty
 .obtain ⟨p, hp⟩ := hE'
  have hp' := mem_inter.mp hp
  by_cases hDn : (a5 C bit a ∩ a5 C bit b).Nonempty
  .obtain ⟨q, hq⟩ := hDn
   have hq' := mem_inter.mp hq
   have heqD := c6 hq (f9 hD hy)
   have hyq := g7 hD hq
   by_cases hb1 : (a5 C bit b).card <= 1
   .have hB := c6 hq'.2 hb1
    apply r7 (q, y) hyq
    rintro e (he | he)
    .exact c9 heqD hD (Finset.Subset.refl _) he
    .exact d4 hB hE inter_subset_right he
   .have hAp := c6 hp (f9 hE (by omega))
    apply Q0 (q, y) (p, b) hyq (g7 hE hp)
    .rintro e (he | he)
     .exact inl (c9 heqD hD (Finset.Subset.refl _) he)
     .exact inr (c9 hAp hE (Finset.Subset.refl _) he)
    .exact y5 (hD q hq p hp'.2) hp'.2 hq'.2
    .exact M4 (hD q hq p hp'.2)
    .exact T4 (hD q hq p hp'.2) hp'.2 hq'.2
    .obtain ⟨j, hj, hjI⟩ := t8 hm hr hq'.1 hp'.1 (hD q hq p hp'.2)
     exact ⟨j, hjI, inl hj⟩
  .by_cases hBn : (a5 C bit b).Nonempty
   .obtain ⟨l, hl⟩ := hBn
    by_cases hb1 : (a5 C bit b).card <= 1
    .have hB := c6 hl hb1
     apply T5 l y a
     .intro u hu
      have hu' := mem_inter.mp hu
      exact g7 hE.symm hl (mem_inter.mpr ⟨hu'.2, hu'.1⟩)
     .rintro e (he | he)
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
      .exact d4 hB hE inter_subset_right he
     .rintro e (he | he)
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
      .exact d4 hB hE inter_subset_left he
    .have hAp := c6 hp (f9 hE (by omega))
     apply r7 (p, b) (g7 hE hp)
     rintro e (he | he)
     .exact (c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)).elim
     .exact c9 hAp hE (Finset.Subset.refl _) he
   .apply I5 hr
    rintro e (he | he)
    .exact c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)
    .exact c7 e (not_nonempty_iff_eq_empty.mp hBn ▸ he.2)
 .by_cases hDn : (a5 C bit a ∩ a5 C bit b).Nonempty
  .obtain ⟨q, hq⟩ := hDn
   have heqD := c6 hq (f9 hD hy)
   apply r7 (q, y) (g7 hD hq)
   rintro e (he | he)
   .exact c9 heqD hD (Finset.Subset.refl _) he
   .exact (c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)).elim
  .apply I5 hr
   rintro e (he | he)
   .exact c7 e (not_nonempty_iff_eq_empty.mp hDn ▸ he.1)
   .exact c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)
private lemma T6 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y))
  (hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b))
  (hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a)) :
  B4 C bit (Jw a b y) (λ e =>
   m6 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) e \/
   m6 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) e \/
   m6 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) e) := by
 by_cases hYn : (a5 C bit y).Nonempty
 .obtain ⟨c, hc⟩ := hYn
  by_cases hy1 : (a5 C bit y).card <= 1
  .have hY := c6 hc hy1
   have hsmall : ∀ U : Finset (Fin 27), (U ∩ a5 C bit y).card <= 1 := λ U =>
    (card_le_card inter_subset_right).trans hy1
   by_cases hcA : c ∈ a5 C bit a
   .have hcB : c ∉ a5 C bit b := λ h =>
     o5 _ (hE _ (mem_inter.mpr ⟨hcA, hc⟩) _ h)
    apply r7 (c, b) (g7 hE (mem_inter.mpr ⟨hcA, hc⟩))
    rintro e (he | he | he)
    .exact d4 hY hD inter_subset_right he
    .exact c9
      (c6 (mem_inter.mpr ⟨hcA, hc⟩) (hsmall _)) hE
      (Finset.Subset.refl _) he
    .exfalso
     have hzero : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hY, hcB]
     exact c7 e (hzero ▸ he.1)
   .have hzeroA : a5 C bit a ∩ a5 C bit y = ∅ := by simp [hY, hcA]
    by_cases hcB : c ∈ a5 C bit b
    .apply r7 (c, a) (g7 hF (mem_inter.mpr ⟨hcB, hc⟩))
     rintro e (he | he | he)
     .exact d4 hY hD inter_subset_left he
     .exact (c7 e (hzeroA ▸ he.1)).elim
     .exact c9
       (c6 (mem_inter.mpr ⟨hcB, hc⟩) (hsmall _)) hF
       (Finset.Subset.refl _) he
    .have hzeroB : a5 C bit b ∩ a5 C bit y = ∅ := by simp [hY, hcB]
     apply T5 c a b (g7 hD.symm hc)
     .rintro e (he | he | he)
      .exact d4 hY hD inter_subset_left he
      .exact (c7 e (hzeroA ▸ he.1)).elim
      .exact (c7 e (hzeroB ▸ he.1)).elim
     .rintro e (he | he | he)
      .exact d4 hY hD inter_subset_right he
      .exact (c7 e (hzeroA ▸ he.1)).elim
      .exact (c7 e (hzeroB ▸ he.1)).elim
  .have hy : 1 < (a5 C bit y).card := Nat.lt_of_not_ge hy1
   by_cases hF' : (a5 C bit b ∩ a5 C bit y).Nonempty
   .by_cases hE' : (a5 C bit a ∩ a5 C bit y).Nonempty
    .obtain ⟨p, hp⟩ := hE'
     obtain ⟨l, hl⟩ := hF'
     have hp' := mem_inter.mp hp
     have hl' := mem_inter.mp hl
     have hpl := hE _ hp _ hl'.1
     have hD0 : a5 C bit a ∩ a5 C bit b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact n5 (hD _ hq _ hp'.2) (hD _ hq _ hl'.2) hpl
     have hrE {u v : ℕ} {s t : Fin 27}
       (he : f4 (a5 C bit u ∩ a5 C bit y) (a5 C bit v))
       (hs : s ∈ a5 C bit u ∩ a5 C bit y) (ht : t ∈ a5 C bit v)
       (e : Ed) (h : m6 (a5 C bit u ∩ a5 C bit y) (a5 C bit v) e) :
       e ∈ d0 s (b7 C bit s v) \/ e ∈ d0 t (b7 C bit t u) := by
      by_cases hcard : (a5 C bit v).card <= 1
      .exact inr (d4 (c6 ht hcard) he
        inter_subset_left h)
      .exact inl (c9
        (c6 hs (f9 he (by omega)))
        he (Finset.Subset.refl _) h)
     apply Q0 (p, b) (l, a) (g7 hE hp) (g7 hF hl)
     .rintro e (he | he | he)
      .exact (c7 e (hD0 ▸ he.1)).elim
      .exact hrE hE hp hl'.1 e he
      .exact (hrE hF hl hp'.1 e he).symm
     .exact y5 hpl hl'.1 hp'.1
     .exact M4 hpl
     .exact T4 hpl hl'.1 hp'.1
     .obtain ⟨j, hj, hjI⟩ := t8 hm hr hp'.2 hl'.2 hpl
      exact ⟨j, hjI, inr (inr hj)⟩
    .have hD' : f4 (a5 C bit b ∩ a5 C bit a) (a5 C bit y) := by
      rw [inter_comm]
      exact hD
     apply I6 (K8 hm hr hD' hF hy)
     .intro j hj
      rcases hj with h | h | h
      .exact inr (inl h)
      .exact inl h
      .exact inr (inr h)
     .rintro e (he | he | he)
      .left
       rw [inter_comm]
       exact he
      .exact (c7 e (not_nonempty_iff_eq_empty.mp hE' ▸ he.1)).elim
      .exact inr he
   .apply I6 (K8 hm hr hD hE hy) (λ j hj => hj)
    rintro e (he | he | he)
    .exact inl he
    .exact inr he
    .exact (c7 e (not_nonempty_iff_eq_empty.mp hF' ▸ he.1)).elim
 .apply I5 hr
  have he0 := not_nonempty_iff_eq_empty.mp hYn
  rintro e (h | h | h)
  .exact c7 e (he0 ▸ h.2)
  .exact c7 e (by simpa [he0] using h.1)
  .exact c7 e (by simpa [he0] using h.1)
private lemma E9 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {a b y : ℕ}
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b) /\
    d8 (a7 Q ++ [bit]) (a5 C bit y))) :
  B4 C bit (Jw a b y) (λ e => a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
   a6 e (a5 C bit y)) := by
 by_cases hYf : (26 : Fin 27) ∈ a5 C bit y
 .have hab : f4 (a5 C bit a) (a5 C bit b) :=
   i4 c5 c5 (λ Q hQ ha hb =>
    hs Q hQ ⟨ha, hb, k9 (b9 Q) hYf⟩)
  obtain ⟨r, hrp, hrc⟩ := k6 hr hab
  exact r7 r hrp (λ e he => hrc e he.1 he.2.1)
 .by_cases hAf : (26 : Fin 27) ∈ a5 C bit a
  .have hby : f4 (a5 C bit b) (a5 C bit y) :=
    i4 c5 c5 (λ Q hQ hb hy =>
     hs Q hQ ⟨k9 (b9 Q) hAf, hb, hy⟩)
   obtain ⟨r, hrp, hrc⟩ := k6 hr hby
   exact r7 r hrp (λ e he => hrc e he.2.1 he.2.2)
  .by_cases hBf : (26 : Fin 27) ∈ a5 C bit b
   .have hay : f4 (a5 C bit a) (a5 C bit y) :=
     i4 c5 c5 (λ Q hQ ha hy =>
      hs Q hQ ⟨ha, k9 (b9 Q) hBf, hy⟩)
    obtain ⟨r, hrp, hrc⟩ := k6 hr hay
    exact r7 r hrp (λ e he => hrc e he.1 he.2.2)
   .have hD : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hab hy
     exact hs Q hQ ⟨j0 inter_subset_left hab,
      j0 inter_subset_right hab, hy⟩
    have hE : f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hay hb
     exact hs Q hQ ⟨j0 inter_subset_left hay, hb,
      j0 inter_subset_right hay⟩
    have hF : f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) := by
     apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
     intro Q hQ hby ha
     exact hs Q hQ ⟨ha, j0 inter_subset_left hby,
      j0 inter_subset_right hby⟩
    apply I6 (T6 hm hr hD hE hF) (λ j hj => hj)
    rintro e ⟨ha, hb, hy⟩
    rcases n9 hAf hBf hYf ha hb hy with h | h | h
    .exact inl h
    .exact inr (inl h)
    .exact inr (inr h)
private lemma Q3 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hx : x ∈ (gateAt C h).inputs) (hy : y ∈ (gateAt C h).inputs)
  (hxy : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P x /\ P y)
  (rx1 : OrReaches 27 C x l1) (rx2 : OrReaches 27 C x l2)
  (ry1 : ¬ OrReaches 27 C y l1) (ry2 : ¬ OrReaches 27 C y l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 have core := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
 have hfull : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    a9 C (s ++ [bit]) x /\ a9 C (s ++ [bit]) y) := by
  intro s hlen
  rw [g9 hr hh (d9 _ _ hlen), hxy]
 have hyY : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) y ↔ d8 (s ++ [bit]) (a5 C bit y)) := by
  intro s hlen
  rw [q6 hm hr hu hl1 hl2 hh hy hlen]
  constructor
  .rintro (h' | h' | h')
   .exact h'
   .exact (ry1 h'.1).elim
   .exact (ry2 h'.1).elim
  .exact inl
 have hxX : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) x ↔ d8 (s ++ [bit]) (a5 C bit x) \/
    a9 C (s ++ [bit]) (27 + l1) \/ a9 C (s ++ [bit]) (27 + l2)) := by
  intro s hlen
  rw [q6 hm hr hu hl1 hl2 hh hx hlen]
  constructor
  .rintro (h' | h' | h')
   .exact inl h'
   .exact inr (inl h'.2)
   .exact inr (inr h'.2)
  .rintro (h' | h' | h')
   .exact inl h'
   .exact inr (inl ⟨rx1, h'⟩)
   .exact inr (inr ⟨rx2, h'⟩)
 obtain ⟨gr, hgr⟩ : ∃ g, g ∈ g8 C := by
  rcases w5 hr x l1 rx1 with hx1 | ⟨g, hglt, hgo, _, hgm⟩
  .exfalso
   have rx2' := rx2
   rw [hx1, f5 hr] at rx2'
   obtain ⟨j, _, hj, hcase⟩ := rx2'
   have hjl : j = l1 := by omega
   rw [hjl] at hcase
   rcases hcase with h' | ⟨h', _⟩
   .exact hl h'.symm
   .rw [hl1] at h'
    cases h'
  .exact ⟨g, mem_filter.mpr ⟨mem_range.mpr hglt, hgo, l1, hl1, hgm, e1⟩⟩
 have hgrF : gr < C.gates.length /\ (gateAt C gr).op = .or /\ gr ∉ j6 C /\
   ∀ U : Finset c8, gr ∉ i0 C bit U :=
  ⟨(k3 (bit := bit) (U := ∅) hr hgr).1, (k3 (bit := bit) (U := ∅) hr hgr).2.1,
   (k3 (bit := bit) (U := ∅) hr hgr).2.2.1,
   λ U => (k3 (bit := bit) (U := U) hr hgr).2.2.2⟩
 by_cases hY1 : (a5 C bit y).card <= 1 /\ (26 : Fin 27) ∉ a5 C bit y
 .by_cases hYn : (a5 C bit y).Nonempty
  .obtain ⟨c, hc⟩ := hYn
   have hYc := c6 hc hY1.1
   have hc26 : c ≠ 26 := λ h' => hY1.2 (h' ▸ hc)
   obtain ⟨R, hRcard, hRc, hRm⟩ : ∃ R : Finset c8, R.card <= 4 /\ (∀ r ∈ R, r.1 = c) /\
     ∀ u ∈ e8 c, ((c, u.val) : c8) ∈ R := by
    refine ⟨(e8 c).image (λ u => ((c, u.val) : c8)),
     card_image_le.trans (B8 c), ?_, ?_⟩
    .intro r hr'
     obtain ⟨u, _, rfl⟩ := mem_image.mp hr'
     rfl
    .intro u hu
     exact mem_image.mpr ⟨u, hu, rfl⟩
   have hcov : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
     a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R := by
    intro e hinc he
    have hy' := f8.mp ((hyY _ (d7 e.1 e.2)).mp
     ((hfull _ (d7 e.1 e.2)).mp he).2)
    rw [hYc] at hy'
    have hnear : e9 (pt e.1) (ln e.2) :=
     m8.mpr ⟨e.1, e.2, hinc, inl ⟨rfl, rfl⟩⟩
    rcases hy' with hp | hp | hp
    .have hcp : pt e.1 = c := mem_singleton.mp hp
     have hact : j3 bit (ln e.2) := by
      left
      have hv := o2 e.2
      change (s6 e.2).val < 26
      omega
     have hmem : ln e.2 ∈ e8 c := by
      rw [<- hcp]
      exact e7.mpr hnear
     apply g6 ((c, (ln e.2).val) : c8) (hRm _ hmem)
     change e ∈ d0 c (b7 C bit c (ln e.2).val)
     rw [<- hcp]
     apply q5
     refine mem_inter.mpr ⟨?_, e7.mpr hnear⟩
     rw [v4 hact]
     exact mem_singleton_self _
    .have hcl : ln e.2 = c := mem_singleton.mp hp
     have hact : j3 bit (pt e.1) := by
      left
      have hv := Q8 e.1
      have hlt := e.1.isLt
      change (J9 e.1).val < 26
      omega
     have hmem : pt e.1 ∈ e8 c := by
      rw [<- hcl]
      exact e7.mpr (h9 hnear)
     apply g6 ((c, (pt e.1).val) : c8) (hRm _ hmem)
     change e ∈ d0 c (b7 C bit c (pt e.1).val)
     rw [<- hcl]
     apply r5
     refine mem_inter.mpr ⟨?_, e7.mpr (h9 hnear)⟩
     rw [v4 hact]
     exact mem_singleton_self _
    .exact (hc26 (mem_singleton.mp hp).symm).elim
   obtain ⟨a, h1, h2⟩ := core R {gr} ⟨c, λ r hr' hn => (hn (hRc r hr')).elim⟩ hcov
    (λ g hg => by
     rw [mem_singleton.mp hg]
     exact ⟨hgrF.1, hgrF.2.1, hgrF.2.2.1, λ U _ => hgrF.2.2.2 U⟩)
   have hk := l9 (C := C) (bit := bit) hRc
   have hF1 : ({gr} : Finset ℕ).card = 1 := card_singleton gr
   change 63 <= C.gates.length
   omega
  .have hY0 := not_nonempty_iff_eq_empty.mp hYn
   obtain ⟨a, h1, h2⟩ := core ∅ ∅ ⟨0, λ r hr' _ => (notMem_empty r hr').elim⟩
    (λ e _ he => by
     have hy' := f8.mp ((hyY _ (d7 e.1 e.2)).mp
      ((hfull _ (d7 e.1 e.2)).mp he).2)
     rw [hY0] at hy'
     exact (c7 e hy').elim)
    (λ g hg => (notMem_empty g hg).elim)
   rw [G3] at h2
   simp only [card_empty] at h1 h2
   change 63 <= C.gates.length
   omega
 .have hYne : (a5 C bit y).Nonempty := by
   by_contra hne
   apply hY1
   rw [not_nonempty_iff_eq_empty.mp hne]
   exact ⟨by simp, by simp⟩
  obtain ⟨iy, hiy⟩ := hYne
  have hlowdec : ∀ lo, (gateAt C lo).op = .and ->
    (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo) -> OrReaches 27 C x lo ->
    ∃ a b, a ∈ (gateAt C lo).inputs /\ b ∈ (gateAt C lo).inputs /\
     ∀ s : List Bool, s.length = 26 ->
      (a9 C (s ++ [bit]) (27 + lo) ↔
       d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b)) := by
   intro lo hlo hp hrx
   rcases n8 hm hlo with hz | ⟨a, b, ha, hb, hab⟩
   .exfalso
    obtain ⟨Q, hQ, hqi⟩ := n7 hiy
    apply hsq Q hQ
    apply (hfull _ (b9 Q)).mpr
    refine ⟨?_, (hyY _ (b9 Q)).mpr ⟨iy, hiy, hqi⟩⟩
    apply o7 hr _ (d9 _ _ (b9 Q)) x lo hrx
    apply (g9 hr hlo (d9 _ _ (b9 Q))).mpr
    simp [hz]
   .exact ⟨a, b, ha, hb, λ s hlen => by
     rw [g9 hr hlo (d9 _ _ hlen), hab,
      o1 hm hr hlo hp ha hlen, o1 hm hr hlo hp hb hlen]⟩
  obtain ⟨a1, b1, ha1, hb1, hlow1⟩ := hlowdec l1 hl1 hp1 rx1
  obtain ⟨a2, b2, ha2, hb2, hlow2⟩ := hlowdec l2 hl2 hp2 rx2
  have hH : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1)) \/
      (d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2))) /\
     d8 (s ++ [bit]) (a5 C bit y)) := by
   intro s hlen
   rw [hfull s hlen, hxX s hlen, hyY s hlen, hlow1 s hlen, hlow2 s hlen]
  have hXY : f4 (a5 C bit x) (a5 C bit y) :=
   i4 c5 c5 (λ Q hQ h1 h2 =>
    hsq Q hQ ((hH _ (b9 Q)).mpr ⟨inl h1, h2⟩))
  have hs1 : ∀ Q, d6 Q ->
    ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a1) /\
     d8 (a7 Q ++ [bit]) (a5 C bit b1) /\
     d8 (a7 Q ++ [bit]) (a5 C bit y)) := λ Q hQ hq =>
   hsq Q hQ ((hH _ (b9 Q)).mpr ⟨inr (inl ⟨hq.1, hq.2.1⟩), hq.2.2⟩)
  have hs2 : ∀ Q, d6 Q ->
    ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a2) /\
     d8 (a7 Q ++ [bit]) (a5 C bit b2) /\
     d8 (a7 Q ++ [bit]) (a5 C bit y)) := λ Q hQ hq =>
   hsq Q hQ ((hH _ (b9 Q)).mpr ⟨inr (inr ⟨hq.1, hq.2.1⟩), hq.2.2⟩)
  have hedge : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
    m6 (a5 C bit x) (a5 C bit y) e \/
    (a6 e (a5 C bit a1) /\ a6 e (a5 C bit b1) /\
     a6 e (a5 C bit y)) \/
    (a6 e (a5 C bit a2) /\ a6 e (a5 C bit b2) /\
     a6 e (a5 C bit y)) := by
   intro e he
   obtain ⟨h1, h2⟩ := (hH _ (d7 e.1 e.2)).mp he
   have hy' := f8.mp h2
   rcases h1 with h1 | h1 | h1
   .exact inl ⟨f8.mp h1, hy'⟩
   .exact inr (inl ⟨f8.mp h1.1, f8.mp h1.2, hy'⟩)
   .exact inr (inr ⟨f8.mp h1.1, f8.mp h1.2, hy'⟩)
  by_cases hXn : (a5 C bit x).Nonempty
  .obtain ⟨q, hq⟩ := hXn
   have hYq : a5 C bit y ⊆ e8 q := g7 hXY hq
   have h26 : (26 : Fin 27) ∉ a5 C bit y := λ h' => J3 q (hYq h')
   have hy2 : 1 < (a5 C bit y).card := by
    by_contra hle
    exact hY1 ⟨by omega, h26⟩
   have hX1 : (a5 C bit x).card <= 1 := f9 hXY hy2
   have hXq := c6 hq hX1
   obtain ⟨r1, hr1p, hr1c⟩ := K7 hr hYq hy2 hs1
   obtain ⟨r2, hr2p, hr2c⟩ := K7 hr hYq hy2 hs2
   obtain ⟨g, g', hgg, hgP, hgP'⟩ := W4 (bit := bit) hm hr hl1 hl2 hl rx1 rx2 ⟨q, hq⟩
   have hfree : ∀ g0 : ℕ, (g0 < C.gates.length /\ (gateAt C g0).op = .or /\
     OrReaches 27 C x g0 /\
     (OrReaches 27 C (27 + g0) l1 \/ OrReaches 27 C (27 + g0) l2)) ->
     g0 < C.gates.length /\ (gateAt C g0).op = .or /\ g0 ∉ j6 C /\
      ∀ U : Finset c8, g0 ∉ i0 C bit U := by
    intro g0 hg0
    rcases hg0.2.2.2 with h' | h'
    .exact O0 hr hg0.1 hg0.2.1 hg0.2.2.1 h' e1 hX1
    .exact O0 hr hg0.1 hg0.2.1 hg0.2.2.1 h' e2 hX1
   have hm0 : ((q, y) : c8) ∈ ({(q, y), r1, r2} : Finset c8) := mem_insert_self _ _
   have hm1 : r1 ∈ ({(q, y), r1, r2} : Finset c8) :=
    mem_insert_of_mem (mem_insert_self _ _)
   have hm2 : r2 ∈ ({(q, y), r1, r2} : Finset c8) :=
    mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
   obtain ⟨a, h1, h2⟩ := core {(q, y), r1, r2} {g, g'}
    ⟨0, λ r hr' _ => by
     rcases mem_insert.mp hr' with h' | h'
     .rw [h']
      exact hYq
     .rcases mem_insert.mp h' with h' | h'
      .rw [h']
       exact hr1p
      .rw [mem_singleton.mp h']
       exact hr2p⟩
    (λ e _ he => by
     rcases hedge e he with hb | ht | ht
     .exact g6 ((q, y) : c8) hm0
       (c9 hXq hXY (Finset.Subset.refl _) hb)
     .rcases hr1c e ht.1 ht.2.1 ht.2.2 with h' | h'
      .exact g6 ((q, y) : c8) hm0 h'
      .exact g6 r1 hm1 h'
     .rcases hr2c e ht.1 ht.2.1 ht.2.2 with h' | h'
      .exact g6 ((q, y) : c8) hm0 h'
      .exact g6 r2 hm2 h')
    (λ g0 hg0 => by
     rcases mem_insert.mp hg0 with h' | h'
     .rw [h']
      exact ⟨(hfree g hgP).1, (hfree g hgP).2.1, (hfree g hgP).2.2.1,
       λ U _ => (hfree g hgP).2.2.2 U⟩
     .rw [mem_singleton.mp h']
      exact ⟨(hfree g' hgP').1, (hfree g' hgP').2.1, (hfree g' hgP').2.2.1,
       λ U _ => (hfree g' hgP').2.2.2 U⟩)
   have hR3 : ({(q, y), r1, r2} : Finset c8).card <= 3 := card_le_three
   have hk := g5 (C := C) (bit := bit) (R := {(q, y), r1, r2})
   have hF2 : ({g, g'} : Finset ℕ).card = 2 := card_pair hgg
   change 63 <= C.gates.length
   omega
  .have hX0 := not_nonempty_iff_eq_empty.mp hXn
   have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
    intro Q hQ hh'
    change C.eval _ = true at hh'
    rw [hQuad Q hQ] at hh'
    cases hh'
   have coreD := zaw p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
   have hedge' : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
     (a6 e (a5 C bit a1) /\ a6 e (a5 C bit b1) /\
      a6 e (a5 C bit y)) \/
     (a6 e (a5 C bit a2) /\ a6 e (a5 C bit b2) /\
      a6 e (a5 C bit y)) := by
    intro e he
    rcases hedge e he with hb | ht | ht
    .exact (c7 e (hX0 ▸ hb.1)).elim
    .exact inl ht
    .exact inr ht
   have C1 := E9 (bit := bit) (a := a1) (b := b1) (y := y) hm hr hs1
   have C2 := E9 (bit := bit) (a := a2) (b := b2) (y := y) hm hr hs2
   have fin : ∀ (Ra Rb : Finset c8) (F : Finset ℕ),
     (∃ c : Fin 27, ∀ r ∈ Ra ∪ Rb, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
     (∀ e : Ed, (a6 e (a5 C bit a1) /\ a6 e (a5 C bit b1) /\
      a6 e (a5 C bit y)) -> e ∈ a8 C bit Ra) ->
     (∀ e : Ed, (a6 e (a5 C bit a2) /\ a6 e (a5 C bit b2) /\
      a6 e (a5 C bit y)) -> e ∈ a8 C bit Rb) ->
     (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
      ∀ U : Finset c8, (∀ r ∈ U, r ∉ Ra ∪ Rb -> a5 C bit r.2 ⊆ e8 r.1) ->
       g ∉ i0 C bit U) ->
     ∃ a : ℕ, a + 54 + F.card <= C.gates.length + (Ra.card + Rb.card) /\
      51 <= 4 * a + ((a8 C bit Ra).card + (a8 C bit Rb).card) := by
    intro Ra Rb F hc ha hb hF
    obtain ⟨a, h1, h2⟩ := core (Ra ∪ Rb) F hc (λ e _ he => by
     rcases hedge' e he with h' | h'
     .exact f0 subset_union_left (ha e h')
     .exact f0 subset_union_right (hb e h')) hF
    rw [f3] at h2
    have h3 := card_union_le (a8 C bit Ra) (a8 C bit Rb)
    have h4 := card_union_le Ra Rb
    exact ⟨a, by omega, by omega⟩
   have finD : ∀ (Ra Rb : Finset c8) (F : Finset ℕ) (e0 : Ed) (r0 s0 : c8),
     (∃ c : Fin 27, ∀ r ∈ Ra ∪ Rb, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
     (∀ e : Ed, (a6 e (a5 C bit a1) /\ a6 e (a5 C bit b1) /\
      a6 e (a5 C bit y)) -> e ∈ a8 C bit Ra) ->
     (∀ e : Ed, (a6 e (a5 C bit a2) /\ a6 e (a5 C bit b2) /\
      a6 e (a5 C bit y)) -> e ∈ a8 C bit Rb) ->
     (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
      ∀ U : Finset c8, (∀ r ∈ U, r ∉ Ra ∪ Rb -> a5 C bit r.2 ⊆ e8 r.1) ->
       g ∉ i0 C bit U) ->
     r0 ∈ Ra ∪ Rb -> s0 ∈ Ra ∪ Rb -> r0.1 ≠ s0.1 ->
     e0 ∈ d0 r0.1 (b7 C bit r0.1 r0.2) -> e0 ∈ d0 s0.1 (b7 C bit s0.1 s0.2) ->
     ∃ a : ℕ, a + 55 + F.card <= C.gates.length + (Ra.card + Rb.card) /\
      51 <= 4 * a + ((a8 C bit Ra).card + (a8 C bit Rb).card) := by
    intro Ra Rb F e0 r0 s0 hc ha hb hF hr0 hs0 hne0 h10 h20
    obtain ⟨a, h1, h2⟩ := coreD (Ra ∪ Rb) F hc (λ e _ he => by
     rcases hedge' e he with h' | h'
     .exact f0 subset_union_left (ha e h')
     .exact f0 subset_union_right (hb e h')) hF hr0 hs0 hne0 h10 h20
    rw [f3] at h2
    have h3 := card_union_le (a8 C bit Ra) (a8 C bit Rb)
    have h4 := card_union_le Ra Rb
    exact ⟨a, by omega, by omega⟩
   have one : ∀ r : c8, ({r} : Finset c8).card = 1 := λ r => card_singleton r
   have two : ∀ r s : c8, ({r, s} : Finset c8).card <= 2 := λ r s =>
    (card_insert_le _ _).trans (by simp)
   have k1 : ∀ r : c8, (a8 C bit {r}).card <= 4 := λ r =>
    (g5 (C := C) (bit := bit) (R := {r})).trans (by simp)
   have pure1 : ∀ r : c8, a5 C bit r.2 ⊆ e8 r.1 -> d5 C bit {r} := by
    intro r hp z hz
    rw [mem_singleton.mp hz]
    exact hp
   have pureU : ∀ Ra Rb : Finset c8, d5 C bit Ra -> d5 C bit Rb ->
     ∃ c : Fin 27, ∀ r ∈ Ra ∪ Rb, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1 :=
    λ Ra Rb ha hb => ⟨0, λ r hr' _ => (mem_union.mp hr').elim (ha r) (hb r)⟩
   have cohL : ∀ (c : Fin 27) (w : ℕ) (Rb : Finset c8), d5 C bit Rb ->
     ∃ c' : Fin 27, ∀ r ∈ ({(c, w)} : Finset c8) ∪ Rb, r.1 ≠ c' ->
      a5 C bit r.2 ⊆ e8 r.1 := by
    intro c w Rb hRb
    refine ⟨c, λ r hr' hn => ?_⟩
    rcases mem_union.mp hr' with h' | h'
    .rw [mem_singleton.mp h'] at hn
     exact (hn rfl).elim
    .exact hRb r h'
   have cohR : ∀ (c : Fin 27) (w : ℕ) (Ra : Finset c8), d5 C bit Ra ->
     ∃ c' : Fin 27, ∀ r ∈ Ra ∪ ({(c, w)} : Finset c8), r.1 ≠ c' ->
      a5 C bit r.2 ⊆ e8 r.1 := by
    intro c w Ra hRa
    refine ⟨c, λ r hr' hn => ?_⟩
    rcases mem_union.mp hr' with h' | h'
    .exact hRa r h'
    .rw [mem_singleton.mp h'] at hn
     exact (hn rfl).elim
   have hF0 : ∀ R' : Finset c8, ∀ g ∈ (∅ : Finset ℕ), g < C.gates.length /\
     (gateAt C g).op = .or /\ g ∉ j6 C /\
     ∀ U : Finset c8, (∀ r ∈ U, r ∉ R' -> a5 C bit r.2 ⊆ e8 r.1) ->
      g ∉ i0 C bit U := λ _ g hg => (notMem_empty g hg).elim
   have hFr : ∀ R' : Finset c8, gr < C.gates.length /\
     (gateAt C gr).op = .or /\ gr ∉ j6 C /\
     ∀ U : Finset c8, (∀ r ∈ U, r ∉ R' -> a5 C bit r.2 ⊆ e8 r.1) ->
      gr ∉ i0 C bit U :=
    λ _ => ⟨hgrF.1, hgrF.2.1, hgrF.2.2.1, λ U _ => hgrF.2.2.2 U⟩
   have hFi : ∀ R' : Finset c8, d5 C bit R' -> ∀ g, n4 C bit g ->
     g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
     ∀ U : Finset c8, (∀ r ∈ U, r ∉ R' -> a5 C bit r.2 ⊆ e8 r.1) ->
      g ∉ i0 C bit U := by
    intro R' hR' g hg
    have hPU : ∀ U : Finset c8, (∀ r ∈ U, r ∉ R' -> a5 C bit r.2 ⊆ e8 r.1) ->
      d5 C bit U := by
     intro U hU r hrU
     by_cases hrR : r ∈ R'
     .exact hR' r hrR
     .exact hU r hrU hrR
    have hP0 : d5 C bit (∅ : Finset c8) :=
     λ r hr' => (notMem_empty r hr').elim
    exact ⟨hg.1, hg.2.1, (m9 hr houtQ hP0 hg).2.2.1,
     λ U hU => (m9 hr houtQ (hPU U hU) hg).2.2.2⟩
   have hnr : ∀ j, n4 C bit j -> Jw a1 b1 y j -> j ∉ g8 C := by
    intro j hjI hjJ hjR
    obtain ⟨_, l, hland, hlm, _⟩ := (mem_filter.mp hjR).2
    have hlin : InCone 27 C l j := (k5 hr l j).mpr
     ⟨hjI.1, 27 + l, hlm, Nat.le_add_right 27 l, inl (by omega)⟩
    rcases hjJ with h' | h' | h'
    .have hjl : InCone 27 C j l1 := (k5 hr j l1).mpr
      ⟨e5 hl1, a1, ha1, by omega, inl (by omega)⟩
     exact hp1 l hland (o3 hr l1 l j hlin hjl)
    .have hjl : InCone 27 C j l1 := (k5 hr j l1).mpr
      ⟨e5 hl1, b1, hb1, by omega, inl (by omega)⟩
     exact hp1 l hland (o3 hr l1 l j hlin hjl)
    .have hreach : OrReaches 27 C y l := (f5 hr y l).mpr
      ⟨j, hjI.1, h'.symm, inr ⟨hjI.2.1, 27 + l, hlm,
       j7 hr (e5 hland)⟩⟩
     have hjh : InCone 27 C j h := (k5 hr j h).mpr
      ⟨e5 hh, y, hy, by omega, inl (by omega)⟩
     rcases hu l hland (o3 hr h l j hlin hjh) with h'' | h''
     .rw [h''] at hreach
      exact ry1 hreach
     .rw [h''] at hreach
      exact ry2 hreach
   have hgr1 : ({gr} : Finset ℕ).card = 1 := card_singleton gr
   change 63 <= C.gates.length
   rcases C1 with ⟨r1, hr1p, hc1v⟩ | ⟨c1, w1, w1', hsub1, hc1a, hc1b⟩ |
     ⟨r1, s1, hr1p, hs1p, hc1v, hk1, hne1, ⟨e01, he1a, he1b⟩, j1, hj1I, hj1J⟩
   .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
      ⟨r2, s2, hr2p, hs2p, hc2v, hk2, hne2, ⟨e02, he2a, he2b⟩, j2, hj2I, hj2J⟩
    .obtain ⟨a, h1, h2⟩ := fin {r1} {r2} ∅ (pureU _ _ (pure1 r1 hr1p) (pure1 r2 hr2p))
      (λ e he => by
       rw [e6]
       exact hc1v e he)
      (λ e he => by
       rw [e6]
       exact hc2v e he) (hF0 _)
     have q1 := one r1
     have q2 := one r2
     have q3 := k1 r1
     have q4 := k1 r2
     simp only [card_empty] at h1
     omega
    .obtain ⟨a, h1, h2⟩ := fin {r1} {(c2, w2)} ∅ (cohR c2 w2 _ (pure1 r1 hr1p))
      (λ e he => by
       rw [e6]
       exact hc1v e he)
      (λ e he => by
       rw [e6]
       exact hc2a e he) (hF0 _)
     have q1 := one r1
     have q2 := one (c2, w2)
     have q3 := k1 r1
     have q4 := k1 (c2, w2)
     simp only [card_empty] at h1
     omega
    .obtain ⟨a, h1, h2⟩ := finD {r1} {r2, s2} {gr} e02 r2 s2
      (pureU _ _ (pure1 r1 hr1p) (i9 hr2p hs2p))
      (λ e he => by
       rw [e6]
       exact hc1v e he)
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc2v e he)
      (λ g hg => by
       rw [mem_singleton.mp hg]
       exact hFr _)
      (mem_union_right _ (mem_insert_self _ _))
      (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
      hne2 he2a he2b
     have q1 := one r1
     have q2 := two r2 s2
     have q3 := k1 r1
     omega
   .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
      ⟨r2, s2, hr2p, hs2p, hc2v, hk2, hne2, ⟨e02, he2a, he2b⟩, j2, hj2I, hj2J⟩
    .obtain ⟨a, h1, h2⟩ := fin {(c1, w1)} {r2} ∅ (cohL c1 w1 _ (pure1 r2 hr2p))
      (λ e he => by
       rw [e6]
       exact hc1a e he)
      (λ e he => by
       rw [e6]
       exact hc2v e he) (hF0 _)
     have q1 := one (c1, w1)
     have q2 := one r2
     have q3 := k1 (c1, w1)
     have q4 := k1 r2
     simp only [card_empty] at h1
     omega
    .by_cases hcc : c1 = c2
     .obtain ⟨a, h1, h2⟩ := fin {(c1, w1)} {(c2, w2)} ∅
       ⟨c1, λ r hr' hn => by
        rcases mem_union.mp hr' with h' | h'
        .rw [mem_singleton.mp h'] at hn
         exact (hn rfl).elim
        .rw [mem_singleton.mp h'] at hn
         exact (hn hcc.symm).elim⟩
       (λ e he => by
        rw [e6]
        exact hc1a e he)
       (λ e he => by
        rw [e6]
        exact hc2a e he) (hF0 _)
      have q1 := one (c1, w1)
      have q2 := one (c2, w2)
      have q3 := k1 (c1, w1)
      have q4 := k1 (c2, w2)
      simp only [card_empty] at h1
      omega
     .obtain ⟨v1, Z1, G1, n1, hv1, hZ1p, hZ1c, hG1c, hG1I, hZ1k, hZ1cov⟩ :=
       E7 hm hr hsub1
      obtain ⟨v2, Z2, G2, n2, hv2, hZ2p, hZ2c, hG2c, hG2I, hZ2k, hZ2cov⟩ :=
       E7 hm hr hsub2
      have hPZ : d5 C bit (Z1 ∪ Z2) := λ r hr' =>
       (mem_union.mp hr').elim (hZ1p r) (hZ2p r)
      obtain ⟨a, h1, h2⟩ := fin Z1 Z2 (G1 ∪ G2) (pureU _ _ hZ1p hZ2p)
       (by
        intro e he
        rcases hv1 with h' | h'
        .rw [h'] at hZ1cov
         exact hZ1cov e (hc1a e he)
        .rw [h'] at hZ1cov
         exact hZ1cov e (hc1b e he))
       (by
        intro e he
        rcases hv2 with h' | h'
        .rw [h'] at hZ2cov
         exact hZ2cov e (hc2a e he)
        .rw [h'] at hZ2cov
         exact hZ2cov e (hc2b e he))
       (by
        intro g hg
        rcases mem_union.mp hg with h' | h'
        .exact hFi _ hPZ g (hG1I g h')
        .exact hFi _ hPZ g (hG2I g h'))
      have hg1 := card_le_card (subset_union_left : G1 ⊆ G1 ∪ G2)
      have hg2 := card_le_card (subset_union_right : G2 ⊆ G1 ∪ G2)
      omega
    .obtain ⟨a, h1, h2⟩ := finD {(c1, w1)} {r2, s2} {gr} e02 r2 s2
      (cohL c1 w1 _ (i9 hr2p hs2p))
      (λ e he => by
       rw [e6]
       exact hc1a e he)
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc2v e he)
      (λ g hg => by
       rw [mem_singleton.mp hg]
       exact hFr _)
      (mem_union_right _ (mem_insert_self _ _))
      (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
      hne2 he2a he2b
     have q1 := one (c1, w1)
     have q2 := two r2 s2
     have q3 := k1 (c1, w1)
     omega
   .rcases C2 with ⟨r2, hr2p, hc2v⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩ |
      ⟨r2, s2, hr2p, hs2p, hc2v, hk2, hne2, ⟨e02, he2a, he2b⟩, j2, hj2I, hj2J⟩
    .obtain ⟨a, h1, h2⟩ := finD {r1, s1} {r2} {gr} e01 r1 s1
      (pureU _ _ (i9 hr1p hs1p) (pure1 r2 hr2p))
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc1v e he)
      (λ e he => by
       rw [e6]
       exact hc2v e he)
      (λ g hg => by
       rw [mem_singleton.mp hg]
       exact hFr _)
      (mem_union_left _ (mem_insert_self _ _))
      (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
      hne1 he1a he1b
     have q1 := two r1 s1
     have q2 := one r2
     have q3 := k1 r2
     omega
    .obtain ⟨a, h1, h2⟩ := finD {r1, s1} {(c2, w2)} {gr} e01 r1 s1
      (cohR c2 w2 _ (i9 hr1p hs1p))
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc1v e he)
      (λ e he => by
       rw [e6]
       exact hc2a e he)
      (λ g hg => by
       rw [mem_singleton.mp hg]
       exact hFr _)
      (mem_union_left _ (mem_insert_self _ _))
      (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
      hne1 he1a he1b
     have q1 := two r1 s1
     have q2 := one (c2, w2)
     have q3 := k1 (c2, w2)
     omega
    .have hPR : d5 C bit (({r1, s1} : Finset c8) ∪ {r2, s2}) := λ r hr' =>
      (mem_union.mp hr').elim (i9 hr1p hs1p r) (i9 hr2p hs2p r)
     have hgj : gr ≠ j1 := λ h' => hnr j1 hj1I hj1J (h' ▸ hgr)
     obtain ⟨a, h1, h2⟩ := finD {r1, s1} {r2, s2} {gr, j1} e01 r1 s1
      (pureU _ _ (i9 hr1p hs1p) (i9 hr2p hs2p))
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc1v e he)
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hc2v e he)
      (λ g hg => by
       rcases mem_insert.mp hg with h' | h'
       .rw [h']
        exact hFr _
       .rw [mem_singleton.mp h']
        exact hFi _ hPR j1 hj1I)
      (mem_union_left _ (mem_insert_self _ _))
      (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
      hne1 he1a he1b
     have q1 := two r1 s1
     have q2 := two r2 s2
     have q3 : ({gr, j1} : Finset ℕ).card = 2 := card_pair hgj
     omega
private lemma T7 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hx : x ∈ (gateAt C h).inputs) (hy : y ∈ (gateAt C h).inputs)
  (hxy : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P x /\ P y)
  (rx1 : OrReaches 27 C x l1) (nx2 : ¬ OrReaches 27 C x l2)
  (ry2 : OrReaches 27 C y l2) (ny1 : ¬ OrReaches 27 C y l1)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size \/ ∃ a1 b1 a2 b2 : ℕ, a1 ∈ (gateAt C l1).inputs /\ b1 ∈ (gateAt C l1).inputs /\
   a2 ∈ (gateAt C l2).inputs /\ b2 ∈ (gateAt C l2).inputs /\
   ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1))) /\
     (d8 (s ++ [bit]) (a5 C bit y) \/
      (d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2)))) := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 have core := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
 have hfull : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    a9 C (s ++ [bit]) x /\ a9 C (s ++ [bit]) y) := by
  intro s hlen
  rw [g9 hr hh (d9 _ _ hlen), hxy]
 have hxX : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) x ↔ d8 (s ++ [bit]) (a5 C bit x) \/
    a9 C (s ++ [bit]) (27 + l1)) := by
  intro s hlen
  rw [q6 hm hr hu hl1 hl2 hh hx hlen]
  constructor
  .rintro (h' | h' | h')
   .exact inl h'
   .exact inr h'.2
   .exact (nx2 h'.1).elim
  .rintro (h' | h')
   .exact inl h'
   .exact inr (inl ⟨rx1, h'⟩)
 have hyY : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) y ↔ d8 (s ++ [bit]) (a5 C bit y) \/
    a9 C (s ++ [bit]) (27 + l2)) := by
  intro s hlen
  rw [q6 hm hr hu hl1 hl2 hh hy hlen]
  constructor
  .rintro (h' | h' | h')
   .exact inl h'
   .exact (ny1 h'.1).elim
   .exact inr h'.2
  .rintro (h' | h')
   .exact inl h'
   .exact inr (inr ⟨ry2, h'⟩)
 have onelow : ∀ (lo w : ℕ), (gateAt C lo).op = .and ->
   (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo) ->
   (∀ s : List Bool, s.length = 26 -> (a9 C (s ++ [bit]) w ↔
    d8 (s ++ [bit]) (a5 C bit w) \/ a9 C (s ++ [bit]) (27 + lo))) ->
   (∀ s : List Bool, s.length = 26 -> (a9 C (s ++ [bit]) (27 + h) ↔
    a9 C (s ++ [bit]) w)) -> 63 <= C.size := by
  intro lo w hlo hp hwW hhw
  have hW0 : a5 C bit w = ∅ := by
   by_contra hne
   obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
   obtain ⟨Q, hQ, hqi⟩ := n7 hi
   exact hsq Q hQ ((hhw _ (b9 Q)).mpr
    ((hwW _ (b9 Q)).mpr (inl ⟨i, hi, hqi⟩)))
  have hs2 : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + lo) :=
   λ Q hQ he => hsq Q hQ ((hhw _ (b9 Q)).mpr
    ((hwW _ (b9 Q)).mpr (inr he)))
  obtain ⟨r, hrp, hrc⟩ := x7 hm hr hlo hp hs2
  obtain ⟨a, h1, h2⟩ := core {r} ∅
   ⟨0, λ r' hr' _ => by
    rw [mem_singleton.mp hr']
    exact hrp⟩
   (λ e _ he => by
    rw [e6]
    rcases (hwW _ (d7 e.1 e.2)).mp
     ((hhw _ (d7 e.1 e.2)).mp he) with hy' | hy'
    .rw [hW0] at hy'
     obtain ⟨i, hi, _⟩ := hy'
     exact (notMem_empty i hi).elim
    .exact hrc e hy')
   (λ g hg => (notMem_empty g hg).elim)
  have hk := g5 (C := C) (bit := bit) (R := {r})
  have hone : ({r} : Finset c8).card = 1 := card_singleton r
  simp only [card_empty] at h1
  change 63 <= C.gates.length
  omega
 rcases n8 hm hl1 with hz1 | ⟨a1, b1, ha1, hb1, hab1⟩
 .left
  have hl1t : ∀ s : List Bool, s.length = 26 -> a9 C (s ++ [bit]) (27 + l1) := by
   intro s hlen
   apply (g9 hr hl1 (d9 _ _ hlen)).mpr
   simp [hz1]
  exact onelow l2 y hl2 hp2 hyY (λ s hlen => by
   rw [hfull s hlen, hxX s hlen]
   exact ⟨λ h' => h'.2, λ h' => ⟨inr (hl1t s hlen), h'⟩⟩)
 .rcases n8 hm hl2 with hz2 | ⟨a2, b2, ha2, hb2, hab2⟩
  .left
   have hl2t : ∀ s : List Bool, s.length = 26 -> a9 C (s ++ [bit]) (27 + l2) := by
    intro s hlen
    apply (g9 hr hl2 (d9 _ _ hlen)).mpr
    simp [hz2]
   exact onelow l1 x hl1 hp1 hxX (λ s hlen => by
    rw [hfull s hlen, hyY s hlen]
    exact ⟨λ h' => h'.1, λ h' => ⟨h', inr (hl2t s hlen)⟩⟩)
  .right
   refine ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, λ s hlen => ?_⟩
   have hlow1 : a9 C (s ++ [bit]) (27 + l1) ↔
     d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1) := by
    rw [g9 hr hl1 (d9 _ _ hlen), hab1,
     o1 hm hr hl1 hp1 ha1 hlen, o1 hm hr hl1 hp1 hb1 hlen]
   have hlow2 : a9 C (s ++ [bit]) (27 + l2) ↔
     d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2) := by
    rw [g9 hr hl2 (d9 _ _ hlen), hab2,
     o1 hm hr hl2 hp2 ha2 hlen, o1 hm hr hl2 hp2 hb2 hlen]
   rw [hfull s hlen, hxX s hlen, hyY s hlen, hlow1, hlow2]
private def K9 : Fin 13 -> Fin 13 -> Fin 13 × Fin 13 × Fin 13 :=
 ![![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (1, 2, 5), (0, 0, 0), (1, 4, 6), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 4, 8), (0, 0, 0), (1, 5, 10), (1, 2, 11), (1, 4, 12)],
  ![(0, 0, 0), (1, 2, 5), (0, 0, 0), (2, 3, 4), (2, 3, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (0, 0, 0), (2, 4, 9), (2, 3, 10), (1, 2, 11), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (2, 3, 4), (0, 0, 0), (2, 3, 4), (3, 5, 6), (2, 3, 6), (2, 3, 7), (3, 4, 8), (0, 0, 0), (2, 3, 10), (3, 4, 11), (3, 5, 12)],
  ![(0, 0, 0), (1, 4, 6), (2, 3, 4), (2, 3, 4), (0, 0, 0), (0, 0, 0), (1, 4, 6), (0, 0, 0), (1, 4, 8), (2, 4, 9), (3, 4, 10), (1, 4, 11), (1, 4, 12)],
  ![(0, 0, 0), (1, 2, 5), (1, 2, 5), (3, 5, 6), (0, 0, 0), (0, 0, 0), (2, 5, 6), (0, 0, 0), (3, 5, 8), (2, 5, 9), (1, 5, 10), (1, 5, 11), (1, 5, 12)],
  ![(0, 0, 0), (1, 2, 6), (1, 2, 6), (2, 3, 6), (1, 4, 6), (2, 5, 6), (0, 0, 0), (1, 6, 7), (3, 6, 8), (4, 6, 9), (0, 0, 0), (0, 0, 0), (1, 6, 12)],
  ![(0, 0, 0), (1, 2, 7), (1, 2, 7), (2, 3, 7), (0, 0, 0), (0, 0, 0), (1, 6, 7), (0, 0, 0), (1, 7, 8), (7, 8, 9), (1, 7, 10), (2, 7, 11), (3, 7, 12)],
  ![(0, 0, 0), (1, 4, 8), (0, 0, 0), (3, 4, 8), (1, 4, 8), (3, 5, 8), (3, 6, 8), (1, 7, 8), (0, 0, 0), (5, 8, 9), (1, 8, 10), (1, 8, 11), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (2, 4, 9), (0, 0, 0), (2, 4, 9), (2, 5, 9), (4, 6, 9), (7, 8, 9), (5, 8, 9), (0, 0, 0), (2, 9, 10), (2, 9, 11), (4, 9, 12)],
  ![(0, 0, 0), (1, 5, 10), (2, 3, 10), (2, 3, 10), (3, 4, 10), (1, 5, 10), (0, 0, 0), (1, 7, 10), (1, 8, 10), (2, 9, 10), (0, 0, 0), (0, 0, 0), (1, 10, 12)],
  ![(0, 0, 0), (1, 2, 11), (1, 2, 11), (3, 4, 11), (1, 4, 11), (1, 5, 11), (0, 0, 0), (2, 7, 11), (1, 8, 11), (2, 9, 11), (0, 0, 0), (0, 0, 0), (3, 11, 12)],
  ![(0, 0, 0), (1, 4, 12), (0, 0, 0), (3, 5, 12), (1, 4, 12), (1, 5, 12), (1, 6, 12), (3, 7, 12), (0, 0, 0), (4, 9, 12), (1, 10, 12), (3, 11, 12), (0, 0, 0)]]
private def L0 : Fin 13 -> Fin 13 -> Fin 13 × Fin 13 × Fin 13 :=
 ![![(0, 0, 0), (3, 5, 6), (1, 4, 6), (1, 2, 5), (0, 0, 0), (2, 3, 4), (1, 4, 8), (1, 2, 5), (1, 2, 5), (1, 2, 6), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (1, 4, 6), (1, 2, 5), (0, 0, 0), (0, 0, 0), (1, 4, 8), (1, 2, 5), (1, 2, 5), (1, 2, 6), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 5), (0, 0, 0), (2, 3, 4), (0, 0, 0), (1, 2, 5), (1, 2, 5), (1, 2, 6), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 3, 4), (3, 4, 8), (0, 0, 0), (2, 3, 6), (2, 3, 4), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (1, 4, 6), (0, 0, 0), (0, 0, 0), (2, 3, 4), (1, 4, 8), (1, 4, 6), (0, 0, 0), (1, 4, 6), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (0, 0, 0), (1, 2, 5), (0, 0, 0), (0, 0, 0), (1, 5, 10), (1, 2, 5), (1, 2, 5), (0, 0, 0), (0, 0, 0), (2, 5, 6), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (1, 4, 6), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 2, 6), (1, 2, 6), (1, 2, 6), (0, 0, 0), (2, 3, 6), (0, 0, 0)],
  ![(0, 0, 0), (3, 6, 7), (1, 6, 7), (1, 2, 7), (0, 0, 0), (2, 3, 7), (0, 0, 0), (0, 0, 0), (1, 2, 7), (1, 2, 7), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 8), (1, 4, 8), (1, 7, 8), (0, 0, 0), (0, 0, 0), (1, 4, 8), (0, 0, 0), (0, 0, 0), (1, 4, 8), (0, 0, 0), (3, 4, 8), (0, 0, 0)],
  ![(0, 0, 0), (5, 6, 9), (4, 6, 9), (2, 5, 9), (0, 0, 0), (2, 4, 9), (0, 0, 0), (2, 4, 9), (0, 0, 0), (0, 0, 0), (0, 0, 0), (2, 4, 9), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (1, 7, 10), (1, 5, 10), (0, 0, 0), (2, 3, 10), (1, 5, 10), (0, 0, 0), (1, 5, 10), (0, 0, 0), (0, 0, 0), (2, 3, 10), (0, 0, 0)],
  ![(0, 0, 0), (3, 7, 11), (0, 0, 0), (1, 2, 11), (0, 0, 0), (2, 4, 11), (1, 4, 11), (1, 2, 11), (0, 0, 0), (1, 2, 11), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 12), (1, 4, 12), (0, 0, 0), (0, 0, 0), (3, 7, 12), (1, 4, 12), (1, 4, 12), (1, 5, 12), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]]
private def L1 : Fin 13 -> Fin 13 -> Fin 13 × Fin 13 × Fin 13 :=
 ![![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (6, 7, 8), (5, 8, 9), (0, 0, 0), (3, 7, 11), (3, 5, 8), (5, 6, 9), (3, 5, 6), (3, 6, 7), (0, 0, 0), (3, 5, 6), (0, 0, 0)],
  ![(0, 0, 0), (6, 7, 8), (1, 4, 6), (1, 7, 8), (0, 0, 0), (4, 9, 10), (1, 4, 8), (1, 4, 6), (1, 6, 7), (1, 4, 6), (0, 0, 0), (4, 6, 8), (0, 0, 0)],
  ![(0, 0, 0), (5, 8, 9), (1, 7, 8), (1, 2, 5), (0, 0, 0), (2, 7, 10), (1, 5, 10), (1, 2, 5), (1, 2, 5), (1, 2, 7), (0, 0, 0), (2, 5, 9), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (3, 7, 11), (4, 9, 10), (2, 7, 10), (0, 0, 0), (2, 3, 4), (3, 4, 10), (2, 4, 9), (2, 3, 7), (2, 3, 4), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 8), (1, 4, 8), (1, 5, 10), (0, 0, 0), (3, 4, 10), (1, 4, 8), (1, 4, 11), (1, 5, 10), (1, 4, 8), (0, 0, 0), (3, 4, 8), (0, 0, 0)],
  ![(0, 0, 0), (5, 6, 9), (1, 4, 6), (1, 2, 5), (0, 0, 0), (2, 4, 9), (1, 4, 11), (1, 2, 5), (1, 2, 5), (1, 2, 6), (0, 0, 0), (2, 4, 6), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (1, 6, 7), (1, 2, 5), (0, 0, 0), (2, 3, 7), (1, 5, 10), (1, 2, 5), (1, 2, 5), (1, 2, 6), (0, 0, 0), (2, 3, 6), (0, 0, 0)],
  ![(0, 0, 0), (3, 6, 7), (1, 4, 6), (1, 2, 7), (0, 0, 0), (2, 3, 4), (1, 4, 8), (1, 2, 6), (1, 2, 6), (1, 2, 6), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)],
  ![(0, 0, 0), (3, 5, 6), (4, 6, 8), (2, 5, 9), (0, 0, 0), (2, 3, 4), (3, 4, 8), (2, 4, 6), (2, 3, 6), (2, 3, 4), (0, 0, 0), (2, 3, 4), (0, 0, 0)],
  ![(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)]]
private def L2 : Fin 13 -> Fin 13 -> Fin 13 × Fin 13 × Fin 13 × Fin 13 :=
 ![![(0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)],
  ![(0, 0, 0, 0), (0, 0, 0, 0), (6, 7, 8, 12), (5, 7, 8, 11), (6, 8, 11, 12), (0, 0, 0, 0), (5, 8, 11, 12), (5, 6, 11, 12), (5, 6, 7, 12), (6, 7, 8, 11), (5, 7, 8, 12), (0, 0, 0, 0), (5, 6, 7, 11)],
  ![(0, 0, 0, 0), (6, 7, 8, 12), (0, 0, 0, 0), (0, 0, 0, 0), (6, 8, 10, 12), (4, 7, 10, 12), (4, 8, 10, 12), (0, 0, 0, 0), (6, 7, 10, 12), (4, 6, 7, 8), (4, 7, 8, 12), (4, 6, 8, 10), (4, 6, 7, 10)],
  ![(0, 0, 0, 0), (5, 7, 8, 11), (0, 0, 0, 0), (0, 0, 0, 0), (2, 8, 10, 11), (2, 7, 10, 11), (5, 8, 10, 11), (0, 0, 0, 0), (2, 5, 7, 10), (2, 7, 8, 11), (2, 5, 7, 8), (2, 5, 8, 10), (5, 7, 10, 11)],
  ![(0, 0, 0, 0), (6, 8, 11, 12), (6, 8, 10, 12), (2, 8, 10, 11), (0, 0, 0, 0), (2, 10, 11, 12), (8, 10, 11, 12), (2, 6, 11, 12), (2, 6, 10, 12), (2, 6, 8, 11), (0, 0, 0, 0), (2, 6, 8, 10), (0, 0, 0, 0)],
  ![(0, 0, 0, 0), (0, 0, 0, 0), (4, 7, 10, 12), (2, 7, 10, 11), (2, 10, 11, 12), (0, 0, 0, 0), (4, 10, 11, 12), (2, 4, 11, 12), (2, 7, 10, 12), (2, 4, 7, 11), (2, 4, 7, 12), (0, 0, 0, 0), (4, 7, 10, 11)],
  ![(0, 0, 0, 0), (5, 8, 11, 12), (4, 8, 10, 12), (5, 8, 10, 11), (8, 10, 11, 12), (4, 10, 11, 12), (0, 0, 0, 0), (4, 5, 11, 12), (0, 0, 0, 0), (0, 0, 0, 0), (4, 5, 8, 12), (4, 5, 8, 10), (4, 5, 10, 11)],
  ![(0, 0, 0, 0), (5, 6, 11, 12), (0, 0, 0, 0), (0, 0, 0, 0), (2, 6, 11, 12), (2, 4, 11, 12), (4, 5, 11, 12), (0, 0, 0, 0), (2, 5, 6, 12), (2, 4, 6, 11), (2, 4, 5, 12), (2, 4, 5, 6), (4, 5, 6, 11)],
  ![(0, 0, 0, 0), (5, 6, 7, 12), (6, 7, 10, 12), (2, 5, 7, 10), (2, 6, 10, 12), (2, 7, 10, 12), (0, 0, 0, 0), (2, 5, 6, 12), (0, 0, 0, 0), (0, 0, 0, 0), (2, 5, 7, 12), (2, 5, 6, 10), (5, 6, 7, 10)],
  ![(0, 0, 0, 0), (6, 7, 8, 11), (4, 6, 7, 8), (2, 7, 8, 11), (2, 6, 8, 11), (2, 4, 7, 11), (0, 0, 0, 0), (2, 4, 6, 11), (0, 0, 0, 0), (0, 0, 0, 0), (2, 4, 7, 8), (2, 4, 6, 8), (4, 6, 7, 11)],
  ![(0, 0, 0, 0), (5, 7, 8, 12), (4, 7, 8, 12), (2, 5, 7, 8), (0, 0, 0, 0), (2, 4, 7, 12), (4, 5, 8, 12), (2, 4, 5, 12), (2, 5, 7, 12), (2, 4, 7, 8), (0, 0, 0, 0), (2, 4, 5, 8), (0, 0, 0, 0)],
  ![(0, 0, 0, 0), (0, 0, 0, 0), (4, 6, 8, 10), (2, 5, 8, 10), (2, 6, 8, 10), (0, 0, 0, 0), (4, 5, 8, 10), (2, 4, 5, 6), (2, 5, 6, 10), (2, 4, 6, 8), (2, 4, 5, 8), (0, 0, 0, 0), (4, 5, 6, 10)],
  ![(0, 0, 0, 0), (5, 6, 7, 11), (4, 6, 7, 10), (5, 7, 10, 11), (0, 0, 0, 0), (4, 7, 10, 11), (4, 5, 10, 11), (4, 5, 6, 11), (5, 6, 7, 10), (4, 6, 7, 11), (0, 0, 0, 0), (4, 5, 6, 10), (0, 0, 0, 0)]]
private def z5 (t : Fin 13 × Fin 13 × Fin 13) : Finset (Fin 13) := {0, t.1, t.2.1, t.2.2}
private def O1 (t : Fin 13 × Fin 13 × Fin 13 × Fin 13) : Finset (Fin 13) :=
 {t.1, t.2.1, t.2.2.1, t.2.2.2}
set_option maxRecDepth 100000 in
private lemma Y2 : ∀ d e : Fin 13,
  (∀ l : Fin 13, ¬ (0 - l ∈ f7 /\ d - l ∈ f7 /\ e - l ∈ f7)) ->
  d6 (z5 (K9 d e)) /\ d ∈ z5 (K9 d e) /\ e ∈ z5 (K9 d e) := by
 decide
set_option maxRecDepth 100000 in
private lemma Y3 : ∀ d m : Fin 13, 0 - m ∉ f7 -> d - m ∉ f7 ->
  d6 (z5 (L0 d m)) /\ d ∈ z5 (L0 d m) /\
   j8 (z5 (L0 d m)) m := by
 decide
set_option maxRecDepth 100000 in
private lemma Y4 : ∀ m1 m2 : Fin 13, 0 - m1 ∉ f7 -> 0 - m2 ∉ f7 ->
  d6 (z5 (L1 m1 m2)) /\ j8 (z5 (L1 m1 m2)) m1 /\
   j8 (z5 (L1 m1 m2)) m2 := by
 decide
set_option maxRecDepth 100000 in
private lemma Y5 : ∀ m2 m3 : Fin 13,
  (∀ p : Fin 13, ¬ (p - 0 ∈ f7 /\ p - m2 ∈ f7 /\ p - m3 ∈ f7)) ->
  d6 (O1 (L2 m2 m3)) /\ j8 (O1 (L2 m2 m3)) 0 /\
   j8 (O1 (L2 m2 m3)) m2 /\ j8 (O1 (L2 m2 m3)) m3 := by
 decide
private lemma v6 {t x : Fin 13} {Q : Finset (Fin 13)} (h : x ∈ Q) :
  x + t ∈ l5 t Q := by
 simp only [l5, mem_image]
 exact ⟨x, h, rfl⟩
private lemma L4 (t : Fin 13 × Fin 13 × Fin 13) : (0 : Fin 13) ∈ z5 t := by
 unfold z5
 exact mem_insert_self _ _
private lemma O6 {p1 p2 p3 : Fin 13}
  (h : ∀ l : Fin 13, ¬ (p1 - l ∈ f7 /\ p2 - l ∈ f7 /\ p3 - l ∈ f7)) :
  ∃ Q : Finset (Fin 13), d6 Q /\ p1 ∈ Q /\ p2 ∈ Q /\ p3 ∈ Q := by
 have h' : ∀ l : Fin 13, ¬ (0 - l ∈ f7 /\ (p2 - p1) - l ∈ f7 /\ (p3 - p1) - l ∈ f7) := by
  intro l hl
  apply h (l + p1)
  have e1 : p1 - (l + p1) = 0 - l := by abel
  have e2 : p2 - (l + p1) = (p2 - p1) - l := by abel
  have e3 : p3 - (l + p1) = (p3 - p1) - l := by abel
  rw [e1, e2, e3]
  exact hl
 obtain ⟨hq, hd, he⟩ := Y2 (p2 - p1) (p3 - p1) h'
 refine ⟨l5 p1 (z5 (K9 (p2 - p1) (p3 - p1))), q8 p1 hq, ?_, ?_, ?_⟩
 .have h0 := v6 (t := p1) (L4 (K9 (p2 - p1) (p3 - p1)))
  rwa [zero_add] at h0
 .have h0 := v6 (t := p1) hd
  rwa [sub_add_cancel] at h0
 .have h0 := v6 (t := p1) he
  rwa [sub_add_cancel] at h0
private lemma w7 {p1 p2 l : Fin 13} (h1 : p1 - l ∉ f7) (h2 : p2 - l ∉ f7) :
  ∃ Q : Finset (Fin 13), d6 Q /\ p1 ∈ Q /\ p2 ∈ Q /\ j8 Q l := by
 have h1' : (0 : Fin 13) - (l - p1) ∉ f7 := by
  have e : (0 : Fin 13) - (l - p1) = p1 - l := by abel
  rwa [e]
 have h2' : (p2 - p1) - (l - p1) ∉ f7 := by
  have e : (p2 - p1) - (l - p1) = p2 - l := by abel
  rwa [e]
 obtain ⟨hq, hd, hmis⟩ := Y3 (p2 - p1) (l - p1) h1' h2'
 refine ⟨l5 p1 (z5 (L0 (p2 - p1) (l - p1))), q8 p1 hq, ?_, ?_, ?_⟩
 .have h0 := v6 (t := p1) (L4 (L0 (p2 - p1) (l - p1)))
  rwa [zero_add] at h0
 .have h0 := v6 (t := p1) hd
  rwa [sub_add_cancel] at h0
 .have h0 := m7 p1 hmis
  rwa [sub_add_cancel] at h0
private lemma w8 {p l1 l2 : Fin 13} (h1 : p - l1 ∉ f7) (h2 : p - l2 ∉ f7) :
  ∃ Q : Finset (Fin 13), d6 Q /\ p ∈ Q /\ j8 Q l1 /\ j8 Q l2 := by
 have h1' : (0 : Fin 13) - (l1 - p) ∉ f7 := by
  have e : (0 : Fin 13) - (l1 - p) = p - l1 := by abel
  rwa [e]
 have h2' : (0 : Fin 13) - (l2 - p) ∉ f7 := by
  have e : (0 : Fin 13) - (l2 - p) = p - l2 := by abel
  rwa [e]
 obtain ⟨hq, hm1, hm2⟩ := Y4 (l1 - p) (l2 - p) h1' h2'
 refine ⟨l5 p (z5 (L1 (l1 - p) (l2 - p))), q8 p hq, ?_, ?_, ?_⟩
 .have h0 := v6 (t := p) (L4 (L1 (l1 - p) (l2 - p)))
  rwa [zero_add] at h0
 .have h0 := m7 p hm1
  rwa [sub_add_cancel] at h0
 .have h0 := m7 p hm2
  rwa [sub_add_cancel] at h0
private lemma M6 {l1 l2 l3 : Fin 13}
  (h : ∀ p : Fin 13, ¬ (p - l1 ∈ f7 /\ p - l2 ∈ f7 /\ p - l3 ∈ f7)) :
  ∃ Q : Finset (Fin 13), d6 Q /\ j8 Q l1 /\ j8 Q l2 /\ j8 Q l3 := by
 have h' : ∀ p : Fin 13, ¬ (p - 0 ∈ f7 /\ p - (l2 - l1) ∈ f7 /\ p - (l3 - l1) ∈ f7) := by
  intro p hp
  apply h (p + l1)
  have e1 : p + l1 - l1 = p - 0 := by abel
  have e2 : p + l1 - l2 = p - (l2 - l1) := by abel
  have e3 : p + l1 - l3 = p - (l3 - l1) := by abel
  rw [e1, e2, e3]
  exact hp
 obtain ⟨hq, hm1, hm2, hm3⟩ := Y5 (l2 - l1) (l3 - l1) h'
 refine ⟨l5 l1 (O1 (L2 (l2 - l1) (l3 - l1))), q8 l1 hq, ?_, ?_, ?_⟩
 .have h0 := m7 l1 hm1
  rwa [zero_add] at h0
 .have h0 := m7 l1 hm2
  rwa [sub_add_cancel] at h0
 .have h0 := m7 l1 hm3
  rwa [sub_add_cancel] at h0
private lemma B9 {bit : Bool} {i j k : Fin 27}
  (hi : j3 bit i) (hj : j3 bit j) (hk : j3 bit k)
  (nij : ¬ e9 i j) (nik : ¬ e9 i k) (njk : ¬ e9 j k)
  (hc : ∀ c : Fin 27, ¬ (e9 c i /\ e9 c j /\ e9 c k)) :
  ∃ Q, d6 Q /\ (a7 Q ++ [bit]).getD i.val false = true /\
   (a7 Q ++ [bit]).getD j.val false = true /\
   (a7 Q ++ [bit]).getD k.val false = true := by
 have pts (p : Fin 13) (Q : Finset (Fin 13)) (hp : p ∈ Q) :
   (a7 Q ++ [bit]).getD (pt p).val false = true := by
  change (a7 Q ++ [bit]).getD p.val false = true
  rw [l6 _ _ (by rw [b9]; omega), y8]
  exact decide_eq_true hp
 have lns (l : Fin 13) (Q : Finset (Fin 13)) (hl : j8 Q l) :
   (a7 Q ++ [bit]).getD (ln l).val false = true := by
  change (a7 Q ++ [bit]).getD (s6 l).val false = true
  rw [o2, l6 _ _ (by rw [b9]; omega), y9]
  exact decide_eq_true hl
 have bitv (v : Fin 27) (hv : j3 bit v) (h26 : v.val = 26) (Q : Finset (Fin 13)) :
   (a7 Q ++ [bit]).getD v.val false = true := by
  rw [h26, n6 _ _ (b9 _)]
  exact hv.resolve_left (by omega)
 have cls : ∀ v : Fin 27, v.val ≠ 26 ->
   (∃ p : Fin 13, v = pt p) \/ (∃ l : Fin 13, v = ln l) := by
  intro v hv
  by_cases h1 : v.val < 13
  .exact inl ⟨⟨v.val, h1⟩, Fin.ext rfl⟩
  .have h2 : v.val < 27 := v.isLt
   let l : Fin 13 := ⟨v.val - 13, by omega⟩
   exact inr ⟨l, Fin.ext (by change v.val = (s6 l).val; rw [o2]; dsimp [l]; omega)⟩
 have npl : ∀ {p l : Fin 13}, ¬ e9 (pt p) (ln l) -> p - l ∉ f7 :=
  λ n h => n (m8.mpr ⟨_, _, h, inl ⟨rfl, rfl⟩⟩)
 have nlp : ∀ {p l : Fin 13}, ¬ e9 (ln l) (pt p) -> p - l ∉ f7 :=
  λ n h => n (m8.mpr ⟨_, _, h, inr ⟨rfl, rfl⟩⟩)
 by_cases hi26 : i.val = 26
 .obtain ⟨Q, hQ, h1, h2⟩ := o0 hj hk njk
  exact ⟨Q, hQ, bitv i hi hi26 Q, h1, h2⟩
 .by_cases hj26 : j.val = 26
  .obtain ⟨Q, hQ, h1, h2⟩ := o0 hi hk nik
   exact ⟨Q, hQ, h1, bitv j hj hj26 Q, h2⟩
  .by_cases hk26 : k.val = 26
   .obtain ⟨Q, hQ, h1, h2⟩ := o0 hi hj nij
    exact ⟨Q, hQ, h1, h2, bitv k hk hk26 Q⟩
   .rcases cls i hi26 with ⟨p1, rfl⟩ | ⟨l1, rfl⟩
    .rcases cls j hj26 with ⟨p2, rfl⟩ | ⟨l2, rfl⟩
     .rcases cls k hk26 with ⟨p3, rfl⟩ | ⟨l3, rfl⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := O6 (p1 := p1) (p2 := p2) (p3 := p3)
        (λ l hl => hc (ln l)
         ⟨m8.mpr ⟨_, _, hl.1, inr ⟨rfl, rfl⟩⟩,
          m8.mpr ⟨_, _, hl.2.1, inr ⟨rfl, rfl⟩⟩,
          m8.mpr ⟨_, _, hl.2.2, inr ⟨rfl, rfl⟩⟩⟩)
       exact ⟨Q, hQ, pts _ _ h1, pts _ _ h2, pts _ _ h3⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w7 (npl nik) (npl njk)
       exact ⟨Q, hQ, pts _ _ h1, pts _ _ h2, lns _ _ h3⟩
     .rcases cls k hk26 with ⟨p3, rfl⟩ | ⟨l3, rfl⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w7 (npl nij) (nlp njk)
       exact ⟨Q, hQ, pts _ _ h1, lns _ _ h3, pts _ _ h2⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w8 (npl nij) (npl nik)
       exact ⟨Q, hQ, pts _ _ h1, lns _ _ h2, lns _ _ h3⟩
    .rcases cls j hj26 with ⟨p2, rfl⟩ | ⟨l2, rfl⟩
     .rcases cls k hk26 with ⟨p3, rfl⟩ | ⟨l3, rfl⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w7 (nlp nij) (nlp nik)
       exact ⟨Q, hQ, lns _ _ h3, pts _ _ h1, pts _ _ h2⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w8 (nlp nij) (npl njk)
       exact ⟨Q, hQ, lns _ _ h2, pts _ _ h1, lns _ _ h3⟩
     .rcases cls k hk26 with ⟨p3, rfl⟩ | ⟨l3, rfl⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := w8 (nlp nik) (nlp njk)
       exact ⟨Q, hQ, lns _ _ h2, lns _ _ h3, pts _ _ h1⟩
      .obtain ⟨Q, hQ, h1, h2, h3⟩ := M6 (l1 := l1) (l2 := l2) (l3 := l3)
        (λ p hp => hc (pt p)
         ⟨m8.mpr ⟨_, _, hp.1, inl ⟨rfl, rfl⟩⟩,
          m8.mpr ⟨_, _, hp.2.1, inl ⟨rfl, rfl⟩⟩,
          m8.mpr ⟨_, _, hp.2.2, inl ⟨rfl, rfl⟩⟩⟩)
       exact ⟨Q, hQ, lns _ _ h1, lns _ _ h2, lns _ _ h3⟩
private lemma F0 {a b c : Prop} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : c ≠ b) : False := by
 by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all
private lemma q7 {a b c : Prop} (h1 : a ≠ b) (h2 : a ≠ c) : b = c := by
 by_contra h
 exact F0 h1 h2 (Ne.symm h)
private lemma zab {x1 x2 x3 y1 y2 y3 m : Fin 27}
  (hm1 : e9 m x1) (hm2 : e9 m x2) (hm3 : e9 m x3)
  (e1 : e9 x1 y1) (e2 : e9 x2 y2) (e3 : e9 x3 y3)
  (x12 : x1 ≠ x2) (x13 : x1 ≠ x3) (x23 : x2 ≠ x3)
  (y12 : y1 ≠ y2) (y13 : y1 ≠ y3) (y23 : y2 ≠ y3)
  (c1 : e9 x1 y2 \/ e9 x1 y3) (c2 : e9 x2 y1 \/ e9 x2 y3)
  (c3 : e9 x3 y1 \/ e9 x3 y2) : False := by
 have uniq : ∀ {a b y : Fin 27}, a ≠ b -> e9 m a -> e9 m b -> e9 a y -> e9 b y ->
   y = m := by
  intro a b y hab hma hmb hay hby
  have hy : y ∈ e8 a ∩ e8 b := mem_inter.mpr ⟨e7.mpr hay, e7.mpr hby⟩
  have hmm : m ∈ e8 a ∩ e8 b :=
   mem_inter.mpr ⟨e7.mpr (h9 hma), e7.mpr (h9 hmb)⟩
  exact card_le_one.mp (m5 a b hab) y hy m hmm
 have d1 : y2 = m \/ y3 = m :=
  c1.imp (λ h => uniq x12 hm1 hm2 h e2) (λ h => uniq x13 hm1 hm3 h e3)
 have d2 : y1 = m \/ y3 = m :=
  c2.imp (λ h => uniq x12 hm1 hm2 e1 h) (λ h => uniq x23 hm2 hm3 h e3)
 have d3 : y1 = m \/ y2 = m :=
  c3.imp (λ h => uniq x13 hm1 hm3 e1 h) (λ h => uniq x23 hm2 hm3 e2 h)
 rcases d1 with h1 | h1
 .rcases d2 with h2 | h2
  .exact y12 (h2.trans h1.symm)
  .exact y23 (h1.trans h2.symm)
 .rcases d3 with h3 | h3
  .exact y13 (h3.trans h1.symm)
  .exact y23 (h3.trans h1.symm)
private lemma C5 {u1 v1 u2 v2 u3 v3 : Fin 27}
  (e1 : e9 u1 v1) (e2 : e9 u2 v2) (e3 : e9 u3 v3)
  (t12 : (u1.val < 13) = (u2.val < 13)) (t13 : (u1.val < 13) = (u3.val < 13))
  (x12 : u1 ≠ u2) (x13 : u1 ≠ u3) (x23 : u2 ≠ u3)
  (y12 : v1 ≠ v2) (y13 : v1 ≠ v3) (y23 : v2 ≠ v3)
  (D0 : e9 u1 u2 \/ e9 u1 u3 \/ e9 u2 u3 \/ ∃ m, e9 m u1 /\ e9 m u2 /\ e9 m u3)
  (D1 : e9 u1 v2 \/ e9 u1 v3 \/ e9 v2 v3 \/ ∃ m, e9 m u1 /\ e9 m v2 /\ e9 m v3)
  (D2 : e9 v1 u2 \/ e9 v1 v3 \/ e9 u2 v3 \/ ∃ m, e9 m v1 /\ e9 m u2 /\ e9 m v3)
  (D3 : e9 v1 v2 \/ e9 v1 u3 \/ e9 v2 u3 \/ ∃ m, e9 m v1 /\ e9 m v2 /\ e9 m u3) :
  False := by
 have b1 := m0 _ _ e1
 have b2 := m0 _ _ e2
 have b3 := m0 _ _ e3
 have same : ∀ {a b : Fin 27}, (a.val < 13) = (b.val < 13) -> ¬ e9 a b :=
  λ h hn => m0 _ _ hn h
 have mixed : ∀ {m a b : Fin 27}, e9 m a -> e9 m b -> (a.val < 13) ≠ (b.val < 13) -> False :=
  λ h1 h2 hab => F0 (m0 _ _ h1) (m0 _ _ h2) (Ne.symm hab)
 have t23 : (u2.val < 13) = (u3.val < 13) := t12.symm.trans t13
 have b2' : (u1.val < 13) ≠ (v2.val < 13) := by
  rw [t12]
  exact b2
 have b3' : (u1.val < 13) ≠ (v3.val < 13) := by
  rw [t13]
  exact b3
 have s12 : (v1.val < 13) = (v2.val < 13) := q7 b1 b2'
 have s13 : (v1.val < 13) = (v3.val < 13) := q7 b1 b3'
 have s23 : (v2.val < 13) = (v3.val < 13) := s12.symm.trans s13
 obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, e9 m u1 /\ e9 m u2 /\ e9 m u3 := by
  rcases D0 with h | h | h | h
  .exact (same t12 h).elim
  .exact (same t13 h).elim
  .exact (same t23 h).elim
  .exact h
 have c1 : e9 u1 v2 \/ e9 u1 v3 := by
  rcases D1 with h | h | h | ⟨m', h1, h2, _⟩
  .exact inl h
  .exact inr h
  .exact (same s23 h).elim
  .exact (mixed h1 h2 b2').elim
 have c2 : e9 u2 v1 \/ e9 u2 v3 := by
  rcases D2 with h | h | h | ⟨m', h1, h2, _⟩
  .exact inl (h9 h)
  .exact (same s13 h).elim
  .exact inr h
  .exact (mixed h2 h1 (by rw [<- t12]; exact b1)).elim
 have c3 : e9 u3 v1 \/ e9 u3 v2 := by
  rcases D3 with h | h | h | ⟨m', h1, _, h3⟩
  .exact (same s12 h).elim
  .exact inl (h9 h)
  .exact inr (h9 h)
  .exact (mixed h3 h1 (by rw [<- t13]; exact b1)).elim
 exact zab hm1 hm2 hm3 e1 e2 e3 x12 x13 x23 y12 y13 y23 c1 c2 c3
private lemma O7 {bit : Bool} {S1 S2 S3 S4 : Finset (Fin 27)}
  (ha1 : ∀ u ∈ S1, j3 bit u) (ha2 : ∀ u ∈ S2, j3 bit u)
  (ha3 : ∀ u ∈ S3, j3 bit u)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) S1 /\ d8 (a7 Q ++ [bit]) S2 /\
    d8 (a7 Q ++ [bit]) S3 /\ d8 (a7 Q ++ [bit]) S4))
  (hT4 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S2 /\ w ∈ S3)) (hT3 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S2 /\ w ∈ S4))
  (hT2 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S3 /\ w ∈ S4)) (hT1 : ∀ w, ¬ (w ∈ S2 /\ w ∈ S3 /\ w ∈ S4))
  {u1 v1 u2 v2 u3 v3 : Fin 27}
  (hu1 : u1 ∈ S1 /\ u1 ∈ S2) (hv1 : v1 ∈ S3 /\ v1 ∈ S4) (e1 : e9 u1 v1)
  (hu2 : u2 ∈ S1 /\ u2 ∈ S3) (hv2 : v2 ∈ S2 /\ v2 ∈ S4) (e2 : e9 u2 v2)
  (hu3 : u3 ∈ S1 /\ u3 ∈ S4) (hv3 : v3 ∈ S2 /\ v3 ∈ S3) (e3 : e9 u3 v3) : False := by
 have tri : ∀ {a b c : Fin 27}, j3 bit a -> j3 bit b -> j3 bit c ->
   (a ∈ S1 \/ b ∈ S1 \/ c ∈ S1) -> (a ∈ S2 \/ b ∈ S2 \/ c ∈ S2) ->
   (a ∈ S3 \/ b ∈ S3 \/ c ∈ S3) -> (a ∈ S4 \/ b ∈ S4 \/ c ∈ S4) ->
   e9 a b \/ e9 a c \/ e9 b c \/ ∃ m, e9 m a /\ e9 m b /\ e9 m c := by
  intro a b c haa hab hac h1 h2 h3 h4
  by_cases nab : e9 a b
  .exact inl nab
  .by_cases nac : e9 a c
   .exact inr (inl nac)
   .by_cases nbc : e9 b c
    .exact inr (inr (inl nbc))
    .by_cases hm : ∃ m, e9 m a /\ e9 m b /\ e9 m c
     .exact inr (inr (inr hm))
     .exfalso
      obtain ⟨Q, hQ, qa, qb, qc⟩ := B9 haa hab hac nab nac nbc
       (λ m hmm => hm ⟨m, hmm⟩)
      have hh : ∀ S : Finset (Fin 27), (a ∈ S \/ b ∈ S \/ c ∈ S) ->
        d8 (a7 Q ++ [bit]) S := by
       intro S hS
       rcases hS with h | h | h
       .exact ⟨a, h, qa⟩
       .exact ⟨b, h, qb⟩
       .exact ⟨c, h, qc⟩
      exact hs Q hQ ⟨hh S1 h1, hh S2 h2, hh S3 h3, hh S4 h4⟩
 have au1 := ha1 u1 hu1.1
 have au2 := ha1 u2 hu2.1
 have au3 := ha1 u3 hu3.1
 have av1 := ha3 v1 hv1.1
 have av2 := ha2 v2 hv2.1
 have av3 := ha2 v3 hv3.1
 have D0 := tri au1 au2 au3 (inl hu1.1) (inl hu1.2) (inr (inl hu2.2))
  (inr (inr hu3.2))
 have D1 := tri au1 av2 av3 (inl hu1.1) (inl hu1.2) (inr (inr hv3.2))
  (inr (inl hv2.2))
 have D2 := tri av1 au2 av3 (inr (inl hu2.1)) (inr (inr hv3.1)) (inl hv1.1)
  (inl hv1.2)
 have D3 := tri av1 av2 au3 (inr (inr hu3.1)) (inr (inl hv2.1)) (inl hv1.1)
  (inl hv1.2)
 have n_u1u2 : u1 ≠ u2 := λ h => hT4 u1 ⟨hu1.1, hu1.2, by rw [h]; exact hu2.2⟩
 have n_u1u3 : u1 ≠ u3 := λ h => hT3 u1 ⟨hu1.1, hu1.2, by rw [h]; exact hu3.2⟩
 have n_u2u3 : u2 ≠ u3 := λ h => hT2 u2 ⟨hu2.1, hu2.2, by rw [h]; exact hu3.2⟩
 have n_v1v2 : v1 ≠ v2 := λ h => hT1 v1 ⟨by rw [h]; exact hv2.1, hv1.1, hv1.2⟩
 have n_v1v3 : v1 ≠ v3 := λ h => hT1 v1 ⟨by rw [h]; exact hv3.1, hv1.1, hv1.2⟩
 have n_v2v3 : v2 ≠ v3 := λ h => hT1 v2 ⟨hv2.1, by rw [h]; exact hv3.2, hv2.2⟩
 have n_u1v2 : u1 ≠ v2 := λ h => hT3 u1 ⟨hu1.1, hu1.2, by rw [h]; exact hv2.2⟩
 have n_u1v3 : u1 ≠ v3 := λ h => hT4 u1 ⟨hu1.1, hu1.2, by rw [h]; exact hv3.2⟩
 have n_v1u2 : v1 ≠ u2 := λ h => hT2 v1 ⟨by rw [h]; exact hu2.1, hv1.1, hv1.2⟩
 have n_u2v3 : u2 ≠ v3 := λ h => hT4 u2 ⟨hu2.1, by rw [h]; exact hv3.1, hu2.2⟩
 have n_v1u3 : v1 ≠ u3 := λ h => hT2 v1 ⟨by rw [h]; exact hu3.1, hv1.1, hv1.2⟩
 have n_v2u3 : v2 ≠ u3 := λ h => hT3 v2 ⟨by rw [h]; exact hu3.1, hv2.1, hv2.2⟩
 have b1 := m0 _ _ e1
 have b2 := m0 _ _ e2
 have b3 := m0 _ _ e3
 by_cases t12 : (u1.val < 13) = (u2.val < 13)
 .by_cases t13 : (u1.val < 13) = (u3.val < 13)
  .exact C5 e1 e2 e3 t12 t13 n_u1u2 n_u1u3 n_u2u3 n_v1v2 n_v1v3 n_v2v3
    D0 D1 D2 D3
  .have b2' : (u1.val < 13) ≠ (v2.val < 13) := by
    rw [t12]
    exact b2
   exact C5 (u1 := v1) (v1 := u1) (u2 := v2) (v2 := u2) (u3 := u3) (v3 := v3)
    (h9 e1) (h9 e2) e3 (q7 b1 b2') (q7 b1 t13)
    n_v1v2 n_v1u3 n_v2u3 n_u1u2 n_u1v3 n_u2v3 D3 D2 D1 D0
 .by_cases t13 : (u1.val < 13) = (u3.val < 13)
  .have b3' : (u1.val < 13) ≠ (v3.val < 13) := by
    rw [t13]
    exact b3
   exact C5 (u1 := v1) (v1 := u1) (u2 := u2) (v2 := v2) (u3 := v3) (v3 := u3)
    (h9 e1) e2 (h9 e3) (q7 b1 t12) (q7 b1 b3')
    n_v1u2 n_v1v3 n_u2v3 n_u1v2 n_u1u3 n_v2u3 D2 D3 D0 D1
  .exact C5 (u1 := u1) (v1 := v1) (u2 := v2) (v2 := u2) (u3 := v3) (v3 := u3)
    e1 (h9 e2) (h9 e3) (q7 (Ne.symm t12) b2)
    (q7 (Ne.symm t13) b3)
    n_u1v2 n_u1v3 n_v2v3 n_v1u2 n_v1u3 n_u2u3 D1 D0 D3 D2
private lemma V1 {bit : Bool} {S1 S2 S3 S4 : Finset (Fin 27)}
  (ha1 : ∀ u ∈ S1, j3 bit u) (ha2 : ∀ u ∈ S2, j3 bit u)
  (ha3 : ∀ u ∈ S3, j3 bit u)
  (z1 : (26 : Fin 27) ∉ S1) (z2 : (26 : Fin 27) ∉ S2) (z3 : (26 : Fin 27) ∉ S3)
  (z4 : (26 : Fin 27) ∉ S4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) S1 /\ d8 (a7 Q ++ [bit]) S2 /\
    d8 (a7 Q ++ [bit]) S3 /\ d8 (a7 Q ++ [bit]) S4))
  (hT4 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S2 /\ w ∈ S3)) (hT3 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S2 /\ w ∈ S4))
  (hT2 : ∀ w, ¬ (w ∈ S1 /\ w ∈ S3 /\ w ∈ S4)) (hT1 : ∀ w, ¬ (w ∈ S2 /\ w ∈ S3 /\ w ∈ S4)) :
  (∀ e : Ed, a6 e S1 -> a6 e S2 -> a6 e S3 -> a6 e S4 ->
   m6 (S1 ∩ S2) (S3 ∩ S4) e \/ m6 (S1 ∩ S3) (S2 ∩ S4) e \/ m6 (S1 ∩ S4) (S2 ∩ S3) e) /\
  f4 (S1 ∩ S2) (S3 ∩ S4) /\ f4 (S1 ∩ S3) (S2 ∩ S4) /\ f4 (S1 ∩ S4) (S2 ∩ S3) /\
  ((∀ e : Ed, ¬ m6 (S1 ∩ S2) (S3 ∩ S4) e) \/ (∀ e : Ed, ¬ m6 (S1 ∩ S3) (S2 ∩ S4) e) \/
   (∀ e : Ed, ¬ m6 (S1 ∩ S4) (S2 ∩ S3) e)) := by
 have r12 : f4 (S1 ∩ S2) (S3 ∩ S4) := by
  apply i4 (λ i hi => ha1 i (mem_inter.mp hi).1)
   (λ i hi => ha3 i (mem_inter.mp hi).1)
  intro Q hQ h12 h34
  exact hs Q hQ ⟨j0 inter_subset_left h12, j0 inter_subset_right h12,
   j0 inter_subset_left h34, j0 inter_subset_right h34⟩
 have r13 : f4 (S1 ∩ S3) (S2 ∩ S4) := by
  apply i4 (λ i hi => ha1 i (mem_inter.mp hi).1)
   (λ i hi => ha2 i (mem_inter.mp hi).1)
  intro Q hQ h13 h24
  exact hs Q hQ ⟨j0 inter_subset_left h13, j0 inter_subset_left h24,
   j0 inter_subset_right h13, j0 inter_subset_right h24⟩
 have r14 : f4 (S1 ∩ S4) (S2 ∩ S3) := by
  apply i4 (λ i hi => ha1 i (mem_inter.mp hi).1)
   (λ i hi => ha2 i (mem_inter.mp hi).1)
  intro Q hQ h14 h23
  exact hs Q hQ ⟨j0 inter_subset_left h14, j0 inter_subset_left h23,
   j0 inter_subset_right h23, j0 inter_subset_right h14⟩
 refine ⟨?_, r12, r13, r14, ?_⟩
 .intro e h1 h2 h3 h4
  have h1' : pt e.1 ∈ S1 \/ ln e.2 ∈ S1 := by
   rcases h1 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z1 h).elim
  have h2' : pt e.1 ∈ S2 \/ ln e.2 ∈ S2 := by
   rcases h2 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z2 h).elim
  have h3' : pt e.1 ∈ S3 \/ ln e.2 ∈ S3 := by
   rcases h3 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z3 h).elim
  have h4' : pt e.1 ∈ S4 \/ ln e.2 ∈ S4 := by
   rcases h4 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z4 h).elim
  rcases h1' with a1 | b1 <;> rcases h2' with a2 | b2 <;> rcases h3' with a3 | b3 <;>
   rcases h4' with a4 | b4
  all_goals first
   | exact (hT4 _ ⟨a1, a2, a3⟩).elim
   | exact (hT3 _ ⟨a1, a2, a4⟩).elim
   | exact (hT2 _ ⟨a1, a3, a4⟩).elim
   | exact (hT1 _ ⟨a2, a3, a4⟩).elim
   | exact (hT4 _ ⟨b1, b2, b3⟩).elim
   | exact (hT3 _ ⟨b1, b2, b4⟩).elim
   | exact (hT2 _ ⟨b1, b3, b4⟩).elim
   | exact (hT1 _ ⟨b2, b3, b4⟩).elim
   | exact inl ⟨inl (mem_inter.mpr ⟨a1, a2⟩),
     inr (inl (mem_inter.mpr ⟨b3, b4⟩))⟩
   | exact inl ⟨inr (inl (mem_inter.mpr ⟨b1, b2⟩)),
     inl (mem_inter.mpr ⟨a3, a4⟩)⟩
   | exact inr (inl ⟨inl (mem_inter.mpr ⟨a1, a3⟩),
     inr (inl (mem_inter.mpr ⟨b2, b4⟩))⟩)
   | exact inr (inl ⟨inr (inl (mem_inter.mpr ⟨b1, b3⟩)),
     inl (mem_inter.mpr ⟨a2, a4⟩)⟩)
   | exact inr (inr ⟨inl (mem_inter.mpr ⟨a1, a4⟩),
     inr (inl (mem_inter.mpr ⟨b2, b3⟩))⟩)
   | exact inr (inr ⟨inr (inl (mem_inter.mpr ⟨b1, b4⟩)),
     inl (mem_inter.mpr ⟨a2, a3⟩)⟩)
 .have vx : ∀ {A B : Finset (Fin 27)}, f4 A B -> ∀ {e : Ed}, m6 A B e ->
    ∃ u v, u ∈ A /\ v ∈ B /\ e9 u v := by
   intro A B hR e hb
   rcases U9 hR hb.1 hb.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   .exact ⟨_, _, h1, h2, hR _ h1 _ h2⟩
   .exact ⟨_, _, h1, h2, hR _ h1 _ h2⟩
  by_cases n12 : ∀ e : Ed, ¬ m6 (S1 ∩ S2) (S3 ∩ S4) e
  .exact inl n12
  .by_cases n13 : ∀ e : Ed, ¬ m6 (S1 ∩ S3) (S2 ∩ S4) e
   .exact inr (inl n13)
   .by_cases n14 : ∀ e : Ed, ¬ m6 (S1 ∩ S4) (S2 ∩ S3) e
    .exact inr (inr n14)
    .exfalso
     obtain ⟨e1, hb1⟩ := not_forall_not.mp n12
     obtain ⟨e2, hb2⟩ := not_forall_not.mp n13
     obtain ⟨e3, hb3⟩ := not_forall_not.mp n14
     obtain ⟨u1, v1, hu1, hv1, n1⟩ := vx r12 hb1
     obtain ⟨u2, v2, hu2, hv2, n2⟩ := vx r13 hb2
     obtain ⟨u3, v3, hu3, hv3, n3⟩ := vx r14 hb3
     exact O7 ha1 ha2 ha3 hs hT4 hT3 hT2 hT1
      (mem_inter.mp hu1) (mem_inter.mp hv1) n1
      (mem_inter.mp hu2) (mem_inter.mp hv2) n2
      (mem_inter.mp hu3) (mem_inter.mp hv3) n3
private lemma L5 {a1 a2 a3 b1 b2 b3 p1 p2 p3 q1 q2 q3 : Prop}
  (A11 : p1 \/ a1) (A12 : p2 \/ a2) (A13 : p3 \/ a3)
  (A21 : q1 \/ b1) (A22 : q2 \/ b2) (A23 : q3 \/ b3)
  (N1 : (a1 \/ q1) -> (a2 \/ q2) -> (a3 \/ q3) -> False)
  (N2 : (b1 \/ p1) -> (b2 \/ p2) -> (b3 \/ p3) -> False)
  (N3 : (p1 \/ q1) -> (p2 \/ q2) -> (p3 \/ q3) -> False) : a1 \/ b1 := by
 by_contra hcon
 rw [not_or] at hcon
 have hp1 : p1 := A11.resolve_right hcon.1
 have hq1 : q1 := A21.resolve_right hcon.2
 apply N3 (inl hp1)
 .by_contra h2
  rw [not_or] at h2
  have ha2 : a2 := A12.resolve_left h2.1
  have hb2 : b2 := A22.resolve_left h2.2
  apply N2 (inr hp1) (inl hb2)
  by_contra h3
  rw [not_or] at h3
  have ha3 : a3 := A13.resolve_left h3.2
  exact N1 (inr hq1) (inl ha2) (inl ha3)
 .by_contra h3
  rw [not_or] at h3
  have ha3 : a3 := A13.resolve_left h3.1
  have hb3 : b3 := A23.resolve_left h3.2
  apply N2 (inr hp1) ?_ (inl hb3)
  by_contra h2
  rw [not_or] at h2
  have ha2 : a2 := A12.resolve_left h2.2
  exact N1 (inr hq1) (inl ha2) (inl ha3)
private abbrev Y6 (S1 S2 S3 S4 : Finset (Fin 27)) (x y : Fin 27) : Prop :=
 e9 x y /\ x ∈ S4 /\ (x ∈ S1 \/ y ∈ S1) /\ (x ∈ S2 \/ y ∈ S2) /\ (x ∈ S3 \/ y ∈ S3)
private lemma V2 {bit : Bool} {S1 S2 S3 S4 : Finset (Fin 27)}
  (ha1 : ∀ u ∈ S1, j3 bit u) (ha4 : ∀ u ∈ S4, j3 bit u)
  (z1 : (26 : Fin 27) ∉ S1) (z2 : (26 : Fin 27) ∉ S2) (z3 : (26 : Fin 27) ∉ S3)
  (z4 : (26 : Fin 27) ∉ S4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) S1 /\ d8 (a7 Q ++ [bit]) S2 /\
    d8 (a7 Q ++ [bit]) S3 /\ d8 (a7 Q ++ [bit]) S4))
  {c : Fin 27} (hc1 : c ∈ S1) (hc2 : c ∈ S2) (hc3 : c ∈ S3) :
  S4 ⊆ e8 c /\
  ((∃ v0 : Fin 27, v0 ≠ 26 /\ ∀ e : Ed, a6 e S1 -> a6 e S2 -> a6 e S3 ->
    a6 e S4 -> a6 e {c} \/ a6 e {v0}) \/
   (∃ v1 v2 : Fin 27, v1 ≠ v2 /\ S4 = {v1, v2})) := by
 have hS4 : S4 ⊆ e8 c := by
  intro w hw
  rw [e7]
  by_contra hn
  obtain ⟨Q, hQ, qc, qw⟩ := o0 (ha1 c hc1) (ha4 w hw) hn
  exact hs Q hQ ⟨⟨c, hc1, qc⟩, ⟨c, hc2, qc⟩, ⟨c, hc3, qc⟩, ⟨w, hw, qw⟩⟩
 refine ⟨hS4, ?_⟩
 have pairq : ∀ {a b : Fin 27}, j3 bit a -> j3 bit b -> ¬ e9 a b ->
   ¬ ((a ∈ S1 \/ b ∈ S1) /\ (a ∈ S2 \/ b ∈ S2) /\ (a ∈ S3 \/ b ∈ S3) /\ (a ∈ S4 \/ b ∈ S4)) := by
  intro a b haa hab hn hall
  obtain ⟨Q, hQ, qa, qb⟩ := o0 haa hab hn
  have hh : ∀ S : Finset (Fin 27), (a ∈ S \/ b ∈ S) -> d8 (a7 Q ++ [bit]) S := by
   intro S hS
   rcases hS with h | h
   .exact ⟨a, h, qa⟩
   .exact ⟨b, h, qb⟩
  exact hs Q hQ ⟨hh S1 hall.1, hh S2 hall.2.1, hh S3 hall.2.2.1, hh S4 hall.2.2.2⟩
 have actn : ∀ {u v : Fin 27}, e9 u v -> j3 bit v := by
  intro u v h
  obtain ⟨p, l, _, hcase⟩ := m8.mp h
  rcases hcase with ⟨_, hv⟩ | ⟨_, hv⟩
  .rw [hv]
   left
   have hval := o2 l
   change (s6 l).val < 26
   omega
  .rw [hv]
   left
   have hval := Q8 p
   have hlt := p.isLt
   change (J9 p).val < 26
   omega
 have accE : ∀ e : Ed, a6 e S1 -> a6 e S2 -> a6 e S3 -> a6 e S4 ->
   ∃ x y, Y6 S1 S2 S3 S4 x y /\ a6 e {x} /\ a6 e {y} := by
  intro e h1 h2 h3 h4
  have m1 : pt e.1 ∈ S1 \/ ln e.2 ∈ S1 := by
   rcases h1 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z1 h).elim
  have m2 : pt e.1 ∈ S2 \/ ln e.2 ∈ S2 := by
   rcases h2 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z2 h).elim
  have m3 : pt e.1 ∈ S3 \/ ln e.2 ∈ S3 := by
   rcases h3 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z3 h).elim
  have m4 : pt e.1 ∈ S4 \/ ln e.2 ∈ S4 := by
   rcases h4 with h | h | h
   .exact inl h
   .exact inr h
   .exact (z4 h).elim
  have hpa : j3 bit (pt e.1) := by
   left
   have hval := Q8 e.1
   have hlt := e.1.isLt
   change (J9 e.1).val < 26
   omega
  have hla : j3 bit (ln e.2) := by
   left
   have hval := o2 e.2
   change (s6 e.2).val < 26
   omega
  have hnear : e9 (pt e.1) (ln e.2) := by
   by_contra hn
   exact pairq hpa hla hn ⟨m1, m2, m3, m4⟩
  have hp : a6 e {pt e.1} := inl (mem_singleton_self _)
  have hl : a6 e {ln e.2} := inr (inl (mem_singleton_self _))
  rcases m4 with h | h
  .exact ⟨pt e.1, ln e.2, ⟨hnear, h, m1, m2, m3⟩, hp, hl⟩
  .exact ⟨ln e.2, pt e.1, ⟨h9 hnear, h, m1.symm, m2.symm, m3.symm⟩, hl, hp⟩
 have factsE : ∀ {x y : Fin 27}, Y6 S1 S2 S3 S4 x y -> y ≠ c ->
   e9 c x /\ j3 bit y /\ ((c.val < 13) = (y.val < 13)) := by
  intro x y hE _
  obtain ⟨hn, h4, _, _, _⟩ := hE
  have hcx : e9 c x := e7.mp (hS4 h4)
  exact ⟨hcx, actn hn, q7 (Ne.symm (m0 _ _ hcx)) (m0 _ _ hn)⟩
 have nyw : ∀ {x y w : Fin 27}, Y6 S1 S2 S3 S4 x y -> y ≠ c -> w ∈ S4 -> w ≠ x ->
   ¬ e9 y w := by
  intro x y w hE hyc hw hwx hn'
  obtain ⟨hxy, h4, _, _, _⟩ := hE
  have hcx : e9 c x := e7.mp (hS4 h4)
  have hcw : e9 c w := e7.mp (hS4 hw)
  have h1 : x ∈ e8 c ∩ e8 y :=
   mem_inter.mpr ⟨e7.mpr hcx, e7.mpr (h9 hxy)⟩
  have h2 : w ∈ e8 c ∩ e8 y := mem_inter.mpr ⟨e7.mpr hcw, e7.mpr hn'⟩
  exact hwx (card_le_one.mp (m5 c y (Ne.symm hyc)) w h2 x h1)
 by_cases hA : ∃ x y, Y6 S1 S2 S3 S4 x y /\ y ≠ c
 .obtain ⟨x1, y1, hE1, hy1c⟩ := hA
  by_cases hB : ∃ x y, Y6 S1 S2 S3 S4 x y /\ y ≠ c /\ x ≠ x1
  .right
   obtain ⟨x2, y2, hE2, hy2c, hx21⟩ := hB
   have hx1 : x1 ∈ S4 := hE1.2.1
   have hx2 : x2 ∈ S4 := hE2.2.1
   obtain ⟨hcx1, ay1, ty1⟩ := factsE hE1 hy1c
   obtain ⟨hcx2, ay2, ty2⟩ := factsE hE2 hy2c
   refine ⟨x1, x2, Ne.symm hx21, ?_⟩
   apply Finset.Subset.antisymm
   .intro w hw
    by_contra hw'
    rw [mem_insert, mem_singleton, not_or] at hw'
    have hcw : e9 c w := e7.mp (hS4 hw)
    have n12 : ¬ e9 y1 y2 := λ h => m0 _ _ h (ty1.symm.trans ty2)
    have n1w := nyw hE1 hy1c hw hw'.1
    have n2w := nyw hE2 hy2c hw hw'.2
    have hnc : ∀ m : Fin 27, ¬ (e9 m y1 /\ e9 m y2 /\ e9 m w) := by
     intro m hm
     exact F0 (m0 _ _ hm.1) (m0 _ _ hm.2.2)
      (by rw [<- ty1]; exact Ne.symm (m0 _ _ hcw))
    obtain ⟨Q, hQ, q1, q2, q3⟩ :=
     B9 ay1 ay2 (ha4 w hw) n12 n1w n2w hnc
    have N1 : (y1 ∈ S1 \/ x2 ∈ S1) -> (y1 ∈ S2 \/ x2 ∈ S2) -> (y1 ∈ S3 \/ x2 ∈ S3) -> False :=
     λ h1 h2 h3 => pairq ay1 (ha4 x2 hx2) (nyw hE1 hy1c hx2 hx21)
      ⟨h1, h2, h3, inr hx2⟩
    have N2 : (y2 ∈ S1 \/ x1 ∈ S1) -> (y2 ∈ S2 \/ x1 ∈ S2) -> (y2 ∈ S3 \/ x1 ∈ S3) -> False :=
     λ h1 h2 h3 => pairq ay2 (ha4 x1 hx1) (nyw hE2 hy2c hx1 (Ne.symm hx21))
      ⟨h1, h2, h3, inr hx1⟩
    have n_x : ¬ e9 x1 x2 := λ h => m0 _ _ h
     (q7 (m0 _ _ hcx1) (m0 _ _ hcx2))
    have N3 : (x1 ∈ S1 \/ x2 ∈ S1) -> (x1 ∈ S2 \/ x2 ∈ S2) -> (x1 ∈ S3 \/ x2 ∈ S3) -> False :=
     λ h1 h2 h3 => pairq (ha4 x1 hx1) (ha4 x2 hx2) n_x ⟨h1, h2, h3, inl hx1⟩
    have P1 : y1 ∈ S1 \/ y2 ∈ S1 :=
     L5 hE1.2.2.1 hE1.2.2.2.1 hE1.2.2.2.2 hE2.2.2.1 hE2.2.2.2.1 hE2.2.2.2.2 N1 N2 N3
    have P2 : y1 ∈ S2 \/ y2 ∈ S2 :=
     L5 hE1.2.2.2.1 hE1.2.2.1 hE1.2.2.2.2 hE2.2.2.2.1 hE2.2.2.1 hE2.2.2.2.2
      (λ h2 h1 h3 => N1 h1 h2 h3) (λ h2 h1 h3 => N2 h1 h2 h3)
      (λ h2 h1 h3 => N3 h1 h2 h3)
    have P3 : y1 ∈ S3 \/ y2 ∈ S3 :=
     L5 hE1.2.2.2.2 hE1.2.2.1 hE1.2.2.2.1 hE2.2.2.2.2 hE2.2.2.1 hE2.2.2.2.1
      (λ h3 h1 h2 => N1 h1 h2 h3) (λ h3 h1 h2 => N2 h1 h2 h3)
      (λ h3 h1 h2 => N3 h1 h2 h3)
    have hh : ∀ S : Finset (Fin 27), (y1 ∈ S \/ y2 ∈ S) -> d8 (a7 Q ++ [bit]) S := by
     intro S hS
     rcases hS with h | h
     .exact ⟨y1, h, q1⟩
     .exact ⟨y2, h, q2⟩
    exact hs Q hQ ⟨hh S1 P1, hh S2 P2, hh S3 P3, ⟨w, hw, q3⟩⟩
   .intro w hw
    rcases mem_insert.mp hw with h | h
    .rw [h]
     exact hx1
    .rw [mem_singleton.mp h]
     exact hx2
  .left
   refine ⟨x1, λ h => z4 (h ▸ hE1.2.1), λ e h1 h2 h3 h4 => ?_⟩
   obtain ⟨x, y, hE, hx, hy⟩ := accE e h1 h2 h3 h4
   by_cases hyc : y = c
   .rw [hyc] at hy
    exact inl hy
   .by_cases hxx : x = x1
    .rw [hxx] at hx
     exact inr hx
    .exact (hB ⟨x, y, hE, hyc, hxx⟩).elim
 .left
  refine ⟨c, λ h => z1 (h ▸ hc1), λ e h1 h2 h3 h4 => ?_⟩
  obtain ⟨x, y, hE, _, hy⟩ := accE e h1 h2 h3 h4
  by_cases hyc : y = c
  .rw [hyc] at hy
   exact inl hy
  .exact (hA ⟨x, y, hE, hyc⟩).elim
private lemma i3 {C : Circuit} {bit : Bool} {e : Ed} {v : Fin 27} {w : ℕ}
  (hinc : e.1 - e.2 ∈ f7) (hv : a6 e {v}) (hv26 : v ≠ 26)
  (hS : a6 e (a5 C bit w)) (hvS : v ∉ a5 C bit w)
  (z : (26 : Fin 27) ∉ a5 C bit w) : e ∈ d0 v (b7 C bit v w) := by
 have hnear : e9 (pt e.1) (ln e.2) := m8.mpr ⟨e.1, e.2, hinc, inl ⟨rfl, rfl⟩⟩
 rcases hv with h | h | h
 .have hpv : pt e.1 = v := mem_singleton.mp h
  rcases hS with h' | h' | h'
  .rw [hpv] at h'
   exact (hvS h').elim
  .rw [<- hpv]
   apply q5
   exact mem_inter.mpr ⟨h', e7.mpr hnear⟩
  .exact (z h').elim
 .have hlv : ln e.2 = v := mem_singleton.mp h
  rcases hS with h' | h' | h'
  .rw [<- hlv]
   apply r5
   exact mem_inter.mpr ⟨h', e7.mpr (h9 hnear)⟩
  .rw [hlv] at h'
   exact (hvS h').elim
  .exact (z h').elim
 .exact (hv26 (mem_singleton.mp h).symm).elim
private def s7 (C : Circuit) (bit : Bool) (Q : Ed -> Prop) : Prop :=
 ∃ (R : Finset c8) (F : Finset ℕ),
  (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) /\
  (∀ e, Q e -> e ∈ a8 C bit R) /\
  (∀ g ∈ F, n4 C bit g) /\ (F.Nonempty -> d5 C bit R) /\
  R.card <= 2 + F.card /\ (a8 C bit R).card <= 8
private lemma k8 {C : Circuit} {bit : Bool} {P Q : Ed -> Prop}
  (h : s7 C bit Q) (hPQ : ∀ e, P e -> Q e) : s7 C bit P := by
 obtain ⟨R, F, hc, hcov, hF, hFp, hcard, hk⟩ := h
 exact ⟨R, F, hc, λ e he => hcov e (hPQ e he), hF, hFp, hcard, hk⟩
private def y7 (C : Circuit) (bit : Bool) (Q : Ed -> Prop) : Prop :=
 (∃ r : c8, a5 C bit r.2 ⊆ e8 r.1 /\ ∀ e, Q e -> e ∈ d0 r.1 (b7 C bit r.1 r.2)) \/
 (∃ (c : Fin 27) (w w' : ℕ), a5 C bit w ∩ a5 C bit w' ⊆ e8 c /\
  (∀ e, Q e -> e ∈ d0 c (b7 C bit c w)) /\ (∀ e, Q e -> e ∈ d0 c (b7 C bit c w')))
private lemma I7 {C : Circuit} {bit : Bool} {Q1 Q2 : Ed -> Prop} (r s : c8)
  (hc : ∃ c : Fin 27, ∀ t ∈ ({r, s} : Finset c8), t.1 ≠ c -> a5 C bit t.2 ⊆ e8 t.1)
  (c1 : ∀ e, Q1 e -> e ∈ d0 r.1 (b7 C bit r.1 r.2))
  (c2 : ∀ e, Q2 e -> e ∈ d0 s.1 (b7 C bit s.1 s.2)) :
  s7 C bit (λ e => Q1 e \/ Q2 e) := by
 classical
 have h2 : ({r, s} : Finset c8).card <= 2 := (card_insert_le _ _).trans (by simp)
 have h3 := g5 (C := C) (bit := bit) (R := {r, s})
 refine ⟨{r, s}, ∅, hc, ?_, λ g hg => (notMem_empty g hg).elim,
  λ h => (Finset.not_nonempty_empty h).elim, ?_, ?_⟩
 .intro e he
  rw [j4, e6, mem_union]
  exact he.imp (c1 e) (c2 e)
 .simp only [card_empty]
  omega
 .omega
private lemma u7 {C : Circuit} {bit : Bool} {Q1 Q2 : Ed -> Prop} (r s : c8)
  (hrp : a5 C bit r.2 ⊆ e8 r.1)
  (c1 : ∀ e, Q1 e -> e ∈ d0 r.1 (b7 C bit r.1 r.2))
  (c2 : ∀ e, Q2 e -> e ∈ d0 s.1 (b7 C bit s.1 s.2)) :
  s7 C bit (λ e => Q1 e \/ Q2 e) := by
 classical
 refine I7 r s ⟨s.1, λ t ht hn => ?_⟩ c1 c2
 rcases mem_insert.mp ht with h | h
 .rw [h]
  exact hrp
 .rw [mem_singleton.mp h] at hn
  exact (hn rfl).elim
private lemma o6 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {Q1 Q2 : Ed -> Prop} (h1 : y7 C bit Q1) (h2 : y7 C bit Q2) :
  s7 C bit (λ e => Q1 e \/ Q2 e) := by
 classical
 rcases h1 with ⟨r1, hr1p, hc1⟩ | ⟨c1, w1, w1', hsub1, hc1a, hc1b⟩
 .rcases h2 with ⟨r2, hr2p, hc2⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩
  .exact u7 r1 r2 hr1p hc1 hc2
  .exact u7 r1 (c2, w2) hr1p hc1 hc2a
 .rcases h2 with ⟨r2, hr2p, hc2⟩ | ⟨c2, w2, w2', hsub2, hc2a, hc2b⟩
  .refine I7 (c1, w1) r2 ⟨c1, λ t ht hn => ?_⟩ hc1a hc2
   rcases mem_insert.mp ht with h | h
   .rw [h] at hn
    exact (hn rfl).elim
   .rw [mem_singleton.mp h]
    exact hr2p
  .by_cases hcc : c1 = c2
   .refine I7 (c1, w1) (c2, w2) ⟨c1, λ t ht hn => ?_⟩ hc1a hc2a
    rcases mem_insert.mp ht with h | h
    .rw [h] at hn
     exact (hn rfl).elim
    .rw [mem_singleton.mp h] at hn
     exact (hn hcc.symm).elim
   .obtain ⟨v1, Z1, G1, n1, hv1, hZ1p, hZ1c, hG1c, hG1I, hZ1k, hZ1cov⟩ :=
     E7 hm hr hsub1
    obtain ⟨v2, Z2, G2, n2, hv2, hZ2p, hZ2c, hG2c, hG2I, hZ2k, hZ2cov⟩ :=
     E7 hm hr hsub2
    have hPZ : d5 C bit (Z1 ∪ Z2) := λ r hr' =>
     (mem_union.mp hr').elim (hZ1p r) (hZ2p r)
    refine ⟨Z1 ∪ Z2, G1 ∪ G2, ⟨0, λ t ht _ => hPZ t ht⟩, ?_, ?_, λ _ => hPZ, ?_, ?_⟩
    .intro e he
     rw [f3, mem_union]
     rcases he with he | he
     .left
      rcases hv1 with h | h
      .rw [h] at hZ1cov
       exact hZ1cov e (hc1a e he)
      .rw [h] at hZ1cov
       exact hZ1cov e (hc1b e he)
     .right
      rcases hv2 with h | h
      .rw [h] at hZ2cov
       exact hZ2cov e (hc2a e he)
      .rw [h] at hZ2cov
       exact hZ2cov e (hc2b e he)
    .intro g hg
     rcases mem_union.mp hg with h | h
     .exact hG1I g h
     .exact hG2I g h
    .have h3 := card_union_le Z1 Z2
     have hg1 := card_le_card (subset_union_left : G1 ⊆ G1 ∪ G2)
     have hg2 := card_le_card (subset_union_right : G2 ⊆ G1 ∪ G2)
     omega
    .rw [f3]
     have h3 := card_union_le (a8 C bit Z1) (a8 C bit Z2)
     omega
private lemma U6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {Q : Ed -> Prop} (hplan : s7 C bit Q)
  (hQ : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> Q e) :
  63 <= C.gates.length := by
 classical
 obtain ⟨R, F, hc, hcov, hF, hFp, hcard, hk⟩ := hplan
 obtain ⟨a, h1, h2⟩ := core R F hc (λ e hinc he => hcov e (hQ e hinc he))
  (λ g hg => by
   have hR := hFp ⟨g, hg⟩
   have hPU : ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     d5 C bit U := by
    intro U hU r hrU
    by_cases hrR : r ∈ R
    .exact hR r hrR
    .exact hU r hrU hrR
   have hP0 : d5 C bit (∅ : Finset c8) :=
    λ r hr' => (notMem_empty r hr').elim
   exact ⟨(hF g hg).1, (hF g hg).2.1, (m9 hr houtQ hP0 (hF g hg)).2.2.1,
    λ U hU => (m9 hr houtQ (hPU U hU) (hF g hg)).2.2.2⟩)
 omega
private lemma C0 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {w1 w2 w3 w4 : ℕ}
  (hR : f4 (a5 C bit w1 ∩ a5 C bit w2) (a5 C bit w3 ∩ a5 C bit w4)) :
  y7 C bit (m6 (a5 C bit w1 ∩ a5 C bit w2) (a5 C bit w3 ∩ a5 C bit w4)) := by
 by_cases hUn : (a5 C bit w1 ∩ a5 C bit w2).Nonempty
 .obtain ⟨p, hp⟩ := hUn
  by_cases hU1 : (a5 C bit w1 ∩ a5 C bit w2).card <= 1
  .have heq := c6 hp hU1
   exact inr ⟨p, w3, w4, g7 hR hp,
    λ e he => c9 heq hR inter_subset_left he,
    λ e he => c9 heq hR inter_subset_right he⟩
  .by_cases hVn : (a5 C bit w3 ∩ a5 C bit w4).Nonempty
   .obtain ⟨q, hq⟩ := hVn
    have hV1 : (a5 C bit w3 ∩ a5 C bit w4).card <= 1 :=
     f9 hR.symm (by omega)
    have heq := c6 hq hV1
    exact inr ⟨q, w1, w2, g7 hR.symm hq,
     λ e he => d4 heq hR inter_subset_left he,
     λ e he => d4 heq hR inter_subset_right he⟩
   .exact inl ⟨(0, 27 + C.gates.length), t5 hr, λ e he =>
     (c7 e (not_nonempty_iff_eq_empty.mp hVn ▸ he.2)).elim⟩
 .exact inl ⟨(0, 27 + C.gates.length), t5 hr, λ e he =>
   (c7 e (not_nonempty_iff_eq_empty.mp hUn ▸ he.1)).elim⟩
private lemma W6 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {w1 w2 w3 w4 : ℕ}
  (z1 : (26 : Fin 27) ∉ a5 C bit w1) (z2 : (26 : Fin 27) ∉ a5 C bit w2)
  (z3 : (26 : Fin 27) ∉ a5 C bit w3) (z4 : (26 : Fin 27) ∉ a5 C bit w4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4)))
  (hT4 : ∀ w, ¬ (w ∈ a5 C bit w1 /\ w ∈ a5 C bit w2 /\ w ∈ a5 C bit w3))
  (hT3 : ∀ w, ¬ (w ∈ a5 C bit w1 /\ w ∈ a5 C bit w2 /\ w ∈ a5 C bit w4))
  (hT2 : ∀ w, ¬ (w ∈ a5 C bit w1 /\ w ∈ a5 C bit w3 /\ w ∈ a5 C bit w4))
  (hT1 : ∀ w, ¬ (w ∈ a5 C bit w2 /\ w ∈ a5 C bit w3 /\ w ∈ a5 C bit w4)) :
  s7 C bit (λ e => a6 e (a5 C bit w1) /\ a6 e (a5 C bit w2) /\
   a6 e (a5 C bit w3) /\ a6 e (a5 C bit w4)) := by
 obtain ⟨hbox, r12, r13, r14, hemp⟩ := V1 (bit := bit) (S1 := a5 C bit w1)
  (S2 := a5 C bit w2) (S3 := a5 C bit w3) (S4 := a5 C bit w4)
  c5 c5 c5 z1 z2 z3 z4 hs hT4 hT3 hT2 hT1
 have s12 := C0 hr r12
 have s13 := C0 hr r13
 have s14 := C0 hr r14
 rcases hemp with h | h | h
 .exact k8 (o6 hm hr s13 s14) (λ e he => by
   rcases hbox e he.1 he.2.1 he.2.2.1 he.2.2.2 with hb | hb | hb
   .exact (h e hb).elim
   .exact inl hb
   .exact inr hb)
 .exact k8 (o6 hm hr s12 s14) (λ e he => by
   rcases hbox e he.1 he.2.1 he.2.2.1 he.2.2.2 with hb | hb | hb
   .exact inl hb
   .exact (h e hb).elim
   .exact inr hb)
 .exact k8 (o6 hm hr s12 s13) (λ e he => by
   rcases hbox e he.1 he.2.1 he.2.2.1 he.2.2.2 with hb | hb | hb
   .exact inl hb
   .exact inr hb
   .exact (h e hb).elim)
private lemma C6 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {w1 w2 w3 w4 : ℕ} (h26 : (26 : Fin 27) ∈ a5 C bit w4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4))) :
  s7 C bit (λ e => a6 e (a5 C bit w1) /\ a6 e (a5 C bit w2) /\
   a6 e (a5 C bit w3) /\ a6 e (a5 C bit w4)) := by
 have hs3 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3)) := λ Q hQ hq =>
  hs Q hQ ⟨hq.1, hq.2.1, hq.2.2, k9 (b9 Q) h26⟩
 have cert := E9 (bit := bit) (a := w1) (b := w2) (y := w3) hm hr hs3
 have hdummy : y7 C bit (λ _ : Ed => False) :=
  inl ⟨(0, 27 + C.gates.length), t5 hr, λ e he => he.elim⟩
 rcases cert with ⟨r, hrp, hc⟩ | ⟨c, w, w', hsub, hca, hcb⟩ | ⟨r, s, hrp, hsp, hc, _, _, _, _⟩
 .exact k8 (o6 hm hr
   (Q1 := λ e => a6 e (a5 C bit w1) /\ a6 e (a5 C bit w2) /\
    a6 e (a5 C bit w3))
   (inl ⟨r, hrp, hc⟩) hdummy) (λ e he => inl ⟨he.1, he.2.1, he.2.2.1⟩)
 .exact k8 (o6 hm hr
   (Q1 := λ e => a6 e (a5 C bit w1) /\ a6 e (a5 C bit w2) /\
    a6 e (a5 C bit w3))
   (inr ⟨c, w, w', hsub, hca, hcb⟩) hdummy) (λ e he => inl ⟨he.1, he.2.1, he.2.2.1⟩)
 .exact k8 (u7
   (Q1 := λ e => e ∈ d0 r.1 (b7 C bit r.1 r.2))
   (Q2 := λ e => e ∈ d0 s.1 (b7 C bit s.1 s.2))
   r s hrp (λ e he => he) (λ e he => he))
   (λ e he => hc e ⟨he.1, he.2.1, he.2.2.1⟩)
private lemma C7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {w1 w2 w3 w4 : ℕ}
  (z1 : (26 : Fin 27) ∉ a5 C bit w1) (z2 : (26 : Fin 27) ∉ a5 C bit w2)
  (z3 : (26 : Fin 27) ∉ a5 C bit w3) (z4 : (26 : Fin 27) ∉ a5 C bit w4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4)))
  {c : Fin 27} (hc1 : c ∈ a5 C bit w1) (hc2 : c ∈ a5 C bit w2)
  (hc3 : c ∈ a5 C bit w3) :
  s7 C bit (λ e => e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit w1) /\
   a6 e (a5 C bit w2) /\ a6 e (a5 C bit w3) /\
   a6 e (a5 C bit w4)) := by
 classical
 obtain ⟨hS4, hcase⟩ := V2 (bit := bit) (S1 := a5 C bit w1) (S2 := a5 C bit w2)
  (S3 := a5 C bit w3) (S4 := a5 C bit w4) c5 c5 z1 z2 z3 z4 hs
  hc1 hc2 hc3
 have hc26 : c ≠ 26 := λ h => z1 (h ▸ hc1)
 have hc4 : c ∉ a5 C bit w4 := λ h => o5 c (e7.mp (hS4 h))
 have pairq : ∀ {a b : Fin 27}, j3 bit a -> j3 bit b -> ¬ e9 a b ->
   ¬ ((a ∈ a5 C bit w1 \/ b ∈ a5 C bit w1) /\ (a ∈ a5 C bit w2 \/ b ∈ a5 C bit w2) /\
    (a ∈ a5 C bit w3 \/ b ∈ a5 C bit w3) /\
    (a ∈ a5 C bit w4 \/ b ∈ a5 C bit w4)) := by
  intro a b haa hab hn hall
  obtain ⟨Q, hQ, qa, qb⟩ := o0 haa hab hn
  have hh : ∀ S : Finset (Fin 27), (a ∈ S \/ b ∈ S) -> d8 (a7 Q ++ [bit]) S := by
   intro S hS
   rcases hS with h | h
   .exact ⟨a, h, qa⟩
   .exact ⟨b, h, qb⟩
  exact hs Q hQ ⟨hh _ hall.1, hh _ hall.2.1, hh _ hall.2.2.1, hh _ hall.2.2.2⟩
 have coverC : ∀ e : Ed, e.1 - e.2 ∈ f7 -> a6 e {c} -> a6 e (a5 C bit w4) ->
   e ∈ d0 c (b7 C bit c w4) :=
  λ e hinc hc h4 => i3 hinc hc hc26 h4 hc4 z4
 rcases hcase with ⟨v0, hv026, hv0⟩ | ⟨v1, v2, hv12, hS4eq⟩
 .have anyRoot : ∃ s : c8, ∀ e : Ed, e.1 - e.2 ∈ f7 -> a6 e {v0} ->
    a6 e (a5 C bit w1) -> a6 e (a5 C bit w2) -> a6 e (a5 C bit w3) ->
    a6 e (a5 C bit w4) -> e ∈ d0 s.1 (b7 C bit s.1 s.2) := by
   by_cases m1 : v0 ∈ a5 C bit w1
   .by_cases m2 : v0 ∈ a5 C bit w2
    .by_cases m3 : v0 ∈ a5 C bit w3
     .by_cases m4 : v0 ∈ a5 C bit w4
      .exfalso
       obtain ⟨Q, hQ, hq⟩ := n7 m1
       exact hs Q hQ ⟨⟨v0, m1, hq⟩, ⟨v0, m2, hq⟩, ⟨v0, m3, hq⟩, ⟨v0, m4, hq⟩⟩
      .exact ⟨(v0, w4), λ e hinc hv _ _ _ h4 => i3 hinc hv hv026 h4 m4 z4⟩
     .exact ⟨(v0, w3), λ e hinc hv _ _ h3 _ => i3 hinc hv hv026 h3 m3 z3⟩
    .exact ⟨(v0, w2), λ e hinc hv _ h2 _ _ => i3 hinc hv hv026 h2 m2 z2⟩
   .exact ⟨(v0, w1), λ e hinc hv h1 _ _ _ => i3 hinc hv hv026 h1 m1 z1⟩
  obtain ⟨s, hsc⟩ := anyRoot
  exact k8
   (u7
    (Q1 := λ e => e.1 - e.2 ∈ f7 /\ a6 e {c} /\ a6 e (a5 C bit w4))
    (Q2 := λ e => e.1 - e.2 ∈ f7 /\ a6 e {v0} /\ a6 e (a5 C bit w1) /\
     a6 e (a5 C bit w2) /\ a6 e (a5 C bit w3) /\ a6 e (a5 C bit w4))
    (c, w4) s hS4 (λ e he => coverC e he.1 he.2.1 he.2.2)
    (λ e he => hsc e he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2))
   (λ e he => by
    rcases hv0 e he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2 with h | h
    .exact inl ⟨he.1, h, he.2.2.2.2⟩
    .exact inr ⟨he.1, h, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩)
 .have hv1 : v1 ∈ a5 C bit w4 := by
   rw [hS4eq]
   exact mem_insert_self _ _
  have hv2 : v2 ∈ a5 C bit w4 := by
   rw [hS4eq]
   exact mem_insert_of_mem (mem_singleton_self _)
  have sideV : ∀ v v' : Fin 27, v ∈ a5 C bit w4 -> v' ∈ a5 C bit w4 -> v ≠ v' ->
    y7 C bit (λ e => e.1 - e.2 ∈ f7 /\ a6 e {v} /\ a6 e (a5 C bit w1) /\
     a6 e (a5 C bit w2) /\ a6 e (a5 C bit w3) /\
     a6 e (a5 C bit w4)) := by
   intro v v' hv hv' hvv
   have hv26 : v ≠ 26 := λ h => z4 (h ▸ hv)
   have av : j3 bit v := c5 v hv
   have subP : ∀ w : ℕ, (∀ u ∈ a5 C bit w, ¬ e9 v u -> False) ->
     a5 C bit w ⊆ e8 v := by
    intro w hw u hu
    rw [e7]
    by_contra hn
    exact hw u hu hn
   by_cases m1 : v ∈ a5 C bit w1
   .by_cases m2 : v ∈ a5 C bit w2
    .by_cases m3 : v ∈ a5 C bit w3
     .exfalso
      obtain ⟨Q, hQ, hq⟩ := n7 hv
      exact hs Q hQ ⟨⟨v, m1, hq⟩, ⟨v, m2, hq⟩, ⟨v, m3, hq⟩, ⟨v, hv, hq⟩⟩
     .exact inl ⟨(v, w3), subP w3 (λ u hu hn => pairq av (c5 u hu) hn
        ⟨inl m1, inl m2, inr hu, inl hv⟩),
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.2.1 m3 z3⟩
    .by_cases m3 : v ∈ a5 C bit w3
     .exact inl ⟨(v, w2), subP w2 (λ u hu hn => pairq av (c5 u hu) hn
        ⟨inl m1, inr hu, inl m3, inl hv⟩),
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.1 m2 z2⟩
     .refine inr ⟨v, w2, w3, ?_,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.1 m2 z2,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.2.1 m3 z3⟩
      intro u hu
      have hu' := mem_inter.mp hu
      rw [e7]
      by_contra hn
      exact pairq av (c5 u hu'.1) hn
       ⟨inl m1, inr hu'.1, inr hu'.2, inl hv⟩
   .by_cases m2 : v ∈ a5 C bit w2
    .by_cases m3 : v ∈ a5 C bit w3
     .exact inl ⟨(v, w1), subP w1 (λ u hu hn => pairq av (c5 u hu) hn
        ⟨inr hu, inl m2, inl m3, inl hv⟩),
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.1 m1 z1⟩
     .refine inr ⟨v, w1, w3, ?_,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.1 m1 z1,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.2.1 m3 z3⟩
      intro u hu
      have hu' := mem_inter.mp hu
      rw [e7]
      by_contra hn
      exact pairq av (c5 u hu'.1) hn
       ⟨inr hu'.1, inl m2, inr hu'.2, inl hv⟩
    .by_cases m3 : v ∈ a5 C bit w3
     .refine inr ⟨v, w1, w2, ?_,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.1 m1 z1,
       λ e he => i3 he.1 he.2.1 hv26 he.2.2.2.1 m2 z2⟩
      intro u hu
      have hu' := mem_inter.mp hu
      rw [e7]
      by_contra hn
      exact pairq av (c5 u hu'.1) hn
       ⟨inr hu'.1, inr hu'.2, inl m3, inl hv⟩
     .refine inl ⟨(c, w4), hS4, λ e he => ?_⟩
      obtain ⟨hinc, hve, h1, h2, h3, h4⟩ := he
      have hnear : e9 (pt e.1) (ln e.2) :=
       m8.mpr ⟨e.1, e.2, hinc, inl ⟨rfl, rfl⟩⟩
      obtain ⟨u, huv, hue, hmem⟩ : ∃ u : Fin 27, e9 u v /\ a6 e {u} /\
        ∀ S : Finset (Fin 27), a6 e S -> v ∉ S -> (26 : Fin 27) ∉ S -> u ∈ S := by
       rcases hve with h | h | h
       .have hpv : pt e.1 = v := mem_singleton.mp h
        refine ⟨ln e.2, ?_, inr (inl (mem_singleton_self _)), ?_⟩
        .rw [<- hpv]
         exact h9 hnear
        .intro S hS hvS zS
         rcases hS with h' | h' | h'
         .rw [hpv] at h'
          exact (hvS h').elim
         .exact h'
         .exact (zS h').elim
       .have hlv : ln e.2 = v := mem_singleton.mp h
        refine ⟨pt e.1, ?_, inl (mem_singleton_self _), ?_⟩
        .rw [<- hlv]
         exact hnear
        .intro S hS hvS zS
         rcases hS with h' | h' | h'
         .exact h'
         .rw [hlv] at h'
          exact (hvS h').elim
         .exact (zS h').elim
       .exact (hv26 (mem_singleton.mp h).symm).elim
      have u1 := hmem _ h1 m1 z1
      have u2 := hmem _ h2 m2 z2
      have u3 := hmem _ h3 m3 z3
      have au : j3 bit u := c5 u u1
      have huv' : e9 u v' := by
       by_contra hn
       exact pairq au (c5 v' hv') hn
        ⟨inl u1, inl u2, inl u3, inr hv'⟩
      have huc : u = c := by
       by_contra hne
       have hcv : e9 c v := e7.mp (hS4 hv)
       have hcv' : e9 c v' := e7.mp (hS4 hv')
       have i1 : v ∈ e8 u ∩ e8 c :=
        mem_inter.mpr ⟨e7.mpr huv, e7.mpr hcv⟩
       have i2 : v' ∈ e8 u ∩ e8 c :=
        mem_inter.mpr ⟨e7.mpr huv', e7.mpr hcv'⟩
       exact hvv (card_le_one.mp (m5 u c hne) v i1 v' i2)
      rw [huc] at hue
      exact coverC e hinc hue h4
  exact k8
   (o6 hm hr (sideV v1 v2 hv1 hv2 hv12) (sideV v2 v1 hv2 hv1 (Ne.symm hv12)))
   (λ e he => by
    have h4 := he.2.2.2.2
    rw [hS4eq] at h4
    rcases h4 with h | h | h
    .rcases mem_insert.mp h with h' | h'
     .exact inl ⟨he.1, inl (mem_singleton.mpr h'), he.2.1, he.2.2.1,
       he.2.2.2.1, he.2.2.2.2⟩
     .exact inr ⟨he.1, inl h', he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩
    .rcases mem_insert.mp h with h' | h'
     .exact inl ⟨he.1, inr (inl (mem_singleton.mpr h')), he.2.1, he.2.2.1,
       he.2.2.2.1, he.2.2.2.2⟩
     .exact inr ⟨he.1, inr (inl h'), he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩
    .exfalso
     apply z4
     rw [hS4eq]
     exact h)
private lemma Y7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {w1 w2 w3 w4 : ℕ}
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4))) :
  s7 C bit (λ e => e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit w1) /\
   a6 e (a5 C bit w2) /\ a6 e (a5 C bit w3) /\
   a6 e (a5 C bit w4)) := by
 have hs3 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3)) :=
  λ Q hQ h => hs Q hQ ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
 have hs2 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w2)) :=
  λ Q hQ h => hs Q hQ ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩
 have hs1 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit w2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w4) /\
    d8 (a7 Q ++ [bit]) (a5 C bit w1)) :=
  λ Q hQ h => hs Q hQ ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩
 by_cases z4 : (26 : Fin 27) ∈ a5 C bit w4
 .exact k8 (C6 hm hr z4 hs) (λ e he => he.2)
 .by_cases z3 : (26 : Fin 27) ∈ a5 C bit w3
  .exact k8 (C6 hm hr z3 hs3)
    (λ e he => ⟨he.2.1, he.2.2.1, he.2.2.2.2, he.2.2.2.1⟩)
  .by_cases z2 : (26 : Fin 27) ∈ a5 C bit w2
   .exact k8 (C6 hm hr z2 hs2)
     (λ e he => ⟨he.2.1, he.2.2.2.1, he.2.2.2.2, he.2.2.1⟩)
   .by_cases z1 : (26 : Fin 27) ∈ a5 C bit w1
    .exact k8 (C6 hm hr z1 hs1)
      (λ e he => ⟨he.2.2.1, he.2.2.2.1, he.2.2.2.2, he.2.1⟩)
    .by_cases H4 : ∃ c, c ∈ a5 C bit w1 /\ c ∈ a5 C bit w2 /\ c ∈ a5 C bit w3
     .obtain ⟨c, h1, h2, h3⟩ := H4
      exact C7 hm hr z1 z2 z3 z4 hs h1 h2 h3
     .by_cases H3 : ∃ c, c ∈ a5 C bit w1 /\ c ∈ a5 C bit w2 /\ c ∈ a5 C bit w4
      .obtain ⟨c, h1, h2, h4⟩ := H3
       exact k8 (C7 hm hr z1 z2 z4 z3 hs3 h1 h2 h4)
        (λ e he => ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.2, he.2.2.2.1⟩)
      .by_cases H2 : ∃ c, c ∈ a5 C bit w1 /\ c ∈ a5 C bit w3 /\ c ∈ a5 C bit w4
       .obtain ⟨c, h1, h3, h4⟩ := H2
        exact k8 (C7 hm hr z1 z3 z4 z2 hs2 h1 h3 h4)
         (λ e he => ⟨he.1, he.2.1, he.2.2.2.1, he.2.2.2.2, he.2.2.1⟩)
       .by_cases H1 : ∃ c, c ∈ a5 C bit w2 /\ c ∈ a5 C bit w3 /\
          c ∈ a5 C bit w4
        .obtain ⟨c, h2, h3, h4⟩ := H1
         exact k8 (C7 hm hr z2 z3 z4 z1 hs1 h2 h3 h4)
          (λ e he => ⟨he.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2, he.2.1⟩)
        .exact k8 (W6 hm hr z1 z2 z3 z4 hs
          (λ w hw => H4 ⟨w, hw⟩) (λ w hw => H3 ⟨w, hw⟩)
          (λ w hw => H2 ⟨w, hw⟩) (λ w hw => H1 ⟨w, hw⟩)) (λ e he => he.2)
private lemma L3 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2)
  (hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1)
  (hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (hx : x ∈ (gateAt C h).inputs) (hy : y ∈ (gateAt C h).inputs)
  (hxy : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P x /\ P y)
  (rx1 : OrReaches 27 C x l1) (nx2 : ¬ OrReaches 27 C x l2)
  (ry2 : OrReaches 27 C y l2) (ny1 : ¬ OrReaches 27 C y l1)
  (hX0 : a5 C bit x = ∅) (hY0 : a5 C bit y = ∅)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size := by
 classical
 rcases T7 p0 l0 C bit hm hr hl1 hl2 hh hl hu hp1 hp2 hrest t e1 e2 hx hy hxy
  rx1 nx2 ry2 ny1 hPos hQuad with hb | ⟨a1, b1, a2, b2, _, _, _, _, heval⟩
 .exact hb
 .have hsq := i6 (bit := bit) hr hQuad t
  have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
   intro Q hQ hh'
   change C.eval _ = true at hh'
   rw [hQuad Q hQ] at hh'
   cases hh'
  have hs4 : ∀ Q, d6 Q ->
    ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a1) /\
     d8 (a7 Q ++ [bit]) (a5 C bit b1) /\
     d8 (a7 Q ++ [bit]) (a5 C bit a2) /\
     d8 (a7 Q ++ [bit]) (a5 C bit b2)) := λ Q hQ hq =>
   hsq Q hQ ((heval _ (b9 Q)).mpr
    ⟨inr ⟨hq.1, hq.2.1⟩, inr ⟨hq.2.2.1, hq.2.2.2⟩⟩)
  have hplan := Y7 (bit := bit) (w1 := a1) (w2 := b1) (w3 := a2) (w4 := b2)
   hm hr hs4
  have hne : ∀ s : List Bool, ¬ d8 s (∅ : Finset (Fin 27)) := by
   intro s hs'
   obtain ⟨i, hi, _⟩ := hs'
   exact notMem_empty i hi
  change 63 <= C.gates.length
  exact U6 hr houtQ
   (E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad) hplan
   (λ e hinc he => by
    have hv := (heval _ (d7 e.1 e.2)).mp he
    rw [hX0, hY0] at hv
    have h1 := hv.1.resolve_left (hne _)
    have h2 := hv.2.resolve_left (hne _)
    exact ⟨hinc, f8.mp h1.1, f8.mp h1.2, f8.mp h2.1, f8.mp h2.2⟩)
private def J4 (C : Circuit) (bit : Bool) : Prop :=
 ∃ h l1 l2 x y : ℕ, l1 ≠ l2 /\ (gateAt C l1).op = .and /\ (gateAt C l2).op = .and /\
  (gateAt C h).op = .and /\ InCone 27 C l1 h /\ InCone 27 C l2 h /\
  OrReaches 27 C C.output h /\ ¬ OrReaches 27 C C.output l1 /\ ¬ OrReaches 27 C C.output l2 /\
  x ∈ (gateAt C h).inputs /\ y ∈ (gateAt C h).inputs /\
  OrReaches 27 C x l1 /\ ¬ OrReaches 27 C x l2 /\ OrReaches 27 C y l2 /\ ¬ OrReaches 27 C y l1 /\
  ¬ ((∀ i ∈ orIn 27 C x, ¬ (i.val < 26 \/ bit = true)) /\
   (∀ i ∈ orIn 27 C y, ¬ (i.val < 26 \/ bit = true)))
private lemma T8 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hA : V0 C) : 63 <= C.size \/ J4 C bit := by
 obtain ⟨h, l1, l2, hl, hA1, hA2, t, e1, e2, nb1, nb2⟩ := hA
 obtain ⟨p, q, _, _, _, hall⟩ := x5 hPairs
 have a2 := (hall l1 h hA1).imp j5 j5
 have a3 := (hall l2 h hA2).imp j5 j5
 have hlt1 := (o9 hr h l1 hA1.2.2).1
 have hlt2 := (o9 hr h l2 hA2.2.2).1
 have hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2 := by
  intro i hi hc
  have a1 := (hall i h ⟨hi, hA1.2.1, hc⟩).imp j5 j5
  omega
 have hu' : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l2 \/ i = l1 :=
  λ i hi hc => (hu i hi hc).symm
 have hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1 := by
  intro i hi hc
  have a1 := (hall i l1 ⟨hi, hA1.1, hc⟩).imp j5 j5
  omega
 have hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2 := by
  intro i hi hc
  have a1 := (hall i l2 ⟨hi, hA2.1, hc⟩).imp j5 j5
  omega
 have hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g := by
  intro g hg _ hgh i hi hc
  have a1 := (hall i g ⟨hi, hg, hc⟩).imp j5 j5
  omega
 rcases n8 hm hA1.2.1 with hz | ⟨x, y, hx, hy, hxy⟩
 .exfalso
  apply i6 (bit := bit) hr hQuad t (l8 0) (l7 0)
  apply (g9 hr hA1.2.1 (d9 _ _ (b9 _))).mpr
  simp [hz]
 .have n1 : ¬ (OrReaches 27 C x l1 /\ OrReaches 27 C y l1) := λ h' =>
   nb1 ((hxy (λ w => OrReaches 27 C w l1)).mpr h')
  have n2 : ¬ (OrReaches 27 C x l2 /\ OrReaches 27 C y l2) := λ h' =>
   nb2 ((hxy (λ w => OrReaches 27 C w l2)).mpr h')
  have hxy' : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P y /\ P x :=
   λ P => (hxy P).trans and_comm
  by_cases rx1 : OrReaches 27 C x l1
  .have ry1 : ¬ OrReaches 27 C y l1 := λ h' => n1 ⟨rx1, h'⟩
   by_cases rx2 : OrReaches 27 C x l2
   .have ry2 : ¬ OrReaches 27 C y l2 := λ h' => n2 ⟨rx2, h'⟩
    exact inl (Q3 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hp2 hrest
     t e1 e2 hx hy hxy rx1 rx2 ry1 ry2 hPos hQuad)
   .by_cases ry2 : OrReaches 27 C y l2
    .by_cases hE : (∀ i ∈ orIn 27 C x, ¬ (i.val < 26 \/ bit = true)) /\
       (∀ i ∈ orIn 27 C y, ¬ (i.val < 26 \/ bit = true))
     .exact inl (L3 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hp2
       hrest t e1 e2 hx hy hxy rx1 rx2 ry2 ry1
       (filter_eq_empty_iff.mpr hE.1) (filter_eq_empty_iff.mpr hE.2)
       hPos hQuad)
     .exact inr ⟨h, l1, l2, x, y, hl, hA1.1, hA2.1, hA1.2.1, hA1.2.2, hA2.2.2,
       t, e1, e2, hx, hy, rx1, rx2, ry2, ry1, hE⟩
    .exact inl (E1 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hrest
      t e1 e2 hx hy hxy rx2 ry2 hPos hQuad)
  .by_cases rx2 : OrReaches 27 C x l2
   .have ry2 : ¬ OrReaches 27 C y l2 := λ h' => n2 ⟨rx2, h'⟩
    by_cases ry1 : OrReaches 27 C y l1
    .by_cases hE : (∀ i ∈ orIn 27 C y, ¬ (i.val < 26 \/ bit = true)) /\
       (∀ i ∈ orIn 27 C x, ¬ (i.val < 26 \/ bit = true))
     .exact inl (L3 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hp2
       hrest t e1 e2 hy hx hxy' ry1 ry2 rx2 rx1
       (filter_eq_empty_iff.mpr hE.1) (filter_eq_empty_iff.mpr hE.2)
       hPos hQuad)
     .exact inr ⟨h, l1, l2, y, x, hl, hA1.1, hA2.1, hA1.2.1, hA1.2.2, hA2.2.2,
       t, e1, e2, hy, hx, ry1, ry2, rx2, rx1, hE⟩
    .exact inl (E1 p0 l0 C bit hm hr hA2.1 hA1.1 hA1.2.1 hl.symm hu' hp2 hrest
      t e2 e1 hx hy hxy rx1 ry1 hPos hQuad)
   .by_cases ry1 : OrReaches 27 C y l1
    .by_cases ry2 : OrReaches 27 C y l2
     .exact inl (Q3 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hp2
       hrest t e1 e2 hy hx hxy' ry1 ry2 rx1 rx2 hPos hQuad)
     .exact inl (E1 p0 l0 C bit hm hr hA1.1 hA2.1 hA1.2.1 hl hu hp1 hrest
       t e1 e2 hx hy hxy rx2 ry2 hPos hQuad)
    .exact inl (E1 p0 l0 C bit hm hr hA2.1 hA1.1 hA1.2.1 hl.symm hu' hp2 hrest
      t e2 e1 hx hy hxy rx1 ry1 hPos hQuad)
private lemma V3 {C : Circuit} (hr : ReadsBack 27 C) {lo : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo) :
  ∀ w : ℕ, OrReaches 27 C w lo -> w ≠ 27 + lo ->
   ∃ g, g ∈ g8 C /\ OrReaches 27 C w g /\ 27 + lo ∈ (gateAt C g).inputs := by
 classical
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw hne
  obtain ⟨j, hj, hwj, hcase⟩ := (f5 hr w lo).mp hw
  rcases hcase with h | ⟨ho, u, hu, hur⟩
  .exact (hne (by rw [hwj, h])).elim
  .have hult := hr j hj u hu
   by_cases hul : u = 27 + lo
   .rw [hul] at hu
    refine ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, ho, lo, hlo, hu, e0⟩, ?_, hu⟩
    rw [hwj]
    exact j7 hr hj
   .obtain ⟨g, hg, hug, hin⟩ := ih u (by omega) hur hul
    exact ⟨g, hg, (f5 hr w g).mpr ⟨j, hj, hwj, inr ⟨ho, u, hu, hug⟩⟩, hin⟩
private lemma U7 {C : Circuit} {bit : Bool} {R : Finset c8} {c d : Fin 27}
  (h : ∀ r ∈ R, r.1 = c \/ r.1 = d) : (a8 C bit R).card <= 8 := by
 have hsub : a8 C bit R ⊆ d0 c (e8 c) ∪ d0 d (e8 d) := by
  intro e he
  obtain ⟨r, hr', her⟩ := mem_biUnion.mp he
  have he' : e ∈ d0 r.1 (e8 r.1) :=
   t7 (λ u hu => (mem_inter.mp hu).2) her
  rcases h r hr' with h' | h'
  .rw [h'] at he'
   exact mem_union_left _ he'
  .rw [h'] at he'
   exact mem_union_right _ he'
 have h1 : (d0 c (e8 c)).card <= 4 := card_image_le.trans (B8 c)
 have h2 : (d0 d (e8 d)).card <= 4 := card_image_le.trans (B8 d)
 have h3 := (card_le_card hsub).trans (card_union_le _ _)
 omega
private lemma R8 {C : Circuit} {bit : Bool} {e : Ed} {v : Fin 27} {u z : ℕ}
  (hinc : e.1 - e.2 ∈ f7) (hv : a6 e {v}) (hv26 : v ≠ 26)
  (hS : a6 e (a5 C bit u ∪ a5 C bit z))
  (hvS : v ∉ a5 C bit u ∪ a5 C bit z)
  (zS : (26 : Fin 27) ∉ a5 C bit u ∪ a5 C bit z) :
  e ∈ d0 v (b7 C bit v u) \/ e ∈ d0 v (b7 C bit v z) := by
 rw [mem_union, not_or] at hvS zS
 rcases k7.mp hS with h | h
 .exact inl (i3 hinc hv hv26 h hvS.1 zS.1)
 .exact inr (i3 hinc hv hv26 h hvS.2 zS.2)
private lemma za5 {C : Circuit} {bit : Bool} {u1 z1 u2 z2 u3 z3 u4 z4 zo : ℕ}
  (y1 : (26 : Fin 27) ∉ a5 C bit u1 ∪ a5 C bit z1)
  (y2 : (26 : Fin 27) ∉ a5 C bit u2 ∪ a5 C bit z2)
  (y3 : (26 : Fin 27) ∉ a5 C bit u3 ∪ a5 C bit z3)
  (y4 : (26 : Fin 27) ∉ a5 C bit u4 ∪ a5 C bit z4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit u1 ∪ a5 C bit z1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u2 ∪ a5 C bit z2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u3 ∪ a5 C bit z3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u4 ∪ a5 C bit z4)))
  {c : Fin 27} (hc1 : c ∈ a5 C bit u1 ∪ a5 C bit z1)
  (hz1 : z1 = z4 \/ z1 = zo) (hz2 : z2 = z4 \/ z2 = zo) (hz3 : z3 = z4 \/ z3 = zo)
  (hS4 : a5 C bit u4 ∪ a5 C bit z4 ⊆ e8 c) {v0 : Fin 27} (hv26 : v0 ≠ 26)
  (hv0 : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a6 e (a5 C bit u1 ∪ a5 C bit z1) ->
    a6 e (a5 C bit u2 ∪ a5 C bit z2) ->
    a6 e (a5 C bit u3 ∪ a5 C bit z3) ->
    a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
    a6 e {c} \/ a6 e {v0}) :
  (∃ (d : Fin 27) (r2 : c8), r2.1 = d /\ ∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a6 e (a5 C bit u1 ∪ a5 C bit z1) ->
    a6 e (a5 C bit u2 ∪ a5 C bit z2) ->
    a6 e (a5 C bit u3 ∪ a5 C bit z3) ->
    a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
    e ∈ d0 c (b7 C bit c u4) \/ e ∈ d0 r2.1 (b7 C bit r2.1 r2.2) \/
    e ∈ d0 c (b7 C bit c z4) \/ e ∈ d0 d (b7 C bit d zo)) := by
 classical
 have hc26 : c ≠ 26 := λ h => y1 (h ▸ hc1)
 have hc4 : c ∉ a5 C bit u4 ∪ a5 C bit z4 :=
  λ h => o5 c (e7.mp (hS4 h))
 have atc : ∀ e : Ed, e.1 - e.2 ∈ f7 -> a6 e {c} ->
   a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
   e ∈ d0 c (b7 C bit c u4) \/ e ∈ d0 c (b7 C bit c z4) :=
  λ e hinc hc h4 => R8 hinc hc hc26 h4 hc4 y4
 by_cases hv4 : v0 ∈ a5 C bit u4 ∪ a5 C bit z4
 .have hnear : e9 c v0 := e7.mp (hS4 hv4)
  have hl0 : b7 C bit v0 z4 = ∅ := by
   apply eq_empty_iff_forall_notMem.mpr
   intro w hw
   have hw' := mem_inter.mp hw
   exact n5 hnear (e7.mp (hS4 (mem_union_right _ hw'.1)))
    (e7.mp hw'.2)
  have hmiss : v0 ∉ a5 C bit u1 ∪ a5 C bit z1 \/ v0 ∉ a5 C bit u2 ∪ a5 C bit z2 \/
    v0 ∉ a5 C bit u3 ∪ a5 C bit z3 := by
   by_contra hcon
   simp only [not_or, not_not] at hcon
   obtain ⟨Q, hQ, hq⟩ : ∃ Q, d6 Q /\
     (a7 Q ++ [bit]).getD v0.val false = true := by
    rcases mem_union.mp hv4 with h | h
    .exact n7 h
    .exact n7 h
   exact hs Q hQ ⟨⟨v0, hcon.1, hq⟩, ⟨v0, hcon.2.1, hq⟩, ⟨v0, hcon.2.2, hq⟩, ⟨v0, hv4, hq⟩⟩
  have fin : ∀ (u z : ℕ), (z = z4 \/ z = zo) -> v0 ∉ a5 C bit u ∪ a5 C bit z ->
    (26 : Fin 27) ∉ a5 C bit u ∪ a5 C bit z ->
    ∀ e : Ed, e.1 - e.2 ∈ f7 -> (a6 e {c} \/ a6 e {v0}) ->
     a6 e (a5 C bit u ∪ a5 C bit z) ->
     a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
     e ∈ d0 c (b7 C bit c u4) \/ e ∈ d0 v0 (b7 C bit v0 u) \/
     e ∈ d0 c (b7 C bit c z4) \/ e ∈ d0 v0 (b7 C bit v0 zo) := by
   intro u z hz hm h26 e hinc hcv hj h4
   rcases hcv with hc | hv
   .exact (atc e hinc hc h4).elim inl (λ h => inr (inr (inl h)))
   .rcases R8 hinc hv hv26 hj hm h26 with h | h
    .exact inr (inl h)
    .rcases hz with hz | hz
     .rw [hz, hl0] at h
      simp [d0] at h
     .rw [hz] at h
      exact inr (inr (inr h))
  rcases hmiss with h | h | h
  .exact ⟨v0, (v0, u1), rfl, λ e hinc h1 h2 h3 h4 =>
    fin u1 z1 hz1 h y1 e hinc (hv0 e hinc h1 h2 h3 h4) h1 h4⟩
  .exact ⟨v0, (v0, u2), rfl, λ e hinc h1 h2 h3 h4 =>
    fin u2 z2 hz2 h y2 e hinc (hv0 e hinc h1 h2 h3 h4) h2 h4⟩
  .exact ⟨v0, (v0, u3), rfl, λ e hinc h1 h2 h3 h4 =>
    fin u3 z3 hz3 h y3 e hinc (hv0 e hinc h1 h2 h3 h4) h3 h4⟩
 .have atv : ∀ e : Ed, e.1 - e.2 ∈ f7 -> a6 e {v0} ->
    a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
    e ∈ d0 v0 (b7 C bit v0 u4) \/ e ∈ d0 v0 (b7 C bit v0 z4) :=
   λ e hinc hv h4 => R8 hinc hv hv26 h4 hv4 y4
  by_cases hcv : v0 = c
  .refine ⟨c, (c, u4), rfl, λ e hinc h1 h2 h3 h4 => ?_⟩
   have hcc : a6 e {c} :=
    (hv0 e hinc h1 h2 h3 h4).elim id (λ h => by rw [<- hcv]; exact h)
   exact (atc e hinc hcc h4).elim inl (λ h => inr (inr (inl h)))
  .have hsub : ∀ w, a5 C bit w ⊆ a5 C bit u4 ∪ a5 C bit z4 ->
     b7 C bit v0 w ⊆ e8 c ∩ e8 v0 := by
    intro w hw i hi
    have hi' := mem_inter.mp hi
    exact mem_inter.mpr ⟨hS4 (hw hi'.1), hi'.2⟩
   have hle := m5 c v0 (λ h => hcv h.symm)
   by_cases hne : (b7 C bit v0 u4).Nonempty
   .obtain ⟨m, hm⟩ := hne
    refine ⟨v0, (v0, u4), rfl, λ e hinc h1 h2 h3 h4 => ?_⟩
    rcases hv0 e hinc h1 h2 h3 h4 with hc | hv
    .exact (atc e hinc hc h4).elim inl (λ h => inr (inr (inl h)))
    .rcases atv e hinc hv h4 with h | h
     .exact inr (inl h)
     .refine inr (inl (t7 (λ i hi => ?_) h))
      have hi2 := card_le_one.mp hle i (hsub z4 subset_union_right hi) m
       (hsub u4 subset_union_left hm)
      rw [hi2]
      exact hm
   .rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨v0, (v0, z4), rfl, λ e hinc h1 h2 h3 h4 => ?_⟩
    rcases hv0 e hinc h1 h2 h3 h4 with hc | hv
    .exact (atc e hinc hc h4).elim inl (λ h => inr (inr (inl h)))
    .rcases atv e hinc hv h4 with h | h
     .rw [hne] at h
      simp [d0] at h
     .exact inr (inl h)
private lemma X0 {C : Circuit} {bit : Bool} {u1 z1 u2 z2 u3 z3 u4 z4 zo : ℕ}
  (y1 : (26 : Fin 27) ∉ a5 C bit u1 ∪ a5 C bit z1)
  (y2 : (26 : Fin 27) ∉ a5 C bit u2 ∪ a5 C bit z2)
  (y3 : (26 : Fin 27) ∉ a5 C bit u3 ∪ a5 C bit z3)
  (y4 : (26 : Fin 27) ∉ a5 C bit u4 ∪ a5 C bit z4)
  (hs : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit u1 ∪ a5 C bit z1) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u2 ∪ a5 C bit z2) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u3 ∪ a5 C bit z3) /\
    d8 (a7 Q ++ [bit]) (a5 C bit u4 ∪ a5 C bit z4)))
  {c : Fin 27} (hc1 : c ∈ a5 C bit u1 ∪ a5 C bit z1)
  (hc2 : c ∈ a5 C bit u2 ∪ a5 C bit z2) (hc3 : c ∈ a5 C bit u3 ∪ a5 C bit z3)
  (hz1 : z1 = z4 \/ z1 = zo) (hz2 : z2 = z4 \/ z2 = zo) (hz3 : z3 = z4 \/ z3 = zo) :
  a5 C bit u4 ∪ a5 C bit z4 ⊆ e8 c /\
  ((∃ (d : Fin 27) (r2 : c8), r2.1 = d /\ ∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a6 e (a5 C bit u1 ∪ a5 C bit z1) ->
    a6 e (a5 C bit u2 ∪ a5 C bit z2) ->
    a6 e (a5 C bit u3 ∪ a5 C bit z3) ->
    a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
    e ∈ d0 c (b7 C bit c u4) \/ e ∈ d0 r2.1 (b7 C bit r2.1 r2.2) \/
    e ∈ d0 c (b7 C bit c z4) \/ e ∈ d0 d (b7 C bit d zo)) \/
   (∃ v1 v2 : Fin 27, v1 ≠ v2 /\ a5 C bit u4 ∪ a5 C bit z4 = {v1, v2} /\
    (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit u1 ∪ a5 C bit z1) /\
     a6 e (a5 C bit u2 ∪ a5 C bit z2) /\
     a6 e (a5 C bit u3 ∪ a5 C bit z3) /\
     a6 e (a5 C bit u4 ∪ a5 C bit z4) /\ ¬ a6 e {c} /\ ¬ a6 e {v1}) /\
    (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit u1 ∪ a5 C bit z1) /\
     a6 e (a5 C bit u2 ∪ a5 C bit z2) /\
     a6 e (a5 C bit u3 ∪ a5 C bit z3) /\
     a6 e (a5 C bit u4 ∪ a5 C bit z4) /\ ¬ a6 e {c} /\ ¬ a6 e {v2}))) := by
 classical
 have ha : ∀ u z : ℕ, ∀ v ∈ a5 C bit u ∪ a5 C bit z, j3 bit v := λ u z v hv =>
  (mem_union.mp hv).elim (c5 v) (c5 v)
 obtain ⟨hS4, halt⟩ := V2 (bit := bit) (ha u1 z1) (ha u4 z4) y1 y2 y3 y4 hs hc1 hc2 hc3
 refine ⟨hS4, ?_⟩
 have key : ∀ v0 : Fin 27, v0 ≠ 26 ->
   (¬ ∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit u1 ∪ a5 C bit z1) /\
     a6 e (a5 C bit u2 ∪ a5 C bit z2) /\
     a6 e (a5 C bit u3 ∪ a5 C bit z3) /\
     a6 e (a5 C bit u4 ∪ a5 C bit z4) /\ ¬ a6 e {c} /\ ¬ a6 e {v0}) ->
   (∃ (d : Fin 27) (r2 : c8), r2.1 = d /\ ∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a6 e (a5 C bit u1 ∪ a5 C bit z1) ->
    a6 e (a5 C bit u2 ∪ a5 C bit z2) ->
    a6 e (a5 C bit u3 ∪ a5 C bit z3) ->
    a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
    e ∈ d0 c (b7 C bit c u4) \/ e ∈ d0 r2.1 (b7 C bit r2.1 r2.2) \/
    e ∈ d0 c (b7 C bit c z4) \/ e ∈ d0 d (b7 C bit d zo)) := by
  intro v0 hv26 hno
  exact za5 y1 y2 y3 y4 hs hc1 hz1 hz2 hz3 hS4 hv26
   (λ e hinc h1 h2 h3 h4 => by
    by_contra hd
    exact hno ⟨e, hinc, h1, h2, h3, h4, λ hc => hd (inl hc), λ hv => hd (inr hv)⟩)
 rcases halt with ⟨v0, hv26, hv0⟩ | ⟨v1, v2, hne, heq⟩
 .exact inl (key v0 hv26 (λ ⟨e, _, h1, h2, h3, h4, nc, nv⟩ =>
   (hv0 e h1 h2 h3 h4).elim nc nv))
 .have hm1 : v1 ∈ a5 C bit u4 ∪ a5 C bit z4 := by
   rw [heq]
   exact mem_insert_self _ _
  have hm2 : v2 ∈ a5 C bit u4 ∪ a5 C bit z4 := by
   rw [heq]
   exact mem_insert_of_mem (mem_singleton_self _)
  by_cases n1 : (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit u1 ∪ a5 C bit z1) /\
    a6 e (a5 C bit u2 ∪ a5 C bit z2) /\
    a6 e (a5 C bit u3 ∪ a5 C bit z3) /\
    a6 e (a5 C bit u4 ∪ a5 C bit z4) /\ ¬ a6 e {c} /\ ¬ a6 e {v1})
  .by_cases n2 : (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e (a5 C bit u1 ∪ a5 C bit z1) /\
    a6 e (a5 C bit u2 ∪ a5 C bit z2) /\
    a6 e (a5 C bit u3 ∪ a5 C bit z3) /\
    a6 e (a5 C bit u4 ∪ a5 C bit z4) /\ ¬ a6 e {c} /\ ¬ a6 e {v2})
   .exact inr ⟨v1, v2, hne, heq, n1, n2⟩
   .exact inl (key v2 (λ h => y4 (h ▸ hm2)) n2)
  .exact inl (key v1 (λ h => y4 (h ▸ hm1)) n1)
private lemma zak {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {c : Fin 27} {w w' : ℕ} (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 c) :
  ∃ (v : ℕ) (Zr : Finset c8) (G : Finset ℕ) (n : ℕ),
   (v = w \/ v = w') /\ d5 C bit Zr /\ Zr.card <= 1 + n /\ 2 * n <= G.card /\
   (∀ g ∈ G, n4 C bit g) /\ (a8 C bit Zr).card <= 4 /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) /\
   (∀ r ∈ Zr, r.1 = c) := by
 classical
 have hdisj : Disjoint (i8 C bit c {w}) (i8 C bit c {w'}) := by
  rw [disjoint_left]
  intro g hg hg'
  have h1 := j9 (bit := bit) hr (s5 hg)
  have h2 := j9 (bit := bit) hr (s5 hg')
  exact (mem_filter.mp hg).2
   (λ x hx => hsub (mem_inter.mpr ⟨h1 hx, h2 hx⟩))
 have hcardG := card_union_of_disjoint hdisj
 have hG : ∀ g ∈ i8 C bit c {w} ∪ i8 C bit c {w'}, n4 C bit g := by
  intro g hg
  rcases mem_union.mp hg with h | h
  .exact s4 h
  .exact s4 h
 have side : ∀ v : ℕ, ∃ Zr : Finset c8, d5 C bit Zr /\
   Zr.card <= 1 + (i8 C bit c {v}).card /\ (a8 C bit Zr).card <= 4 /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) /\
   (∀ r ∈ Zr, r.1 = c) := by
  intro v
  obtain ⟨Z, hZp, hZc, hZl⟩ := X9 (bit := bit) (c := c) hm hr _ {v} rfl
  refine ⟨Z.image (λ z => (c, z)), ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  .intro r hr'
   obtain ⟨z, _, rfl⟩ := mem_image.mp hr'
   rfl
  .intro r hr'
   obtain ⟨z, hz, rfl⟩ := mem_image.mp hr'
   exact hZp z hz
  .have h1 := card_image_le (s := Z) (f := λ z => ((c, z) : c8))
   have h2 : ({v} : Finset ℕ).card = 1 := card_singleton v
   omega
  .apply l9 (c := c)
   intro r hr'
   obtain ⟨z, _, rfl⟩ := mem_image.mp hr'
   rfl
  .intro e he
   obtain ⟨u, hu, rfl⟩ := mem_image.mp he
   have hu' : u ∈ ({v} : Finset ℕ).biUnion (b7 C bit c) :=
    mem_biUnion.mpr ⟨v, mem_singleton_self v, hu⟩
   obtain ⟨z, hz, huz⟩ := mem_biUnion.mp (hZl hu')
   exact mem_biUnion.mpr ⟨(c, z), mem_image.mpr ⟨z, hz, rfl⟩,
    mem_image.mpr ⟨u, huz, rfl⟩⟩
 by_cases hle : (i8 C bit c {w}).card <= (i8 C bit c {w'}).card
 .obtain ⟨Zr, hp, hc, hk, hcov, hcen⟩ := side w
  exact ⟨w, Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w}).card,
   inl rfl, hp, hc, by omega, hG, hk, hcov, hcen⟩
 .obtain ⟨Zr, hp, hc, hk, hcov, hcen⟩ := side w'
  exact ⟨w', Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w'}).card,
   inr rfl, hp, hc, by omega, hG, hk, hcov, hcen⟩
private lemma L6 {A X B Y : Finset (Fin 27)} (hX : ∀ w ∈ X, w ∉ B ∪ Y)
  (hY : ∀ w ∈ Y, w ∉ A ∪ X) : (A ∪ X) ∩ (B ∪ Y) = A ∩ B := by
 ext w
 simp only [mem_inter, mem_union]
 constructor
 .rintro ⟨h1 | h1, h2 | h2⟩
  .exact ⟨h1, h2⟩
  .exact (hY w h2 (mem_union_left _ h1)).elim
  .exact (hX w h1 (mem_union_left _ h2)).elim
  .exact (hX w h1 (mem_union_right _ h2)).elim
 .exact λ h => ⟨inl h.1, inl h.2⟩
private lemma V4 {A B X : Finset (Fin 27)} : (A ∪ X) ∩ (B ∪ X) = A ∩ B ∪ X := by
 ext w
 simp only [mem_inter, mem_union]
 tauto
private lemma O2 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output) {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {Q : Ed -> Prop} (hplan : s7 C bit Q)
  (Rz : Finset c8) (hRz : d5 C bit Rz)
  {F : Finset ℕ} (hF : F ⊆ g8 C) (hFi : ∀ g ∈ F, ¬ n4 C bit g)
  (hnum : Rz.card = 0 \/ (Rz.card <= 1 /\ 2 <= F.card))
  (hQ : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> Q e \/ e ∈ a8 C bit Rz) :
  63 <= C.gates.length := by
 classical
 obtain ⟨R, F4, hc4, hcov, hF4, hFp, hcard, hk⟩ := hplan
 obtain ⟨c4, hc4⟩ := hc4
 have hdis : Disjoint F4 F := disjoint_left.mpr (λ g h4 hf => hFi g hf (hF4 g h4))
 obtain ⟨a, h1, h2⟩ := core (R ∪ Rz) (F4 ∪ F)
  ⟨c4, λ r hr' hn => (mem_union.mp hr').elim (λ h' => hc4 r h' hn)
   (λ h' => hRz r h')⟩
  (λ e hinc he => by
   rw [f3, mem_union]
   exact (hQ e hinc he).imp (hcov e) id)
  (λ g hg => by
   rcases mem_union.mp hg with h' | h'
   .have hR := hFp ⟨g, h'⟩
    have hPU : ∀ U : Finset c8, (∀ r ∈ U, r ∉ R ∪ Rz -> a5 C bit r.2 ⊆ e8 r.1) ->
      d5 C bit U := by
     intro U hU r hrU
     by_cases hrR : r ∈ R ∪ Rz
     .exact (mem_union.mp hrR).elim (hR r) (hRz r)
     .exact hU r hrU hrR
    have hP0 : d5 C bit (∅ : Finset c8) :=
     λ r hr' => (notMem_empty r hr').elim
    exact ⟨(hF4 g h').1, (hF4 g h').2.1, (m9 hr houtQ hP0 (hF4 g h')).2.2.1,
     λ U hU => (m9 hr houtQ (hPU U hU) (hF4 g h')).2.2.2⟩
   .exact ⟨(k3 (bit := bit) (U := ∅) hr (hF h')).1,
     (k3 (bit := bit) (U := ∅) hr (hF h')).2.1,
     (k3 (bit := bit) (U := ∅) hr (hF h')).2.2.1,
     λ U _ => (k3 hr (hF h')).2.2.2⟩)
 have hcu := card_union_le R Rz
 have hfu := card_union_of_disjoint hdis
 have hkz := g5 (C := C) (bit := bit) (R := Rz)
 rw [f3] at h2
 have hku := card_union_le (a8 C bit R) (a8 C bit Rz)
 omega
private lemma V5 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output) {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {cz : Fin 27} {z w w' : ℕ}
  (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 cz)
  {Q2 : Ed -> Prop} (s : y7 C bit Q2)
  {F : Finset ℕ} (hF : F ⊆ g8 C) (hFi : ∀ g ∈ F, ¬ n4 C bit g) (hF1 : 1 <= F.card)
  (hzp : a5 C bit z ⊆ e8 cz)
  (hQ : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   e ∈ d0 cz (b7 C bit cz z) \/
   (e ∈ d0 cz (b7 C bit cz w) /\ e ∈ d0 cz (b7 C bit cz w')) \/ Q2 e) :
  63 <= C.gates.length := by
 classical
 have rdr : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   ∀ U : Finset c8, g ∉ i0 C bit U := λ g hg =>
  ⟨(k3 (bit := bit) (U := ∅) hr (hF hg)).1,
   (k3 (bit := bit) (U := ∅) hr (hF hg)).2.1,
   (k3 (bit := bit) (U := ∅) hr (hF hg)).2.2.1,
   λ U => (k3 hr (hF hg)).2.2.2⟩
 have three : ∀ r3 : c8, (r3.1 = cz \/ a5 C bit r3.2 ⊆ e8 r3.1) ->
   (∀ e, Q2 e -> e ∈ d0 r3.1 (b7 C bit r3.1 r3.2)) -> 63 <= C.gates.length := by
  intro r3 h3 hc3
  have hmem : ∀ r ∈ ({(cz, z), (cz, w), r3} : Finset c8),
    r = (cz, z) \/ r = (cz, w) \/ r = r3 := by
   intro r hr'
   rcases mem_insert.mp hr' with h' | h'
   .exact inl h'
   .rcases mem_insert.mp h' with h'' | h''
    .exact inr (inl h'')
    .exact inr (inr (mem_singleton.mp h''))
  obtain ⟨a, h1, h2⟩ := core {(cz, z), (cz, w), r3} F
   ⟨cz, λ r hr' hn => by
    rcases hmem r hr' with h' | h' | h'
    .rw [h'] at hn
     exact (hn rfl).elim
    .rw [h'] at hn
     exact (hn rfl).elim
    .rw [h'] at hn ⊢
     exact h3.resolve_left hn⟩
   (λ e hinc he => by
    rw [j4, j4, e6, mem_union, mem_union]
    rcases hQ e hinc he with h' | h' | h'
    .exact inl h'
    .exact inr (inl h'.1)
    .exact inr (inr (hc3 e h')))
   (λ g hg => ⟨(rdr g hg).1, (rdr g hg).2.1, (rdr g hg).2.2.1,
    λ U _ => (rdr g hg).2.2.2 U⟩)
  have hk : (a8 C bit ({(cz, z), (cz, w), r3} : Finset c8)).card <= 8 :=
   U7 (c := cz) (d := r3.1) (λ r hr' => by
    rcases hmem r hr' with h' | h' | h'
    .subst h'
     exact inl rfl
    .subst h'
     exact inl rfl
    .subst h'
     exact inr rfl)
  have hi1 := card_insert_le (cz, z) ({(cz, w), r3} : Finset c8)
  have hi2 := card_insert_le (cz, w) ({r3} : Finset c8)
  have hi3 : ({r3} : Finset c8).card = 1 := card_singleton r3
  omega
 rcases s with ⟨r, hrp, hc2⟩ | ⟨c2, w3, w4, hsub2, hc2a, hc2b⟩
 .exact three r (inr hrp) hc2
 .by_cases hcc : c2 = cz
  .exact three (c2, w3) (inl hcc) hc2a
  .obtain ⟨v1, Z1, G1, n1, hv1, hZ1p, hZ1c, hG1c, hG1I, hZ1k, hZ1cov, hcen⟩ :=
    zak hm hr hsub
   obtain ⟨v2, Z2, G2, n2, hv2, hZ2p, hZ2c, hG2c, hG2I, hZ2k, hZ2cov⟩ :=
    E7 hm hr hsub2
   have hRp : d5 C bit (insert (cz, z) Z1 ∪ Z2) := by
    intro r hr'
    rcases mem_union.mp hr' with h' | h'
    .rcases mem_insert.mp h' with h'' | h''
     .rw [h'']
      exact hzp
     .exact hZ1p r h''
    .exact hZ2p r h'
   have hGI : ∀ g ∈ G1 ∪ G2, n4 C bit g := λ g hg =>
    (mem_union.mp hg).elim (hG1I g) (hG2I g)
   have hdis : Disjoint (G1 ∪ G2) F :=
    disjoint_left.mpr (λ g hgG hf => hFi g hf (hGI g hgG))
   obtain ⟨a, h1, h2⟩ := core (insert (cz, z) Z1 ∪ Z2) ((G1 ∪ G2) ∪ F)
    ⟨0, λ r hr' _ => hRp r hr'⟩
    (λ e hinc he => by
     rw [f3, mem_union, j4, mem_union]
     rcases hQ e hinc he with h' | h' | h'
     .exact inl (inl h')
     .left
      right
      rcases hv1 with hv | hv
      .rw [hv] at hZ1cov
       exact hZ1cov e h'.1
      .rw [hv] at hZ1cov
       exact hZ1cov e h'.2
     .right
      rcases hv2 with hv | hv
      .rw [hv] at hZ2cov
       exact hZ2cov e (hc2a e h')
      .rw [hv] at hZ2cov
       exact hZ2cov e (hc2b e h'))
    (λ g hg => by
     rcases mem_union.mp hg with h' | h'
     .have hPU : ∀ U : Finset c8,
        (∀ r ∈ U, r ∉ insert (cz, z) Z1 ∪ Z2 -> a5 C bit r.2 ⊆ e8 r.1) ->
        d5 C bit U := by
       intro U hU r hrU
       by_cases hrR : r ∈ insert (cz, z) Z1 ∪ Z2
       .exact hRp r hrR
       .exact hU r hrU hrR
      have hP0 : d5 C bit (∅ : Finset c8) :=
       λ r hr' => (notMem_empty r hr').elim
      exact ⟨(hGI g h').1, (hGI g h').2.1, (m9 hr houtQ hP0 (hGI g h')).2.2.1,
       λ U hU => (m9 hr houtQ (hPU U hU) (hGI g h')).2.2.2⟩
     .exact ⟨(rdr g h').1, (rdr g h').2.1, (rdr g h').2.2.1,
       λ U _ => (rdr g h').2.2.2 U⟩)
   have hk1 : (a8 C bit (insert (cz, z) Z1)).card <= 4 :=
    l9 (c := cz) (λ r hr' => by
     rcases mem_insert.mp hr' with h' | h'
     .subst h'
      rfl
     .exact hcen r h')
   rw [f3] at h2
   have hku := card_union_le (a8 C bit (insert (cz, z) Z1)) (a8 C bit Z2)
   have hcu := card_union_le (insert (cz, z) Z1) Z2
   have hci := card_insert_le (cz, z) Z1
   have hfu := card_union_of_disjoint hdis
   have hg1 := card_le_card (subset_union_left : G1 ⊆ G1 ∪ G2)
   have hg2 := card_le_card (subset_union_right : G2 ⊆ G1 ∪ G2)
   omega
private lemma za6 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  {h x y a1 b1 a2 b2 : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {F : Finset ℕ} (hF : F ⊆ g8 C)
  (hFa : ∀ g ∈ F, a5 C bit (27 + g) ⊆ a5 C bit x \/
   a5 C bit (27 + g) ⊆ a5 C bit y)
  (hF1 : (a5 C bit x).Nonempty \/ (a5 C bit y).Nonempty -> 1 <= F.card)
  (hF2 : (a5 C bit x).Nonempty -> (a5 C bit y).Nonempty -> 2 <= F.card)
  (y1 : (26 : Fin 27) ∉ a5 C bit a1 ∪ a5 C bit x)
  (y2 : (26 : Fin 27) ∉ a5 C bit b1 ∪ a5 C bit x)
  (y3 : (26 : Fin 27) ∉ a5 C bit a2 ∪ a5 C bit y)
  (y4 : (26 : Fin 27) ∉ a5 C bit b2 ∪ a5 C bit y)
  (hs4 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit a2 ∪ a5 C bit y) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b2 ∪ a5 C bit y)))
  (hacc : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e (a5 C bit a1 ∪ a5 C bit x) /\ a6 e (a5 C bit b1 ∪ a5 C bit x) /\
   a6 e (a5 C bit a2 ∪ a5 C bit y) /\
   a6 e (a5 C bit b2 ∪ a5 C bit y))
  (hT4 : ∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit b1 ∪ a5 C bit x /\
   w ∈ a5 C bit a2 ∪ a5 C bit y))
  (hT3 : ∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit b1 ∪ a5 C bit x /\
   w ∈ a5 C bit b2 ∪ a5 C bit y))
  (hT2 : ∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit a2 ∪ a5 C bit y /\
   w ∈ a5 C bit b2 ∪ a5 C bit y))
  (hT1 : ∀ w, ¬ (w ∈ a5 C bit b1 ∪ a5 C bit x /\ w ∈ a5 C bit a2 ∪ a5 C bit y /\
   w ∈ a5 C bit b2 ∪ a5 C bit y)) :
  63 <= C.gates.length := by
 classical
 have ha : ∀ u z : ℕ, ∀ v ∈ a5 C bit u ∪ a5 C bit z, j3 bit v := λ u z v hv =>
  (mem_union.mp hv).elim (c5 v) (c5 v)
 obtain ⟨hbox, r12, r13, r14, hemp⟩ := V1 (bit := bit) (ha a1 x) (ha b1 x) (ha a2 y)
  y1 y2 y3 y4 hs4 hT4 hT3 hT2 hT1
 have hx3 : ∀ w ∈ a5 C bit x, w ∉ a5 C bit a2 ∪ a5 C bit y := λ w hw h3 =>
  hT4 w ⟨mem_union_right _ hw, mem_union_right _ hw, h3⟩
 have hx4 : ∀ w ∈ a5 C bit x, w ∉ a5 C bit b2 ∪ a5 C bit y := λ w hw h4 =>
  hT3 w ⟨mem_union_right _ hw, mem_union_right _ hw, h4⟩
 have hy1' : ∀ w ∈ a5 C bit y, w ∉ a5 C bit a1 ∪ a5 C bit x := λ w hw h1 =>
  hT2 w ⟨h1, mem_union_right _ hw, mem_union_right _ hw⟩
 have hy2' : ∀ w ∈ a5 C bit y, w ∉ a5 C bit b1 ∪ a5 C bit x := λ w hw h2 =>
  hT1 w ⟨h2, mem_union_right _ hw, mem_union_right _ hw⟩
 have e13 := L6 hx3 hy1'
 have e24 := L6 hx4 hy2'
 have e14 := L6 hx4 hy1'
 have e23 := L6 hx3 hy2'
 rw [e13, e24] at r13
 rw [e14, e23] at r14
 simp only [e13, e24, e14, e23] at hbox hemp
 have s13 := C0 hr r13
 have s14 := C0 hr r14
 have e12 : (a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x) =
   a5 C bit a1 ∩ a5 C bit b1 ∪ a5 C bit x := V4
 have e34 : (a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y) =
   a5 C bit a2 ∩ a5 C bit b2 ∪ a5 C bit y := V4
 have pure0 : d5 C bit (∅ : Finset c8) :=
  λ r hr' => (notMem_empty r hr').elim
 have pk : (∃ (Rz : Finset c8) (Q' : Ed -> Prop) (F' : Finset ℕ), d5 C bit Rz /\
   y7 C bit Q' /\
   (∀ e, m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
    ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e ->
    Q' e \/ e ∈ a8 C bit Rz) /\ F' ⊆ g8 C /\
   (∀ g ∈ F', ¬ n4 C bit g) /\ (Rz.card = 0 \/ (Rz.card <= 1 /\ 2 <= F'.card))) \/
   (∃ (cz : Fin 27) (z w w' : ℕ), a5 C bit z ⊆ e8 cz /\
    a5 C bit w ∩ a5 C bit w' ⊆ e8 cz /\ (∀ g ∈ F, ¬ n4 C bit g) /\ 1 <= F.card /\
    ∀ e, m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
     ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e ->
     e ∈ d0 cz (b7 C bit cz z) \/
     (e ∈ d0 cz (b7 C bit cz w) /\ e ∈ d0 cz (b7 C bit cz w'))) := by
  have hdummy : y7 C bit (λ _ : Ed => False) :=
   inl ⟨(0, 27 + C.gates.length), t5 hr, λ e he => he.elim⟩
  by_cases hUn : ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x)).Nonempty
  swap
  .rw [not_nonempty_iff_eq_empty] at hUn
   exact inl ⟨∅, λ _ => False, ∅, pure0, hdummy,
    λ e he => (c7 e (hUn ▸ he.1)).elim, empty_subset _,
    λ g hg => (notMem_empty g hg).elim, inl card_empty⟩
  by_cases hVn : ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)).Nonempty
  swap
  .rw [not_nonempty_iff_eq_empty] at hVn
   exact inl ⟨∅, λ _ => False, ∅, pure0, hdummy,
    λ e he => (c7 e (hVn ▸ he.2)).elim, empty_subset _,
    λ g hg => (notMem_empty g hg).elim, inl card_empty⟩
  obtain ⟨u0, hu0⟩ := hUn
  obtain ⟨v0, hv0⟩ := hVn
  have hVu := g7 r12 hu0
  have hUv := g7 r12.symm hv0
  have hXv : a5 C bit x ⊆ e8 v0 := λ w hw => hUv (mem_inter.mpr
   ⟨mem_union_right _ hw, mem_union_right _ hw⟩)
  have hYu : a5 C bit y ⊆ e8 u0 := λ w hw => hVu (mem_inter.mpr
   ⟨mem_union_right _ hw, mem_union_right _ hw⟩)
  have hFi : ∀ g ∈ F, ¬ n4 C bit g := λ g hg hI =>
   (hFa g hg).elim (λ h' => hI.2.2.2 v0 (h'.trans hXv))
    (λ h' => hI.2.2.2 u0 (h'.trans hYu))
  by_cases hU1 : ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x)).card <= 1
  .have heq := c6 hu0 hU1
   have hRa : f4 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
     (a5 C bit a2 ∩ a5 C bit b2) := λ a ha' b hb' =>
    r12 a ha' b (mem_inter.mpr
     ⟨mem_union_left _ (mem_inter.mp hb').1,
      mem_union_left _ (mem_inter.mp hb').2⟩)
   have hRy : f4 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
     (a5 C bit y) := λ a ha' b hb' =>
    r12 a ha' b (mem_inter.mpr
     ⟨mem_union_right _ hb', mem_union_right _ hb'⟩)
   have hside : y7 C bit
     (m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
      (a5 C bit a2 ∩ a5 C bit b2)) :=
    inr ⟨u0, a2, b2, g7 hRa hu0,
     λ e he => c9 heq hRa inter_subset_left he,
     λ e he => c9 heq hRa inter_subset_right he⟩
   have hsplit : ∀ e,
     m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
      ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e ->
     m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
      (a5 C bit a2 ∩ a5 C bit b2) e \/ e ∈ d0 u0 (b7 C bit u0 y) := by
    intro e he
    have h2 := he.2
    rw [e34, k7] at h2
    rcases h2 with h2 | h2
    .exact inl ⟨he.1, h2⟩
    .exact inr (c9 heq hRy (Finset.Subset.refl _) ⟨he.1, h2⟩)
   by_cases hY : (a5 C bit y).Nonempty
   .by_cases hX : (a5 C bit x).Nonempty
    .exact inl ⟨{(u0, y)}, _, F,
      λ r hr' => by rw [mem_singleton.mp hr']; exact hYu, hside,
      λ e he => (hsplit e he).imp id (λ h' => by rw [e6]; exact h'),
      hF, hFi, inr ⟨by simp, hF2 hX hY⟩⟩
    .exact inr ⟨u0, y, a2, b2, hYu, g7 hRa hu0, hFi, hF1 (inr hY),
      λ e he => (hsplit e he).symm.imp id (λ h' =>
       ⟨c9 heq hRa inter_subset_left h',
        c9 heq hRa inter_subset_right h'⟩)⟩
   .refine inl ⟨∅, _, ∅, pure0, hside, λ e he => (hsplit e he).imp id (λ h' => ?_),
     empty_subset _, λ g hg => (notMem_empty g hg).elim,
     inl card_empty⟩
    rw [not_nonempty_iff_eq_empty] at hY
    simp [b7, hY, d0] at h'
  .have hV1 : ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)).card <= 1 :=
    f9 r12.symm (by omega)
   have heq := c6 hv0 hV1
   have hRa : f4 (a5 C bit a1 ∩ a5 C bit b1)
     ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) :=
    λ a ha' b hb' => r12 a (mem_inter.mpr
     ⟨mem_union_left _ (mem_inter.mp ha').1,
      mem_union_left _ (mem_inter.mp ha').2⟩) b hb'
   have hRx : f4 (a5 C bit x)
     ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) :=
    λ a ha' b hb' => r12 a (mem_inter.mpr
     ⟨mem_union_right _ ha', mem_union_right _ ha'⟩) b hb'
   have hside : y7 C bit (m6 (a5 C bit a1 ∩ a5 C bit b1)
     ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y))) :=
    inr ⟨v0, a1, b1, g7 hRa.symm hv0,
     λ e he => d4 heq hRa inter_subset_left he,
     λ e he => d4 heq hRa inter_subset_right he⟩
   have hsplit : ∀ e,
     m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
      ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e ->
     m6 (a5 C bit a1 ∩ a5 C bit b1)
      ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e \/
      e ∈ d0 v0 (b7 C bit v0 x) := by
    intro e he
    have h2 := he.1
    rw [e12, k7] at h2
    rcases h2 with h2 | h2
    .exact inl ⟨h2, he.2⟩
    .exact inr (d4 heq hRx (Finset.Subset.refl _) ⟨h2, he.2⟩)
   by_cases hX : (a5 C bit x).Nonempty
   .by_cases hY : (a5 C bit y).Nonempty
    .exact inl ⟨{(v0, x)}, _, F,
      λ r hr' => by rw [mem_singleton.mp hr']; exact hXv, hside,
      λ e he => (hsplit e he).imp id (λ h' => by rw [e6]; exact h'),
      hF, hFi, inr ⟨by simp, hF2 hX hY⟩⟩
    .exact inr ⟨v0, x, a1, b1, hXv, g7 hRa.symm hv0, hFi, hF1 (inl hX),
      λ e he => (hsplit e he).symm.imp id (λ h' =>
       ⟨d4 heq hRa inter_subset_left h',
        d4 heq hRa inter_subset_right h'⟩)⟩
   .refine inl ⟨∅, _, ∅, pure0, hside, λ e he => (hsplit e he).imp id (λ h' => ?_),
     empty_subset _, λ g hg => (notMem_empty g hg).elim,
     inl card_empty⟩
    rw [not_nonempty_iff_eq_empty] at hX
    simp [b7, hX, d0] at h'
 have hA : (∀ e : Ed, ¬ m6 ((a5 C bit a1 ∪ a5 C bit x) ∩ (a5 C bit b1 ∪ a5 C bit x))
   ((a5 C bit a2 ∪ a5 C bit y) ∩ (a5 C bit b2 ∪ a5 C bit y)) e) ->
   63 <= C.gates.length := λ h0 =>
  O2 hr houtQ core (o6 hm hr s13 s14) ∅ pure0
   (F := ∅) (empty_subset _) (λ g hg => (notMem_empty g hg).elim)
   (inl card_empty)
   (λ e hinc he => by
    obtain ⟨q1, q2, q3, q4⟩ := hacc e he
    rcases hbox e q1 q2 q3 q4 with hb | hb | hb
    .exact (h0 e hb).elim
    .exact inl (inl hb)
    .exact inl (inr hb))
 rcases pk with ⟨Rz, Q', F', hRz, sQ, hsp, hF'r, hF'i, hnum⟩ | ⟨cz, z, w, w', hzp, hsub, hFi, hF1', hsp⟩
 .rcases hemp with h0 | h0 | h0
  .exact hA h0
  .exact O2 hr houtQ core (o6 hm hr sQ s14) Rz hRz hF'r hF'i hnum
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hbox e q1 q2 q3 q4 with hb | hb | hb
     .exact (hsp e hb).imp inl id
     .exact (h0 e hb).elim
     .exact inl (inr hb))
  .exact O2 hr houtQ core (o6 hm hr sQ s13) Rz hRz hF'r hF'i hnum
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hbox e q1 q2 q3 q4 with hb | hb | hb
     .exact (hsp e hb).imp inl id
     .exact inl (inr hb)
     .exact (h0 e hb).elim)
 .rcases hemp with h0 | h0 | h0
  .exact hA h0
  .exact V5 hm hr houtQ core hsub s14 hF hFi hF1' hzp
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hbox e q1 q2 q3 q4 with hb | hb | hb
     .exact (hsp e hb).elim inl (λ h' => inr (inl h'))
     .exact (h0 e hb).elim
     .exact inr (inr hb))
  .exact V5 hm hr houtQ core hsub s13 hF hFi hF1' hzp
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hbox e q1 q2 q3 q4 with hb | hb | hb
     .exact (hsp e hb).elim inl (λ h' => inr (inl h'))
     .exact inr (inr hb)
     .exact (h0 e hb).elim)
private lemma za4 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {h a b : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  (hsq : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + h))
  (hev : ∀ s : List Bool, s.length = 26 -> (a9 C (s ++ [bit]) (27 + h) ↔
   d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b))) :
  63 <= C.gates.length := by
 have hR : f4 (a5 C bit a) (a5 C bit b) := i4 c5 c5
  (λ Q hQ ha hb => hsq Q hQ ((hev _ (b9 Q)).mpr ⟨ha, hb⟩))
 obtain ⟨r, hrp, hrc⟩ := k6 hr hR
 obtain ⟨a', h1, h2⟩ := core {r} ∅
  ⟨0, λ r' hr' _ => by
   rw [mem_singleton.mp hr']
   exact hrp⟩
  (λ e _ he => by
   rw [e6]
   have hv := (hev _ (d7 e.1 e.2)).mp he
   exact hrc e (f8.mp hv.1) (f8.mp hv.2))
  (λ g hg => (notMem_empty g hg).elim)
 have hk := g5 (C := C) (bit := bit) (R := {r})
 have hone : ({r} : Finset c8).card = 1 := card_singleton r
 simp only [card_empty] at h1
 omega
private lemma T9 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {h y a b : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  (hsq : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) (27 + h))
  (hev : ∀ s : List Bool, s.length = 26 -> (a9 C (s ++ [bit]) (27 + h) ↔
   d8 (s ++ [bit]) (a5 C bit y) \/
    (d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b)))) :
  63 <= C.gates.length := by
 have hY0 : a5 C bit y = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨Q, hQ, hqi⟩ := n7 hi
  exact hsq Q hQ ((hev _ (b9 Q)).mpr (inl ⟨i, hi, hqi⟩))
 refine za4 hr core hsq (a := a) (b := b) (λ s hlen => ?_)
 rw [hev s hlen, hY0]
 constructor
 .rintro (h' | h')
  .obtain ⟨i, hi, _⟩ := h'
   exact (notMem_empty i hi).elim
  .exact h'
 .exact inr
private lemma zar {C : Circuit} {bit : Bool} {a b : ℕ}
  (hn : ¬ ((26 : Fin 27) ∈ a5 C bit a /\ (26 : Fin 27) ∈ a5 C bit b)) :
  ∃ a' b' : ℕ, (a' = a \/ a' = b) /\ (b' = a \/ b' = b) /\ (26 : Fin 27) ∉ a5 C bit a' /\
   (26 : Fin 27) ∉ a5 C bit b' /\ ∀ s : List Bool, s.length = 26 ->
    ((d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b)) ↔
     (d8 (s ++ [bit]) (a5 C bit a') /\ d8 (s ++ [bit]) (a5 C bit b'))) := by
 by_cases ha : (26 : Fin 27) ∈ a5 C bit a
 .have hb : (26 : Fin 27) ∉ a5 C bit b := λ h => hn ⟨ha, h⟩
  exact ⟨b, b, inr rfl, inr rfl, hb, hb, λ s hlen =>
   ⟨λ h => ⟨h.2, h.2⟩, λ h => ⟨k9 hlen ha, h.1⟩⟩⟩
 .by_cases hb : (26 : Fin 27) ∈ a5 C bit b
  .exact ⟨a, a, inl rfl, inl rfl, ha, ha, λ s hlen =>
    ⟨λ h => ⟨h.1, h.1⟩, λ h => ⟨h.1, k9 hlen hb⟩⟩⟩
  .exact ⟨a, b, inl rfl, inr rfl, ha, hb, λ s hlen => Iff.rfl⟩
private lemma J5 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {h x y : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {F : Finset ℕ} (hF : F ⊆ g8 C)
  (hF1 : (a5 C bit x).Nonempty \/ (a5 C bit y).Nonempty -> 1 <= F.card)
  (hF2 : (a5 C bit x).Nonempty -> (a5 C bit y).Nonempty -> 2 <= F.card)
  {c d cx cy : Fin 27} {r1 r2 : c8}
  (h1 : r1.1 = c) (p1 : a5 C bit r1.2 ⊆ e8 c) (h2 : r2.1 = d)
  (hcx : cx = d \/ (cx = c /\ a5 C bit x ⊆ e8 c))
  (hcy : cy = d \/ (cy = c /\ a5 C bit y ⊆ e8 c))
  (hcov : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   e ∈ d0 r1.1 (b7 C bit r1.1 r1.2) \/ e ∈ d0 r2.1 (b7 C bit r2.1 r2.2) \/
   e ∈ d0 cx (b7 C bit cx x) \/ e ∈ d0 cy (b7 C bit cy y)) :
  63 <= C.gates.length := by
 classical
 have key : ∀ (cz : Fin 27) (z : ℕ), ∃ Rz : Finset c8, (∀ r ∈ Rz, r = (cz, z)) /\
   (∀ e, e ∈ d0 cz (b7 C bit cz z) -> e ∈ a8 C bit Rz) /\ Rz.card <= 1 /\
   (¬ (a5 C bit z).Nonempty -> Rz.card = 0) := by
  intro cz z
  by_cases hz : (a5 C bit z).Nonempty
  .exact ⟨{(cz, z)}, λ r hr' => mem_singleton.mp hr',
    λ e he => by rw [e6]; exact he, by simp, λ hn => (hn hz).elim⟩
  .refine ⟨∅, λ r hr' => (notMem_empty r hr').elim, λ e he => ?_, by simp,
    λ _ => card_empty⟩
   rw [not_nonempty_iff_eq_empty] at hz
   simp [b7, hz, d0] at he
 obtain ⟨Rx, hxm, hxc, hxk, hx0⟩ := key cx x
 obtain ⟨Ry, hym, hyc, hyk, hy0⟩ := key cy y
 have h2c : ({r1, r2} : Finset c8).card <= 2 := (card_insert_le _ _).trans (by simp)
 have hmem : ∀ r ∈ ({r1, r2} : Finset c8) ∪ Rx ∪ Ry,
   r = r1 \/ r = r2 \/ r = (cx, x) \/ r = (cy, y) := by
  intro r hr'
  rcases mem_union.mp hr' with h' | h'
  .rcases mem_union.mp h' with h'' | h''
   .rcases mem_insert.mp h'' with h3 | h3
    .exact inl h3
    .exact inr (inl (mem_singleton.mp h3))
   .exact inr (inr (inl (hxm r h'')))
  .exact inr (inr (inr (hym r h')))
 obtain ⟨a, ha1, ha2⟩ := core (({r1, r2} : Finset c8) ∪ Rx ∪ Ry) F
  ⟨d, λ r hr' hn => by
   rcases hmem r hr' with h' | h' | h' | h'
   .rw [h', h1]
    exact p1
   .rw [h', h2] at hn
    exact (hn rfl).elim
   .rw [h'] at hn ⊢
    rcases hcx with h3 | ⟨h3, h4⟩
    .exact (hn h3).elim
    .rw [h3]
     exact h4
   .rw [h'] at hn ⊢
    rcases hcy with h3 | ⟨h3, h4⟩
    .exact (hn h3).elim
    .rw [h3]
     exact h4⟩
  (λ e hinc he => by
   rw [f3, f3, mem_union, mem_union]
   rcases hcov e hinc he with h' | h' | h' | h'
   .left
    left
    rw [j4]
    exact mem_union_left _ h'
   .left
    left
    rw [j4, e6]
    exact mem_union_right _ h'
   .left
    right
    exact hxc e h'
   .right
    exact hyc e h')
  (λ g hg => ⟨(k3 (bit := bit) (U := ∅) hr (hF hg)).1,
   (k3 (bit := bit) (U := ∅) hr (hF hg)).2.1,
   (k3 (bit := bit) (U := ∅) hr (hF hg)).2.2.1,
   λ U _ => (k3 hr (hF hg)).2.2.2⟩)
 have hk : (a8 C bit (({r1, r2} : Finset c8) ∪ Rx ∪ Ry)).card <= 8 :=
  U7 (c := c) (d := d) (λ r hr' => by
   rcases hmem r hr' with h' | h' | h' | h'
   .left
    rw [h']
    exact h1
   .right
    rw [h']
    exact h2
   .rw [h']
    exact hcx.elim inr (λ h3 => inl h3.1)
   .rw [h']
    exact hcy.elim inr (λ h3 => inl h3.1))
 have hc1 := card_union_le (({r1, r2} : Finset c8) ∪ Rx) Ry
 have hc2 := card_union_le ({r1, r2} : Finset c8) Rx
 by_cases hX : (a5 C bit x).Nonempty
 .by_cases hY : (a5 C bit y).Nonempty
  .have hf := hF2 hX hY
   omega
  .have hf := hF1 (inl hX)
   have hy0' := hy0 hY
   omega
 .by_cases hY : (a5 C bit y).Nonempty
  .have hf := hF1 (inr hY)
   have hx0' := hx0 hX
   omega
  .have hx0' := hx0 hX
   have hy0' := hy0 hY
   omega
private def z9 (S1 S2 S3 S4 : Finset (Fin 27)) : Prop :=
 ∃ c v1 v2 : Fin 27, c ∈ S1 /\ c ∈ S2 /\ c ∈ S3 /\ v1 ≠ v2 /\ S4 = {v1, v2} /\
  (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e S1 /\ a6 e S2 /\ a6 e S3 /\ a6 e S4 /\
   ¬ a6 e {c} /\ ¬ a6 e {v1}) /\
  (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e S1 /\ a6 e S2 /\ a6 e S3 /\ a6 e S4 /\
   ¬ a6 e {c} /\ ¬ a6 e {v2})
private def za0 (S1 S2 S3 S4 : Finset (Fin 27)) : Prop :=
 ((26 : Fin 27) ∈ S1 \/ (26 : Fin 27) ∈ S2 \/ (26 : Fin 27) ∈ S3 \/ (26 : Fin 27) ∈ S4) \/
 z9 S1 S2 S3 S4 \/ z9 S1 S2 S4 S3 \/ z9 S1 S3 S4 S2 \/ z9 S2 S3 S4 S1
private lemma za3 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y a1 b1 a2 b2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (rx1 : OrReaches 27 C x l1) (nx2 : ¬ OrReaches 27 C x l2)
  (ry2 : OrReaches 27 C y l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (heval : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    (d8 (s ++ [bit]) (a5 C bit x) \/
     (d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1))) /\
    (d8 (s ++ [bit]) (a5 C bit y) \/
     (d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2))))) :
  63 <= C.size \/ za0 (a5 C bit a1 ∪ a5 C bit x) (a5 C bit b1 ∪ a5 C bit x)
   (a5 C bit a2 ∪ a5 C bit y) (a5 C bit b2 ∪ a5 C bit y) := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh'
  change C.eval _ = true at hh'
  rw [hQuad Q hQ] at hh'
  cases hh'
 have core := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
 have hs4 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit a2 ∪ a5 C bit y) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b2 ∪ a5 C bit y)) := by
  intro Q hQ hq
  obtain ⟨q1, q2, q3, q4⟩ := hq
  rw [F6] at q1 q2 q3 q4
  refine hsq Q hQ ((heval _ (b9 Q)).mpr ⟨?_, ?_⟩)
  .rcases q1 with q1 | q1
   .rcases q2 with q2 | q2
    .exact inr ⟨q1, q2⟩
    .exact inl q2
   .exact inl q1
  .rcases q3 with q3 | q3
   .rcases q4 with q4 | q4
    .exact inr ⟨q3, q4⟩
    .exact inl q4
   .exact inl q3
 have hacc : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e (a5 C bit a1 ∪ a5 C bit x) /\ a6 e (a5 C bit b1 ∪ a5 C bit x) /\
   a6 e (a5 C bit a2 ∪ a5 C bit y) /\
   a6 e (a5 C bit b2 ∪ a5 C bit y) := by
  intro e he
  obtain ⟨hx', hy'⟩ := (heval _ (d7 e.1 e.2)).mp he
  refine ⟨k7.mpr ?_, k7.mpr ?_, k7.mpr ?_,
   k7.mpr ?_⟩
  .exact hx'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.1))
  .exact hx'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.2))
  .exact hy'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.1))
  .exact hy'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.2))
 have hand : ∀ {lo : ℕ}, (gateAt C lo).op = .and -> a5 C bit (27 + lo) = ∅ := by
  intro lo hlo
  simp [a5, z6 hr (e5 hlo) hlo]
 have rdr : ∀ {lo w : ℕ}, (gateAt C lo).op = .and -> ¬ OrReaches 27 C C.output lo ->
   OrReaches 27 C w lo -> (a5 C bit w).Nonempty ->
   ∃ g, g ∈ g8 C /\ OrReaches 27 C w g /\ 27 + lo ∈ (gateAt C g).inputs := by
  intro lo w hlo e0 hw hne
  refine V3 hr hlo e0 w hw (λ h' => ?_)
  rw [h', hand hlo] at hne
  exact Finset.not_nonempty_empty hne
 have hthru : ∀ {w g lo : ℕ}, g ∈ g8 C -> OrReaches 27 C w g ->
   (gateAt C lo).op = .and -> 27 + lo ∈ (gateAt C g).inputs -> OrReaches 27 C w lo := by
  intro w g lo hg hwg hlo hin
  have hg' := mem_filter.mp hg
  exact r8 hr w g lo hwg ((f5 hr (27 + g) lo).mpr
   ⟨g, mem_range.mp hg'.1, rfl,
    inr ⟨hg'.2.1, 27 + lo, hin, j7 hr (e5 hlo)⟩⟩)
 have hFex : ∃ F : Finset ℕ, F ⊆ g8 C /\
   (∀ g ∈ F, a5 C bit (27 + g) ⊆ a5 C bit x \/
    a5 C bit (27 + g) ⊆ a5 C bit y) /\
   ((a5 C bit x).Nonempty \/ (a5 C bit y).Nonempty -> 1 <= F.card) /\
   ((a5 C bit x).Nonempty -> (a5 C bit y).Nonempty -> 2 <= F.card) := by
  by_cases hX : (a5 C bit x).Nonempty
  .obtain ⟨g1, hg1, hxg1, hin1⟩ := rdr hl1 e1 rx1 hX
   by_cases hY : (a5 C bit y).Nonempty
   .obtain ⟨g2, hg2, hyg2, hin2⟩ := rdr hl2 e2 ry2 hY
    have hne : g1 ≠ g2 := λ h' => nx2 (hthru hg1 hxg1 hl2 (by rw [h']; exact hin2))
    refine ⟨{g1, g2}, ?_, ?_, λ _ => ?_, λ _ _ => ?_⟩
    .intro g hg
     rcases mem_insert.mp hg with h' | h'
     .rw [h']
      exact hg1
     .rw [mem_singleton.mp h']
      exact hg2
    .intro g hg
     rcases mem_insert.mp hg with h' | h'
     .rw [h']
      exact inl (j9 hr hxg1)
     .rw [mem_singleton.mp h']
      exact inr (j9 hr hyg2)
    .rw [card_pair hne]
     omega
    .rw [card_pair hne]
   .exact ⟨{g1}, Finset.singleton_subset_iff.mpr hg1,
     λ g hg => by rw [mem_singleton.mp hg]; exact inl (j9 hr hxg1),
     λ _ => by simp, λ _ h' => (hY h').elim⟩
  .by_cases hY : (a5 C bit y).Nonempty
   .obtain ⟨g2, hg2, hyg2, _⟩ := rdr hl2 e2 ry2 hY
    exact ⟨{g2}, Finset.singleton_subset_iff.mpr hg2,
     λ g hg => by rw [mem_singleton.mp hg]; exact inr (j9 hr hyg2),
     λ _ => by simp, λ h' => (hX h').elim⟩
   .exact ⟨∅, empty_subset _, λ g hg => (notMem_empty g hg).elim,
     λ h' => (h'.elim hX hY).elim, λ h' => (hX h').elim⟩
 obtain ⟨F, hF, hFa, hF1, hF2⟩ := hFex
 by_cases h26 : (26 : Fin 27) ∈ a5 C bit a1 ∪ a5 C bit x \/
   (26 : Fin 27) ∈ a5 C bit b1 ∪ a5 C bit x \/
   (26 : Fin 27) ∈ a5 C bit a2 ∪ a5 C bit y \/
   (26 : Fin 27) ∈ a5 C bit b2 ∪ a5 C bit y
 .exact inr (inl h26)
 simp only [not_or] at h26
 obtain ⟨y1, y2, y3, y4⟩ := h26
 by_cases hN : (∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit b1 ∪ a5 C bit x /\
    w ∈ a5 C bit a2 ∪ a5 C bit y)) /\
   (∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit b1 ∪ a5 C bit x /\
    w ∈ a5 C bit b2 ∪ a5 C bit y)) /\
   (∀ w, ¬ (w ∈ a5 C bit a1 ∪ a5 C bit x /\ w ∈ a5 C bit a2 ∪ a5 C bit y /\
    w ∈ a5 C bit b2 ∪ a5 C bit y)) /\
   (∀ w, ¬ (w ∈ a5 C bit b1 ∪ a5 C bit x /\ w ∈ a5 C bit a2 ∪ a5 C bit y /\
    w ∈ a5 C bit b2 ∪ a5 C bit y))
 .obtain ⟨hT4, hT3, hT2, hT1⟩ := hN
  left
  change 63 <= C.gates.length
  exact za6 hm hr houtQ core hF hFa hF1 hF2 y1 y2 y3 y4 hs4 hacc hT4 hT3 hT2 hT1
 have hT : (∃ c, c ∈ a5 C bit a1 ∪ a5 C bit x /\ c ∈ a5 C bit b1 ∪ a5 C bit x /\
    c ∈ a5 C bit a2 ∪ a5 C bit y) \/
   (∃ c, c ∈ a5 C bit a1 ∪ a5 C bit x /\ c ∈ a5 C bit b1 ∪ a5 C bit x /\
    c ∈ a5 C bit b2 ∪ a5 C bit y) \/
   (∃ c, c ∈ a5 C bit a1 ∪ a5 C bit x /\ c ∈ a5 C bit a2 ∪ a5 C bit y /\
    c ∈ a5 C bit b2 ∪ a5 C bit y) \/
   (∃ c, c ∈ a5 C bit b1 ∪ a5 C bit x /\ c ∈ a5 C bit a2 ∪ a5 C bit y /\
    c ∈ a5 C bit b2 ∪ a5 C bit y) := by
  by_contra hcon
  simp only [not_or, not_exists] at hcon
  exact hN hcon
 rcases hT with ⟨c, c1, c2, c3⟩ | ⟨c, c1, c2, c4⟩ | ⟨c, c1, c3, c4⟩ | ⟨c, c2, c3, c4⟩
 .obtain ⟨hS, hres⟩ := X0 (zo := x) y1 y2 y3 y4 hs4 c1 c2 c3
   (inr rfl) (inr rfl) (inl rfl)
  rcases hres with ⟨d, r2, hd, hcv⟩ | ⟨v1, v2, hne, heq, n1, n2⟩
  .left
   change 63 <= C.gates.length
   exact J5 hr core hF hF1 hF2 (c := c) (d := d) (cx := d) (cy := c)
    (r1 := (c, b2)) (r2 := r2) rfl
    (λ i hi => hS (mem_union_left _ hi)) hd (inl rfl)
    (inr ⟨rfl, λ i hi => hS (mem_union_right _ hi)⟩)
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hcv e hinc q1 q2 q3 q4 with h' | h' | h' | h'
     .exact inl h'
     .exact inr (inl h')
     .exact inr (inr (inr h'))
     .exact inr (inr (inl h')))
  .exact inr (inr (inl ⟨c, v1, v2, c1, c2, c3, hne, heq, n1, n2⟩))
 .obtain ⟨hS, hres⟩ := X0 (zo := x) y1 y2 y4 y3
   (λ Q hQ hq => hs4 Q hQ ⟨hq.1, hq.2.1, hq.2.2.2, hq.2.2.1⟩) c1 c2 c4
   (inr rfl) (inr rfl) (inl rfl)
  rcases hres with ⟨d, r2, hd, hcv⟩ | ⟨v1, v2, hne, heq, n1, n2⟩
  .left
   change 63 <= C.gates.length
   exact J5 hr core hF hF1 hF2 (c := c) (d := d) (cx := d) (cy := c)
    (r1 := (c, a2)) (r2 := r2) rfl
    (λ i hi => hS (mem_union_left _ hi)) hd (inl rfl)
    (inr ⟨rfl, λ i hi => hS (mem_union_right _ hi)⟩)
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hcv e hinc q1 q2 q4 q3 with h' | h' | h' | h'
     .exact inl h'
     .exact inr (inl h')
     .exact inr (inr (inr h'))
     .exact inr (inr (inl h')))
  .exact inr (inr (inr (inl ⟨c, v1, v2, c1, c2, c4, hne, heq, n1, n2⟩)))
 .obtain ⟨hS, hres⟩ := X0 (zo := y) y1 y3 y4 y2
   (λ Q hQ hq => hs4 Q hQ ⟨hq.1, hq.2.2.2, hq.2.1, hq.2.2.1⟩) c1 c3 c4
   (inl rfl) (inr rfl) (inr rfl)
  rcases hres with ⟨d, r2, hd, hcv⟩ | ⟨v1, v2, hne, heq, n1, n2⟩
  .left
   change 63 <= C.gates.length
   exact J5 hr core hF hF1 hF2 (c := c) (d := d) (cx := c) (cy := d)
    (r1 := (c, b1)) (r2 := r2) rfl
    (λ i hi => hS (mem_union_left _ hi)) hd
    (inr ⟨rfl, λ i hi => hS (mem_union_right _ hi)⟩) (inl rfl)
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hcv e hinc q1 q3 q4 q2 with h' | h' | h' | h'
     .exact inl h'
     .exact inr (inl h')
     .exact inr (inr (inl h'))
     .exact inr (inr (inr h')))
  .exact inr (inr (inr (inr (inl ⟨c, v1, v2, c1, c3, c4, hne, heq, n1, n2⟩))))
 .obtain ⟨hS, hres⟩ := X0 (zo := y) y2 y3 y4 y1
   (λ Q hQ hq => hs4 Q hQ ⟨hq.2.2.2, hq.1, hq.2.1, hq.2.2.1⟩) c2 c3 c4
   (inl rfl) (inr rfl) (inr rfl)
  rcases hres with ⟨d, r2, hd, hcv⟩ | ⟨v1, v2, hne, heq, n1, n2⟩
  .left
   change 63 <= C.gates.length
   exact J5 hr core hF hF1 hF2 (c := c) (d := d) (cx := c) (cy := d)
    (r1 := (c, a1)) (r2 := r2) rfl
    (λ i hi => hS (mem_union_left _ hi)) hd
    (inr ⟨rfl, λ i hi => hS (mem_union_right _ hi)⟩) (inl rfl)
    (λ e hinc he => by
     obtain ⟨q1, q2, q3, q4⟩ := hacc e he
     rcases hcv e hinc q2 q3 q4 q1 with h' | h' | h' | h'
     .exact inl h'
     .exact inr (inl h')
     .exact inr (inr (inl h'))
     .exact inr (inr (inr h')))
  .exact inr (inr (inr (inr (inr ⟨c, v1, v2, c2, c3, c4, hne, heq, n1, n2⟩))))
private def Y8 (S1 S2 S3 S4 : Finset (Fin 27)) : Prop :=
 ((26 : Fin 27) ∉ S1 /\ (26 : Fin 27) ∉ S2 /\ (26 : Fin 27) ∉ S3 /\ (26 : Fin 27) ∉ S4) /\
 (z9 S1 S2 S3 S4 \/ z9 S1 S2 S4 S3 \/ z9 S1 S3 S4 S2 \/ z9 S2 S3 S4 S1)
private lemma zax (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {l1 l2 h x y a1 b1 a2 b2 : ℕ}
  (hl1 : (gateAt C l1).op = .and) (hl2 : (gateAt C l2).op = .and)
  (hh : (gateAt C h).op = .and) (hl : l1 ≠ l2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t : OrReaches 27 C C.output h)
  (e1 : ¬ OrReaches 27 C C.output l1) (e2 : ¬ OrReaches 27 C C.output l2)
  (rx1 : OrReaches 27 C x l1) (nx2 : ¬ OrReaches 27 C x l2)
  (ry2 : OrReaches 27 C y l2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (ha1 : a1 ∈ (gateAt C l1).inputs) (hb1 : b1 ∈ (gateAt C l1).inputs)
  (ha2 : a2 ∈ (gateAt C l2).inputs) (hb2 : b2 ∈ (gateAt C l2).inputs)
  (heval : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    (d8 (s ++ [bit]) (a5 C bit x) \/
     (d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1))) /\
    (d8 (s ++ [bit]) (a5 C bit y) \/
     (d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2))))) :
  63 <= C.size \/ ∃ a1' b1' a2' b2' : ℕ, a1' ∈ (gateAt C l1).inputs /\
   b1' ∈ (gateAt C l1).inputs /\ a2' ∈ (gateAt C l2).inputs /\ b2' ∈ (gateAt C l2).inputs /\
   (∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (d8 (s ++ [bit]) (a5 C bit a1') /\ d8 (s ++ [bit]) (a5 C bit b1'))) /\
     (d8 (s ++ [bit]) (a5 C bit y) \/
      (d8 (s ++ [bit]) (a5 C bit a2') /\ d8 (s ++ [bit]) (a5 C bit b2'))))) /\
   Y8 (a5 C bit a1' ∪ a5 C bit x) (a5 C bit b1' ∪ a5 C bit x)
    (a5 C bit a2' ∪ a5 C bit y) (a5 C bit b2' ∪ a5 C bit y) := by
 classical
 have hsq := i6 (bit := bit) hr hQuad t
 have core := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
 by_cases hx26 : (26 : Fin 27) ∈ a5 C bit x
 .left
  change 63 <= C.gates.length
  exact T9 hr core hsq (y := y) (a := a2) (b := b2) (λ s hlen => by
   rw [heval s hlen]
   exact ⟨λ h' => h'.2, λ h' => ⟨inl (k9 hlen hx26), h'⟩⟩)
 by_cases hy26 : (26 : Fin 27) ∈ a5 C bit y
 .left
  change 63 <= C.gates.length
  exact T9 hr core hsq (y := x) (a := a1) (b := b1) (λ s hlen => by
   rw [heval s hlen]
   exact ⟨λ h' => h'.1, λ h' => ⟨h', inl (k9 hlen hy26)⟩⟩)
 by_cases h1 : (26 : Fin 27) ∈ a5 C bit a1 /\ (26 : Fin 27) ∈ a5 C bit b1
 .left
  change 63 <= C.gates.length
  exact T9 hr core hsq (y := y) (a := a2) (b := b2) (λ s hlen => by
   rw [heval s hlen]
   exact ⟨λ h' => h'.2,
    λ h' => ⟨inr ⟨k9 hlen h1.1, k9 hlen h1.2⟩, h'⟩⟩)
 by_cases h2 : (26 : Fin 27) ∈ a5 C bit a2 /\ (26 : Fin 27) ∈ a5 C bit b2
 .left
  change 63 <= C.gates.length
  exact T9 hr core hsq (y := x) (a := a1) (b := b1) (λ s hlen => by
   rw [heval s hlen]
   exact ⟨λ h' => h'.1,
    λ h' => ⟨h', inr ⟨k9 hlen h2.1, k9 hlen h2.2⟩⟩⟩)
 obtain ⟨a1', b1', ha1', hb1', za1, zb1, hf1⟩ := zar h1
 obtain ⟨a2', b2', ha2', hb2', za2, zb2, hf2⟩ := zar h2
 have heval' : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    (d8 (s ++ [bit]) (a5 C bit x) \/
     (d8 (s ++ [bit]) (a5 C bit a1') /\ d8 (s ++ [bit]) (a5 C bit b1'))) /\
    (d8 (s ++ [bit]) (a5 C bit y) \/
     (d8 (s ++ [bit]) (a5 C bit a2') /\ d8 (s ++ [bit]) (a5 C bit b2')))) := by
  intro s hlen
  rw [heval s hlen, hf1 s hlen, hf2 s hlen]
 have y1 : (26 : Fin 27) ∉ a5 C bit a1' ∪ a5 C bit x :=
  λ h' => (mem_union.mp h').elim za1 hx26
 have y2 : (26 : Fin 27) ∉ a5 C bit b1' ∪ a5 C bit x :=
  λ h' => (mem_union.mp h').elim zb1 hx26
 have y3 : (26 : Fin 27) ∉ a5 C bit a2' ∪ a5 C bit y :=
  λ h' => (mem_union.mp h').elim za2 hy26
 have y4 : (26 : Fin 27) ∉ a5 C bit b2' ∪ a5 C bit y :=
  λ h' => (mem_union.mp h').elim zb2 hy26
 rcases za3 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 rx1 nx2 ry2 hPos hQuad heval'
  with hb | hc26 | hthree
 .exact inl hb
 .exfalso
  rcases hc26 with h' | h' | h' | h'
  .exact y1 h'
  .exact y2 h'
  .exact y3 h'
  .exact y4 h'
 .refine inr ⟨a1', b1', a2', b2', ?_, ?_, ?_, ?_, heval', ⟨y1, y2, y3, y4⟩, hthree⟩
  .rcases ha1' with h' | h'
   .rw [h']
    exact ha1
   .rw [h']
    exact hb1
  .rcases hb1' with h' | h'
   .rw [h']
    exact ha1
   .rw [h']
    exact hb1
  .rcases ha2' with h' | h'
   .rw [h']
    exact ha2
   .rw [h']
    exact hb2
  .rcases hb2' with h' | h'
   .rw [h']
    exact ha2
   .rw [h']
    exact hb2
private def U8 (C : Circuit) (bit : Bool) : Prop :=
 ∃ h l1 l2 x y a1 b1 a2 b2 : ℕ, l1 ≠ l2 /\ (gateAt C l1).op = .and /\
  (gateAt C l2).op = .and /\ (gateAt C h).op = .and /\ InCone 27 C l1 h /\
  InCone 27 C l2 h /\ OrReaches 27 C C.output h /\ ¬ OrReaches 27 C C.output l1 /\
  ¬ OrReaches 27 C C.output l2 /\ x ∈ (gateAt C h).inputs /\ y ∈ (gateAt C h).inputs /\
  OrReaches 27 C x l1 /\ ¬ OrReaches 27 C x l2 /\ OrReaches 27 C y l2 /\
  ¬ OrReaches 27 C y l1 /\
  a1 ∈ (gateAt C l1).inputs /\ b1 ∈ (gateAt C l1).inputs /\
  a2 ∈ (gateAt C l2).inputs /\ b2 ∈ (gateAt C l2).inputs /\
  (∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + h) ↔
    (d8 (s ++ [bit]) (a5 C bit x) \/
     (d8 (s ++ [bit]) (a5 C bit a1) /\ d8 (s ++ [bit]) (a5 C bit b1))) /\
    (d8 (s ++ [bit]) (a5 C bit y) \/
     (d8 (s ++ [bit]) (a5 C bit a2) /\ d8 (s ++ [bit]) (a5 C bit b2))))) /\
  Y8 (a5 C bit a1 ∪ a5 C bit x) (a5 C bit b1 ∪ a5 C bit x)
   (a5 C bit a2 ∪ a5 C bit y) (a5 C bit b2 ∪ a5 C bit y)
private lemma zas (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hX : J4 C bit) : 63 <= C.size \/ U8 C bit := by
 obtain ⟨h, l1, l2, x, y, hl, hl1, hl2, hh, c1, c2, t, e1, e2, hx, hy, rx1, nx2, ry2, ny1, _⟩ :=
  hX
 obtain ⟨p, q, _, _, _, hall⟩ := x5 hPairs
 have a2' := (hall l1 h ⟨hl1, hh, c1⟩).imp j5 j5
 have a3' := (hall l2 h ⟨hl2, hh, c2⟩).imp j5 j5
 have hlt1 := (o9 hr h l1 c1).1
 have hlt2 := (o9 hr h l2 c2).1
 have hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i h -> i = l1 \/ i = l2 := by
  intro i hi hc
  have a1' := (hall i h ⟨hi, hh, hc⟩).imp j5 j5
  omega
 have hp1 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l1 := by
  intro i hi hc
  have a1' := (hall i l1 ⟨hi, hl1, hc⟩).imp j5 j5
  omega
 have hp2 : ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i l2 := by
  intro i hi hc
  have a1' := (hall i l2 ⟨hi, hl2, hc⟩).imp j5 j5
  omega
 have hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g := by
  intro g hg _ hgh i hi hc
  have a1' := (hall i g ⟨hi, hg, hc⟩).imp j5 j5
  omega
 have hne : x ≠ y := λ h' => ny1 (h' ▸ rx1)
 rcases n8 hm hh with hz | ⟨x', y', _, _, hxy'⟩
 .rw [hz] at hx
  cases hx
 have hmem : ∀ w ∈ (gateAt C h).inputs, w = x' \/ w = y' :=
  (hxy' (λ w => w = x' \/ w = y')).mpr ⟨inl rfl, inr rfl⟩
 have hxy : ∀ P : ℕ -> Prop, (∀ w ∈ (gateAt C h).inputs, P w) ↔ P x /\ P y := by
  rcases hmem x hx with h1 | h1 <;> rcases hmem y hy with h2 | h2
  .exact (hne (h1.trans h2.symm)).elim
  .rw [h1, h2]
   exact hxy'
  .rw [h1, h2]
   exact λ P => (hxy' P).trans and_comm
  .exact (hne (h1.trans h2.symm)).elim
 rcases T7 p0 l0 C bit hm hr hl1 hl2 hh hl hu hp1 hp2 hrest t e1 e2 hx hy hxy
  rx1 nx2 ry2 ny1 hPos hQuad with hb | ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, heval⟩
 .exact inl hb
 .rcases zax p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 rx1 nx2 ry2 hPos hQuad
   ha1 hb1 ha2 hb2 heval with hb | ⟨a1', b1', a2', b2', ha1', hb1', ha2', hb2', heval', hc⟩
  .exact inl hb
  .exact inr ⟨h, l1, l2, x, y, a1', b1', a2', b2', hl, hl1, hl2, hh, c1, c2, t, e1, e2,
    hx, hy, rx1, nx2, ry2, ny1, ha1', hb1', ha2', hb2', heval', hc⟩
private lemma zay (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hleaf : U8 C bit -> 63 <= C.size)
  (hX : J4 C bit) : 63 <= C.size :=
 (zas p0 l0 C bit hm hr hPairs hPos hQuad hX).elim id hleaf
private def O3 (A B : Finset (Fin 13)) (bit : Bool) : List Bool :=
 ((List.ofFn λ i : Fin 13 => decide (i ∈ A)) ++
  List.ofFn λ i : Fin 13 => decide (i ∈ B)) ++ [bit]
private lemma Y9 (p l : Fin 13) (bit : Bool) :
  O3 {p} {l} bit = b8 p l ++ [bit] := by
 unfold O3 b8
 apply congrArg (· ++ [bit])
 exact congrArg₂ (· ++ ·)
  (congrArg List.ofFn (funext λ _ => decide_eq_decide.mpr mem_singleton))
  (congrArg List.ofFn (funext λ _ => decide_eq_decide.mpr mem_singleton))
private lemma Z0 (Q : Finset (Fin 13)) (bit : Bool) :
  O3 Q {l : Fin 13 | ∀ p ∈ Q, p - l ∉ f7} bit = a7 Q ++ [bit] := by
 unfold O3 a7
 apply congrArg (· ++ [bit])
 apply congrArg ((List.ofFn λ i : Fin 13 => decide (i ∈ Q)) ++ ·)
 exact congrArg List.ofFn (funext λ _ => decide_eq_decide.mpr (by simp))
private lemma Z3 : ∀ u : Fin 27, ¬ e9 u (26 : Fin 27) := by
 let _ := U3
 decide
private lemma zal {C : Circuit} (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  {lo h1 h2 : ℕ} (hh : h1 ≠ h2) (hA1 : u6 C lo h1) (hA2 : u6 C lo h2) :
  (∀ i, (gateAt C i).op = .and -> InCone 27 C i h1 -> i = lo) /\
  (∀ i, (gateAt C i).op = .and -> InCone 27 C i h2 -> i = lo) /\
  (∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i lo) /\
  (∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g) := by
 obtain ⟨p, q, hpq, hp0, hq0, hall⟩ := x5 hPairs
 have hl1 := (o9 hr h1 lo hA1.2.2).1
 have hl2 := (o9 hr h2 lo hA2.2.2).1
 have key : ∀ i g, (gateAt C i).op = .and -> (gateAt C g).op = .and ->
   InCone 27 C i g -> i = lo /\ (g = h1 \/ g = h2) := by
  intro i g hi hg hc
  have a1 := (hall lo h1 hA1).imp j5 j5
  have a2 := (hall lo h2 hA2).imp j5 j5
  have a3 := (hall i g ⟨hi, hg, hc⟩).imp j5 j5
  omega
 refine ⟨λ i hi hc => (key i h1 hi hA1.2.1 hc).1, λ i hi hc => (key i h2 hi hA2.2.1 hc).1,
  ?_, ?_⟩
 .intro i hi hc
  have h := key i lo hi hA1.1 hc
  omega
 .intro g hg _ hg1 hg2 i hi hc
  have h := key i g hi hg hc
  omega
private lemma zat {C : Circuit} (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo : ℕ}
  (hlo : (gateAt C lo).op = .and) :
  ∀ g : ℕ, InCone 27 C lo g ->
   (∀ i, (gateAt C i).op = .and -> InCone 27 C i g -> i = lo) ->
   ∃ w ∈ (gateAt C g).inputs, OrReaches 27 C w lo := by
 intro g
 induction g using Nat.strong_induction_on with
 | ind g ih =>
  intro hc hu
  obtain ⟨hg, w, hw, hnw, hcase⟩ := (k5 hr lo g).mp hc
  have hwlt := hr g hg w hw
  refine ⟨w, hw, ?_⟩
  rcases hcase with h | h
  .have hw' : w = 27 + lo := by omega
   rw [hw']
   exact j7 hr (e5 hlo)
  .have hk := (o9 hr (w - 27) lo h).2
   have hkl := (o9 hr (w - 27) lo h).1
   have hkc : InCone 27 C (w - 27) g :=
    (k5 hr (w - 27) g).mpr ⟨hg, w, hw, hnw, inl rfl⟩
   rcases p7 hm hk with ha | ho
   .exfalso
    have h1 := hu (w - 27) ha hkc
    omega
   .obtain ⟨u, hu', hur⟩ := ih (w - 27) (by omega) h
     (λ i hi hci => hu i hi (o3 hr g i (w - 27) hci hkc))
    have hw' : w = 27 + (w - 27) := by omega
    rw [hw']
    exact (f5 hr _ lo).mpr ⟨w - 27, hk, rfl, inr ⟨ho, u, hu', hur⟩⟩
private lemma L7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {lo hi : ℕ} (L : List Bool -> Prop)
  (hlo : (gateAt C lo).op = .and) (hhi : (gateAt C hi).op = .and)
  (hc : InCone 27 C lo hi)
  (hu : ∀ i, (gateAt C i).op = .and -> InCone 27 C i hi -> i = lo)
  (nb : ¬ s9 C lo hi)
  (hlow : ∀ s : List Bool, s.length = 26 ->
   (a9 C (s ++ [bit]) (27 + lo) ↔ L (s ++ [bit]))) :
  ∃ x y : ℕ, x ∈ (gateAt C hi).inputs /\ y ∈ (gateAt C hi).inputs /\
   OrReaches 27 C x lo /\ ¬ OrReaches 27 C y lo /\
   ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + hi) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/ L (s ++ [bit])) /\
     d8 (s ++ [bit]) (a5 C bit y)) := by
 obtain ⟨w0, hw0, hw0r⟩ := zat hm hr hlo hi hc hu
 rcases n8 hm hhi with hz | ⟨x, y, hx, hy, hxy⟩
 .rw [hz] at hw0
  cases hw0
 .have hcalc (s : List Bool) (hlen : s.length = 26) :
    a9 C (s ++ [bit]) (27 + hi) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (OrReaches 27 C x lo /\ a9 C (s ++ [bit]) (27 + lo))) /\
     (d8 (s ++ [bit]) (a5 C bit y) \/
      (OrReaches 27 C y lo /\ a9 C (s ++ [bit]) (27 + lo))) := by
   rw [g9 hr hhi (d9 _ _ hlen), hxy,
    w6 hm hr hu hlo hhi hx hlen, w6 hm hr hu hlo hhi hy hlen]
  by_cases hx' : OrReaches 27 C x lo
  .have hy' : ¬ OrReaches 27 C y lo := λ h =>
    nb ((hxy (λ w => OrReaches 27 C w lo)).mpr ⟨hx', h⟩)
   refine ⟨x, y, hx, hy, hx', hy', λ s hlen => ?_⟩
   rw [hcalc s hlen, hlow s hlen]
   constructor
   .rintro ⟨h1, h2⟩
    exact ⟨h1.imp id And.right, h2.resolve_right (λ h => hy' h.1)⟩
   .rintro ⟨h1, h2⟩
    exact ⟨h1.imp id (λ h => ⟨hx', h⟩), inl h2⟩
  .have hy' : OrReaches 27 C y lo := by
    by_contra h
    exact (hxy (λ w => ¬ OrReaches 27 C w lo)).mpr ⟨hx', h⟩ w0 hw0 hw0r
   refine ⟨y, x, hy, hx, hy', hx', λ s hlen => ?_⟩
   rw [hcalc s hlen, hlow s hlen]
   constructor
   .rintro ⟨h1, h2⟩
    exact ⟨h2.imp id And.right, h1.resolve_right (λ h => hx' h.1)⟩
   .rintro ⟨h1, h2⟩
    exact ⟨inl h2, h1.imp id (λ h => ⟨hy', h⟩)⟩
private lemma V6 {C : Circuit} {bit : Bool} {a b x y : ℕ}
  (hQ : ∀ Q, d6 Q -> ¬ ((d8 (a7 Q ++ [bit]) (a5 C bit x) \/
   (d8 (a7 Q ++ [bit]) (a5 C bit a) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b))) /\
   d8 (a7 Q ++ [bit]) (a5 C bit y))) :
  f4 (a5 C bit x) (a5 C bit y) /\
  f4 (a5 C bit a ∩ a5 C bit y) (a5 C bit b) /\
  f4 (a5 C bit b ∩ a5 C bit y) (a5 C bit a) /\
  f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) /\
  ((26 : Fin 27) ∈ a5 C bit y -> f4 (a5 C bit a) (a5 C bit b)) /\
  ((26 : Fin 27) ∈ a5 C bit a -> f4 (a5 C bit b) (a5 C bit y)) /\
  ((26 : Fin 27) ∈ a5 C bit b -> f4 (a5 C bit a) (a5 C bit y)) := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 .exact i4 c5 c5 (λ Q hQ' h₁ h₂ => hQ Q hQ' ⟨inl h₁, h₂⟩)
 .apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
  intro Q hQ' hay hb
  exact hQ Q hQ' ⟨inr ⟨j0 inter_subset_left hay, hb⟩,
   j0 inter_subset_right hay⟩
 .apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
  intro Q hQ' hby ha
  exact hQ Q hQ' ⟨inr ⟨ha, j0 inter_subset_left hby⟩,
   j0 inter_subset_right hby⟩
 .apply i4 (λ i hi => c5 i (mem_inter.mp hi).1) c5
  intro Q hQ' hab hy
  exact hQ Q hQ' ⟨inr ⟨j0 inter_subset_left hab,
   j0 inter_subset_right hab⟩, hy⟩
 .intro hf
  apply i4 c5 c5
  intro Q hQ' ha hb
  exact hQ Q hQ' ⟨inr ⟨ha, hb⟩, k9 (b9 Q) hf⟩
 .intro hf
  apply i4 c5 c5
  intro Q hQ' hb hy
  exact hQ Q hQ' ⟨inr ⟨k9 (b9 Q) hf, hb⟩, hy⟩
 .intro hf
  apply i4 c5 c5
  intro Q hQ' ha hy
  exact hQ Q hQ' ⟨inr ⟨ha, k9 (b9 Q) hf⟩, hy⟩
private lemma p5 {e : Ed} {S S' : Finset (Fin 27)} (hS : S ⊆ S') (h : a6 e S) :
  a6 e S' := by
 rcases h with h | h | h
 .exact inl (hS h)
 .exact inr (inl (hS h))
 .exact inr (inr (hS h))
private lemma w9 {e : Ed} {S : Finset (Fin 27)} (h : a6 e S) : S.Nonempty := by
 rcases h with h | h | h
 .exact ⟨_, h⟩
 .exact ⟨_, h⟩
 .exact ⟨_, h⟩
private lemma W7 {C : Circuit} {bit : Bool} {U V : Finset (Fin 27)} {u v : ℕ}
  (hU : U ⊆ a5 C bit u) (hV : V ⊆ a5 C bit v) (h : f4 U V) :
  ∃ r : c8, ∀ e : Ed, a6 e U -> a6 e V ->
   e ∈ d0 r.1 (b7 C bit r.1 r.2) := by
 by_cases hUn : U.Nonempty
 .obtain ⟨c, hc⟩ := hUn
  by_cases hs : U.card <= 1
  .exact ⟨(c, v), λ e ha hb =>
    c9 (c6 hc hs) h hV ⟨ha, hb⟩⟩
  .by_cases hVn : V.Nonempty
   .obtain ⟨d, hd⟩ := hVn
    have hV1 : V.card <= 1 := f9 h.symm (by omega)
    exact ⟨(d, u), λ e ha hb =>
     d4 (c6 hd hV1) h hU ⟨ha, hb⟩⟩
   .exact ⟨(0, 0), λ e _ hb =>
     (c7 e (not_nonempty_iff_eq_empty.mp hVn ▸ hb)).elim⟩
 .exact ⟨(0, 0), λ e ha _ =>
   (c7 e (not_nonempty_iff_eq_empty.mp hUn ▸ ha)).elim⟩
private lemma U0 {C : Circuit} (hr : ReadsBack 27 C) {lo : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo) :
  ∀ w : ℕ, OrReaches 27 C w lo -> w ≠ 27 + lo ->
   ∃ g, g ∈ g8 C /\ OrReaches 27 C w g := by
 classical
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw hne
  obtain ⟨j, hj, hwj, hcase⟩ := (f5 hr w lo).mp hw
  rcases hcase with h | ⟨ho, u, hu, hur⟩
  .exact (hne (by rw [hwj, h])).elim
  .by_cases hul : u = 27 + lo
   .refine ⟨j, ?_, ?_⟩
    .rw [hul] at hu
     exact mem_filter.mpr ⟨mem_range.mpr hj, ho, lo, hlo, hu, e0⟩
    .rw [hwj]
     exact j7 hr hj
   .have hult := hr j hj u hu
    obtain ⟨g, hg, hug⟩ := ih u (by omega) hur hul
    refine ⟨g, hg, ?_⟩
    rw [hwj]
    exact (f5 hr _ g).mpr ⟨j, hj, rfl, inr ⟨ho, u, hu, hug⟩⟩
private lemma J6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {lo x : ℕ}
  (hlo : (gateAt C lo).op = .and) (hx : OrReaches 27 C x lo)
  (hne : (a5 C bit x).Nonempty) :
  ∃ j, j < C.gates.length /\ x = 27 + j /\ (gateAt C j).op = .or /\ x ≠ 27 + lo := by
 obtain ⟨j, hj, hxj, hcase⟩ := (f5 hr x lo).mp hx
 have hnl : lo ≠ j := by
  intro h
  obtain ⟨i, hi⟩ := hne
  have hi' := (mem_filter.mp hi).1
  rw [hxj, <- h, z6 hr (e5 hlo) hlo] at hi'
  exact notMem_empty _ hi'
 rcases hcase with h | ⟨ho, _⟩
 .exact (hnl h).elim
 .exact ⟨j, hj, hxj, ho, λ h => hnl (by omega)⟩
private def I8 (C : Circuit) (bit : Bool) (g : ℕ) : Prop :=
 g ∈ g8 C \/ (g < C.gates.length /\ (gateAt C g).op = .or /\
  (a5 C bit (27 + g)).Nonempty /\ (a5 C bit (27 + g)).card <= 1)
private lemma zac {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  (hs : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output)
  {U : Finset c8} {g : ℕ} (hg : I8 C bit g) :
  g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\ g ∉ i0 C bit U := by
 classical
 rcases hg with h | ⟨h1, h2, h3, h4⟩
 .exact k3 hr h
 .refine ⟨h1, h2, ?_, ?_⟩
  .intro ht
   have he := z8 hr hs ht
   exact Finset.not_nonempty_empty (he ▸ h3)
  .intro hroot
   obtain ⟨c, _, hc'⟩ := mem_biUnion.mp hroot
   have hc1 := (mem_filter.mp hc').1
   simp only [f6, mem_filter, mem_range] at hc1
   have h2' := hc1.2.2.1
   have hle : (b7 C bit c (27 + g)).card <= (a5 C bit (27 + g)).card :=
    card_le_card inter_subset_left
   omega
private def o8 (C : Circuit) (bit : Bool) (Q : Ed -> Prop) : Prop :=
 ∃ (R : Finset c8) (F : Finset ℕ), l4 C bit R /\
  (∀ g ∈ F, I8 C bit g \/ (d5 C bit R /\ n4 C bit g)) /\
  (∀ e, Q e -> e ∈ a8 C bit R) /\
  ((R.card <= F.card + 2 /\ (a8 C bit R).card <= 14) \/
   (R.card <= F.card + 3 /\ (a8 C bit R).card <= 10) \/
   (R.card <= F.card + 4 /\ (a8 C bit R).card <= 6))
private lemma I9 {C : Circuit} {bit : Bool} {P Q : Ed -> Prop}
  (h : o8 C bit Q) (hPQ : ∀ e, P e -> Q e) : o8 C bit P := by
 obtain ⟨R, F, hc, hF, hcov, hnum⟩ := h
 exact ⟨R, F, hc, hF, λ e he => hcov e (hPQ e he), hnum⟩
private lemma V7 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) {lo h1 h2 : ℕ}
  (hlo : (gateAt C lo).op = .and) (hh1 : (gateAt C h1).op = .and)
  (hh2 : (gateAt C h2).op = .and) (hh : h1 ≠ h2)
  (hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h1 -> g ≠ h2 ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g)
  (t1 : OrReaches 27 C C.output h1) (t2 : OrReaches 27 C C.output h2)
  (e0 : ¬ OrReaches 27 C C.output lo)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hplan : o8 C bit (λ e =>
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h1) \/
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h2))) :
  63 <= C.size := by
 classical
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh'
  change C.eval _ = true at hh'
  rw [hQuad Q hQ] at hh'
  cases hh'
 obtain ⟨R, F, hcoh, hF, hcov, hnum⟩ := hplan
 obtain ⟨S0, hS0c, hS0p, hS0cov⟩ := v7 (bit := bit) hm hr hQuad hrest
 have hT1 : h1 ∈ i5 C := g3.mpr ⟨hh1, t1⟩
 have hT2 : h2 ∈ (i5 C).erase h1 :=
  mem_erase.mpr ⟨hh.symm, g3.mpr ⟨hh2, t2⟩⟩
 have hc1' := card_erase_add_one hT1
 have hc2' := card_erase_add_one hT2
 have hN := M3 hlo e0
 change 63 <= C.gates.length
 have hcohU : l4 C bit (S0 ∪ R) := by
  obtain ⟨c, hc⟩ := hcoh
  exact ⟨c, λ r hr' hn => (mem_union.mp hr').elim (λ h => hS0p r h)
   (λ h => hc r h hn)⟩
 have hcv : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   (p, l) ∈ a8 C bit (S0 ∪ R) := by
  intro p l hinc hne
  obtain ⟨j, hjand, hjtop, hv⟩ := u5 (e := (p, l)) hm hr hQuad (hPos p l hinc hne)
  by_cases hj1 : j = h1
  .rw [hj1] at hv
   exact f0 subset_union_right (hcov (p, l) (inl hv))
  .by_cases hj2 : j = h2
   .rw [hj2] at hv
    exact f0 subset_union_right (hcov (p, l) (inr hv))
   .exact f0 subset_union_left (hS0cov j hjand hjtop hj1 hj2 (p, l) hv)
 have hFU : ∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
   g ∉ i0 C bit (S0 ∪ R) := by
  intro g hg
  rcases hF g hg with h | ⟨hRp, hI⟩
  .exact zac hr houtQ h
  .exact m9 hr houtQ
    (λ r hr' => (mem_union.mp hr').elim (hS0p r) (hRp r)) hI
 have hmf := F1 p0 l0 C bit hm hr hQuad _ hcohU hcv F hFU
 have hcap := o4 p0 l0 _ hcv
 rw [f3] at hcap
 have h3 := card_union_le (a8 C bit S0) (a8 C bit R)
 have h4 := g5 (C := C) (bit := bit) (R := S0)
 have hcu := card_union_le S0 R
 omega
private lemma Z4 {C : Circuit} {bit : Bool} {u v : Fin 27} {w w' : ℕ}
  (huv : e9 u v) (hv : v ∈ a5 C bit w) :
  (a8 C bit {(u, w), (v, w')}).card <= 7 := by
 classical
 by_cases hu : u ∈ a5 C bit w'
 .exact y5 huv hv hu
 .have h1 : (d0 u (b7 C bit u w)).card <= 4 :=
   card_image_le.trans ((card_le_card inter_subset_right).trans (B8 u))
  have hsub : b7 C bit v w' ⊆ (e8 v).erase u := by
   intro z hz
   have hz' := mem_inter.mp hz
   exact mem_erase.mpr ⟨λ h => hu (h ▸ hz'.1), hz'.2⟩
  have hun : u ∈ e8 v := e7.mpr (h9 huv)
  have h2 : (d0 v (b7 C bit v w')).card <= 3 := by
   have h5 := card_le_card hsub
   have h6 := card_erase_of_mem hun
   have h7 := B8 v
   exact card_image_le.trans (by omega)
  rw [j4, e6]
  show (d0 u (b7 C bit u w) ∪ d0 v (b7 C bit v w')).card <= 7
  exact (card_union_le _ _).trans (by omega)
private lemma J7 {C : Circuit} {bit : Bool} {a b : ℕ} {Y : Finset (Fin 27)}
  {p l : Fin 27}
  (hpA : p ∈ a5 C bit a) (hlB : l ∈ a5 C bit b)
  (hAl : a5 C bit a ⊆ e8 l) (hBp : a5 C bit b ⊆ e8 p)
  (hE : f4 (a5 C bit a ∩ Y) (a5 C bit b))
  (hF : f4 (a5 C bit b ∩ Y) (a5 C bit a))
  (hf : (26 : Fin 27) ∈ Y -> f4 (a5 C bit a) (a5 C bit b))
  {e : Ed} (ha : a6 e (a5 C bit a)) (hb : a6 e (a5 C bit b))
  (hy : a6 e Y) :
  e ∈ d0 p (b7 C bit p b) \/ e ∈ d0 l (b7 C bit l a) := by
 have hlp : e9 l p := e7.mp (hAl hpA)
 have hA26 : (26 : Fin 27) ∉ a5 C bit a := λ h =>
  Z3 l (e7.mp (hAl h))
 have hB26 : (26 : Fin 27) ∉ a5 C bit b := λ h =>
  Z3 p (e7.mp (hBp h))
 have star' : ∀ u ∈ a5 C bit a, ∀ v ∈ a5 C bit b, e9 u v -> u = p \/ v = l := by
  intro u hu v hv huv
  by_contra hcon
  rcases not_or.mp hcon with ⟨h1, h2⟩
  have hl' : l ∈ e8 u ∩ e8 p :=
   mem_inter.mpr ⟨e7.mpr (h9 (e7.mp (hAl hu))), hBp hlB⟩
  have hv' : v ∈ e8 u ∩ e8 p := mem_inter.mpr ⟨e7.mpr huv, hBp hv⟩
  exact h2 (card_le_one.mp (m5 u p h1) v hv' l hl')
 have core : ∀ u ∈ a5 C bit a, ∀ v ∈ a5 C bit b,
   (u ∈ Y \/ v ∈ Y \/ (26 : Fin 27) ∈ Y) -> u = p \/ v = l := by
  intro u hu v hv hyc
  rcases hyc with h | h | h
  .exact star' u hu v hv (hE u (mem_inter.mpr ⟨hu, h⟩) v hv)
  .exact star' u hu v hv (h9 (hF v (mem_inter.mpr ⟨hv, h⟩) u hu))
  .exact star' u hu v hv (hf h u hu v hv)
 have ha' : pt e.1 ∈ a5 C bit a \/ ln e.2 ∈ a5 C bit a := by
  rcases ha with h | h | h
  .exact inl h
  .exact inr h
  .exact (hA26 h).elim
 have hb' : pt e.1 ∈ a5 C bit b \/ ln e.2 ∈ a5 C bit b := by
  rcases hb with h | h | h
  .exact inl h
  .exact inr h
  .exact (hB26 h).elim
 rcases ha' with haP | haL <;> rcases hb' with hbP | hbL
 .exact (n5 hlp (e7.mp (hAl haP)) (e7.mp (hBp hbP))).elim
 .rcases core (pt e.1) haP (ln e.2) hbL hy with h | h
  .left
   subst h
   exact q5 (mem_inter.mpr ⟨hbL, hBp hbL⟩)
  .right
   subst h
   exact r5 (mem_inter.mpr ⟨haP, hAl haP⟩)
 .have hy' : ln e.2 ∈ Y \/ pt e.1 ∈ Y \/ (26 : Fin 27) ∈ Y := by
   rcases hy with h | h | h
   .exact inr (inl h)
   .exact inl h
   .exact inr (inr h)
  rcases core (ln e.2) haL (pt e.1) hbP hy' with h | h
  .left
   subst h
   exact r5 (mem_inter.mpr ⟨hbP, hBp hbP⟩)
  .right
   subst h
   exact q5 (mem_inter.mpr ⟨haL, hAl haL⟩)
 .exact (n5 hlp (e7.mp (hAl haL)) (e7.mp (hBp hbL))).elim
private lemma B5 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {lo x1 y1 x2 y2 : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (hx1 : OrReaches 27 C x1 lo) (hx2 : OrReaches 27 C x2 lo)
  (hX1 : f4 (a5 C bit x1) (a5 C bit y1)) (hX2 : f4 (a5 C bit x2) (a5 C bit y2))
  (T : Ed -> Prop) (RT : Finset c8) (hRTc : l4 C bit RT)
  (hcT : ∀ e, T e -> e ∈ a8 C bit RT)
  (hnum : RT.card <= 1 \/ (RT.card <= 2 /\ (a5 C bit x1 = ∅ \/ a5 C bit x2 = ∅)) \/
   (RT.card <= 2 /\ (a8 C bit RT).card <= 2)) :
  o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
 classical
 obtain ⟨r1, hr1p, hr1c⟩ := k6 hr hX1
 obtain ⟨r2, hr2p, hr2c⟩ := k6 hr hX2
 have hRT2 : RT.card <= 2 := by
  rcases hnum with h | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
 have mk : ∀ (RX : Finset c8) (F : Finset ℕ), d5 C bit RX ->
   (∀ g ∈ F, I8 C bit g) ->
   (∀ e, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) -> e ∈ a8 C bit RX) ->
   (∀ e, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) -> e ∈ a8 C bit RX) ->
   RX.card + RT.card <= F.card + 2 -> RX.card + RT.card <= 3 ->
   o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
    (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
  intro RX F hRX hF h1 h2 hn hn3
  obtain ⟨c, hc⟩ := hRTc
  refine ⟨RX ∪ RT, F, ⟨c, λ r hr' hn' => (mem_union.mp hr').elim
   (λ h => hRX r h) (λ h => hc r h hn')⟩, λ g hg => inl (hF g hg), ?_,
   inl ⟨?_, ?_⟩⟩
  .rintro e (he | he | he)
   .exact f0 subset_union_left (h1 e he.1 he.2)
   .exact f0 subset_union_left (h2 e he.1 he.2)
   .exact f0 subset_union_right (hcT e he)
  .exact (card_union_le _ _).trans hn
  .have h5 := g5 (C := C) (bit := bit) (R := RX ∪ RT)
   have h6 := card_union_le RX RT
   omega
 have rdr : ∀ {x : ℕ}, OrReaches 27 C x lo -> a5 C bit x ≠ ∅ -> ∃ g, g ∈ g8 C := by
  intro x hx hne
  obtain ⟨j, _, _, _, hxl⟩ := J6 hr hlo hx (nonempty_iff_ne_empty.mpr hne)
  obtain ⟨g, hg, _⟩ := U0 hr hlo e0 x hx hxl
  exact ⟨g, hg⟩
 have pure1 : ∀ r : c8, a5 C bit r.2 ⊆ e8 r.1 -> d5 C bit {r} := by
  intro r hp x hx
  rw [mem_singleton.mp hx]
  exact hp
 have free1 : ∀ g : ℕ, g ∈ g8 C -> ∀ g' ∈ ({g} : Finset ℕ), I8 C bit g' := by
  intro g hg g' hg'
  rw [mem_singleton.mp hg']
  exact inl hg
 by_cases h1 : a5 C bit x1 = ∅
 .by_cases h2 : a5 C bit x2 = ∅
  .exact mk ∅ ∅ (λ r hr' => (notMem_empty r hr').elim)
    (λ g hg => (notMem_empty g hg).elim)
    (λ e he _ => (c7 e (h1 ▸ he)).elim)
    (λ e he _ => (c7 e (h2 ▸ he)).elim)
    (by simp only [card_empty]; omega) (by simp only [card_empty]; omega)
  .obtain ⟨g, hg⟩ := rdr hx2 h2
   exact mk {r2} {g} (pure1 r2 hr2p) (free1 g hg)
    (λ e he _ => (c7 e (h1 ▸ he)).elim)
    (λ e ha hb => g6 r2 (mem_singleton_self _) (hr2c e ha hb))
    (by simp only [card_singleton]; omega) (by simp only [card_singleton]; omega)
 .by_cases h2 : a5 C bit x2 = ∅
  .obtain ⟨g, hg⟩ := rdr hx1 h1
   exact mk {r1} {g} (pure1 r1 hr1p) (free1 g hg)
    (λ e ha hb => g6 r1 (mem_singleton_self _) (hr1c e ha hb))
    (λ e he _ => (c7 e (h2 ▸ he)).elim)
    (by simp only [card_singleton]; omega) (by simp only [card_singleton]; omega)
  .obtain ⟨g, hg⟩ := rdr hx1 h1
   have hc2 : ({r1, r2} : Finset c8).card <= 2 := card_le_two
   by_cases hRT1 : RT.card <= 1
   .exact mk {r1, r2} {g} (i9 hr1p hr2p) (free1 g hg)
     (λ e ha hb => g6 r1 (mem_insert_self _ _) (hr1c e ha hb))
     (λ e ha hb => g6 r2 (mem_insert_of_mem (mem_singleton_self _))
      (hr2c e ha hb))
     (by simp only [card_singleton]; omega) (by omega)
   .have hk : (a8 C bit RT).card <= 2 := by
     rcases hnum with h | ⟨_, h | h⟩ | ⟨_, h⟩
     .exact (hRT1 h).elim
     .exact (h1 h).elim
     .exact (h2 h).elim
     .exact h
    obtain ⟨c, hc⟩ := hRTc
    refine ⟨{r1, r2} ∪ RT, {g}, ⟨c, λ r hr' hn' => (mem_union.mp hr').elim
     (λ h => i9 hr1p hr2p r h) (λ h => hc r h hn')⟩,
     λ g' hg' => inl (free1 g hg g' hg'), ?_, inr (inl ⟨?_, ?_⟩)⟩
    .rintro e (he | he | he)
     .exact f0 subset_union_left
       (g6 r1 (mem_insert_self _ _) (hr1c e he.1 he.2))
     .exact f0 subset_union_left
       (g6 r2 (mem_insert_of_mem (mem_singleton_self _))
        (hr2c e he.1 he.2))
     .exact f0 subset_union_right (hcT e he)
    .have h5 := card_union_le ({r1, r2} : Finset c8) RT
     rw [card_singleton]
     omega
    .rw [f3]
     have h5 := card_union_le (a8 C bit {r1, r2}) (a8 C bit RT)
     have h6 := g5 (C := C) (bit := bit) (R := {r1, r2})
     omega
private lemma Z5 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C) {lo x y : ℕ}
  {p : Fin 27}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (hx : OrReaches 27 C x lo) (hpY : p ∈ a5 C bit y)
  (hX : f4 (a5 C bit x) (a5 C bit y)) (hn : (a5 C bit x).Nonempty) :
  ∃ (r : c8) (g : ℕ), a5 C bit r.2 ⊆ e8 r.1 /\
   (∀ e : Ed, a6 e (a5 C bit x) -> a6 e (a5 C bit y) ->
    e ∈ d0 r.1 (b7 C bit r.1 r.2)) /\
   I8 C bit g /\ a5 C bit (27 + g) ⊆ a5 C bit x /\
   (((a5 C bit (27 + g)).Nonempty /\
     ∀ w' : ℕ, (a8 C bit {r, (p, w')}).card <= 7) \/ r.1 = p) := by
 classical
 obtain ⟨j, hj, hxj, hjo, hxl⟩ := J6 hr hlo hx hn
 obtain ⟨q, hq⟩ := hn
 by_cases hc : (a5 C bit x).card <= 1
 .have heq := c6 hq hc
  subst hxj
  exact ⟨(q, y), j, g7 hX hq,
   λ e ha hb => c9 heq hX (Finset.Subset.refl _) ⟨ha, hb⟩,
   inr ⟨hj, hjo, ⟨q, hq⟩, hc⟩, Finset.Subset.refl _,
   inl ⟨⟨q, hq⟩, λ w' => Z4 (hX q hq p hpY) hpY⟩⟩
 .have hy1 : (a5 C bit y).card <= 1 := f9 hX.symm (by omega)
  have heq := c6 hpY hy1
  obtain ⟨g, hg, hxg⟩ := U0 hr hlo e0 x hx hxl
  exact ⟨(p, x), g, g7 hX.symm hpY,
   λ e ha hb => d4 heq hX (Finset.Subset.refl _) ⟨ha, hb⟩,
   inl hg, j9 hr hxg, inr rfl⟩
private lemma U1 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  {lo a b x1 y1 x2 y2 : ℕ} {p l : Fin 27}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (hx1 : OrReaches 27 C x1 lo) (hx2 : OrReaches 27 C x2 lo)
  (hpA : p ∈ a5 C bit a) (hAl : a5 C bit a ⊆ e8 l) (hBp : a5 C bit b ⊆ e8 p)
  (hpY : p ∈ a5 C bit y1) (hlY : l ∈ a5 C bit y2)
  (hX1 : f4 (a5 C bit x1) (a5 C bit y1)) (hX2 : f4 (a5 C bit x2) (a5 C bit y2))
  (hn1 : (a5 C bit x1).Nonempty) (hn2 : (a5 C bit x2).Nonempty)
  (T : Ed -> Prop)
  (hcT : ∀ e : Ed, T e -> e ∈ d0 p (b7 C bit p b) \/ e ∈ d0 l (b7 C bit l a)) :
  o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
 classical
 have hlp : e9 l p := e7.mp (hAl hpA)
 obtain ⟨r1, g1, hr1p, hr1c, hg1, hs1, hfl1⟩ := Z5 hr hlo e0 hx1 hpY hX1 hn1
 obtain ⟨r2, g2, hr2p, hr2c, hg2, hs2, hfl2⟩ := Z5 hr hlo e0 hx2 hlY hX2 hn2
 have hdisj : ∀ z, z ∈ a5 C bit x1 -> z ∈ a5 C bit x2 -> False := by
  intro z h1 h2
  exact n5 (hX1 z h1 p hpY) (hX2 z h2 l hlY) (h9 hlp)
 have same : ∀ (r : c8) (c : Fin 27) (w : ℕ), r.1 = c ->
   (a8 C bit {r, (c, w)}).card <= 4 := by
  intro r c w h
  apply l9 (c := c)
  intro r' hr'
  rcases mem_insert.mp hr' with h' | h'
  .rw [h']
   exact h
  .rw [mem_singleton.mp h']
 have hk1 : (a8 C bit {r1, (p, b)}).card <= 7 := by
  rcases hfl1 with ⟨_, h⟩ | h
  .exact h b
  .exact (same r1 p b h).trans (by decide)
 have hk2 : (a8 C bit {r2, (l, a)}).card <= 7 := by
  rcases hfl2 with ⟨_, h⟩ | h
  .exact h a
  .exact (same r2 l a h).trans (by decide)
 have hRp : d5 C bit ({r1, (p, b)} ∪ {r2, (l, a)}) := by
  intro r hr'
  rcases mem_union.mp hr' with h | h
  .exact i9 (p := r1) (q := (p, b)) hr1p hBp r h
  .exact i9 (p := r2) (q := (l, a)) hr2p hAl r h
 have hRc : (({r1, (p, b)} : Finset c8) ∪ {r2, (l, a)}).card <= 4 :=
  (card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two)
 have hcov : ∀ e, ((a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) ->
   e ∈ a8 C bit ({r1, (p, b)} ∪ {r2, (l, a)}) := by
  rintro e (he | he | he)
  .exact g6 r1 (mem_union_left _ (mem_insert_self _ _))
    (hr1c e he.1 he.2)
  .exact g6 r2 (mem_union_right _ (mem_insert_self _ _))
    (hr2c e he.1 he.2)
  .rcases hcT e he with h | h
   .exact g6 (p, b) (mem_union_left _
     (mem_insert_of_mem (mem_singleton_self _))) h
   .exact g6 (l, a) (mem_union_right _
     (mem_insert_of_mem (mem_singleton_self _))) h
 have hkR : (a8 C bit ({r1, (p, b)} ∪ {r2, (l, a)})).card <=
   (a8 C bit {r1, (p, b)}).card + (a8 C bit {r2, (l, a)}).card := by
  rw [f3]
  exact card_union_le _ _
 by_cases hg : g1 = g2
 .have hc1 : r1.1 = p := by
   rcases hfl1 with ⟨⟨z, hz⟩, _⟩ | h
   .exact (hdisj z (hs1 hz) (hs2 (by rw [<- hg]; exact hz))).elim
   .exact h
  have hc2 : r2.1 = l := by
   rcases hfl2 with ⟨⟨z, hz⟩, _⟩ | h
   .exact (hdisj z (hs1 (by rw [hg]; exact hz)) (hs2 hz)).elim
   .exact h
  have hk1' := same r1 p b hc1
  have hk2' := same r2 l a hc2
  refine ⟨_, {g1}, i7 hRp, ?_, hcov, inr (inl ⟨?_, ?_⟩)⟩
  .intro g hg'
   rw [mem_singleton.mp hg']
   exact inl hg1
  .rw [card_singleton]
   omega
  .omega
 .refine ⟨_, {g1, g2}, i7 hRp, ?_, hcov, inl ⟨?_, ?_⟩⟩
  .intro g hg'
   rcases mem_insert.mp hg' with h | h
   .rw [h]
    exact inl hg1
   .rw [mem_singleton.mp h]
    exact inl hg2
  .rw [card_pair hg]
   omega
  .omega
private lemma J8 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  {lo x1 y1 x2 y2 w : ℕ} {W : Finset (Fin 27)}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (hx1 : OrReaches 27 C x1 lo) (hx2 : OrReaches 27 C x2 lo)
  (hX1 : f4 (a5 C bit x1) (a5 C bit y1)) (hX2 : f4 (a5 C bit x2) (a5 C bit y2))
  (hWw : W ⊆ a5 C bit w)
  (hW1 : f4 W (a5 C bit y1)) (hW2 : f4 W (a5 C bit y2))
  (T : Ed -> Prop)
  (hT : ∀ e, T e -> (a6 e W /\ a6 e (a5 C bit y1)) \/
   (a6 e W /\ a6 e (a5 C bit y2))) :
  o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
 classical
 by_cases hWn : W.Nonempty
 swap
 .have hW0 := not_nonempty_iff_eq_empty.mp hWn
  refine B5 hr hlo e0 hx1 hx2 hX1 hX2 T ∅
   (i7 (λ r hr' => (notMem_empty r hr').elim)) ?_ (inl (by simp))
  intro e he
  rcases hT e he with h | h
  .exact (c7 e (hW0 ▸ h.1)).elim
  .exact (c7 e (hW0 ▸ h.1)).elim
 obtain ⟨u, hu⟩ := hWn
 have pureY1 : a5 C bit y1 ⊆ e8 u := g7 hW1 hu
 have pureY2 : a5 C bit y2 ⊆ e8 u := g7 hW2 hu
 have hRTp : d5 C bit {(u, y1), (u, y2)} :=
  i9 (p := (u, y1)) (q := (u, y2)) pureY1 pureY2
 have hRT4 : (a8 C bit {(u, y1), (u, y2)}).card <= 4 := by
  apply l9 (c := u)
  intro r hr'
  rcases mem_insert.mp hr' with h | h
  .rw [h]
  .rw [mem_singleton.mp h]
 have m1 : (u, y1) ∈ ({(u, y1), (u, y2)} : Finset c8) := mem_insert_self _ _
 have m2 : (u, y2) ∈ ({(u, y1), (u, y2)} : Finset c8) :=
  mem_insert_of_mem (mem_singleton_self _)
 have covT : W = {u} -> ∀ e, T e -> e ∈ a8 C bit {(u, y1), (u, y2)} := by
  intro hWu e he
  rcases hT e he with h | h
  .exact g6 (u, y1) m1
    (c9 hWu hW1 (Finset.Subset.refl _) ⟨h.1, h.2⟩)
  .exact g6 (u, y2) m2
    (c9 hWu hW2 (Finset.Subset.refl _) ⟨h.1, h.2⟩)
 have big : ∀ (x y : ℕ), f4 (a5 C bit x) (a5 C bit y) -> f4 W (a5 C bit y) ->
   1 < (a5 C bit y).card -> a5 C bit x ⊆ W := by
  intro x y hX hW hy q hq
  obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp hy
  have h1 : q ∈ e8 s ∩ e8 t := mem_inter.mpr
   ⟨e7.mpr (h9 (hX q hq s hs)), e7.mpr (h9 (hX q hq t ht))⟩
  have h2 : u ∈ e8 s ∩ e8 t := mem_inter.mpr
   ⟨e7.mpr (h9 (hW u hu s hs)), e7.mpr (h9 (hW u hu t ht))⟩
  rw [card_le_one.mp (m5 s t hst) q h1 u h2]
  exact hu
 have fin3 : ∀ r : c8, a5 C bit r.2 ⊆ e8 r.1 -> W = {u} ->
   (∀ e, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) ->
    e ∈ a8 C bit ({(u, y1), (u, y2)} ∪ {r})) ->
   (∀ e, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
    e ∈ a8 C bit ({(u, y1), (u, y2)} ∪ {r})) ->
   o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
    (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
  intro r hrp hWu c1 c2
  refine ⟨{(u, y1), (u, y2)} ∪ {r}, ∅, i7 ?_,
   λ g hg => (notMem_empty g hg).elim, ?_, inr (inl ⟨?_, ?_⟩)⟩
  .intro r' hr'
   rcases mem_union.mp hr' with h | h
   .exact hRTp r' h
   .rw [mem_singleton.mp h]
    exact hrp
  .rintro e (he | he | he)
   .exact c1 e he.1 he.2
   .exact c2 e he.1 he.2
   .exact f0 subset_union_left (covT hWu e he)
  .have h5 := card_union_le ({(u, y1), (u, y2)} : Finset c8) {r}
   have h6 : ({(u, y1), (u, y2)} : Finset c8).card <= 2 := card_le_two
   simp only [card_singleton, card_empty] at h5 ⊢
   omega
  .rw [f3]
   have h5 := card_union_le (a8 C bit {(u, y1), (u, y2)}) (a8 C bit {r})
   have h6 := g5 (C := C) (bit := bit) (R := {r})
   simp only [card_singleton] at h6
   omega
 by_cases hb1 : 1 < (a5 C bit y1).card
 .have hWu : W = {u} := c6 hu (f9 hW1 hb1)
  have cX1 : ∀ e, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) ->
    e ∈ a8 C bit {(u, y1), (u, y2)} := λ e ha hb =>
   g6 (u, y1) m1 (c9 hWu hW1 (Finset.Subset.refl _)
    ⟨p5 (big x1 y1 hX1 hW1 hb1) ha, hb⟩)
  by_cases hb2 : 1 < (a5 C bit y2).card
  .have cX2 : ∀ e, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
     e ∈ a8 C bit {(u, y1), (u, y2)} := λ e ha hb =>
    g6 (u, y2) m2 (c9 hWu hW2 (Finset.Subset.refl _)
     ⟨p5 (big x2 y2 hX2 hW2 hb2) ha, hb⟩)
   refine ⟨{(u, y1), (u, y2)}, ∅, i7 hRTp,
    λ g hg => (notMem_empty g hg).elim, ?_, inl ⟨?_, ?_⟩⟩
   .rintro e (he | he | he)
    .exact cX1 e he.1 he.2
    .exact cX2 e he.1 he.2
    .exact covT hWu e he
   .exact card_le_two.trans (by simp)
   .omega
  .obtain ⟨r2, hr2p, hr2c⟩ := k6 hr hX2
   exact fin3 r2 hr2p hWu
    (λ e ha hb => f0 subset_union_left (cX1 e ha hb))
    (λ e ha hb => g6 r2 (mem_union_right _ (mem_singleton_self _))
     (hr2c e ha hb))
 .by_cases hb2 : 1 < (a5 C bit y2).card
  .have hWu : W = {u} := c6 hu (f9 hW2 hb2)
   have cX2 : ∀ e, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
     e ∈ a8 C bit {(u, y1), (u, y2)} := λ e ha hb =>
    g6 (u, y2) m2 (c9 hWu hW2 (Finset.Subset.refl _)
     ⟨p5 (big x2 y2 hX2 hW2 hb2) ha, hb⟩)
   obtain ⟨r1, hr1p, hr1c⟩ := k6 hr hX1
   exact fin3 r1 hr1p hWu
    (λ e ha hb => g6 r1 (mem_union_right _ (mem_singleton_self _))
     (hr1c e ha hb))
    (λ e ha hb => f0 subset_union_left (cX2 e ha hb))
  .have hy1 : (a5 C bit y1).card <= 1 := by omega
   have hy2 : (a5 C bit y2).card <= 1 := by omega
   have sc : ∀ (U : Finset (Fin 27)) (w' y : ℕ) (c : Fin 27), a5 C bit y ⊆ {c} ->
     f4 U (a5 C bit y) -> U ⊆ a5 C bit w' ->
     ∀ e : Ed, a6 e U -> a6 e (a5 C bit y) ->
      e ∈ d0 c (b7 C bit c w') := by
    intro U w' y c hsub hrect hs e hu' hy
    rcases subset_singleton_iff.mp hsub with h0 | h1
    .exact (c7 e (h0 ▸ hy)).elim
    .exact d4 h1 hrect hs ⟨hu', hy⟩
   have one_centre : ∀ c : Fin 27, a5 C bit y1 ⊆ {c} -> a5 C bit y2 ⊆ {c} ->
     o8 C bit (λ e =>
      (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
      (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/ T e) := by
    intro c h1 h2
    have hsame : ∀ r ∈ ({(c, x1), (c, x2), (c, w)} : Finset c8), r.1 = c := by
     intro r hr'
     simp only [mem_insert, mem_singleton] at hr'
     rcases hr' with h | h | h <;> rw [h]
    refine ⟨{(c, x1), (c, x2), (c, w)}, ∅, ⟨c, λ r hr' hn => (hn (hsame r hr')).elim⟩,
     λ g hg => (notMem_empty g hg).elim, ?_, inr (inl ⟨?_, ?_⟩)⟩
    .rintro e (he | he | he)
     .exact g6 (c, x1) (by simp)
       (sc _ x1 y1 c h1 hX1 (Finset.Subset.refl _) e he.1 he.2)
     .exact g6 (c, x2) (by simp)
       (sc _ x2 y2 c h2 hX2 (Finset.Subset.refl _) e he.1 he.2)
     .rcases hT e he with h | h
      .exact g6 (c, w) (by simp) (sc W w y1 c h1 hW1 hWw e h.1 h.2)
      .exact g6 (c, w) (by simp) (sc W w y2 c h2 hW2 hWw e h.1 h.2)
    .exact card_le_three.trans (by simp)
    .exact (l9 hsame).trans (by decide)
   rcases eq_empty_or_nonempty (a5 C bit y1) with h1e | ⟨c1, hc1⟩
   .rcases eq_empty_or_nonempty (a5 C bit y2) with h2e | ⟨c2, hc2⟩
    .exact one_centre 0 (by rw [h1e]; exact empty_subset _)
      (by rw [h2e]; exact empty_subset _)
    .exact one_centre c2 (by rw [h1e]; exact empty_subset _)
      (Finset.subset_of_eq (c6 hc2 hy2))
   .have hY1 := c6 hc1 hy1
    rcases eq_empty_or_nonempty (a5 C bit y2) with h2e | ⟨c2, hc2⟩
    .exact one_centre c1 (Finset.subset_of_eq hY1)
      (by rw [h2e]; exact empty_subset _)
    .have hY2 := c6 hc2 hy2
     by_cases hcc : c1 = c2
     .exact one_centre c1 (Finset.subset_of_eq hY1)
       (by rw [hcc]; exact Finset.subset_of_eq hY2)
     .have hWu : W = {u} := by
       apply c6 hu
       have hsub : W ⊆ e8 c1 ∩ e8 c2 := λ z hz => mem_inter.mpr
        ⟨e7.mpr (h9 (hW1 z hz c1 hc1)),
         e7.mpr (h9 (hW2 z hz c2 hc2))⟩
       exact (card_le_card hsub).trans (m5 c1 c2 hcc)
      have hk : (a8 C bit {(u, y1), (u, y2)}).card <= 2 := by
       rw [j4, e6]
       show (d0 u (b7 C bit u y1) ∪ d0 u (b7 C bit u y2)).card <= 2
       have s1 : (d0 u (b7 C bit u y1)).card <= 1 := card_image_le.trans
        ((card_le_card inter_subset_left).trans hy1)
       have s2 : (d0 u (b7 C bit u y2)).card <= 1 := card_image_le.trans
        ((card_le_card inter_subset_left).trans hy2)
       exact (card_union_le _ _).trans (by omega)
      exact B5 hr hlo e0 hx1 hx2 hX1 hX2 T {(u, y1), (u, y2)}
       (i7 hRTp) (covT hWu) (inr (inr ⟨card_le_two, hk⟩))
private lemma Z6 {C : Circuit} {bit : Bool} (hr : ReadsBack 27 C)
  {lo a b x1 y1 x2 y2 : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (hx1 : OrReaches 27 C x1 lo) (hx2 : OrReaches 27 C x2 lo)
  (hX1 : f4 (a5 C bit x1) (a5 C bit y1)) (hX2 : f4 (a5 C bit x2) (a5 C bit y2))
  (hE1 : f4 (a5 C bit a ∩ a5 C bit y1) (a5 C bit b))
  (hE2 : f4 (a5 C bit a ∩ a5 C bit y2) (a5 C bit b))
  (hD1 : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y1))
  (hD2 : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y2))
  (hfA : (26 : Fin 27) ∉ a5 C bit a) (hfB : (26 : Fin 27) ∉ a5 C bit b)
  (hfY1 : (26 : Fin 27) ∉ a5 C bit y1) (hfY2 : (26 : Fin 27) ∉ a5 C bit y2)
  (hBY : ¬ (a5 C bit b ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty) :
  o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
   (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
    (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) \/
  ((a5 C bit a ∩ a5 C bit b).Nonempty /\
   (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty /\
   1 < (a5 C bit b).card) := by
 classical
 have split : ∀ e : Ed, (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
   (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2))) ->
   ((a6 e (a5 C bit a ∩ a5 C bit b) /\ a6 e (a5 C bit y1)) \/
    (a6 e (a5 C bit a ∩ a5 C bit b) /\ a6 e (a5 C bit y2))) \/
   (a6 e (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)) /\
    a6 e (a5 C bit b)) := by
  rintro e ⟨ha, hb, hy | hy⟩
  .rcases n9 hfA hfB hfY1 ha hb hy with h | h | h
   .exact inl (inl h)
   .exact inr ⟨p5 (inter_subset_inter_left subset_union_left) h.1,
     h.2⟩
   .exact (hBY (w9 (p5
     (inter_subset_inter_left subset_union_left) h.1))).elim
  .rcases n9 hfA hfB hfY2 ha hb hy with h | h | h
   .exact inl (inr h)
   .exact inr ⟨p5 (inter_subset_inter_left subset_union_right) h.1,
     h.2⟩
   .exact (hBY (w9 (p5
     (inter_subset_inter_left subset_union_right) h.1))).elim
 by_cases hABn : (a5 C bit a ∩ a5 C bit b).Nonempty
 .by_cases hAYn : (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty
  .by_cases hB1 : 1 < (a5 C bit b).card
   .exact inr ⟨hABn, hAYn, hB1⟩
   .left
    obtain ⟨u, hu⟩ := hABn
    have hBle : (a5 C bit b).card <= 1 := by omega
    have hsub : a5 C bit b ⊆ a5 C bit a ∩ a5 C bit b := by
     intro z hz
     rw [card_le_one.mp hBle z hz u (mem_inter.mp hu).2]
     exact hu
    refine J8 hr hlo e0 hx1 hx2 hX1 hX2 (W := a5 C bit a ∩ a5 C bit b)
     (w := a) inter_subset_left hD1 hD2 _ ?_
    intro e he
    exact he.2.2.elim (λ hy => inl ⟨p5 hsub he.2.1, hy⟩)
     (λ hy => inr ⟨p5 hsub he.2.1, hy⟩)
  .left
   refine J8 hr hlo e0 hx1 hx2 hX1 hX2 (W := a5 C bit a ∩ a5 C bit b)
    (w := a) inter_subset_left hD1 hD2 _ ?_
   intro e he
   rcases split e he with h | h
   .exact h
   .exact (hAYn (w9 h.1)).elim
 .left
  have hErect : f4 (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)) (a5 C bit b) := by
   intro z hz v hv
   rcases mem_union.mp (mem_inter.mp hz).2 with h | h
   .exact hE1 z (mem_inter.mpr ⟨(mem_inter.mp hz).1, h⟩) v hv
   .exact hE2 z (mem_inter.mpr ⟨(mem_inter.mp hz).1, h⟩) v hv
  obtain ⟨r, hrc⟩ := W7 (C := C) (bit := bit) (u := a) (v := b)
   inter_subset_left (Finset.Subset.refl _) hErect
  refine B5 hr hlo e0 hx1 hx2 hX1 hX2 _ {r} (p9 C bit r) ?_
   (inl (by simp))
  intro e he
  rw [e6]
  rcases split e he with (h | h) | h
  .exact (hABn (w9 h.1)).elim
  .exact (hABn (w9 h.1)).elim
  .exact hrc e h.1 h.2
private lemma Q4 {C : Circuit} (hr : ReadsBack 27 C) {lo : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo) :
  ∀ w : ℕ, OrReaches 27 C w lo -> w ≠ 27 + lo ->
   ∃ g, g ∈ g8 C /\ lo < g := by
 classical
 intro w
 induction w using Nat.strong_induction_on with
 | ind w ih =>
  intro hw hne
  obtain ⟨j, hj, hwj, hcase⟩ := (f5 hr w lo).mp hw
  rcases hcase with h | ⟨ho, u, hu, hur⟩
  .exact (hne (by rw [hwj, h])).elim
  .have hult := hr j hj u hu
   by_cases hul : u = 27 + lo
   .refine ⟨j, ?_, by omega⟩
    rw [hul] at hu
    exact mem_filter.mpr ⟨mem_range.mpr hj, ho, lo, hlo, hu, e0⟩
   .exact ih u (by omega) hur hul
private lemma V8 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {lo a b x1 y1 x2 y2 : ℕ}
  (hlo : (gateAt C lo).op = .and) (e0 : ¬ OrReaches 27 C C.output lo)
  (ha : a ∈ (gateAt C lo).inputs)
  (hx1 : OrReaches 27 C x1 lo) (hx2 : OrReaches 27 C x2 lo)
  (hX1 : f4 (a5 C bit x1) (a5 C bit y1)) (hX2 : f4 (a5 C bit x2) (a5 C bit y2))
  (hE1 : f4 (a5 C bit a ∩ a5 C bit y1) (a5 C bit b))
  (hE2 : f4 (a5 C bit a ∩ a5 C bit y2) (a5 C bit b))
  (hD1 : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y1))
  (hD2 : f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y2))
  (hfA : (26 : Fin 27) ∉ a5 C bit a) (hfB : (26 : Fin 27) ∉ a5 C bit b)
  (hfY1 : (26 : Fin 27) ∉ a5 C bit y1) (hfY2 : (26 : Fin 27) ∉ a5 C bit y2)
  (hBY : ¬ (a5 C bit b ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty)
  (hABn : (a5 C bit a ∩ a5 C bit b).Nonempty)
  (hAYn : (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty)
  (hB1 : 1 < (a5 C bit b).card) :
  o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
   (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
   (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
    (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) := by
 classical
 obtain ⟨u, hu⟩ := hABn
 obtain ⟨p, hp⟩ := hAYn
 have huA := (mem_inter.mp hu).1
 have huB := (mem_inter.mp hu).2
 have hpA := (mem_inter.mp hp).1
 have hpY := (mem_inter.mp hp).2
 have hErect : f4 (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)) (a5 C bit b) := by
  intro z hz v hv
  rcases mem_union.mp (mem_inter.mp hz).2 with h | h
  .exact hE1 z (mem_inter.mpr ⟨(mem_inter.mp hz).1, h⟩) v hv
  .exact hE2 z (mem_inter.mpr ⟨(mem_inter.mp hz).1, h⟩) v hv
 have hAYp : a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2) = {p} :=
  c6 hp (f9 hErect hB1)
 have hBp : a5 C bit b ⊆ e8 p := g7 hErect hp
 have hpu : e9 p u := e7.mp (hBp huB)
 obtain ⟨ja, hja, hjaI⟩ := t8 hm hr hpA huA hpu
 have halt := hr lo (e5 hlo) a ha
 have split : ∀ e : Ed, (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
   (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2))) ->
   ((a6 e (a5 C bit a ∩ a5 C bit b) /\ a6 e (a5 C bit y1)) \/
    (a6 e (a5 C bit a ∩ a5 C bit b) /\ a6 e (a5 C bit y2))) \/
   (a6 e (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)) /\
    a6 e (a5 C bit b)) := by
  rintro e ⟨ha', hb', hy | hy⟩
  .rcases n9 hfA hfB hfY1 ha' hb' hy with h | h | h
   .exact inl (inl h)
   .exact inr ⟨p5 (inter_subset_inter_left subset_union_left) h.1,
     h.2⟩
   .exact (hBY (w9 (p5
     (inter_subset_inter_left subset_union_left) h.1))).elim
  .rcases n9 hfA hfB hfY2 ha' hb' hy with h | h | h
   .exact inl (inr h)
   .exact inr ⟨p5 (inter_subset_inter_left subset_union_right) h.1,
     h.2⟩
   .exact (hBY (w9 (p5
     (inter_subset_inter_left subset_union_right) h.1))).elim
 have cP : ∀ e : Ed, a6 e (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)) ->
   a6 e (a5 C bit b) -> e ∈ d0 p (b7 C bit p b) :=
  λ e h1 h2 => c9 hAYp hErect (Finset.Subset.refl _) ⟨h1, h2⟩
 by_cases hone : a5 C bit y1 ⊆ {p} /\ a5 C bit y2 ⊆ {p}
 .have sc : ∀ (y : ℕ), a5 C bit y ⊆ {p} ->
    f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) ->
    ∀ e : Ed, a6 e (a5 C bit a ∩ a5 C bit b) -> a6 e (a5 C bit y) ->
     e ∈ d0 p (b7 C bit p b) := by
   intro y hsub hrect e hu' hy
   rcases subset_singleton_iff.mp hsub with h0 | h1
   .exact (c7 e (h0 ▸ hy)).elim
   .exact d4 h1 hrect inter_subset_right ⟨hu', hy⟩
  refine B5 hr hlo e0 hx1 hx2 hX1 hX2 _ {(p, b)} (p9 C bit (p, b)) ?_
   (inl (by simp))
  intro e he
  rw [e6]
  rcases split e he with (h | h) | h
  .exact sc y1 hone.1 hD1 e h.1 h.2
  .exact sc y2 hone.2 hD2 e h.1 h.2
  .exact cP e h.1 h.2
 .have hWu : a5 C bit a ∩ a5 C bit b = {u} := by
   have key : ∀ (y : ℕ) (y' : Fin 27),
     f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) -> y' ∈ a5 C bit y ->
     y' ≠ p -> a5 C bit a ∩ a5 C bit b = {u} := by
    intro y y' hD hy' hne
    apply c6 hu
    have hsub : a5 C bit a ∩ a5 C bit b ⊆ e8 p ∩ e8 y' := λ z hz =>
     mem_inter.mpr ⟨hBp (mem_inter.mp hz).2,
      e7.mpr (h9 (hD z hz y' hy'))⟩
    exact (card_le_card hsub).trans (m5 p y' (Ne.symm hne))
   by_cases h1 : a5 C bit y1 ⊆ {p}
   .have h2 : ¬ a5 C bit y2 ⊆ {p} := λ h => hone ⟨h1, h⟩
    obtain ⟨y', hy', hn⟩ := not_subset.mp h2
    exact key y2 y' hD2 hy' (λ h => hn (mem_singleton.mpr h))
   .obtain ⟨y', hy', hn⟩ := not_subset.mp h1
    exact key y1 y' hD1 hy' (λ h => hn (mem_singleton.mpr h))
  have pureY1 : a5 C bit y1 ⊆ e8 u := g7 hD1 hu
  have pureY2 : a5 C bit y2 ⊆ e8 u := g7 hD2 hu
  have hUp : d5 C bit {(u, y1), (u, y2)} :=
   i9 (p := (u, y1)) (q := (u, y2)) pureY1 pureY2
  have hU4 : (a8 C bit {(u, y1), (u, y2)}).card <= 4 := by
   apply l9 (c := u)
   intro r hr'
   rcases mem_insert.mp hr' with h | h
   .rw [h]
   .rw [mem_singleton.mp h]
  have m1 : (u, y1) ∈ ({(u, y1), (u, y2)} : Finset c8) := mem_insert_self _ _
  have m2 : (u, y2) ∈ ({(u, y1), (u, y2)} : Finset c8) :=
   mem_insert_of_mem (mem_singleton_self _)
  have hP4 : (a8 C bit {(p, b)}).card <= 4 :=
   (g5 (C := C) (bit := bit) (R := {(p, b)})).trans (by simp)
  have cU1 : ∀ e : Ed, a6 e (a5 C bit a ∩ a5 C bit b) ->
    a6 e (a5 C bit y1) -> e ∈ d0 u (b7 C bit u y1) := λ e h1 h2 =>
   c9 hWu hD1 (Finset.Subset.refl _) ⟨h1, h2⟩
  have cU2 : ∀ e : Ed, a6 e (a5 C bit a ∩ a5 C bit b) ->
    a6 e (a5 C bit y2) -> e ∈ d0 u (b7 C bit u y2) := λ e h1 h2 =>
   c9 hWu hD2 (Finset.Subset.refl _) ⟨h1, h2⟩
  obtain ⟨R0, hR0⟩ : ∃ R0 : Finset c8, R0 = {(u, y1), (u, y2)} ∪ {(p, b)} := ⟨_, rfl⟩
  have mU : ({(u, y1), (u, y2)} : Finset c8) ⊆ R0 := by
   rw [hR0]
   exact subset_union_left
  have mP : (p, b) ∈ R0 := by
   rw [hR0]
   exact mem_union_right _ (mem_singleton_self _)
  have hR0p : d5 C bit R0 := by
   intro r hr'
   rw [hR0] at hr'
   rcases mem_union.mp hr' with h | h
   .exact hUp r h
   .rw [mem_singleton.mp h]
    exact hBp
  have covT : ∀ e : Ed, (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
    (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2))) ->
    e ∈ a8 C bit R0 := by
   intro e he
   rcases split e he with (h | h) | h
   .exact g6 (u, y1) (mU m1) (cU1 e h.1 h.2)
   .exact g6 (u, y2) (mU m2) (cU2 e h.1 h.2)
   .exact g6 (p, b) mP (cP e h.1 h.2)
  have hR0c : R0.card <= 3 := by
   rw [hR0]
   have h5 := card_union_le ({(u, y1), (u, y2)} : Finset c8) {(p, b)}
   have h6 : ({(u, y1), (u, y2)} : Finset c8).card <= 2 := card_le_two
   simp only [card_singleton] at h5
   omega
  have hR0k : (a8 C bit R0).card <= 8 := by
   rw [hR0, f3]
   have h5 := card_union_le (a8 C bit {(u, y1), (u, y2)})
    (a8 C bit {(p, b)})
   omega
  have big : ∀ (x y : ℕ), f4 (a5 C bit x) (a5 C bit y) ->
    f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) ->
    1 < (a5 C bit y).card -> a5 C bit x ⊆ a5 C bit a ∩ a5 C bit b := by
   intro x y hX hW hy q hq
   obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp hy
   have h1 : q ∈ e8 s ∩ e8 t := mem_inter.mpr
    ⟨e7.mpr (h9 (hX q hq s hs)), e7.mpr (h9 (hX q hq t ht))⟩
   have h2 : u ∈ e8 s ∩ e8 t := mem_inter.mpr
    ⟨e7.mpr (h9 (hW u hu s hs)), e7.mpr (h9 (hW u hu t ht))⟩
   rw [card_le_one.mp (m5 s t hst) q h1 u h2]
   exact hu
  have side : ∀ (x y : ℕ), (u, y) ∈ ({(u, y1), (u, y2)} : Finset c8) ->
    f4 (a5 C bit x) (a5 C bit y) ->
    f4 (a5 C bit a ∩ a5 C bit b) (a5 C bit y) ->
    (∀ e : Ed, a6 e (a5 C bit x) -> a6 e (a5 C bit y) ->
     e ∈ a8 C bit R0) \/
    ((a5 C bit y).card <= 1 /\ (a5 C bit x).Nonempty) := by
   intro x y hmem hX hD
   by_cases hb : 1 < (a5 C bit y).card
   .left
    intro e ha' hb'
    exact g6 (u, y) (mU hmem) (c9 hWu hD (Finset.Subset.refl _)
     ⟨p5 (big x y hX hD hb) ha', hb'⟩)
   .by_cases hn : (a5 C bit x).Nonempty
    .exact inr ⟨by omega, hn⟩
    .left
     intro e ha' _
     exact (c7 e (not_nonempty_iff_eq_empty.mp hn ▸ ha')).elim
  have plan0 : (∀ e : Ed, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) ->
     e ∈ a8 C bit R0) ->
    (∀ e : Ed, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
     e ∈ a8 C bit R0) ->
    o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
     (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
     (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
      (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) := by
   intro c1 c2
   refine ⟨R0, {ja}, i7 hR0p, ?_, ?_, inl ⟨?_, ?_⟩⟩
   .intro g hg
    rw [mem_singleton.mp hg]
    exact inr ⟨hR0p, hjaI⟩
   .rintro e (he | he | he)
    .exact c1 e he.1 he.2
    .exact c2 e he.1 he.2
    .exact covT e he
   .rw [card_singleton]
    omega
   .omega
  have plan1 : ∀ (x : ℕ) (r : c8), OrReaches 27 C x lo -> (a5 C bit x).Nonempty ->
    a5 C bit r.2 ⊆ e8 r.1 ->
    (∀ e : Ed, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) ->
     e ∈ a8 C bit (R0 ∪ {r})) ->
    (∀ e : Ed, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
     e ∈ a8 C bit (R0 ∪ {r})) ->
    o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
     (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
     (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
      (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) := by
   intro x r hx hn hrp c1 c2
   obtain ⟨j, _, _, _, hxl⟩ := J6 hr hlo hx hn
   obtain ⟨g, hg, hlg⟩ := Q4 hr hlo e0 x hx hxl
   have hne : ja ≠ g := by omega
   have hRp : d5 C bit (R0 ∪ {r}) := by
    intro r' hr'
    rcases mem_union.mp hr' with h | h
    .exact hR0p r' h
    .rw [mem_singleton.mp h]
     exact hrp
   refine ⟨R0 ∪ {r}, {ja, g}, i7 hRp, ?_, ?_, inl ⟨?_, ?_⟩⟩
   .intro g' hg'
    rcases mem_insert.mp hg' with h | h
    .rw [h]
     exact inr ⟨hRp, hjaI⟩
    .rw [mem_singleton.mp h]
     exact inl (inl hg)
   .rintro e (he | he | he)
    .exact c1 e he.1 he.2
    .exact c2 e he.1 he.2
    .exact f0 subset_union_left (covT e he)
   .have h5 := card_union_le R0 {r}
    rw [card_pair hne]
    simp only [card_singleton] at h5
    omega
   .rw [f3]
    have h5 := card_union_le (a8 C bit R0) (a8 C bit {r})
    have h6 := g5 (C := C) (bit := bit) (R := {r})
    simp only [card_singleton] at h6
    omega
  have plan2 : ∀ (xa : ℕ) (rb : c8), OrReaches 27 C xa lo -> (a5 C bit xa).Nonempty ->
    (a5 C bit y1).card <= 1 -> (a5 C bit y2).card <= 1 ->
    a5 C bit rb.2 ⊆ e8 rb.1 -> a5 C bit xa ⊆ e8 p ->
    (∀ e : Ed, a6 e (a5 C bit x1) -> a6 e (a5 C bit y1) ->
     e ∈ a8 C bit (({(u, y1), (u, y2)} ∪ {(p, b), (p, xa)}) ∪ {rb})) ->
    (∀ e : Ed, a6 e (a5 C bit x2) -> a6 e (a5 C bit y2) ->
     e ∈ a8 C bit (({(u, y1), (u, y2)} ∪ {(p, b), (p, xa)}) ∪ {rb})) ->
    o8 C bit (λ e => (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
     (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
     (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
      (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) := by
   intro xa rb hx hn hy1 hy2 hrbp hxap c1 c2
   obtain ⟨j, _, _, _, hxl⟩ := J6 hr hlo hx hn
   obtain ⟨g, hg, hlg⟩ := Q4 hr hlo e0 xa hx hxl
   have hne : ja ≠ g := by omega
   have hPp : d5 C bit {(p, b), (p, xa)} :=
    i9 (p := (p, b)) (q := (p, xa)) hBp hxap
   have hRp : d5 C bit (({(u, y1), (u, y2)} ∪ {(p, b), (p, xa)}) ∪ {rb}) := by
    intro r' hr'
    rcases mem_union.mp hr' with h | h
    .rcases mem_union.mp h with h | h
     .exact hUp r' h
     .exact hPp r' h
    .rw [mem_singleton.mp h]
     exact hrbp
   have hk2 : (a8 C bit {(u, y1), (u, y2)}).card <= 2 := by
    rw [j4, e6]
    show (d0 u (b7 C bit u y1) ∪ d0 u (b7 C bit u y2)).card <= 2
    have s1 : (d0 u (b7 C bit u y1)).card <= 1 := card_image_le.trans
     ((card_le_card inter_subset_left).trans hy1)
    have s2 : (d0 u (b7 C bit u y2)).card <= 1 := card_image_le.trans
     ((card_le_card inter_subset_left).trans hy2)
    exact (card_union_le _ _).trans (by omega)
   have hk4 : (a8 C bit {(p, b), (p, xa)}).card <= 4 := by
    apply l9 (c := p)
    intro r hr'
    rcases mem_insert.mp hr' with h | h
    .rw [h]
    .rw [mem_singleton.mp h]
   refine ⟨({(u, y1), (u, y2)} ∪ {(p, b), (p, xa)}) ∪ {rb}, {ja, g}, i7 hRp,
    ?_, ?_, inr (inl ⟨?_, ?_⟩)⟩
   .intro g' hg'
    rcases mem_insert.mp hg' with h | h
    .rw [h]
     exact inr ⟨hRp, hjaI⟩
    .rw [mem_singleton.mp h]
     exact inl (inl hg)
   .rintro e (he | he | he)
    .exact c1 e he.1 he.2
    .exact c2 e he.1 he.2
    .rcases split e he with (h | h) | h
     .exact g6 (u, y1)
       (mem_union_left _ (mem_union_left _ m1)) (cU1 e h.1 h.2)
     .exact g6 (u, y2)
       (mem_union_left _ (mem_union_left _ m2)) (cU2 e h.1 h.2)
     .exact g6 (p, b) (mem_union_left _
       (mem_union_right _ (mem_insert_self _ _))) (cP e h.1 h.2)
   .have h5 := card_union_le
     (({(u, y1), (u, y2)} : Finset c8) ∪ {(p, b), (p, xa)}) {rb}
    have h6 := card_union_le ({(u, y1), (u, y2)} : Finset c8) {(p, b), (p, xa)}
    have h7 : ({(u, y1), (u, y2)} : Finset c8).card <= 2 := card_le_two
    have h8 : ({(p, b), (p, xa)} : Finset c8).card <= 2 := card_le_two
    rw [card_pair hne]
    simp only [card_singleton] at h5
    omega
   .rw [f3, f3]
    have h5 := card_union_le
     (a8 C bit {(u, y1), (u, y2)} ∪ a8 C bit {(p, b), (p, xa)})
     (a8 C bit {rb})
    have h6 := card_union_le (a8 C bit {(u, y1), (u, y2)})
     (a8 C bit {(p, b), (p, xa)})
    have h7 := g5 (C := C) (bit := bit) (R := {rb})
    simp only [card_singleton] at h7
    omega
  rcases side x1 y1 m1 hX1 hD1 with c1 | ⟨s1, n1⟩
  .rcases side x2 y2 m2 hX2 hD2 with c2 | ⟨s2, n2⟩
   .exact plan0 c1 c2
   .obtain ⟨r2, hr2p, hr2c⟩ := k6 hr hX2
    exact plan1 x2 r2 hx2 n2 hr2p
     (λ e ha' hb' => f0 subset_union_left (c1 e ha' hb'))
     (λ e ha' hb' => g6 r2 (mem_union_right _ (mem_singleton_self _))
      (hr2c e ha' hb'))
  .rcases side x2 y2 m2 hX2 hD2 with c2 | ⟨s2, n2⟩
   .obtain ⟨r1, hr1p, hr1c⟩ := k6 hr hX1
    exact plan1 x1 r1 hx1 n1 hr1p
     (λ e ha' hb' => g6 r1 (mem_union_right _ (mem_singleton_self _))
      (hr1c e ha' hb'))
     (λ e ha' hb' => f0 subset_union_left (c2 e ha' hb'))
   .rcases mem_union.mp hpY with hpY1 | hpY2
    .have hY1 := c6 hpY1 s1
     obtain ⟨r2, hr2p, hr2c⟩ := k6 hr hX2
     exact plan2 x1 r2 hx1 n1 s1 s2 hr2p (g7 hX1.symm hpY1)
      (λ e ha' hb' => g6 (p, x1) (mem_union_left _
       (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))))
       (d4 hY1 hX1 (Finset.Subset.refl _) ⟨ha', hb'⟩))
      (λ e ha' hb' => g6 r2 (mem_union_right _ (mem_singleton_self _))
       (hr2c e ha' hb'))
    .have hY2 := c6 hpY2 s2
     obtain ⟨r1, hr1p, hr1c⟩ := k6 hr hX1
     exact plan2 x2 r1 hx2 n2 s1 s2 hr1p (g7 hX2.symm hpY2)
      (λ e ha' hb' => g6 r1 (mem_union_right _ (mem_singleton_self _))
       (hr1c e ha' hb'))
      (λ e ha' hb' => g6 (p, x2) (mem_union_left _
       (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))))
       (d4 hY2 hX2 (Finset.Subset.refl _) ⟨ha', hb'⟩))
private lemma R9 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hres : T3 C) :
  63 <= C.size := by
 classical
 obtain ⟨h1, h2, lo, l2, hh, hA1, hA2, t1, t2, e1, _, hl12, nb1, nb2⟩ := hres
 subst hl12
 obtain ⟨hu1, hu2, hp, hrest⟩ := zal hr hPairs hh hA1 hA2
 have hlo := hA1.1
 have hh1 := hA1.2.1
 have hh2 := hA2.2.1
 rcases n8 hm hlo with hz | ⟨a, b, ha, hb, hab⟩
 .have hlowT : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + lo) ↔ (λ _ : List Bool => True) (s ++ [bit])) := by
   intro s hlen
   refine iff_true_intro ?_
   apply (g9 hr hlo (d9 _ _ hlen)).mpr
   simp [hz]
  obtain ⟨x1, y1, _, _, _, _, hf1⟩ :=
   L7 hm hr (λ _ : List Bool => True) hlo hh1 hA1.2.2 hu1 nb1 hlowT
  obtain ⟨x2, y2, _, _, _, _, hf2⟩ :=
   L7 hm hr (λ _ : List Bool => True) hlo hh2 hA2.2.2 hu2 nb2 hlowT
  have none : ∀ (h x y : ℕ), OrReaches 27 C C.output h ->
    (∀ s : List Bool, s.length = 26 ->
     (a9 C (s ++ [bit]) (27 + h) ↔
      (d8 (s ++ [bit]) (a5 C bit x) \/ True) /\ d8 (s ++ [bit]) (a5 C bit y))) ->
    ∀ e : Ed, ¬ a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) := by
   intro h x y ht hf e he
   obtain ⟨i, hi, _⟩ := ((hf _ (d7 e.1 e.2)).mp he).2
   obtain ⟨Q, hQ, hqi⟩ := n7 hi
   exact i6 (bit := bit) hr hQuad ht Q hQ
    ((hf _ (b9 Q)).mpr ⟨inr trivial, i, hi, hqi⟩)
  apply V7 p0 l0 C bit hm hr hlo hh1 hh2 hh hrest t1 t2 e1 hPos hQuad
  refine ⟨∅, ∅, i7 (λ r hr' => (notMem_empty r hr').elim),
   λ g hg => (notMem_empty g hg).elim, ?_, inl ⟨by simp, by simp [G3]⟩⟩
  intro e he
  exact (he.elim (none h1 x1 y1 t1 hf1 e) (none h2 x2 y2 t2 hf2 e)).elim
 .have hlow' : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + lo) ↔
     d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b)) := by
   intro s hlen
   rw [g9 hr hlo (d9 _ _ hlen), hab,
    o1 hm hr hlo hp ha hlen, o1 hm hr hlo hp hb hlen]
  obtain ⟨x1, y1, hx1m, hy1m, hx1, hy1, hf1'⟩ :=
   L7 hm hr (λ inp : List Bool => d8 inp (a5 C bit a) /\ d8 inp (a5 C bit b))
    hlo hh1 hA1.2.2 hu1 nb1 hlow'
  obtain ⟨x2, y2, hx2m, hy2m, hx2, hy2, hf2'⟩ :=
   L7 hm hr (λ inp : List Bool => d8 inp (a5 C bit a) /\ d8 inp (a5 C bit b))
    hlo hh2 hA2.2.2 hu2 nb2 hlow'
  have hf1 : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h1) ↔
     (d8 (s ++ [bit]) (a5 C bit x1) \/
      (d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b))) /\
     d8 (s ++ [bit]) (a5 C bit y1)) := hf1'
  have hf2 : ∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h2) ↔
     (d8 (s ++ [bit]) (a5 C bit x2) \/
      (d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b))) /\
     d8 (s ++ [bit]) (a5 C bit y2)) := hf2'
  obtain ⟨TX1, T21, T31, D1, Tf1, TA1, TB1⟩ := V6 (C := C) (bit := bit) (a := a) (b := b)
   (x := x1) (y := y1) (λ Q hQ h => i6 (bit := bit) hr hQuad t1 Q hQ
    ((hf1 _ (b9 Q)).mpr h))
  obtain ⟨TX2, T22, T32, D2, Tf2, TA2, TB2⟩ := V6 (C := C) (bit := bit) (a := a) (b := b)
   (x := x2) (y := y2) (λ Q hQ h => i6 (bit := bit) hr hQuad t2 Q hQ
    ((hf2 _ (b9 Q)).mpr h))
  have hE : ∀ (h x y : ℕ), (∀ s : List Bool, s.length = 26 ->
    (a9 C (s ++ [bit]) (27 + h) ↔
     (d8 (s ++ [bit]) (a5 C bit x) \/
      (d8 (s ++ [bit]) (a5 C bit a) /\ d8 (s ++ [bit]) (a5 C bit b))) /\
     d8 (s ++ [bit]) (a5 C bit y))) ->
    ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
     (a6 e (a5 C bit x) /\ a6 e (a5 C bit y)) \/
     (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
      a6 e (a5 C bit y)) := by
   intro h x y hf e he
   have h' := (hf _ (d7 e.1 e.2)).mp he
   rcases h'.1 with hx | ⟨ha', hb'⟩
   .exact inl ⟨f8.mp hx, f8.mp h'.2⟩
   .exact inr ⟨f8.mp ha', f8.mp hb', f8.mp h'.2⟩
  have finish : o8 C bit (λ e =>
    (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
    (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
    (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
     (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) -> 63 <= C.size := by
   intro hplan
   apply V7 p0 l0 C bit hm hr hlo hh1 hh2 hh hrest t1 t2 e1 hPos hQuad
   apply I9 hplan
   rintro e (he | he)
   .rcases hE h1 x1 y1 hf1 e he with h | ⟨h1', h2', h3'⟩
    .exact inl h
    .exact inr (inr ⟨h1', h2', inl h3'⟩)
   .rcases hE h2 x2 y2 hf2 e he with h | ⟨h1', h2', h3'⟩
    .exact inr (inl h)
    .exact inr (inr ⟨h1', h2', inr h3'⟩)
  by_cases hAB : f4 (a5 C bit a) (a5 C bit b)
  .apply finish
   obtain ⟨r, hrp, hrc⟩ := k6 hr hAB
   exact B5 hr hlo e1 hx1 hx2 TX1 TX2 _ {r} (p9 C bit r)
    (λ e he => by
     rw [e6]
     exact hrc e he.1 he.2.1) (inl (by simp))
  .by_cases hal : (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty /\
     (a5 C bit b ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty
   .apply finish
    obtain ⟨⟨p, hp⟩, ⟨l, hl⟩⟩ := hal
    obtain ⟨hpA, hpY⟩ := mem_inter.mp hp
    obtain ⟨hlB, hlY⟩ := mem_inter.mp hl
    have hAl : a5 C bit a ⊆ e8 l := by
     rcases mem_union.mp hlY with h | h
     .exact g7 T31 (mem_inter.mpr ⟨hlB, h⟩)
     .exact g7 T32 (mem_inter.mpr ⟨hlB, h⟩)
    have hBp : a5 C bit b ⊆ e8 p := by
     rcases mem_union.mp hpY with h | h
     .exact g7 T21 (mem_inter.mpr ⟨hpA, h⟩)
     .exact g7 T22 (mem_inter.mpr ⟨hpA, h⟩)
    have hlp : e9 l p := e7.mp (hAl hpA)
    have hcT : ∀ e : Ed, (a6 e (a5 C bit a) /\ a6 e (a5 C bit b) /\
      (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2))) ->
      e ∈ d0 p (b7 C bit p b) \/ e ∈ d0 l (b7 C bit l a) := by
     rintro e ⟨ha', hb', hy | hy⟩
     .exact J7 hpA hlB hAl hBp T21 T31 Tf1 ha' hb' hy
     .exact J7 hpA hlB hAl hBp T22 T32 Tf2 ha' hb' hy
    by_cases hn : (a5 C bit x1).Nonempty /\ (a5 C bit x2).Nonempty
    .obtain ⟨hn1, hn2⟩ := hn
     rcases mem_union.mp hpY with hpY1 | hpY2
     .rcases mem_union.mp hlY with hlY1 | hlY2
      .obtain ⟨q, hq⟩ := hn1
       exact (n5 (TX1 q hq p hpY1) (TX1 q hq l hlY1) (h9 hlp)).elim
      .exact U1 hr hlo e1 hx1 hx2 hpA hAl hBp hpY1 hlY2 TX1 TX2 hn1 hn2 _ hcT
     .rcases mem_union.mp hlY with hlY1 | hlY2
      .refine I9 (U1 hr hlo e1 hx2 hx1 hpA hAl hBp hpY2 hlY1 TX2 TX1
        hn2 hn1 _ hcT) ?_
       rintro e (he | he | he)
       .exact inr (inl he)
       .exact inl he
       .exact inr (inr he)
      .obtain ⟨q, hq⟩ := hn2
       exact (n5 (TX2 q hq p hpY2) (TX2 q hq l hlY2) (h9 hlp)).elim
    .have hem : a5 C bit x1 = ∅ \/ a5 C bit x2 = ∅ := by
      by_contra hcon
      rcases not_or.mp hcon with ⟨h1', h2'⟩
      exact hn ⟨nonempty_iff_ne_empty.mpr h1', nonempty_iff_ne_empty.mpr h2'⟩
     exact B5 hr hlo e1 hx1 hx2 TX1 TX2 _ {(p, b), (l, a)}
      (i7 (i9 (p := (p, b)) (q := (l, a)) hBp hAl))
      (λ e he => by
       rw [j4, e6, mem_union]
       exact hcT e he) (inr (inl ⟨card_le_two, hem⟩))
   .have hfY1 : (26 : Fin 27) ∉ a5 C bit y1 := λ h => hAB (Tf1 h)
    have hfY2 : (26 : Fin 27) ∉ a5 C bit y2 := λ h => hAB (Tf2 h)
    apply finish
    by_cases hfA : (26 : Fin 27) ∈ a5 C bit a
    .exact J8 hr hlo e1 hx1 hx2 TX1 TX2 (W := a5 C bit b) (w := b)
      (Finset.Subset.refl _) (TA1 hfA) (TA2 hfA) _
      (λ e he => by
       exact he.2.2.elim (λ h => inl ⟨he.2.1, h⟩) (λ h => inr ⟨he.2.1, h⟩))
    .by_cases hfB : (26 : Fin 27) ∈ a5 C bit b
     .exact J8 hr hlo e1 hx1 hx2 TX1 TX2 (W := a5 C bit a) (w := a)
       (Finset.Subset.refl _) (TB1 hfB) (TB2 hfB) _
       (λ e he => by
        exact he.2.2.elim (λ h => inl ⟨he.1, h⟩) (λ h => inr ⟨he.1, h⟩))
     .by_cases hBY : (a5 C bit b ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty
      .have hAY : ¬ (a5 C bit a ∩ (a5 C bit y1 ∪ a5 C bit y2)).Nonempty :=
        λ h => hal ⟨h, hBY⟩
       have D1' : f4 (a5 C bit b ∩ a5 C bit a) (a5 C bit y1) := by
        rw [inter_comm]
        exact D1
       have D2' : f4 (a5 C bit b ∩ a5 C bit a) (a5 C bit y2) := by
        rw [inter_comm]
        exact D2
       have hswap : o8 C bit (λ e =>
         (a6 e (a5 C bit x1) /\ a6 e (a5 C bit y1)) \/
         (a6 e (a5 C bit x2) /\ a6 e (a5 C bit y2)) \/
         (a6 e (a5 C bit b) /\ a6 e (a5 C bit a) /\
          (a6 e (a5 C bit y1) \/ a6 e (a5 C bit y2)))) := by
        rcases Z6 hr (a := b) (b := a) hlo e1 hx1 hx2 TX1 TX2 T31 T32 D1' D2'
         hfB hfA hfY1 hfY2 hAY with hplan | ⟨hn1, hn2, hn3⟩
        .exact hplan
        .exact V8 hm hr (a := b) (b := a) hlo e1 hb hx1 hx2 TX1 TX2 T31 T32
          D1' D2' hfB hfA hfY1 hfY2 hAY hn1 hn2 hn3
       apply I9 hswap
       rintro e (he | he | ⟨h1', h2', h3'⟩)
       .exact inl he
       .exact inr (inl he)
       .exact inr (inr ⟨h2', h1', h3'⟩)
      .rcases Z6 hr (a := a) (b := b) hlo e1 hx1 hx2 TX1 TX2 T21 T22 D1 D2
        hfA hfB hfY1 hfY2 hBY with hplan | ⟨hn1, hn2, hn3⟩
       .exact hplan
       .exact V8 hm hr (a := a) (b := b) hlo e1 ha hx1 hx2 TX1 TX2 T21 T22
         D1 D2 hfA hfB hfY1 hfY2 hBY hn1 hn2 hn3
private lemma W8 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false) :
  63 <= C.size \/ J4 C bit := by
 rcases zaj p0 l0 C bit hm hr hPairs hPos hQuad with h | h | h
 .exact inl h
 .exact T8 p0 l0 C bit hm hr hPairs hPos hQuad h
 .exact inl (R9 p0 l0 C bit hm hr hPairs hPos hQuad h)
private lemma zaz {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  {c : Fin 27} {w w' : ℕ} (hsub : a5 C bit w ∩ a5 C bit w' ⊆ e8 c) :
  ∃ (v : ℕ) (Zr : Finset c8) (G : Finset ℕ) (n : ℕ),
   (v = w \/ (v = w' /\ 2 * n + 1 <= G.card)) /\ d5 C bit Zr /\ Zr.card <= 1 + n /\
   2 * n <= G.card /\ (∀ g ∈ G, n4 C bit g) /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) /\
   (∀ r ∈ Zr, r.1 = c) := by
 classical
 have hdisj : Disjoint (i8 C bit c {w}) (i8 C bit c {w'}) := by
  rw [disjoint_left]
  intro g hg hg'
  have h1 := j9 (bit := bit) hr (s5 hg)
  have h2 := j9 (bit := bit) hr (s5 hg')
  exact (mem_filter.mp hg).2
   (λ x hx => hsub (mem_inter.mpr ⟨h1 hx, h2 hx⟩))
 have hcardG := card_union_of_disjoint hdisj
 have hG : ∀ g ∈ i8 C bit c {w} ∪ i8 C bit c {w'}, n4 C bit g := by
  intro g hg
  rcases mem_union.mp hg with h | h
  .exact s4 h
  .exact s4 h
 have side : ∀ v : ℕ, ∃ Zr : Finset c8, d5 C bit Zr /\
   Zr.card <= 1 + (i8 C bit c {v}).card /\
   (∀ e : Ed, e ∈ d0 c (b7 C bit c v) -> e ∈ a8 C bit Zr) /\
   (∀ r ∈ Zr, r.1 = c) := by
  intro v
  obtain ⟨Z, hZp, hZc, hZl⟩ := X9 (bit := bit) (c := c) hm hr _ {v} rfl
  refine ⟨Z.image (λ z => (c, z)), ?_, ?_, ?_, ?_⟩
  rotate_left 3
  .intro r hr'
   obtain ⟨z, _, rfl⟩ := mem_image.mp hr'
   rfl
  .intro r hr'
   obtain ⟨z, hz, rfl⟩ := mem_image.mp hr'
   exact hZp z hz
  .have h1 := card_image_le (s := Z) (f := λ z => ((c, z) : c8))
   have h2 : ({v} : Finset ℕ).card = 1 := card_singleton v
   omega
  .intro e he
   obtain ⟨u, hu, rfl⟩ := mem_image.mp he
   have hu' : u ∈ ({v} : Finset ℕ).biUnion (b7 C bit c) :=
    mem_biUnion.mpr ⟨v, mem_singleton_self v, hu⟩
   obtain ⟨z, hz, huz⟩ := mem_biUnion.mp (hZl hu')
   exact mem_biUnion.mpr ⟨(c, z), mem_image.mpr ⟨z, hz, rfl⟩,
    mem_image.mpr ⟨u, huz, rfl⟩⟩
 by_cases hle : (i8 C bit c {w}).card <= (i8 C bit c {w'}).card
 .obtain ⟨Zr, hp, hc, hcov, hcen⟩ := side w
  exact ⟨w, Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w}).card,
   inl rfl, hp, hc, by omega, hG, hcov, hcen⟩
 .obtain ⟨Zr, hp, hc, hcov, hcen⟩ := side w'
  exact ⟨w', Zr, i8 C bit c {w} ∪ i8 C bit c {w'}, (i8 C bit c {w'}).card,
   inr ⟨rfl, by omega⟩, hp, hc, by omega, hG, hcov, hcen⟩
private lemma Z7 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output) {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {d1 d2 : Fin 27} {p1 q1 p2 q2 : ℕ}
  (hs1 : a5 C bit p1 ∩ a5 C bit q1 ⊆ e8 d1)
  (hs2 : a5 C bit p2 ∩ a5 C bit q2 ⊆ e8 d2)
  {Rz : Finset c8} (hRz : d5 C bit Rz) (hRzc : ∀ r ∈ Rz, r.1 = d1 \/ r.1 = d2)
  {rE : c8} (hE : a5 C bit rE.2 ⊆ e8 rE.1)
  (hEk : (d0 rE.1 (b7 C bit rE.1 rE.2)).card <= 2)
  {F : Finset ℕ} (hF : F ⊆ g8 C) (hFi : ∀ g ∈ F, ¬ n4 C bit g)
  (hnum : Rz.card <= F.card)
  (hQ : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   e ∈ a8 C bit Rz \/
   (e ∈ d0 d1 (b7 C bit d1 p1) /\
    (e ∈ d0 d1 (b7 C bit d1 q1) \/ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2))) \/
   (e ∈ d0 d2 (b7 C bit d2 p2) /\
    (e ∈ d0 d2 (b7 C bit d2 q2) \/ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2)))) :
  63 <= C.gates.length := by
 classical
 obtain ⟨v1, Z1, G1, n1, hv1, hZ1p, hZ1c, hG1c, hG1I, hZ1cov, hcen1⟩ := zaz hm hr hs1
 obtain ⟨v2, Z2, G2, n2, hv2, hZ2p, hZ2c, hG2c, hG2I, hZ2cov, hcen2⟩ := zaz hm hr hs2
 have hGI : ∀ g ∈ G1 ∪ G2, n4 C bit g := λ g hg =>
  (mem_union.mp hg).elim (hG1I g) (hG2I g)
 have hdis : Disjoint (G1 ∪ G2) F :=
  disjoint_left.mpr (λ g hgG hf => hFi g hf (hGI g hgG))
 have hfu := card_union_of_disjoint hdis
 have hg1 := card_le_card (subset_union_left : G1 ⊆ G1 ∪ G2)
 have hg2 := card_le_card (subset_union_right : G2 ⊆ G1 ∪ G2)
 have hk0 : (a8 C bit (Z1 ∪ Z2 ∪ Rz)).card <= 8 :=
  U7 (c := d1) (d := d2) (λ r hr' => by
   rcases mem_union.mp hr' with h' | h'
   .rcases mem_union.mp h' with h'' | h''
    .exact inl (hcen1 r h'')
    .exact inr (hcen2 r h'')
   .exact hRzc r h')
 have fin : ∀ Ze : Finset c8, d5 C bit Ze -> (a8 C bit Ze).card <= 2 ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 -> a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
    e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) \/ e ∈ a8 C bit Ze) ->
   n1 + n2 + Rz.card + Ze.card <= (G1 ∪ G2).card + F.card -> 63 <= C.gates.length := by
  intro Ze hZe hZek hcv hcnt
  have hRp : d5 C bit (Z1 ∪ Z2 ∪ Rz ∪ Ze) := by
   intro r hr'
   rcases mem_union.mp hr' with h' | h'
   .rcases mem_union.mp h' with h'' | h''
    .rcases mem_union.mp h'' with h3 | h3
     .exact hZ1p r h3
     .exact hZ2p r h3
    .exact hRz r h''
   .exact hZe r h'
  obtain ⟨a, h1, h2⟩ := core (Z1 ∪ Z2 ∪ Rz ∪ Ze) ((G1 ∪ G2) ∪ F)
   ⟨0, λ r hr' _ => hRp r hr'⟩
   (λ e hinc he => by
    rw [f3, mem_union]
    exact hcv e hinc he)
   (λ g hg => by
    rcases mem_union.mp hg with h' | h'
    .have hPU : ∀ U : Finset c8,
       (∀ r ∈ U, r ∉ Z1 ∪ Z2 ∪ Rz ∪ Ze -> a5 C bit r.2 ⊆ e8 r.1) ->
       d5 C bit U := by
      intro U hU r hrU
      by_cases hrR : r ∈ Z1 ∪ Z2 ∪ Rz ∪ Ze
      .exact hRp r hrR
      .exact hU r hrU hrR
     have hP0 : d5 C bit (∅ : Finset c8) :=
      λ r hr' => (notMem_empty r hr').elim
     exact ⟨(hGI g h').1, (hGI g h').2.1, (m9 hr houtQ hP0 (hGI g h')).2.2.1,
      λ U hU => (m9 hr houtQ (hPU U hU) (hGI g h')).2.2.2⟩
    .exact ⟨(k3 (bit := bit) (U := ∅) hr (hF h')).1,
      (k3 (bit := bit) (U := ∅) hr (hF h')).2.1,
      (k3 (bit := bit) (U := ∅) hr (hF h')).2.2.1,
      λ U _ => (k3 hr (hF h')).2.2.2⟩)
  rw [f3] at h2
  have hku := card_union_le (a8 C bit (Z1 ∪ Z2 ∪ Rz)) (a8 C bit Ze)
  have hc1 := card_union_le (Z1 ∪ Z2 ∪ Rz) Ze
  have hc2 := card_union_le (Z1 ∪ Z2) Rz
  have hc3 := card_union_le Z1 Z2
  omega
 have m1 : ∀ e, e ∈ a8 C bit Z1 -> e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) := λ e he => by
  rw [f3, f3]
  exact mem_union_left _ (mem_union_left _ he)
 have m2 : ∀ e, e ∈ a8 C bit Z2 -> e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) := λ e he => by
  rw [f3, f3]
  exact mem_union_left _ (mem_union_right _ he)
 have m3 : ∀ e, e ∈ a8 C bit Rz -> e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) := λ e he => by
  rw [f3]
  exact mem_union_right _ he
 have pE : d5 C bit ({rE} : Finset c8) := λ r hr' => by
  rw [mem_singleton.mp hr']
  exact hE
 have kE : (a8 C bit ({rE} : Finset c8)).card <= 2 := by
  rw [e6]
  exact hEk
 have p0 : d5 C bit (∅ : Finset c8) := λ r hr' => (notMem_empty r hr').elim
 have k0 : (a8 C bit (∅ : Finset c8)).card <= 2 := by simp [a8]
 have t1 : ∀ e, e ∈ d0 d1 (b7 C bit d1 p1) ->
   (e ∈ d0 d1 (b7 C bit d1 q1) \/ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2)) ->
   e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) \/
    (2 * n1 + 1 <= G1.card /\ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2)) := by
  intro e hp hq
  rcases hv1 with hv | ⟨hv, hst⟩
  .rw [hv] at hZ1cov
   exact inl (m1 e (hZ1cov e hp))
  .rw [hv] at hZ1cov
   exact hq.elim (λ h' => inl (m1 e (hZ1cov e h'))) (λ h' => inr ⟨hst, h'⟩)
 have t2 : ∀ e, e ∈ d0 d2 (b7 C bit d2 p2) ->
   (e ∈ d0 d2 (b7 C bit d2 q2) \/ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2)) ->
   e ∈ a8 C bit (Z1 ∪ Z2 ∪ Rz) \/
    (2 * n2 + 1 <= G2.card /\ e ∈ d0 rE.1 (b7 C bit rE.1 rE.2)) := by
  intro e hp hq
  rcases hv2 with hv | ⟨hv, hst⟩
  .rw [hv] at hZ2cov
   exact inl (m2 e (hZ2cov e hp))
  .rw [hv] at hZ2cov
   exact hq.elim (λ h' => inl (m2 e (hZ2cov e h'))) (λ h' => inr ⟨hst, h'⟩)
 by_cases hst : 2 * n1 + 1 <= G1.card \/ 2 * n2 + 1 <= G2.card
 .refine fin {rE} pE kE (λ e hinc he => ?_) (by simp only [card_singleton]; omega)
  rw [e6]
  rcases hQ e hinc he with h' | h' | h'
  .exact inl (m3 e h')
  .exact (t1 e h'.1 h'.2).imp id (λ h'' => h''.2)
  .exact (t2 e h'.1 h'.2).imp id (λ h'' => h''.2)
 .refine fin ∅ p0 k0 (λ e hinc he => ?_) (by simp only [card_empty]; omega)
  rcases hQ e hinc he with h' | h' | h'
  .exact inl (m3 e h')
  .exact (t1 e h'.1 h'.2).elim inl (λ h'' => (hst (inl h''.1)).elim)
  .exact (t2 e h'.1 h'.2).elim inl (λ h'' => (hst (inr h''.1)).elim)
private lemma L8 {e : Ed} {v : Fin 27} (hinc : e.1 - e.2 ∈ f7) (hve : a6 e {v})
  (hv26 : v ≠ 26) : ∃ u : Fin 27, e9 u v /\ a6 e {u} /\
   ∀ S : Finset (Fin 27), a6 e S -> v ∉ S -> (26 : Fin 27) ∉ S -> u ∈ S := by
 have hnear : e9 (pt e.1) (ln e.2) := m8.mpr ⟨e.1, e.2, hinc, inl ⟨rfl, rfl⟩⟩
 rcases hve with h | h | h
 .have hpv : pt e.1 = v := mem_singleton.mp h
  refine ⟨ln e.2, ?_, inr (inl (mem_singleton_self _)), ?_⟩
  .rw [<- hpv]
   exact h9 hnear
  .intro S hS hvS zS
   rcases hS with h' | h' | h'
   .rw [hpv] at h'
    exact (hvS h').elim
   .exact h'
   .exact (zS h').elim
 .have hlv : ln e.2 = v := mem_singleton.mp h
  refine ⟨pt e.1, ?_, inl (mem_singleton_self _), ?_⟩
  .rw [<- hlv]
   exact hnear
  .intro S hS hvS zS
   rcases hS with h' | h' | h'
   .exact h'
   .rw [hlv] at h'
    exact (hvS h').elim
   .exact (zS h').elim
 .exact (hv26 (mem_singleton.mp h).symm).elim
private lemma H0 {e : Ed} {t : Fin 27} {S : Finset (Fin 27)} (ht : a6 e {t})
  (hS : t ∈ S) : a6 e S := by
 rcases ht with h' | h' | h'
 .exact inl (by rw [mem_singleton.mp h']; exact hS)
 .exact inr (inl (by rw [mem_singleton.mp h']; exact hS))
 .exact inr (inr (by rw [mem_singleton.mp h']; exact hS))
private lemma H5 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output) {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {uP uQ uQ' u4 z4 zo : ℕ}
  (yP : (26 : Fin 27) ∉ a5 C bit uP ∪ a5 C bit z4)
  (yQ : (26 : Fin 27) ∉ a5 C bit uQ ∪ a5 C bit zo)
  (yQ' : (26 : Fin 27) ∉ a5 C bit uQ' ∪ a5 C bit zo)
  (y4 : (26 : Fin 27) ∉ a5 C bit u4 ∪ a5 C bit z4)
  (pq : ∀ a b : Fin 27, j3 bit a -> j3 bit b -> ¬ e9 a b ->
   ¬ ((a ∈ a5 C bit uP ∪ a5 C bit z4 \/ b ∈ a5 C bit uP ∪ a5 C bit z4) /\
    (a ∈ a5 C bit uQ ∪ a5 C bit zo \/ b ∈ a5 C bit uQ ∪ a5 C bit zo) /\
    (a ∈ a5 C bit uQ' ∪ a5 C bit zo \/ b ∈ a5 C bit uQ' ∪ a5 C bit zo) /\
    (a ∈ a5 C bit u4 ∪ a5 C bit z4 \/ b ∈ a5 C bit u4 ∪ a5 C bit z4)))
  (hacc : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e (a5 C bit uP ∪ a5 C bit z4) /\ a6 e (a5 C bit uQ ∪ a5 C bit zo) /\
   a6 e (a5 C bit uQ' ∪ a5 C bit zo) /\ a6 e (a5 C bit u4 ∪ a5 C bit z4))
  {c v1 v2 : Fin 27} (hcP : c ∈ a5 C bit uP ∪ a5 C bit z4)
  (hc : a5 C bit u4 ∪ a5 C bit z4 ⊆ e8 c)
  (hv1 : v1 ∈ a5 C bit u4 ∪ a5 C bit z4) (hv2 : v2 ∈ a5 C bit u4 ∪ a5 C bit z4)
  (hS4 : ∀ w ∈ a5 C bit u4 ∪ a5 C bit z4, w = v1 \/ w = v2) (hne : v1 ≠ v2)
  (m1P : v1 ∉ a5 C bit uP ∪ a5 C bit z4) (m1Q : v1 ∉ a5 C bit uQ ∪ a5 C bit zo)
  (i1 : v1 ∈ a5 C bit uQ' ∪ a5 C bit zo)
  (m2 : v2 ∉ a5 C bit uQ' ∪ a5 C bit zo)
  (hpat : (v2 ∈ a5 C bit uP ∪ a5 C bit z4 /\ v2 ∉ a5 C bit uQ ∪ a5 C bit zo) \/
   (v2 ∉ a5 C bit uP ∪ a5 C bit z4 /\ v2 ∈ a5 C bit uQ ∪ a5 C bit zo))
  {F : Finset ℕ} (hF : F ⊆ g8 C)
  (hFa : ∀ g ∈ F, a5 C bit (27 + g) ⊆ a5 C bit zo \/
   a5 C bit (27 + g) ⊆ a5 C bit z4)
  (hF1 : (a5 C bit zo).Nonempty -> 1 <= F.card) :
  63 <= C.gates.length := by
 classical
 have hv126 : v1 ≠ 26 := λ h' => y4 (h' ▸ hv1)
 have hv226 : v2 ≠ 26 := λ h' => y4 (h' ▸ hv2)
 have hc26 : c ≠ 26 := λ h' => yP (h' ▸ hcP)
 have ha : ∀ u z : ℕ, ∀ v ∈ a5 C bit u ∪ a5 C bit z, j3 bit v := λ u z v hv =>
  (mem_union.mp hv).elim (c5 v) (c5 v)
 have a1 := ha _ _ v1 hv1
 have a2 := ha _ _ v2 hv2
 have hcv1 : e9 c v1 := e7.mp (hc hv1)
 have hcv2 : e9 c v2 := e7.mp (hc hv2)
 have hc4 : c ∉ a5 C bit u4 := λ h' =>
  o5 c (e7.mp (hc (mem_union_left _ h')))
 have com : ∀ t : Fin 27, e9 t v1 -> e9 t v2 -> t = c := by
  intro t h1 h2
  by_contra hne'
  exact hne (card_le_one.mp (m5 t c hne') v1
   (mem_inter.mpr ⟨e7.mpr h1, e7.mpr hcv1⟩) v2
   (mem_inter.mpr ⟨e7.mpr h2, e7.mpr hcv2⟩))
 have no4 : ∀ t : Fin 27, t ∈ a5 C bit u4 ∪ a5 C bit z4 ->
   ∀ v ∈ a5 C bit u4 ∪ a5 C bit z4, ¬ e9 t v :=
  λ t ht v hv => n5 (e7.mp (hc ht)) (e7.mp (hc hv))
 have zon : ∀ t ∈ a5 C bit zo, t ∈ a5 C bit uP ∪ a5 C bit z4 ->
   ∀ v ∈ a5 C bit u4 ∪ a5 C bit z4, e9 t v := by
  intro t ht tP v hv
  by_contra hn
  exact pq t v (c5 t ht) (ha _ _ v hv) hn ⟨inl tP,
   inl (mem_union_right _ ht), inl (mem_union_right _ ht), inr hv⟩
 have v1u4 : v1 ∈ a5 C bit u4 := (mem_union.mp hv1).resolve_right
  (λ h' => m1P (mem_union_right _ h'))
 have sub1 : a5 C bit uP ∩ a5 C bit uQ ⊆ e8 v1 := by
  intro w hw
  have hw' := mem_inter.mp hw
  rw [e7]
  by_contra hn
  exact pq v1 w a1 (c5 w hw'.1) hn
   ⟨inr (mem_union_left _ hw'.1), inr (mem_union_left _ hw'.2),
    inl i1, inl hv1⟩
 have e4 : ∀ e : Ed, a6 e (a5 C bit u4 ∪ a5 C bit z4) ->
   a6 e {v1} \/ a6 e {v2} := by
  intro e h'
  rcases h' with h'' | h'' | h''
  .exact (hS4 _ h'').elim (λ h3 => inl (inl (mem_singleton.mpr h3)))
    (λ h3 => inr (inl (mem_singleton.mpr h3)))
  .exact (hS4 _ h'').elim (λ h3 => inl (inr (inl (mem_singleton.mpr h3))))
    (λ h3 => inr (inr (inl (mem_singleton.mpr h3))))
  .exact (y4 h'').elim
 have hEk : (d0 c (b7 C bit c u4)).card <= 2 := by
  refine card_image_le.trans
   ((card_le_card (t := {v1, v2}) ?_).trans card_le_two)
  intro w hw
  have h3 := hS4 w (mem_union_left _ (mem_inter.mp hw).1)
  simp only [mem_insert, mem_singleton]
  exact h3
 have side1 : ∀ e : Ed, e.1 - e.2 ∈ f7 ->
   a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> a6 e {v1} ->
   e ∈ d0 v1 (b7 C bit v1 uP) /\
    (e ∈ d0 v1 (b7 C bit v1 uQ) \/ e ∈ d0 c (b7 C bit c u4)) := by
  intro e hinc he hv
  obtain ⟨qP, qQ, qQ', q4⟩ := hacc e he
  obtain ⟨t, htv, hte, hmem⟩ := L8 hinc hv hv126
  have tP := hmem _ qP m1P yP
  have tQ := hmem _ qQ m1Q yQ
  have tuP : t ∈ a5 C bit uP := (mem_union.mp tP).resolve_right
   (λ h' => no4 t (mem_union_right _ h') v1 hv1 htv)
  refine ⟨i3 hinc hv hv126 (H0 hte tuP)
   (λ h' => m1P (mem_union_left _ h')) (λ h' => yP (mem_union_left _ h')), ?_⟩
  rcases mem_union.mp tQ with h' | h'
  .exact inl (i3 hinc hv hv126 (H0 hte h')
    (λ h'' => m1Q (mem_union_left _ h''))
    (λ h'' => yQ (mem_union_left _ h'')))
  .right
   have htc : t = c := com t htv (zon t h' tP v2 hv2)
   rw [htc] at hte
   exact i3 hinc hte hc26 (H0 hv v1u4) hc4
    (λ h'' => y4 (mem_union_left _ h''))
 rcases hpat with ⟨i2P, m2Q⟩ | ⟨m2P, i2Q⟩
 .have sub2 : ∀ w, w ∈ a5 C bit uQ ∪ a5 C bit zo ->
    w ∈ a5 C bit uQ' ∪ a5 C bit zo -> e9 v2 w := by
   intro w hw hw'
   by_contra hn
   exact pq v2 w a2 (ha _ _ w hw) hn ⟨inl i2P, inr hw, inr hw', inl hv2⟩
  have zop : a5 C bit zo ⊆ e8 v2 := λ w hw =>
   e7.mpr (sub2 w (mem_union_right _ hw) (mem_union_right _ hw))
  have hFi : ∀ g ∈ F, ¬ n4 C bit g := λ g hg himp =>
   (hFa g hg).elim (λ h' => himp.2.2.2 v2 (h'.trans zop))
    (λ h' => himp.2.2.2 c (λ w hw => hc (mem_union_right _ (h' hw))))
  obtain ⟨Rz, hRzm, hRzc, hRzk⟩ : ∃ Rz : Finset c8, (∀ r ∈ Rz, r = (v2, zo)) /\
    (∀ e, e ∈ d0 v2 (b7 C bit v2 zo) -> e ∈ a8 C bit Rz) /\
    Rz.card <= F.card := by
   by_cases hz : (a5 C bit zo).Nonempty
   .exact ⟨{(v2, zo)}, λ r hr' => mem_singleton.mp hr',
     λ e he => by rw [e6]; exact he, by simpa using hF1 hz⟩
   .refine ⟨∅, λ r hr' => (notMem_empty r hr').elim, λ e he => ?_, by simp⟩
    rw [not_nonempty_iff_eq_empty] at hz
    simp [b7, hz, d0] at he
  refine Z7 hm hr houtQ core (d1 := v1) (d2 := v2) (p1 := uP) (q1 := uQ) (p2 := uQ)
   (q2 := uQ') sub1
   (λ w hw => e7.mpr (sub2 w (mem_union_left _ (mem_inter.mp hw).1)
    (mem_union_left _ (mem_inter.mp hw).2)))
   (Rz := Rz) (λ r hr' => by rw [hRzm r hr']; exact zop)
   (λ r hr' => by rw [hRzm r hr']; exact inr rfl)
   (rE := (c, u4)) (λ w hw => hc (mem_union_left _ hw)) hEk hF hFi hRzk
   (λ e hinc he => ?_)
  obtain ⟨qP, qQ, qQ', q4⟩ := hacc e he
  rcases e4 e q4 with hv | hv
  .exact inr (inl (side1 e hinc he hv))
  .obtain ⟨t, htv, hte, hmem⟩ := L8 hinc hv hv226
   have tQ := hmem _ qQ m2Q yQ
   have tQ' := hmem _ qQ' m2 yQ'
   by_cases hz : t ∈ a5 C bit zo
   .exact inl (hRzc e (i3 hinc hv hv226 (H0 hte hz)
     (λ h' => m2 (mem_union_right _ h'))
     (λ h' => yQ (mem_union_right _ h'))))
   .exact inr (inr ⟨i3 hinc hv hv226
      (H0 hte ((mem_union.mp tQ).resolve_right hz))
      (λ h' => m2Q (mem_union_left _ h'))
      (λ h' => yQ (mem_union_left _ h')),
     inl (i3 hinc hv hv226
      (H0 hte ((mem_union.mp tQ').resolve_right hz))
      (λ h' => m2 (mem_union_left _ h'))
      (λ h' => yQ' (mem_union_left _ h')))⟩)
 .have sub2 : a5 C bit uP ∩ a5 C bit uQ' ⊆ e8 v2 := by
   intro w hw
   have hw' := mem_inter.mp hw
   rw [e7]
   by_contra hn
   exact pq v2 w a2 (c5 w hw'.1) hn
    ⟨inr (mem_union_left _ hw'.1), inl i2Q,
     inr (mem_union_left _ hw'.2), inl hv2⟩
  have v2u4 : v2 ∈ a5 C bit u4 := (mem_union.mp hv2).resolve_right
   (λ h' => m2P (mem_union_right _ h'))
  refine Z7 hm hr houtQ core (d1 := v1) (d2 := v2) (p1 := uP) (q1 := uQ) (p2 := uP)
   (q2 := uQ') sub1 sub2
   (Rz := ∅) (λ r hr' => (notMem_empty r hr').elim)
   (λ r hr' => (notMem_empty r hr').elim)
   (rE := (c, u4)) (λ w hw => hc (mem_union_left _ hw)) hEk (F := ∅)
   (empty_subset _) (λ g hg => (notMem_empty g hg).elim) (by simp)
   (λ e hinc he => ?_)
  obtain ⟨qP, qQ, qQ', q4⟩ := hacc e he
  rcases e4 e q4 with hv | hv
  .exact inr (inl (side1 e hinc he hv))
  .obtain ⟨t, htv, hte, hmem⟩ := L8 hinc hv hv226
   have tP := hmem _ qP m2P yP
   have tQ' := hmem _ qQ' m2 yQ'
   have tuP : t ∈ a5 C bit uP := (mem_union.mp tP).resolve_right
    (λ h' => no4 t (mem_union_right _ h') v2 hv2 htv)
   refine inr (inr ⟨i3 hinc hv hv226 (H0 hte tuP)
    (λ h' => m2P (mem_union_left _ h'))
    (λ h' => yP (mem_union_left _ h')), ?_⟩)
   rcases mem_union.mp tQ' with h' | h'
   .exact inl (i3 hinc hv hv226 (H0 hte h')
     (λ h'' => m2 (mem_union_left _ h''))
     (λ h'' => yQ' (mem_union_left _ h'')))
   .right
    have htc : t = c := com t (zon t h' tP v1 hv1) htv
    rw [htc] at hte
    exact i3 hinc hte hc26 (H0 hv v2u4) hc4
     (λ h'' => y4 (mem_union_left _ h''))
private lemma X1 {C : Circuit} {bit : Bool} (hm : Monotone2 C) (hr : ReadsBack 27 C)
  (houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output) {h : ℕ}
  (core : ∀ (R : Finset c8) (F : Finset ℕ),
   (∃ c : Fin 27, ∀ r ∈ R, r.1 ≠ c -> a5 C bit r.2 ⊆ e8 r.1) ->
   (∀ e : Ed, e.1 - e.2 ∈ f7 ->
    a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) -> e ∈ a8 C bit R) ->
   (∀ g ∈ F, g < C.gates.length /\ (gateAt C g).op = .or /\ g ∉ j6 C /\
    ∀ U : Finset c8, (∀ r ∈ U, r ∉ R -> a5 C bit r.2 ⊆ e8 r.1) ->
     g ∉ i0 C bit U) ->
   ∃ a : ℕ, a + 54 + F.card <= C.gates.length + R.card /\
    51 <= 4 * a + (a8 C bit R).card)
  {uP uQ uQ' u4 z4 zo : ℕ} {SP SQ SQ' S4 : Finset (Fin 27)}
  (eP : SP = a5 C bit uP ∪ a5 C bit z4) (eQ : SQ = a5 C bit uQ ∪ a5 C bit zo)
  (eQ' : SQ' = a5 C bit uQ' ∪ a5 C bit zo) (e4 : S4 = a5 C bit u4 ∪ a5 C bit z4)
  (yP : (26 : Fin 27) ∉ SP) (yQ : (26 : Fin 27) ∉ SQ) (yQ' : (26 : Fin 27) ∉ SQ')
  (y4 : (26 : Fin 27) ∉ S4)
  (hs : ∀ Q, d6 Q -> ¬ (d8 (a7 Q ++ [bit]) SP /\ d8 (a7 Q ++ [bit]) SQ /\
   d8 (a7 Q ++ [bit]) SQ' /\ d8 (a7 Q ++ [bit]) S4))
  (hacc : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e SP /\ a6 e SQ /\ a6 e SQ' /\ a6 e S4)
  {c v1 v2 : Fin 27} (hcP : c ∈ SP) (hcQ : c ∈ SQ) (hcQ' : c ∈ SQ') (hne : v1 ≠ v2)
  (heq : S4 = {v1, v2})
  (n1 : ∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e SP /\ a6 e SQ /\ a6 e SQ' /\
   a6 e S4 /\ ¬ a6 e {c} /\ ¬ a6 e {v1})
  (n2 : ∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e SP /\ a6 e SQ /\ a6 e SQ' /\
   a6 e S4 /\ ¬ a6 e {c} /\ ¬ a6 e {v2})
  {F : Finset ℕ} (hF : F ⊆ g8 C)
  (hFa : ∀ g ∈ F, a5 C bit (27 + g) ⊆ a5 C bit zo \/
   a5 C bit (27 + g) ⊆ a5 C bit z4)
  (hF1 : (a5 C bit zo).Nonempty -> 1 <= F.card) :
  63 <= C.gates.length := by
 classical
 have ha : ∀ u z : ℕ, ∀ v ∈ a5 C bit u ∪ a5 C bit z, j3 bit v := λ u z v hv =>
  (mem_union.mp hv).elim (c5 v) (c5 v)
 have haP : ∀ v ∈ SP, j3 bit v := by
  rw [eP]
  exact ha _ _
 have haQ : ∀ v ∈ SQ, j3 bit v := by
  rw [eQ]
  exact ha _ _
 have haQ' : ∀ v ∈ SQ', j3 bit v := by
  rw [eQ']
  exact ha _ _
 have ha4 : ∀ v ∈ S4, j3 bit v := by
  rw [e4]
  exact ha _ _
 have pq : ∀ a b : Fin 27, j3 bit a -> j3 bit b -> ¬ e9 a b ->
   ¬ ((a ∈ SP \/ b ∈ SP) /\ (a ∈ SQ \/ b ∈ SQ) /\ (a ∈ SQ' \/ b ∈ SQ') /\ (a ∈ S4 \/ b ∈ S4)) := by
  intro a b haa hab hn hall
  obtain ⟨Q, hQ, qa, qb⟩ := o0 haa hab hn
  have hh : ∀ S : Finset (Fin 27), (a ∈ S \/ b ∈ S) -> d8 (a7 Q ++ [bit]) S := by
   intro S hS
   rcases hS with h' | h'
   .exact ⟨a, h', qa⟩
   .exact ⟨b, h', qb⟩
  exact hs Q hQ ⟨hh _ hall.1, hh _ hall.2.1, hh _ hall.2.2.1, hh _ hall.2.2.2⟩
 have hv1 : v1 ∈ S4 := by
  rw [heq]
  exact mem_insert_self _ _
 have hv2 : v2 ∈ S4 := by
  rw [heq]
  exact mem_insert_of_mem (mem_singleton_self _)
 have hS4 : ∀ w ∈ S4, w = v1 \/ w = v2 := by
  intro w hw
  rw [heq] at hw
  simpa using hw
 have hc : S4 ⊆ e8 c := by
  intro w hw
  rw [e7]
  by_contra hn
  exact pq c w (haP c hcP) (ha4 w hw) hn ⟨inl hcP, inl hcQ, inl hcQ', inr hw⟩
 have wit : ∀ va vb : Fin 27, va ∈ S4 -> vb ∈ S4 -> (∀ w ∈ S4, w = va \/ w = vb) -> va ≠ vb ->
   (∃ e : Ed, e.1 - e.2 ∈ f7 /\ a6 e SP /\ a6 e SQ /\ a6 e SQ' /\
    a6 e S4 /\ ¬ a6 e {c} /\ ¬ a6 e {vb}) ->
   (va ∈ SP /\ vb ∉ SP) \/ (va ∈ SQ /\ vb ∉ SQ) \/ (va ∈ SQ' /\ vb ∉ SQ') := by
  intro va vb hva hvb hab hneab ⟨e, hinc, p, q, q', f, nc, nv⟩
  have hva26 : va ≠ 26 := λ h' => y4 (h' ▸ hva)
  have aa := ha4 va hva
  have hat : a6 e {va} := by
   rcases f with h' | h' | h'
   .rcases hab _ h' with h3 | h3
    .exact inl (mem_singleton.mpr h3)
    .exact (nv (inl (mem_singleton.mpr h3))).elim
   .rcases hab _ h' with h3 | h3
    .exact inr (inl (mem_singleton.mpr h3))
    .exact (nv (inr (inl (mem_singleton.mpr h3)))).elim
   .exact (y4 h').elim
  obtain ⟨w, hwv, hwe, hwm⟩ := L8 hinc hat hva26
  have hwn : ¬ e9 w vb := by
   intro h'
   apply nc
   have hwc : w = c := by
    by_contra hne'
    exact hneab (card_le_one.mp (m5 w c hne') va
     (mem_inter.mpr ⟨e7.mpr hwv, hc hva⟩) vb
     (mem_inter.mpr ⟨e7.mpr h', hc hvb⟩))
   rw [<- hwc]
   exact hwe
  have mis : va ∉ SP \/ va ∉ SQ \/ va ∉ SQ' := by
   by_contra hcon
   simp only [not_or, not_not] at hcon
   exact pq va va aa aa (o5 va)
    ⟨inl hcon.1, inl hcon.2.1, inl hcon.2.2, inl hva⟩
  have aw : j3 bit w := by
   rcases mis with h' | h' | h'
   .exact haP w (hwm _ p h' yP)
   .exact haQ w (hwm _ q h' yQ)
   .exact haQ' w (hwm _ q' h' yQ')
  by_contra hcon
  simp only [not_or, not_and, not_not] at hcon
  have g : ∀ S : Finset (Fin 27), a6 e S -> (26 : Fin 27) ∉ S -> (va ∈ S -> vb ∈ S) ->
    (w ∈ S \/ vb ∈ S) := by
   intro S hS z imp
   by_cases h' : va ∈ S
   .exact inr (imp h')
   .exact inl (hwm S hS h' z)
  exact pq w vb aw (ha4 vb hvb) hwn
   ⟨g _ p yP hcon.1, g _ q yQ hcon.2.1, g _ q' yQ' hcon.2.2, inr hvb⟩
 have hS4' : ∀ w ∈ S4, w = v2 \/ w = v1 := λ w hw => (hS4 w hw).symm
 have J := wit v1 v2 hv1 hv2 hS4 hne n2
 have K := wit v2 v1 hv2 hv1 hS4' hne.symm n1
 have M : (v1 ∉ SP /\ v2 ∉ SP) \/ (v1 ∉ SQ /\ v2 ∉ SQ) \/ (v1 ∉ SQ' /\ v2 ∉ SQ') := by
  by_contra hcon
  simp only [not_or, not_and_or, not_not] at hcon
  exact pq v1 v2 (ha4 v1 hv1) (ha4 v2 hv2)
   (n5 (e7.mp (hc hv1)) (e7.mp (hc hv2)))
   ⟨hcon.1, hcon.2.1, hcon.2.2, inl hv1⟩
 have pq' : ∀ a b : Fin 27, j3 bit a -> j3 bit b -> ¬ e9 a b ->
   ¬ ((a ∈ SP \/ b ∈ SP) /\ (a ∈ SQ' \/ b ∈ SQ') /\ (a ∈ SQ \/ b ∈ SQ) /\ (a ∈ S4 \/ b ∈ S4)) :=
  λ a b haa hab hn hall => pq a b haa hab hn ⟨hall.1, hall.2.2.1, hall.2.1, hall.2.2.2⟩
 have hacc' : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e SP /\ a6 e SQ' /\ a6 e SQ /\ a6 e S4 := λ e he =>
  ⟨(hacc e he).1, (hacc e he).2.2.1, (hacc e he).2.1, (hacc e he).2.2.2⟩
 subst eP eQ eQ' e4
 rcases M with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
 .rcases J with ⟨j1, j2⟩ | ⟨j1, j2⟩ | ⟨j1, j2⟩
  .exact (a j1).elim
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact (b k1).elim
   .exact (j2 k1).elim
   .exact H5 hm hr houtQ core yP yQ' yQ y4 pq' hacc' hcP hc hv1 hv2 hS4 hne
     a k2 j1 j2 (inr ⟨b, k1⟩) hF hFa hF1
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact (b k1).elim
   .exact H5 hm hr houtQ core yP yQ yQ' y4 pq hacc hcP hc hv1 hv2 hS4 hne
     a k2 j1 j2 (inr ⟨b, k1⟩) hF hFa hF1
   .exact (j2 k1).elim
 .rcases J with ⟨j1, j2⟩ | ⟨j1, j2⟩ | ⟨j1, j2⟩
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact (j2 k1).elim
   .exact (b k1).elim
   .exact H5 hm hr houtQ core yP yQ yQ' y4 pq hacc hcP hc hv2 hv1 hS4' hne.symm
     j2 b k1 k2 (inl ⟨j1, a⟩) hF hFa hF1
  .exact (a j1).elim
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact H5 hm hr houtQ core yP yQ yQ' y4 pq hacc hcP hc hv1 hv2 hS4 hne
     k2 a j1 j2 (inl ⟨k1, b⟩) hF hFa hF1
   .exact (b k1).elim
   .exact (j2 k1).elim
 .rcases J with ⟨j1, j2⟩ | ⟨j1, j2⟩ | ⟨j1, j2⟩
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact (j2 k1).elim
   .exact H5 hm hr houtQ core yP yQ' yQ y4 pq' hacc' hcP hc hv2 hv1 hS4' hne.symm
     j2 b k1 k2 (inl ⟨j1, a⟩) hF hFa hF1
   .exact (b k1).elim
  .rcases K with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
   .exact H5 hm hr houtQ core yP yQ' yQ y4 pq' hacc' hcP hc hv1 hv2 hS4 hne
     k2 a j1 j2 (inl ⟨k1, b⟩) hF hFa hF1
   .exact (j2 k1).elim
   .exact (b k1).elim
  .exact (a j1).elim
private lemma W9 (p0 l0 : Fin 13) (C : Circuit) (bit : Bool)
  (hm : Monotone2 C) (hr : ReadsBack 27 C) (hPairs : andPairs 27 C = 2)
  (hPos : ∀ p l : Fin 13, p - l ∈ f7 -> p ≠ p0 \/ l ≠ l0 ->
   C.eval (b8 p l ++ [bit]) = true)
  (hQuad : ∀ Q : Finset (Fin 13), d6 Q ->
   C.eval (a7 Q ++ [bit]) = false)
  (hleaf : U8 C bit) : 63 <= C.size := by
 classical
 obtain ⟨h, l1, l2, x, y, a1, b1, a2, b2, hl, hl1, hl2, hh, c1, c2, t, e1, e2, hx, hy, rx1, nx2,
  ry2, ny1, ha1, hb1, ha2, hb2, heval, ⟨y1, y2, y3, y4⟩, hthree⟩ := hleaf
 obtain ⟨p, q, _, _, _, hall⟩ := x5 hPairs
 have a2' := (hall l1 h ⟨hl1, hh, c1⟩).imp j5 j5
 have a3' := (hall l2 h ⟨hl2, hh, c2⟩).imp j5 j5
 have hlt1 := (o9 hr h l1 c1).1
 have hlt2 := (o9 hr h l2 c2).1
 have hrest : ∀ g, (gateAt C g).op = .and -> OrReaches 27 C C.output g -> g ≠ h ->
   ∀ i, (gateAt C i).op = .and -> ¬ InCone 27 C i g := by
  intro g hg _ hgh i hi hc
  have a1' := (hall i g ⟨hi, hg, hc⟩).imp j5 j5
  omega
 have hsq := i6 (bit := bit) hr hQuad t
 have houtQ : ∀ Q, d6 Q -> ¬ a9 C (a7 Q ++ [bit]) C.output := by
  intro Q hQ hh'
  change C.eval _ = true at hh'
  rw [hQuad Q hQ] at hh'
  cases hh'
 have core := E8 p0 l0 C bit hm hr hl1 hl2 hh hl hrest t e1 e2 hPos hQuad
 have hs4 : ∀ Q, d6 Q ->
   ¬ (d8 (a7 Q ++ [bit]) (a5 C bit a1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b1 ∪ a5 C bit x) /\
    d8 (a7 Q ++ [bit]) (a5 C bit a2 ∪ a5 C bit y) /\
    d8 (a7 Q ++ [bit]) (a5 C bit b2 ∪ a5 C bit y)) := by
  intro Q hQ hq
  obtain ⟨q1, q2, q3, q4⟩ := hq
  rw [F6] at q1 q2 q3 q4
  refine hsq Q hQ ((heval _ (b9 Q)).mpr ⟨?_, ?_⟩)
  .rcases q1 with q1 | q1
   .rcases q2 with q2 | q2
    .exact inr ⟨q1, q2⟩
    .exact inl q2
   .exact inl q1
  .rcases q3 with q3 | q3
   .rcases q4 with q4 | q4
    .exact inr ⟨q3, q4⟩
    .exact inl q4
   .exact inl q3
 have hacc : ∀ e : Ed, a9 C (b8 e.1 e.2 ++ [bit]) (27 + h) ->
   a6 e (a5 C bit a1 ∪ a5 C bit x) /\ a6 e (a5 C bit b1 ∪ a5 C bit x) /\
   a6 e (a5 C bit a2 ∪ a5 C bit y) /\
   a6 e (a5 C bit b2 ∪ a5 C bit y) := by
  intro e he
  obtain ⟨hx', hy'⟩ := (heval _ (d7 e.1 e.2)).mp he
  refine ⟨k7.mpr ?_, k7.mpr ?_, k7.mpr ?_,
   k7.mpr ?_⟩
  .exact hx'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.1))
  .exact hx'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.2))
  .exact hy'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.1))
  .exact hy'.elim (λ h' => inr (f8.mp h')) (λ h' => inl (f8.mp h'.2))
 have hand : ∀ {lo : ℕ}, (gateAt C lo).op = .and -> a5 C bit (27 + lo) = ∅ := by
  intro lo hlo
  simp [a5, z6 hr (e5 hlo) hlo]
 have rdr : ∀ {lo w : ℕ}, (gateAt C lo).op = .and -> ¬ OrReaches 27 C C.output lo ->
   OrReaches 27 C w lo -> (a5 C bit w).Nonempty ->
   ∃ g, g ∈ g8 C /\ OrReaches 27 C w g /\ 27 + lo ∈ (gateAt C g).inputs := by
  intro lo w hlo e0 hw hne
  refine V3 hr hlo e0 w hw (λ h' => ?_)
  rw [h', hand hlo] at hne
  exact Finset.not_nonempty_empty hne
 have hthru : ∀ {w g lo : ℕ}, g ∈ g8 C -> OrReaches 27 C w g ->
   (gateAt C lo).op = .and -> 27 + lo ∈ (gateAt C g).inputs -> OrReaches 27 C w lo := by
  intro w g lo hg hwg hlo hin
  have hg' := mem_filter.mp hg
  exact r8 hr w g lo hwg ((f5 hr (27 + g) lo).mpr
   ⟨g, mem_range.mp hg'.1, rfl,
    inr ⟨hg'.2.1, 27 + lo, hin, j7 hr (e5 hlo)⟩⟩)
 have hFex : ∃ F : Finset ℕ, F ⊆ g8 C /\
   (∀ g ∈ F, a5 C bit (27 + g) ⊆ a5 C bit x \/
    a5 C bit (27 + g) ⊆ a5 C bit y) /\
   ((a5 C bit x).Nonempty \/ (a5 C bit y).Nonempty -> 1 <= F.card) /\
   ((a5 C bit x).Nonempty -> (a5 C bit y).Nonempty -> 2 <= F.card) := by
  by_cases hX : (a5 C bit x).Nonempty
  .obtain ⟨g1, hg1, hxg1, hin1⟩ := rdr hl1 e1 rx1 hX
   by_cases hY : (a5 C bit y).Nonempty
   .obtain ⟨g2, hg2, hyg2, hin2⟩ := rdr hl2 e2 ry2 hY
    have hne : g1 ≠ g2 := λ h' => nx2 (hthru hg1 hxg1 hl2 (by rw [h']; exact hin2))
    refine ⟨{g1, g2}, ?_, ?_, λ _ => ?_, λ _ _ => ?_⟩
    .intro g hg
     rcases mem_insert.mp hg with h' | h'
     .rw [h']
      exact hg1
     .rw [mem_singleton.mp h']
      exact hg2
    .intro g hg
     rcases mem_insert.mp hg with h' | h'
     .rw [h']
      exact inl (j9 hr hxg1)
     .rw [mem_singleton.mp h']
      exact inr (j9 hr hyg2)
    .rw [card_pair hne]
     omega
    .rw [card_pair hne]
   .exact ⟨{g1}, Finset.singleton_subset_iff.mpr hg1,
     λ g hg => by rw [mem_singleton.mp hg]; exact inl (j9 hr hxg1),
     λ _ => by simp, λ _ h' => (hY h').elim⟩
  .by_cases hY : (a5 C bit y).Nonempty
   .obtain ⟨g2, hg2, hyg2, _⟩ := rdr hl2 e2 ry2 hY
    exact ⟨{g2}, Finset.singleton_subset_iff.mpr hg2,
     λ g hg => by rw [mem_singleton.mp hg]; exact inr (j9 hr hyg2),
     λ _ => by simp, λ h' => (hX h').elim⟩
   .exact ⟨∅, empty_subset _, λ g hg => (notMem_empty g hg).elim,
     λ h' => (h'.elim hX hY).elim, λ h' => (hX h').elim⟩
 obtain ⟨F, hF, hFa, hF1, hF2⟩ := hFex
 change 63 <= C.gates.length
 rcases hthree with ⟨c, v1, v2, m1, m2, m3, hne, heq, n1, n2⟩ |
  ⟨c, v1, v2, m1, m2, m3, hne, heq, n1, n2⟩ | ⟨c, v1, v2, m1, m2, m3, hne, heq, n1, n2⟩ |
  ⟨c, v1, v2, m1, m2, m3, hne, heq, n1, n2⟩
 .obtain ⟨f1, i1, p1, p2, p3, p4, nc1, nv1⟩ := n1
  obtain ⟨f2, i2, q1, q2, q3, q4, nc2, nv2⟩ := n2
  exact X1 hm hr houtQ core (uP := a2) (uQ := a1) (uQ' := b1) (u4 := b2) (z4 := y)
   (zo := x) rfl rfl rfl rfl y3 y1 y2 y4
   (λ Q hQ hq => hs4 Q hQ ⟨hq.2.1, hq.2.2.1, hq.1, hq.2.2.2⟩)
   (λ e he => ⟨(hacc e he).2.2.1, (hacc e he).1, (hacc e he).2.1, (hacc e he).2.2.2⟩)
   m3 m1 m2 hne heq ⟨f1, i1, p3, p1, p2, p4, nc1, nv1⟩ ⟨f2, i2, q3, q1, q2, q4, nc2, nv2⟩
   hF hFa (λ hz => hF1 (inl hz))
 .obtain ⟨f1, i1, p1, p2, p3, p4, nc1, nv1⟩ := n1
  obtain ⟨f2, i2, q1, q2, q3, q4, nc2, nv2⟩ := n2
  exact X1 hm hr houtQ core (uP := b2) (uQ := a1) (uQ' := b1) (u4 := a2) (z4 := y)
   (zo := x) rfl rfl rfl rfl y4 y1 y2 y3
   (λ Q hQ hq => hs4 Q hQ ⟨hq.2.1, hq.2.2.1, hq.2.2.2, hq.1⟩)
   (λ e he => ⟨(hacc e he).2.2.2, (hacc e he).1, (hacc e he).2.1, (hacc e he).2.2.1⟩)
   m3 m1 m2 hne heq ⟨f1, i1, p3, p1, p2, p4, nc1, nv1⟩ ⟨f2, i2, q3, q1, q2, q4, nc2, nv2⟩
   hF hFa (λ hz => hF1 (inl hz))
 .exact X1 hm hr houtQ core (uP := a1) (uQ := a2) (uQ' := b2) (u4 := b1) (z4 := x)
   (zo := y) rfl rfl rfl rfl y1 y3 y4 y2
   (λ Q hQ hq => hs4 Q hQ ⟨hq.1, hq.2.2.2, hq.2.1, hq.2.2.1⟩)
   (λ e he => ⟨(hacc e he).1, (hacc e he).2.2.1, (hacc e he).2.2.2, (hacc e he).2.1⟩)
   m1 m2 m3 hne heq n1 n2 hF (λ g hg => (hFa g hg).symm) (λ hz => hF1 (inr hz))
 .exact X1 hm hr houtQ core (uP := b1) (uQ := a2) (uQ' := b2) (u4 := a1) (z4 := x)
   (zo := y) rfl rfl rfl rfl y2 y3 y4 y1
   (λ Q hQ hq => hs4 Q hQ ⟨hq.2.2.2, hq.1, hq.2.1, hq.2.2.1⟩)
   (λ e he => ⟨(hacc e he).2.1, (hacc e he).2.2.1, (hacc e he).2.2.2, (hacc e he).1⟩)
   m1 m2 m3 hne heq n1 n2 hF (λ g hg => (hFa g hg).symm) (λ hz => hF1 (inr hz))
end PEqualNP.Outside.L_meta_17818

theorem PEqualNP.Outside.L_meta_17818 : (∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : Fin (13 : ℕ)) (x4 : Bool),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (27 : ℕ) x1 →       PEqualNP.TopForm.andPairs (27 : ℕ) x1 = (2 : ℕ) →         have x8 : Finset (Fin (13 : ℕ)) := {(0 : Fin (13 : ℕ)), (1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))};         have x9 : Finset (Fin (13 : ℕ)) → Finset (Fin (13 : ℕ)) → List Bool := fun (x9 x10 : Finset (Fin (13 : ℕ))) => ((List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x9)) ++ List.ofFn fun (x11 : Fin (13 : ℕ)) => Decidable.decide (x11 ∈ x10)) ++ [x4];         (∀ (x10 x11 : Fin (13 : ℕ)), x10 - x11 ∈ x8 → x10 ≠ x2 ∨ x11 ≠ x3 → x1.eval (x9 {x10} {x11}) = Bool.true) → (∀ (x11 : Finset (Fin (13 : ℕ))), x11.card = (4 : ℕ) → (∀ (x13 : Fin (13 : ℕ)), {x14 ∈ x11 | x14 - x13 ∈ x8}.card ≤ (2 : ℕ)) → x1.eval (x9 x11 {x14 : Fin (13 : ℕ) | ∀ x15 ∈ x11, x15 - x14 ∉ x8}) = Bool.false) → (∀ (x12 x13 x14 x15 : Fin (13 : ℕ)), x12 - x14 ∉ x8 → x12 - x15 ∉ x8 → x13 - x14 ∉ x8 → x13 - x15 ∉ x8 → x1.eval (x9 {x12, x13} {x14, x15}) = Bool.false) → x1.eval (x9 {x2} {x3}) = Bool.false → (63 : ℕ) ≤ x1.size) := by
  intro C p0 l0 bit hMono hRB hPairs x8 x9 hPos hQuad h22 hrej
  have hPos' : ∀ p l : Fin 13, p - l ∈ PEqualNP.Outside.L_meta_17818.f7 → p ≠ p0 ∨ l ≠ l0 →
      C.eval (PEqualNP.Outside.L_meta_17818.b8 p l ++ [bit]) = true := by
    intro p l hinc hne
    rw [← PEqualNP.Outside.L_meta_17818.Y9]
    exact hPos p l hinc hne
  have hQuad' : ∀ Q : Finset (Fin 13), PEqualNP.Outside.L_meta_17818.d6 Q →
      C.eval (PEqualNP.Outside.L_meta_17818.a7 Q ++ [bit]) = false := by
    intro Q hQ
    rw [← PEqualNP.Outside.L_meta_17818.Z0]
    exact hQuad Q hQ.1 hQ.2
  rcases PEqualNP.Outside.L_meta_17818.W8 p0 l0 C bit hMono hRB hPairs hPos' hQuad' with h | hX
  · exact h
  · exact PEqualNP.Outside.L_meta_17818.zay p0 l0 C bit hMono hRB hPairs hPos' hQuad'
      (PEqualNP.Outside.L_meta_17818.W9 p0 l0 C bit hMono hRB hPairs hPos' hQuad') hX
