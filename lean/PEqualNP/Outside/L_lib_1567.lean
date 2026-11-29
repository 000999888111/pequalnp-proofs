import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1567

private abbrev Vertex := Finset (Fin 4)
private abbrev Code := Fin 16

-- Encode the four coordinates as the binary digits of a vertex.
private def decode (a : Code) : Vertex :=
  Finset.univ.filter (fun i => a.val.testBit i.val = true)

private theorem decode_injective : ∀ a b : Code, decode a = decode b → a = b := by
  decide +kernel

private def vertexMap : Code ↪ Vertex :=
  ⟨decode, decode_injective⟩

private theorem map_univ : (Finset.univ : Finset Code).map vertexMap = Finset.univ := by
  decide +kernel

private def flip (i : Fin 4) (a : Code) : Code :=
  Fin.ofNat 16 (a.val ^^^ (2 ^ i.val))

private theorem decode_flip : ∀ (i : Fin 4) (a : Code),
    vertexMap (flip i a) =
      (if i ∈ vertexMap a then (vertexMap a).erase i else insert i (vertexMap a)) := by
  decide +kernel

private abbrev covers (H : Finset Code) : Prop :=
  ∀ i : Fin 4, ∃ a ∈ H, a.val.testBit i.val = false ∧ flip i a ∈ H

private def neighbours (H : Finset Code) (a : Code) : Nat :=
  (Finset.univ.filter (fun i : Fin 4 => flip i a ∈ H)).card

private def maximum (H : Finset Code) : Nat := H.sup (neighbours H)

private def candidates : Finset (Finset Code) :=
  (Finset.univ : Finset Code).powersetCard 5

private def covered : Finset (Finset Code) := candidates.filter covers

-- Enumerate each five-element subset once, in the order given by sublistsLen.
private def listCovers (l : List Code) : Bool :=
  (List.finRange 4).all (fun i =>
    l.any (fun a => (a.val.testBit i.val == false) && l.contains (flip i a)))

private def listDegree (l : List Code) (a : Code) : Nat :=
  ((List.finRange 4).filter (fun i => l.contains (flip i a))).length

private def listPeak (l : List Code) : Nat :=
  (l.map (listDegree l)).foldr max 0

private def rows : List (List Code) := (List.finRange 16).sublistsLen 5

-- The zero selector counts every covered set. Other selectors require that peak degree.
private def listCount (k : Nat) : Nat :=
  (rows.filter (fun l => listCovers l && ((k == 0) || (listPeak l == k)))).length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem counts :
    listCount 0 = 400 ∧
    listCount 2 = 192 ∧
    listCount 3 = 192 ∧
    listCount 4 = 16 := by
  decide +kernel

private abbrev multisetCovers (m : Multiset Code) : Prop :=
  ∀ i : Fin 4, ∃ a ∈ m, a.val.testBit i.val = false ∧ flip i a ∈ m

private def multisetDegree (m : Multiset Code) (a : Code) : Nat :=
  (Finset.univ.filter (fun i : Fin 4 => flip i a ∈ m)).card

private def multisetPeak (m : Multiset Code) : Nat :=
  (m.map (multisetDegree m)).sup

private theorem covers_list (l : List Code) :
    multisetCovers (l : Multiset Code) ↔ listCovers l = true := by
  simp only [multisetCovers, listCovers, List.all_eq_true, List.mem_finRange, forall_const,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Multiset.mem_coe]

private theorem degree_list (l : List Code) (a : Code) :
    multisetDegree (l : Multiset Code) a = listDegree l a := by
  have he (i : Fin 4) :
      decide (flip i a ∈ (l : Multiset Code)) = l.contains (flip i a) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Multiset.mem_coe, List.contains_iff_mem]
  rw [multisetDegree, Fin.univ_def]
  change ((List.finRange 4).filter (fun i => decide (flip i a ∈ (l : Multiset Code)))).length = _
  simp only [he, listDegree]

private theorem peak_list (l : List Code) :
    multisetPeak (l : Multiset Code) = listPeak l := by
  rw [multisetPeak, Multiset.map_coe]
  change (l.map (multisetDegree (l : Multiset Code))).foldr max 0 = _
  rw [listPeak, show multisetDegree (l : Multiset Code) = listDegree l from funext (degree_list l)]

private theorem candidates_values :
    candidates.val.map Finset.val = (rows.map Multiset.ofList : Multiset (Multiset Code)) := by
  unfold candidates rows Finset.powersetCard
  rw [Multiset.map_pmap]
  change (Multiset.pmap (fun x _ => x) _ _) = _
  rw [Multiset.pmap_eq_map, Multiset.map_id', Fin.univ_def]
  exact Multiset.powersetCard_coe _ _

-- Compare the list count with filtering the corresponding finset of subsets.
private theorem count_transfer (p : Finset Code → Prop) [DecidablePred p]
    (q : Multiset Code → Prop) [DecidablePred q]
    (r : List Code → Bool)
    (hq : ∀ H : Finset Code, p H ↔ q H.val)
    (hr : ∀ l : List Code, q (l : Multiset Code) ↔ r l = true) :
    (candidates.filter p).card = (rows.filter r).length := by
  change (candidates.val.filter p).card = _
  have hf : candidates.val.filter p = candidates.val.filter (q ∘ Finset.val) :=
    Multiset.filter_congr (fun H _ => hq H)
  rw [hf, ← Multiset.card_map Finset.val, ← Multiset.filter_map (p := q), candidates_values,
    Multiset.filter_coe, Multiset.coe_card, List.filter_map, List.length_map]
  apply congrArg List.length
  apply congrArg (fun f => List.filter f rows)
  funext l
  apply Bool.eq_iff_iff.mpr
  simpa only [Function.comp_apply, decide_eq_true_eq] using hr l

private theorem bucket_count (k : Nat) :
    (covered.filter (fun H => k = 0 ∨ maximum H = k)).card =
      listCount k := by
  unfold covered listCount
  rw [Finset.filter_filter]
  apply count_transfer _ (fun m => multisetCovers m ∧ (k = 0 ∨ multisetPeak m = k))
  · intro H
    rfl
  · intro l
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, covers_list, peak_list]

private theorem count_covered : covered.card = 400 := by
  simpa using (bucket_count 0).trans counts.1

private theorem count_two : (covered.filter (fun H => maximum H = 2)).card = 192 := by
  simpa using (bucket_count 2).trans counts.2.1

private theorem count_three : (covered.filter (fun H => maximum H = 3)).card = 192 := by
  simpa using (bucket_count 3).trans counts.2.2.1

private theorem count_four : (covered.filter (fun H => maximum H = 4)).card = 16 := by
  simpa using (bucket_count 4).trans counts.2.2.2

private abbrev coversVertices (H : Finset Vertex) : Prop :=
  ∀ i : Fin 4, ∃ A ∈ H, i ∉ A ∧ insert i A ∈ H

private def degreeVertices (H : Finset Vertex) (A : Vertex) : Nat :=
  (Finset.univ.filter (fun i : Fin 4 =>
    (if i ∈ A then A.erase i else insert i A) ∈ H)).card

private def peakVertices (H : Finset Vertex) : Nat := H.sup (degreeVertices H)

private def validVertices : Finset (Finset Vertex) :=
  ((Finset.univ : Finset Vertex).powersetCard 5).filter coversVertices

private def holeMap : Finset Code ↪ Finset Vertex :=
  (Finset.mapEmbedding vertexMap).toEmbedding

private theorem absent (i : Fin 4) (a : Code) :
    i ∉ vertexMap a ↔ a.val.testBit i.val = false := by
  change i ∉ decode a ↔ _
  simp [decode]

private theorem covers_map (H : Finset Code) :
    coversVertices (H.map vertexMap) ↔ covers H := by
  constructor
  · intro h i
    obtain ⟨A, hA, hi, hB⟩ := h i
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hA
    refine ⟨a, ha, (absent i a).mp hi, (Finset.mem_map' vertexMap).mp ?_⟩
    rwa [decode_flip, if_neg hi]
  · intro h i
    obtain ⟨a, ha, hi, hb⟩ := h i
    have hneg := (absent i a).mpr hi
    refine ⟨vertexMap a, (Finset.mem_map' vertexMap).mpr ha, hneg, ?_⟩
    have hflip := (Finset.mem_map' vertexMap).mpr hb
    rwa [decode_flip, if_neg hneg] at hflip

private theorem peak_map (H : Finset Code) :
    peakVertices (H.map vertexMap) = maximum H := by
  rw [peakVertices, Finset.sup_map, maximum]
  congr 1
  funext a
  simp only [Function.comp_apply, degreeVertices, neighbours, ← decode_flip, Finset.mem_map']

private theorem valid_map : validVertices = covered.map holeMap := by
  unfold validVertices covered candidates
  rw [← map_univ, Finset.powersetCard_map, Finset.filter_map]
  apply congrArg (Finset.map holeMap)
  apply Finset.filter_congr
  intro H _
  exact covers_map H

private theorem bucket_map (k : Nat) :
    (validVertices.filter (fun H => peakVertices H = k)).card =
      (covered.filter (fun H => maximum H = k)).card := by
  rw [valid_map, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro H _
  change peakVertices (H.map vertexMap) = k ↔ maximum H = k
  rw [peak_map]

end PEqualNP.Outside.L_lib_1567

open PEqualNP.Outside.L_lib_1567 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_lib_1567 : let W := Finset (Fin 4)
let holes := (Finset.univ : Finset W).powersetCard 5
let valid := holes.filter (fun H => ∀ i : Fin 4, ∃ A ∈ H, i ∉ A ∧ insert i A ∈ H)
let degree := fun (H : Finset W) (A : W) =>
  (Finset.univ.filter (fun i : Fin 4 =>
    (if i ∈ A then A.erase i else insert i A) ∈ H)).card
let peak := fun (H : Finset W) => H.sup (degree H)
valid.card = 400 ∧ (valid.filter (fun H => peak H = 2)).card = 192 ∧
  (valid.filter (fun H => peak H = 3)).card = 192 ∧
  (valid.filter (fun H => peak H = 4)).card = 16 := by
  change validVertices.card = 400 ∧
    (validVertices.filter (fun H => peakVertices H = 2)).card = 192 ∧
    (validVertices.filter (fun H => peakVertices H = 3)).card = 192 ∧
    (validVertices.filter (fun H => peakVertices H = 4)).card = 16
  rw [bucket_map, bucket_map, bucket_map, valid_map, Finset.card_map]
  exact ⟨count_covered, count_two, count_three, count_four⟩
