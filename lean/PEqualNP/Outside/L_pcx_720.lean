import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_720

open PEqualNP.ProofComplexity

theorem snd_res {V : Type} [DecidableEq V] {C D R : LinClause V} (h : IsLinResolvent C D R) (a : V → Bool) (hR : ¬ LinClauseSat a R) :
    ¬ LinClauseSat a C ∨ ¬ LinClauseSat a D := by
  obtain ⟨f, hC, hD, rfl⟩ := h
  by_cases hf : Odd (f.filter (fun v => a v = true)).card
  · left
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    have := hs.1 hf
    cases this
  · right
    rintro ⟨q, hq, hs⟩
    refine hR ⟨q, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, hq⟩), hs⟩
    rintro rfl
    exact hf (hs.2 rfl)

section gen
variable {V : Type} [DecidableEq V] {ι : Type} [DecidableEq ι] (F : Set (LinClause V)) (Pt : ι → (V → Bool) → Prop)
  (H : ∀ R ∈ F, ∃ k0 : ι, ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R)

def Hit (K : Finset ι) (N : Finset (LinClause V)) : Prop := ∀ k ∈ K, ∃ a, Pt k a ∧ ∃ R ∈ N, ¬ LinClauseSat a R

theorem hit_step {K : Finset ι} {N Q : Finset (LinClause V)} {R : LinClause V} (h : Hit Pt K N)
    (hq : ∀ a, ¬ LinClauseSat a R → ∃ D ∈ Q, ¬ LinClauseSat a D) : Hit Pt K (N.erase R ∪ Q) := by
  intro k hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  by_cases e : M = R
  · subst e
    obtain ⟨D, hD, hd⟩ := hq a hs
    exact ⟨a, ha, D, Finset.mem_union_right _ hD, hd⟩
  · exact ⟨a, ha, M, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨e, hM⟩), hs⟩

theorem hit_ax {K : Finset ι} {N : Finset (LinClause V)} {R : LinClause V} (h : Hit Pt K N) (k0 : ι)
    (hk0 : ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R) : Hit Pt (K.erase k0) (N.erase R) := by
  intro k hk
  obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hk
  obtain ⟨a, ha, M, hM, hs⟩ := h k hk
  refine ⟨a, ha, M, Finset.mem_erase.2 ⟨?_, hM⟩, hs⟩
  rintro rfl
  exact hs (hk0 k hne a ha)

theorem card_step (N Q : Finset (LinClause V)) (R : LinClause V) (hR : R ∈ N) : (N.erase R ∪ Q).card + 1 ≤ N.card + Q.card := by
  have h1 := Finset.card_union_le (N.erase R) Q
  have h2 := Finset.card_erase_of_mem hR
  have h3 := Finset.card_pos.2 ⟨R, hR⟩
  omega

theorem tl {N : Finset (LinClause V)} {R : LinClause V} {π : List (LinClause V)} (h : ∀ M ∈ N, M ∈ R :: π) : ∀ M ∈ N.erase R, M ∈ π := by
  intro M hM
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hM
  rcases List.mem_cons.1 (h M h2) with e | e
  · exact absurd e h1
  · exact e

theorem tln {N : Finset (LinClause V)} {R : LinClause V} {π : List (LinClause V)} (h : ∀ M ∈ N, M ∈ R :: π) (hR : R ∉ N) : ∀ M ∈ N, M ∈ π := by
  intro M hM
  rcases List.mem_cons.1 (h M hM) with e | e
  · subst e; exact absurd hM hR
  · exact e

include H in
theorem plain {π : List (LinClause V)} (hπ : IsLinDerivation F π) : ∀ (N : Finset (LinClause V)) (K : Finset ι),
    (∀ M ∈ N, M ∈ π) → Hit Pt K N → 2 * K.card ≤ π.length + N.card := by
  induction hπ with
  | nil =>
    intro N K hN hK
    have : K = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      obtain ⟨_, _, M, hM, _⟩ := hK k hk
      have := hN M hM
      simp at this
    simp [this]
  | @ax π C hπ hC ih =>
    intro N K hN hK
    by_cases hR : C ∈ N
    · obtain ⟨k0, hk0⟩ := H C hC
      have := ih (N.erase C) (K.erase k0) (tl hN) (hit_ax Pt hK k0 hk0)
      have h2 := Finset.card_erase_of_mem hR
      have h3 := Finset.card_pos.2 ⟨C, hR⟩
      have h4 := Finset.pred_card_le_card_erase (s := K) (a := k0)
      rw [List.length_cons]
      omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega
  | @res π C D R hπ hC hD hr ih =>
    intro N K hN hK
    by_cases hR : R ∈ N
    · have hh := hit_step Pt (Q := {C, D}) hK (R := R) (fun a ha => by
        rcases snd_res hr a ha with h | h
        · exact ⟨C, by simp, h⟩
        · exact ⟨D, by simp, h⟩)
      have := ih _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> assumption) hh
      have h2 := card_step N {C, D} R hR
      have h3 : ({C, D} : Finset (LinClause V)).card ≤ 2 := Finset.card_le_two
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega
  | @weak π C D hπ hC hw ih =>
    intro N K hN hK
    by_cases hR : D ∈ N
    · have hh := hit_step Pt (Q := {C}) hK (R := D) (fun a ha => ⟨C, by simp, fun h => ha (hw a h)⟩)
      have := ih _ K (fun M hM => by
        rcases Finset.mem_union.1 hM with h | h
        · exact tl hN M h
        · simp only [Finset.mem_singleton] at h
          subst h; exact hC) hh
      have h2 := card_step N {C} D hR
      rw [Finset.card_singleton] at h2
      rw [List.length_cons]; omega
    · have := ih N K (tln hN hR) hK
      rw [List.length_cons]; omega

end gen

abbrev Vertex := Fin 27
abbrev Color := Fin 3
abbrev Atom := Vertex × Color
abbrev Index := Fin 186

def edgeList : List (Vertex × Vertex) := [(0, 1), (0, 2), (0, 12), (0, 17), (0, 22), (0, 26), (1, 2), (1, 13), (1, 16), (1, 21), (1, 25), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 18), (3, 9), (3, 10), (3, 14), (4, 10), (4, 11), (4, 19), (4, 20), (5, 12), (5, 13), (5, 23), (5, 24), (6, 14), (6, 15), (6, 21), (6, 22), (7, 16), (7, 17), (7, 25), (7, 26), (8, 18), (8, 19), (8, 23), (9, 11), (9, 15), (10, 13), (11, 12), (14, 17), (15, 16), (18, 20), (18, 24), (19, 22), (20, 21), (23, 26), (24, 25)]

def edges : Finset (Vertex × Vertex) := {(0, 1), (0, 2), (0, 12), (0, 17), (0, 22), (0, 26), (1, 2), (1, 13), (1, 16), (1, 21), (1, 25), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 18), (3, 9), (3, 10), (3, 14), (4, 10), (4, 11), (4, 19), (4, 20), (5, 12), (5, 13), (5, 23), (5, 24), (6, 14), (6, 15), (6, 21), (6, 22), (7, 16), (7, 17), (7, 25), (7, 26), (8, 18), (8, 19), (8, 23), (9, 11), (9, 15), (10, 13), (11, 12), (14, 17), (15, 16), (18, 20), (18, 24), (19, 22), (20, 21), (23, 26), (24, 25)}

def axioms : Set (Clause Atom) :=
  ({C | ∃ v : Vertex, C = Finset.univ.image (fun c : Color => ((v, c), true))} ∪
   {C | ∃ (v : Vertex) (c c' : Color), c ≠ c' ∧ C = {((v, c), false), ((v, c'), false)}} ∪
   {C | ∃ e ∈ edges, ∃ c : Color, C = {((e.1, c), false), ((e.2, c), false)}})

def models : Array (Nat × Nat) := #[(294761304712, 1246918681674),
  (294761304705, 1246918681674),
  (294761304593, 1246918681674),
  (294375428369, 698102604874),
  (148466074385, 1152428319114),
  (724008440593, 1143168590216),
  (174250300177, 698077439018),
  (174248465169, 595023389066),
  (174219105041, 1143839416714),
  (294241211153, 698102604874),
  (171954443537, 1152406299014),
  (70100076642, 1143277298053),
  (563216524386, 1143083704644),
  (285150889058, 1151673344324),
  (174236144401, 1152406299682),
  (174250562321, 698102604810),
  (174250562321, 698102603914),
  (174236144401, 1152406291506),
  (174235882257, 1143839400330),
  (174250824465, 698211128370),
  (174235882257, 1152427270538),
  (174235882257, 1152397910410),
  (174250824465, 697943217202),
  (174252659473, 1142631719306),
  (174234047249, 1238305641522),
  (174234047249, 1118046557234),
  (174252659473, 45267575178),
  (294761304713, 1246918681674),
  (838093841490, 1242085663780),
  (638013556900, 318979197256),
  (285116802129, 1242085663782),
  (294761317002, 1246918681674),
  (657302562068, 328645233040),
  (104325522705, 1151869280646),
  (173026092298, 1186586993286),
  (296966197900, 361939356201),
  (174236144401, 1152406293554),
  (105531380490, 1186051150898),
  (698272598100, 417787584900),
  (174250824465, 698010326066),
  (105531118346, 1186118263434),
  (698243237972, 593546645892),
  (174252659473, 320145482122),
  (104464525410, 593327884841),
  (698239567956, 1246222289960),
  (87548380234, 1246381679653),
  (294761304721, 1246918681674),
  (657300464930, 1186028085892),
  (846279021834, 1186051154564),
  (176249410833, 1152406299013),
  (285150889058, 1151673344326),
  (87133669516, 349051359557),
  (174250562321, 698102604426),
  (838127395938, 1151869291568),
  (104323425546, 1186028085894),
  (174235882257, 1152414687626),
  (835711486050, 1151891317124),
  (105533477642, 1151691410482),
  (174234047249, 1186766033970),
  (293284923553, 1246900855433),
  (837858959970, 1151869290896),
  (296556467361, 1186774405777),
  (284848367889, 1151869281318),
  (655322847330, 1151668101508),
  (700636603041, 1173752455720),
  (293304091921, 1151892349318),
  (285150856290, 1152210215237),
  (844164831393, 1186237538952),
  (726022104337, 1246358561156),
  (838127133794, 1151877679440),
  (296959382177, 1186763919921),
  (174251348753, 698077439018),
  (698237470804, 696466478116),
  (723858364577, 1143680344388),
  (174256853777, 595023384978),
  (698222790740, 422058462248),
  (698505904801, 1173215191592),
  (174286213905, 1143839416714),
  (637980002388, 593387260232),
  (723990485153, 1173745111588),
  (294778082065, 698102604874),
  (698273122388, 422058413096),
  (296909574817, 1186640470569),
  (174235882257, 1143839465866),
  (294375428881, 698102604874),
  (284848366865, 1151869281318),
  (638382655572, 593387260232),
  (284846007050, 1186237407882),
  (294375724298, 1186051154566),
  (837858961506, 1151869297028),
  (174236144401, 1152406299686),
  (846280856849, 1151758525512),
  (698272598100, 417787578768),
  (293301982474, 1186051154566),
  (285919748874, 1186237407882),
  (838127928418, 1151673344324),
  (285921841937, 1151758524810),
  (293304083729, 1151869280646),
  (655289370722, 1143277298052),
  (174250824465, 698211259442),
  (173028189457, 1152406299014),
  (698243237972, 593345712516),
  (174235882257, 1152428319114),
  (837825143569, 1151892349320),
  (698273122388, 417765559336),
  (104306615562, 1186586993286),
  (173044999441, 1151869280646),
  (284848441442, 1143277298053),
  (726005224721, 1152406299012),
  (296523207946, 1186051154565),
  (148739605132, 349051357738),
  (174252659473, 1143168590218),
  (846264341777, 1242600612228),
  (698239567956, 423199181864),
  (174234047249, 1242600608818),
  (837823308561, 1246358557744),
  (698276792404, 327593267588),
  (846280856849, 1151758525508),
  (174236144401, 1152406299690),
  (698545750689, 593387213360),
  (174250562321, 698102604842),
  (838127395938, 1151869290832),
  (698243762260, 593387260296),
  (174235882257, 1152406299018),
  (104323425546, 1186036474502),
  (698273122388, 417787579432),
  (105531118346, 1186051154570),
  (174250824465, 698077434930),
  (838127920226, 1151877685572),
  (174250562321, 698102604170),
  (838127395938, 1151869291056),
  (698243762260, 593387260968),
  (105531380490, 1186051148850),
  (174236144401, 1152406295602),
  (698545750689, 593387217448),
  (174234047249, 1152406295602),
  (105533477642, 1186051148850),
  (698276792404, 417787580804),
  (87127378060, 349051360325),
  (174252659473, 595023389066),
  (838131590242, 1186229029424),
  (174235882257, 1143839416714),
  (837825143569, 1242085630344),
  (698273122388, 422058462248),
  (173028189457, 1152406167942),
  (174250824465, 698211390514),
  (838127920226, 1151676752196),
  (846264341777, 1242063741316),
  (174252659473, 1143705461130),
  (835716204642, 350125066792),
  (284714149137, 1151869280646),
  (294511776529, 1151758524810),
  (657705804898, 1143083704644),
  (723856267425, 1173745111588),
  (174250562321, 698102604874),
  (838127395938, 1151869290896),
  (834906702946, 1151673344324),
  (294408984737, 1186774409865),
  (296523207946, 1186051154566),
  (631936001122, 1143083704644),
  (707079049889, 1173745115688),
  (310483952913, 1151869280646),
  (698272598100, 417787578756),
  (698545750689, 593387213352),
  (174236144401, 1152406299698),
  (698243762260, 593387260200),
  (723856267425, 1173745111620),
  (174250562321, 698102604938),
  (837825143569, 1151891300744),
  (174235882257, 1152429367690),
  (104459806818, 1143279395205),
  (837823308561, 1242063590448),
  (174234047249, 1246895576114),
  (838094365794, 1151673639236),
  (698243237972, 593345319300),
  (296959906465, 1186640192041),
  (174250824465, 698211652658),
  (698273122388, 417762413608),
  (723855480993, 1173753504392),
  (174235882257, 1152431464842),
  (698239567956, 421588569128),
  (723862558881, 623989297476),
  (174252659473, 1144779202954),
  (698276792404, 314708365700),
  (296909574817, 1178040082985),
  (174234047249, 1255485510706)]

def assignment (k : Index) (v : Atom) : Bool :=
  let i := 3 * v.1.val + v.2.val
  let bits := models[k.val]?.getD (0, 0)
  if i < 40 then bits.1.testBit i else bits.2.testBit (i-40)

def vertexIndex (v : Vertex) : Index := Fin.ofNat 186 v.val

def edgeIndex (e : Vertex × Vertex) (c : Color) : Index :=
  Fin.ofNat 186 (27 + 3 * edgeList.idxOf e + c.val)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem vertexChecked : ∀ (v : Vertex) (k : Index), k ≠ vertexIndex v →
    ∃ c : Color, assignment k (v,c) = true := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem differentChecked : ∀ (v : Vertex) (a b : Color), a ≠ b → ∀ k : Index,
    assignment k (v,a) = false ∨ assignment k (v,b) = false := by decide +kernel

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem edgeChecked : ∀ e : Vertex × Vertex, e ∈ edges → ∀ (c : Color) (k : Index),
    k ≠ edgeIndex e c → assignment k (e.1,c) = false ∨ assignment k (e.2,c) = false := by
  decide +kernel

theorem literal_sound {a : Atom → Bool} {C : Clause Atom} (h : ClauseSat a C) :
    LinClauseSat a (linOfClause C) := by
  obtain ⟨⟨v,b⟩, hm, hv⟩ := h
  refine ⟨(({v} : Finset Atom),b), Finset.mem_image.mpr ⟨(v,b),hm,rfl⟩, ?_⟩
  change a v = b at hv
  cases b <;> simp [LinEqSat, Finset.filter_singleton, hv]

def points (k : Index) (a : Atom → Bool) : Prop := a = assignment k

def lifted : Set (LinClause Atom) := (fun C => linOfClause C) '' axioms

theorem separated : ∀ R ∈ lifted, ∃ k0 : Index, ∀ k, k ≠ k0 →
    ∀ a, points k a → LinClauseSat a R := by
  rintro R ⟨C, hc, rfl⟩
  rcases hc with (⟨v, rfl⟩ | ⟨v, c, d, hcd, rfl⟩) | ⟨edge, he, c, rfl⟩
  · refine ⟨vertexIndex v, ?_⟩
    intro k hk a ha
    change a = assignment k at ha
    subst a
    obtain ⟨c, h⟩ := vertexChecked v k hk
    exact literal_sound ⟨((v,c),true), Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, h⟩
  · refine ⟨0, ?_⟩
    intro k hk a ha
    change a = assignment k at ha
    subst a
    rcases differentChecked v c d hcd k with h | h
    · exact literal_sound ⟨((v,c),false), by simp, h⟩
    · exact literal_sound ⟨((v,d),false), by simp, h⟩
  · refine ⟨edgeIndex edge c, ?_⟩
    intro k hk a ha
    change a = assignment k at ha
    subst a
    rcases edgeChecked edge he c k hk with h | h
    · exact literal_sound ⟨((edge.1,c),false), by simp, h⟩
    · exact literal_sound ⟨((edge.2,c),false), by simp, h⟩

theorem minimum {π : List (LinClause Atom)} (h : IsLinRefutation axioms π) : 371 ≤ π.length := by
  have mem : ∀ C ∈ ({∅} : Finset (LinClause Atom)), C ∈ π := by
    intro C hc
    have eq : C = ∅ := Finset.mem_singleton.mp hc
    simpa only [eq] using h.2
  have cover : Hit points Finset.univ ({∅} : Finset (LinClause Atom)) := by
    intro k hk
    refine ⟨assignment k, rfl, ∅, by simp, ?_⟩
    rintro ⟨q, hq, _⟩
    simpa only [Finset.notMem_empty] using hq
  have count := plain lifted points separated h.1 ({∅} : Finset (LinClause Atom)) Finset.univ mem cover
  have bound : 2 * 186 ≤ π.length + 1 := by simpa using count
  omega

end PEqualNP.Outside.L_pcx_720

open PEqualNP.Outside.L_pcx_720 in
theorem PEqualNP.Outside.L_pcx_720 : (¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 27 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (({C | ∃ v : Fin 27, C = Finset.univ.image (fun c : Fin 3 => ((v, c), true))} ∪ {C | ∃ (v : Fin 27) (c c' : Fin 3), c ≠ c' ∧ C = {((v, c), false), ((v, c'), false)}} ∪ {C | ∃ e ∈ ({(0, 1), (0, 2), (0, 12), (0, 17), (0, 22), (0, 26), (1, 2), (1, 13), (1, 16), (1, 21), (1, 25), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (2, 18), (3, 9), (3, 10), (3, 14), (4, 10), (4, 11), (4, 19), (4, 20), (5, 12), (5, 13), (5, 23), (5, 24), (6, 14), (6, 15), (6, 21), (6, 22), (7, 16), (7, 17), (7, 25), (7, 26), (8, 18), (8, 19), (8, 23), (9, 11), (9, 15), (10, 13), (11, 12), (14, 17), (15, 16), (18, 20), (18, 24), (19, 22), (20, 21), (23, 26), (24, 25)} : Finset (Fin 27 × Fin 27)), ∃ c : Fin 3, C = {((e.1, c), false), ((e.2, c), false)}}) : Set (PEqualNP.ProofComplexity.Clause (Fin 27 × Fin 3))) π ∧ π.length ≤ 300)) := by
  rintro ⟨π, valid, claimed⟩
  have required := minimum valid
  omega
