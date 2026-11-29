import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2008

open Finset
open scoped BigOperators

abbrev Word (α : Type) := Finset α

def count [DecidableEq α] (a b : Word α) (i : α) : Nat :=
  (if i ∈ a then 1 else 0) + (if i ∈ b then 1 else 0)

def rect [DecidableEq α] (a b c d : Word α) : Prop :=
  a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    a ∪ b = c ∪ d ∧ a ∩ b = c ∩ d

def good [DecidableEq α] (t : Nat) (P : Finset (Word α)) : Prop :=
  ∀ a b c d, rect a b c d → t ≤ (P ∩ {a,b,c,d}).card

def cost (n t : Nat) : Nat :=
  if n = 2 then t else if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 7 else 8

-- Witnesses for the four allowed distances.
def pins2 (t : Nat) : Finset (Word (Fin 2)) :=
  if t = 1 then {∅} else if t = 2 then {∅,{0}} else if t = 3 then {∅,{0},{1}}
  else {∅,{0},{1},{0,1}}

def pins3 (t : Nat) : Finset (Word (Fin 3)) :=
  if t = 1 then {{0},{1},{2}}
  else if t = 2 then {∅,{0,1},{0,2},{1,2}}
  else if t = 3 then {{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}}
  else {∅,{0},{1},{2},{0,1},{0,2},{1,2},{0,1,2}}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem test2 : ∀ t : Fin 4, good (t.val + 1) (pins2 (t.val + 1)) := by
  simp only [good, rect]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem test3 : ∀ t : Fin 4, good (t.val + 1) (pins3 (t.val + 1)) := by
  simp only [good, rect]
  decide +kernel


-- Each listed rectangle gives a necessary constraint on the selected pins.
def cert2 : List (Word (Fin 2) × Word (Fin 2) × Word (Fin 2) × Word (Fin 2)) :=
  [(∅,{0,1},{0},{1})]

theorem certRect2 : ∀ q ∈ cert2, rect q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  intro q h
  simp only [cert2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl <;> unfold rect <;> decide

def hits2 (t : Nat) (P : Finset (Word (Fin 2))) : Bool :=
  cert2.all fun (a,b,c,d) => decide (t ≤ (P ∩ {a,b,c,d}).card)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower2_1 : ∀ P : Finset (Word (Fin 2)),
    hits2 1 P = true → 1 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower2_2 : ∀ P : Finset (Word (Fin 2)),
    hits2 2 P = true → 2 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower2_3 : ∀ P : Finset (Word (Fin 2)),
    hits2 3 P = true → 3 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower2_4 : ∀ P : Finset (Word (Fin 2)),
    hits2 4 P = true → 4 ≤ P.card := by
  decide +kernel

theorem opt2 (t : Nat) (ht : 1 ≤ t) (ht' : t ≤ 4) :
    (good t (pins2 t) ∧ (pins2 t).card = cost 2 t) ∧
    ∀ P : Finset (Word (Fin 2)), good t P → cost 2 t ≤ P.card := by
  have hl (P : Finset (Word (Fin 2))) (h : good t P) : hits2 t P = true := by
    apply List.all_eq_true.mpr
    rintro ⟨a,b,c,d⟩ hq
    exact decide_eq_true (h a b c d (certRect2 _ hq))
  have ht'' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht'' with rfl | rfl | rfl | rfl
  · exact ⟨⟨test2 0, by decide⟩, fun P h => lower2_1 P (hl P h)⟩
  · exact ⟨⟨test2 1, by decide⟩, fun P h => lower2_2 P (hl P h)⟩
  · exact ⟨⟨test2 2, by decide⟩, fun P h => lower2_3 P (hl P h)⟩
  · exact ⟨⟨test2 3, by decide⟩, fun P h => lower2_4 P (hl P h)⟩

def cert3 : List (Word (Fin 3) × Word (Fin 3) × Word (Fin 3) × Word (Fin 3)) :=
  [(∅,{0,1},{0},{1}),
   (∅,{0,2},{0},{2}),
   (∅,{1,2},{1},{2}),
   (∅,{0,1,2},{0},{1,2}),
   (∅,{0,1,2},{1},{0,2}),
   (∅,{0,1,2},{0,1},{2}),
   ({0},{1,2},{1},{0,2}),
   ({0},{1,2},{0,1},{2}),
   ({0},{0,1,2},{0,1},{0,2}),
   ({1},{0,2},{0,1},{2}),
   ({1},{0,1,2},{0,1},{1,2}),
   ({2},{0,1,2},{0,2},{1,2})]

theorem certRect3 : ∀ q ∈ cert3, rect q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  intro q h
  simp only [cert3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold rect <;> decide

def hits3 (t : Nat) (P : Finset (Word (Fin 3))) : Bool :=
  cert3.all fun (a,b,c,d) => decide (t ≤ (P ∩ {a,b,c,d}).card)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower3_1 : ∀ P : Finset (Word (Fin 3)),
    hits3 1 P = true → 3 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower3_2 : ∀ P : Finset (Word (Fin 3)),
    hits3 2 P = true → 4 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower3_3 : ∀ P : Finset (Word (Fin 3)),
    hits3 3 P = true → 7 ≤ P.card := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem lower3_4 : ∀ P : Finset (Word (Fin 3)),
    hits3 4 P = true → 8 ≤ P.card := by
  decide +kernel

theorem opt3 (t : Nat) (ht : 1 ≤ t) (ht' : t ≤ 4) :
    (good t (pins3 t) ∧ (pins3 t).card = cost 3 t) ∧
    ∀ P : Finset (Word (Fin 3)), good t P → cost 3 t ≤ P.card := by
  have hl (P : Finset (Word (Fin 3))) (h : good t P) : hits3 t P = true := by
    apply List.all_eq_true.mpr
    rintro ⟨a,b,c,d⟩ hq
    exact decide_eq_true (h a b c d (certRect3 _ hq))
  have ht'' : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases ht'' with rfl | rfl | rfl | rfl
  · exact ⟨⟨test3 0, by decide⟩, fun P h => lower3_1 P (hl P h)⟩
  · exact ⟨⟨test3 1, by decide⟩, fun P h => lower3_2 P (hl P h)⟩
  · exact ⟨⟨test3 2, by decide⟩, fun P h => lower3_3 P (hl P h)⟩
  · exact ⟨⟨test3 3, by decide⟩, fun P h => lower3_4 P (hl P h)⟩

theorem same_count [DecidableEq α] {a b c d : Word α} (h : a ∪ b = c ∪ d)
    (h' : a ∩ b = c ∩ d) (i : α) : count a b i = count c d i := by
  have hu := congrArg (fun s : Word α => i ∈ s) h
  have hi := congrArg (fun s : Word α => i ∈ s) h'
  simp only [mem_union, mem_inter, eq_iff_iff] at hu hi
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    by_cases hc : i ∈ c <;> by_cases hd : i ∈ d <;>
    simp_all [count]

theorem count_union_inter [DecidableEq α] {a b c d : Word α}
    (h : ∀ i, count a b i = count c d i) : a ∪ b = c ∪ d ∧ a ∩ b = c ∩ d := by
  constructor <;> ext i <;> specialize h i <;>
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    by_cases hc : i ∈ c <;> by_cases hd : i ∈ d <;>
    simp_all [count]

theorem count_swap [DecidableEq α] (a b : Word α) (i : α) :
    count a b i = count b a i := by simp [count, Nat.add_comm]

theorem cancel_left [DecidableEq α] {a b d : Word α}
    (h : ∀ i, count a b i = count a d i) : b = d := by
  ext i
  specialize h i
  simp only [count, Nat.add_left_cancel_iff] at h
  by_cases hi : i ∈ b <;> by_cases hj : i ∈ d <;> simp_all

theorem double_left [DecidableEq α] {a c d : Word α}
    (h : ∀ i, count a a i = count c d i) : a = c := by
  ext i
  specialize h i
  by_cases ha : i ∈ a <;> by_cases hc : i ∈ c <;> by_cases hd : i ∈ d <;>
    simp_all [count]

theorem rect_of_diff [DecidableEq α] {a b c d : Word α}
    (h : ∀ i, count a b i = count c d i) (hne : ({a,b} : Finset _) ≠ {c,d}) :
    rect a b c d := by
  have hac : a ≠ c := by
    rintro rfl
    have := cancel_left h
    exact hne (by rw [this])
  have had : a ≠ d := by
    rintro rfl
    have eq := cancel_left (fun i => (h i).trans (count_swap c a i))
    exact hne (by rw [eq, Finset.pair_comm])
  have hbc : b ≠ c := by
    rintro rfl
    have eq := cancel_left (fun i => (count_swap b a i).trans (h i))
    exact hne (by rw [eq, Finset.pair_comm])
  have hbd : b ≠ d := by
    rintro rfl
    have eq := cancel_left (fun i => (count_swap b a i).trans ((h i).trans (count_swap c b i)))
    exact hne (by rw [eq])
  have hab : a ≠ b := by
    rintro rfl
    exact hac (double_left h)
  have hcd : c ≠ d := by
    rintro rfl
    exact hac (double_left (fun i => (h i).symm)).symm
  exact ⟨hab,hcd,hac,had,hbc,hbd,count_union_inter h⟩

theorem count_filter {a b : Word α} [DecidableEq α] (h : a ≠ b) (i : α) :
    (({a,b} : Finset (Word α)).filter (fun x => i ∈ x)).card = count a b i := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;>
    simp [filter_insert, ha, hb, count, h, filter_singleton]

theorem count_clip [DecidableEq α] (s a b : Word α) (i : α) :
    count (a ∩ s) (b ∩ s) i = if i ∈ s then count a b i else 0 := by
  by_cases hi : i ∈ s <;> simp [count,hi]

theorem map_rect [DecidableEq α] [DecidableEq β] (e : α ↪ β) (a b c d : Word α) :
    rect (a.map e) (b.map e) (c.map e) (d.map e) ↔ rect a b c d := by
  simp only [rect, ← map_union, ← map_inter, map_inj, (map_injective e).ne_iff]

def wordEmbedding (e : α ↪ β) : Word α ↪ Word β := ⟨map e, map_injective e⟩

theorem card_map_rect [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (P : Finset (Word α)) (a b c d : Word α) :
    (P.map (wordEmbedding e) ∩ {a.map e,b.map e,c.map e,d.map e}).card =
      (P ∩ {a,b,c,d}).card := by
  have hm : ({a,b,c,d} : Finset (Word α)).map (wordEmbedding e) =
      {a.map e,b.map e,c.map e,d.map e} := by
    simp [map_insert, wordEmbedding]
  rw [← hm, ← map_inter, card_map]

theorem embed_block [DecidableEq α] {s : Word α} {n : Nat} (h : s.card = n) :
    ∃ e : Fin n ↪ α, ∀ x : Word α, x ⊆ s ↔ ∃ y : Word (Fin n), y.map e = x := by
  classical
  let f : s ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using h)
  let e : Fin n ↪ α := f.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))
  refine ⟨e, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · refine ⟨univ.filter (fun j => e j ∈ x), ?_⟩
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact hj
    · intro hi
      refine ⟨f ⟨i,hx hi⟩, ?_, ?_⟩
      · simpa [e] using hi
      · simp [e]
  · rintro ⟨y,rfl⟩ i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (f.symm j).property

def localGood [DecidableEq α] (s : Word α) (t : Nat) (P : Finset (Word α)) : Prop :=
  ∀ a b c d, a ⊆ s → b ⊆ s → c ⊆ s → d ⊆ s → rect a b c d →
    t ≤ (P ∩ {a,b,c,d}).card

theorem block_opt [DecidableEq α] {s : Word α} {n t : Nat} (hn : s.card = n)
    {Q : Finset (Word (Fin n))} (hQ : good t Q)
    (hcard : Q.card = cost n t) (hmin : ∀ P : Finset (Word (Fin n)), good t P → cost n t ≤ P.card) :
    (∃ P, (∀ x ∈ P, x ⊆ s) ∧ localGood s t P ∧ P.card = cost n t) ∧
    ∀ P : Finset (Word α), (∀ x ∈ P, x ⊆ s) → localGood s t P → cost n t ≤ P.card := by
  classical
  obtain ⟨e,he⟩ := embed_block hn
  constructor
  · refine ⟨Q.map (wordEmbedding e), ?_, ?_, by simpa using hcard⟩
    · intro x hx
      obtain ⟨y,_,hy⟩ := mem_map.mp hx
      exact (he x).mpr ⟨y,hy⟩
    · intro a b c d ha hb hc hd hr
      obtain ⟨a,rfl⟩ := (he a).mp ha
      obtain ⟨b,rfl⟩ := (he b).mp hb
      obtain ⟨c,rfl⟩ := (he c).mp hc
      obtain ⟨d,rfl⟩ := (he d).mp hd
      rw [card_map_rect]
      exact hQ _ _ _ _ ((map_rect e _ _ _ _).mp hr)
  · intro P hP hg
    let T : Finset (Word (Fin n)) := univ.filter (fun y => y.map e ∈ P)
    have hT : T.map (wordEmbedding e) = P := by
      ext x
      rw [mem_map]
      change (∃ y ∈ T, y.map e = x) ↔ x ∈ P
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (mem_filter.mp hy).2
      · intro hx
        obtain ⟨y,rfl⟩ := (he x).mp (hP x hx)
        exact ⟨y, mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have hgood : good t T := by
      intro a b c d hr
      rw [← card_map_rect e, hT]
      exact hg _ _ _ _ ((he _).mpr ⟨a,rfl⟩) ((he _).mpr ⟨b,rfl⟩)
        ((he _).mpr ⟨c,rfl⟩) ((he _).mpr ⟨d,rfl⟩) ((map_rect e _ _ _ _).mpr hr)
    rw [← hT, card_map]
    exact hmin T hgood

theorem orient_count [DecidableEq α] {a b c d : Word α} {i : α}
    (ha : i ∈ a) (hb : i ∉ b) (h : count a b i = count c d i) :
    (i ∈ c ∧ i ∉ d) ∨ (i ∈ d ∧ i ∉ c) := by
  by_cases hc : i ∈ c <;> by_cases hd : i ∈ d <;> simp_all [count]

theorem pairs_aligned [DecidableEq α] {a b c d : Word α} {i : α}
    (ha : i ∈ a) (hd : i ∉ d) (h : ({a,b} : Finset _) = {c,d}) : a = c := by
  have hm : a ∈ ({c,d} : Finset _) := h ▸ mem_insert_self _ _
  rcases (mem_insert.mp hm) with h' | h'
  · exact h'
  · have h' := mem_singleton.mp h'
    exact False.elim (hd (h' ▸ ha))

theorem reconstruct_aligned [DecidableEq α] {B : Finset (Word α)} {a b c d : Word α}
    (covers : ∀ i j : α, i ≠ j → ∃! s : Word α, s ∈ B ∧ i ∈ s ∧ j ∈ s)
    (h : ∀ i, count a b i = count c d i)
    (proj : ∀ s ∈ B, ({a ∩ s,b ∩ s} : Finset _) = {c ∩ s,d ∩ s})
    {i : α} (ha : i ∈ a) (hc : i ∈ c) (hd : i ∉ d) :
    ({a,b} : Finset _) = {c,d} := by
  have eq : a = c := by
    ext j
    by_cases hij : i = j
    · subst j
      simp [ha,hc]
    · obtain ⟨s,⟨hs,his,hjs⟩,_⟩ := covers i j hij
      have he := pairs_aligned (mem_inter.mpr ⟨ha,his⟩)
        (fun h => hd (mem_inter.mp h).1) (proj s hs)
      simpa [hjs] using congrArg (fun x : Word α => j ∈ x) he
  subst c
  rw [cancel_left h]

theorem reconstruct [DecidableEq α] {B : Finset (Word α)} {a b c d : Word α}
    (covers : ∀ i j : α, i ≠ j → ∃! s : Word α, s ∈ B ∧ i ∈ s ∧ j ∈ s)
    (h : ∀ i, count a b i = count c d i) (hab : a ≠ b)
    (proj : ∀ s ∈ B, ({a ∩ s,b ∩ s} : Finset _) = {c ∩ s,d ∩ s}) :
    ({a,b} : Finset _) = {c,d} := by
  classical
  have forward {x y : Word α}
      (he : ∀ i, count x y i = count c d i)
      (hp : ∀ s ∈ B, ({x ∩ s,y ∩ s} : Finset _) = {c ∩ s,d ∩ s})
      {i : α} (hx : i ∈ x) (hy : i ∉ y) : ({x,y} : Finset _) = {c,d} := by
    rcases orient_count hx hy (he i) with ⟨hc,hd⟩ | ⟨hd,hc⟩
    · exact reconstruct_aligned covers he hp hx hc hd
    · rw [pair_comm c d]
      exact reconstruct_aligned covers (fun i => (he i).trans (count_swap c d i))
        (fun s hs => (hp s hs).trans (pair_comm _ _)) hx hd hc
  have hp : ∃ i : α, (i ∈ a ∧ i ∉ b) ∨ (i ∈ b ∧ i ∉ a) := by
    by_contra hn
    push Not at hn
    exact hab (Finset.ext (fun i => ⟨(hn i).1, (hn i).2⟩))
  obtain ⟨i,⟨ha,hb⟩ | ⟨hb,ha⟩⟩ := hp
  · exact forward h proj ha hb
  · rw [pair_comm a b]
    exact forward (fun i => (count_swap b a i).trans (h i))
      (fun s hs => (pair_comm _ _).trans (proj s hs)) hb ha

theorem small_projection [DecidableEq α] {a b c d s u : Word α}
    (ha : a ⊆ s) (hb : b ⊆ s) (hc : c ⊆ s) (hd : d ⊆ s)
    (small : ∀ i ∈ s ∩ u, ∀ j ∈ s ∩ u, i = j)
    (h : ∀ i, count a b i = count c d i) :
    ({a ∩ u,b ∩ u} : Finset _) = {c ∩ u,d ∩ u} := by
  classical
  by_contra hn
  have rr := rect_of_diff (fun i => by simp only [count_clip, h i]) hn
  have clip (x : Word α) (hx : x ⊆ s) : x ∩ u ⊆ s ∩ u :=
    fun z hz => mem_inter.mpr ⟨hx (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  have two (x : Word α) (hx : x ⊆ s ∩ u) : x = ∅ ∨ x = s ∩ u := by
    rcases x.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · exact Or.inl he
    · right
      apply subset_antisymm hx
      intro j hj
      exact (small i (hx hi) j hj) ▸ hi
  rcases two _ (clip a ha) with h₁ | h₁ <;>
    rcases two _ (clip b hb) with h₂ | h₂ <;>
    rcases two _ (clip c hc) with h₃ | h₃ <;>
    simp_all [rect]

noncomputable section

def pack (s : Word α) : Word α ↪ Word α × Word α :=
  ⟨fun x => (s,x), fun _ _ h => congrArg Prod.snd h⟩

def keyset [DecidableEq α] (B : Finset (Word α)) (P : Word α → Finset (Word α)) :
    Finset (Word α × Word α) :=
  B.biUnion fun s => (P s).image fun x => (s,x)

theorem key_mem [DecidableEq α] {B : Finset (Word α)} {P : Word α → Finset (Word α)}
    (q : Word α × Word α) : q ∈ keyset B P ↔ q.1 ∈ B ∧ q.2 ∈ P q.1 := by
  rcases q with ⟨s,x⟩
  simp [keyset, mem_biUnion, mem_image]

theorem key_card [DecidableEq α] (B : Finset (Word α)) (P : Word α → Finset (Word α)) :
    (keyset B P).card = ∑ s ∈ B, (P s).card := by
  have h (s : Word α) : ((P s).image (fun x => (s,x))) = (P s).map (pack s) :=
    (map_eq_image (pack s) (P s)).symm
  simp only [keyset, h]
  rw [card_biUnion]
  · simp
  · intro s _ u _ hne
    apply disjoint_left.mpr
    rintro q hq hq'
    obtain ⟨x,_,rfl⟩ := mem_map.mp hq
    obtain ⟨y,_,hy⟩ := mem_map.mp hq'
    exact hne (congrArg Prod.fst hy).symm

def marginals (R : Finset (Word α)) (i : α) : Nat := by
  classical
  exact (@Finset.filter _ (fun x => i ∈ x) (fun _ => Classical.propDecidable _) R).card

def hit [DecidableEq α] (R : Finset (Word α)) (q : Word α × Word α) : Prop :=
  ∃ x ∈ R, x ∩ q.1 = q.2

def reports [DecidableEq α] (K : Finset (Word α × Word α)) (R : Finset (Word α))
    (E : Finset (Word α × Word α)) : Finset (Word α × Word α) := by
  classical
  exact @Finset.filter _ (hit R) (fun _ => Classical.propDecidable _) (K \ E)

def distance [DecidableEq α] (K : Finset (Word α × Word α)) (R S : Finset (Word α)) :
    Finset (Word α × Word α) := by
  classical
  exact K.filter fun q => ¬ (hit R q ↔ hit S q)

theorem report_eq [DecidableEq α] {K E : Finset (Word α × Word α)}
    {R S : Finset (Word α)} : reports K R E = reports K S E ↔ distance K R S ⊆ E := by
  classical
  simp only [reports, distance, Finset.ext_iff, mem_filter, mem_sdiff, subset_iff]
  constructor
  · intro h q hq
    by_contra hq'
    exact hq.2 (by simpa [hq.1,hq'] using h q)
  · intro h q
    by_cases hq : q ∈ K <;> by_cases he : q ∈ E <;> simp [hq,he]
    by_contra hd
    exact he (h ⟨hq,hd⟩)

-- The difference set is the smallest erasure set that can hide a collision.
theorem decoder [DecidableEq α] (K : Finset (Word α × Word α)) (t : Nat) :
    (∃ read : (α → Nat) → Finset (Word α × Word α) → Finset (Word α × Word α) →
        Finset (Word α) → Prop,
      ∀ R : Finset (Word α), R.card = 2 →
      ∀ E, E ⊆ K → E.card < t →
      ∀ C, read (marginals R) E (reports K R E) C ↔ (R ∩ C).Nonempty) ↔
    ∀ R S : Finset (Word α), R.card = 2 → S.card = 2 →
      marginals R = marginals S → R ≠ S → t ≤ (distance K R S).card := by
  classical
  constructor
  · rintro ⟨read,hr⟩ R S hR hS hm hne
    by_contra! hlt
    let E := distance K R S
    have he : E ⊆ K := filter_subset _ _
    have hy : reports K R E = reports K S E := report_eq.mpr (Subset.rfl)
    apply hne
    ext x
    have hrx := hr R hR E he hlt {x}
    rw [hm,hy,hr S hS E he hlt {x}] at hrx
    simpa [Finset.Nonempty, and_comm] using hrx.symm
  · intro h
    refine ⟨fun m E Y C => ∃ S : Finset (Word α), S.card = 2 ∧
      marginals S = m ∧ reports K S E = Y ∧ (S ∩ C).Nonempty, ?_⟩
    intro R hR E he hlt C
    constructor
    · rintro ⟨S,hS,hm,hy,hC⟩
      have eq : S = R := by
        by_contra hne
        exact (Nat.not_le_of_gt hlt)
          ((h S R hS hR hm hne).trans (card_le_card (report_eq.mp hy)))
      simpa [eq] using hC
    · intro hc
      exact ⟨R,hR,rfl,rfl,hc⟩

theorem marg_pair [DecidableEq α] {a b : Word α} (hab : a ≠ b) (i : α) :
    marginals ({a,b} : Finset (Word α)) i = count a b i := by
  unfold marginals
  rw [Finset.filter_congr_decidable ({a,b} : Finset (Word α)) (fun x => i ∈ x)
    (fun _ => Classical.propDecidable _)]
  exact count_filter hab i

theorem hit_pair [DecidableEq α] (a b s x : Word α) :
    hit ({a,b} : Finset (Word α)) (s,x) ↔ x ∈ ({a ∩ s,b ∩ s} : Finset _) := by
  simp only [hit, mem_insert, mem_singleton]
  constructor
  · rintro ⟨y,rfl | rfl,h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨a, Or.inl rfl, h.symm⟩
    · exact ⟨b, Or.inr rfl, h.symm⟩

theorem pair_diff [DecidableEq α] {a b c d x : Word α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    ¬ (x ∈ ({a,b} : Finset _) ↔ x ∈ ({c,d} : Finset _)) ↔
      x ∈ ({a,b,c,d} : Finset _) := by
  classical
  simp only [mem_insert, mem_singleton]
  by_cases h₁ : x = a <;> by_cases h₂ : x = b <;>
    by_cases h₃ : x = c <;> by_cases h₄ : x = d <;> simp_all

theorem pack_in_distance [DecidableEq α] {B : Finset (Word α)}
    {P : Word α → Finset (Word α)} {a b c d s : Word α}
    (hs : s ∈ B) (hr : rect (a ∩ s) (b ∩ s) (c ∩ s) (d ∩ s)) :
    ((P s ∩ {a ∩ s,b ∩ s,c ∩ s,d ∩ s}).map (pack s)) ⊆
      distance (keyset B P) {a,b} {c,d} := by
  classical
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hq
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  change (s,x) ∈ _
  exact mem_filter.mpr ⟨(key_mem _).mpr ⟨hs,hx⟩, by
    simpa only [hit_pair, pair_diff hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1]
      using hx'⟩

theorem separation [DecidableEq α] {B : Finset (Word α)}
    (covers : ∀ i j : α, i ≠ j → ∃! s : Word α, s ∈ B ∧ i ∈ s ∧ j ∈ s)
    (P : Word α → Finset (Word α)) (t : Nat) :
    (∀ R S : Finset (Word α), R.card = 2 → S.card = 2 →
      marginals R = marginals S → R ≠ S → t ≤ (distance (keyset B P) R S).card) ↔
    ∀ s ∈ B, localGood s t (P s) := by
  classical
  constructor
  · intro sep s hs a b c d ha hb hc hd hr
    obtain ⟨hab,hcd,hac,had,hbc,hbd,hu,hi⟩ := hr
    have h := same_count hu hi
    have hR : ({a,b} : Finset _).card = 2 := card_eq_two.mpr ⟨a,b,hab,rfl⟩
    have hS : ({c,d} : Finset _).card = 2 := card_eq_two.mpr ⟨c,d,hcd,rfl⟩
    have hm : marginals ({a,b} : Finset _) = marginals ({c,d} : Finset _) := by
      funext i
      simpa only [marg_pair hab, marg_pair hcd] using h i
    have hne : ({a,b} : Finset _) ≠ {c,d} := by
      intro he
      have : a ∈ ({c,d} : Finset _) := he ▸ mem_insert_self _ _
      simpa [hac,had] using this
    refine (sep _ _ hR hS hm hne).trans ?_
    rw [← card_map (s := P s ∩ {a,b,c,d}) (pack s)]
    apply card_le_card
    intro q hq
    obtain ⟨hq,hx⟩ := mem_filter.mp hq
    obtain ⟨huB,hPx⟩ := (key_mem q).mp hq
    have eq : q.1 = s := by
      by_contra hn
      have small : ∀ i ∈ s ∩ q.1, ∀ j ∈ s ∩ q.1, i = j := by
        intro i hi j hj
        by_contra hij
        obtain ⟨u,_,uniq⟩ := covers i j hij
        exact hn ((uniq _ ⟨huB,(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩).trans
          (uniq _ ⟨hs,(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩).symm)
      have he := small_projection ha hb hc hd small h
      apply hx
      rcases q with ⟨u,x⟩
      simp only [hit_pair]
      rw [he]
    rcases q with ⟨u,x⟩
    change u = s at eq
    subst u
    refine mem_map.mpr ⟨x, mem_inter.mpr ⟨hPx, ?_⟩, rfl⟩
    simpa only [hit_pair, inter_eq_left.mpr ha, inter_eq_left.mpr hb,
      inter_eq_left.mpr hc, inter_eq_left.mpr hd, pair_diff hac had hbc hbd] using hx
  · intro hlocal R S hR hS hm hne
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hR
    obtain ⟨c,d,hcd,rfl⟩ := card_eq_two.mp hS
    have h (i : α) : count a b i = count c d i := by
      simpa only [marg_pair hab, marg_pair hcd] using congrFun hm i
    have hs : ∃ s ∈ B, ({a ∩ s,b ∩ s} : Finset _) ≠ {c ∩ s,d ∩ s} := by
      by_contra! hn
      exact hne (reconstruct covers h hab hn)
    obtain ⟨s,hs,hd⟩ := hs
    have hr := rect_of_diff (fun i => by simp only [count_clip, h i]) hd
    have H := hlocal s hs _ _ _ _ inter_subset_right inter_subset_right
      inter_subset_right inter_subset_right hr
    exact H.trans (by simpa only [card_map] using card_le_card (pack_in_distance hs hr))

end

theorem block_bounds [DecidableEq α] {s : Word α} {t : Nat}
    (hs : s.card = 2 ∨ s.card = 3) (ht : 1 ≤ t) (ht' : t ≤ 4) :
    (∃ P, (∀ x ∈ P, x ⊆ s) ∧ localGood s t P ∧ P.card = cost s.card t) ∧
    ∀ P : Finset (Word α), (∀ x ∈ P, x ⊆ s) → localGood s t P → cost s.card t ≤ P.card := by
  rcases hs with h | h
  · obtain ⟨⟨hq,hcard⟩,hmin⟩ := opt2 t ht ht'
    simpa only [h] using block_opt h hq hcard hmin
  · obtain ⟨⟨hq,hcard⟩,hmin⟩ := opt3 t ht ht'
    simpa only [h] using block_opt h hq hcard hmin

theorem sum_cost [DecidableEq α] (B : Finset (Word α))
    (sizes : ∀ s ∈ B, s.card = 2 ∨ s.card = 3) (t : Nat) :
    (∑ s ∈ B, cost s.card t) =
      (B.filter (fun s => s.card = 2)).card * t +
      (B.filter (fun s => s.card = 3)).card *
        (if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 7 else 8) := by
  let z := if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 7 else 8
  change _ = _ * t + _ * z
  have h : ∀ s ∈ B, cost s.card t =
      (if s.card = 2 then t else 0) + (if s.card = 3 then z else 0) := by
    intro s hs
    rcases sizes s hs with h | h <;> simp [cost,h,z]
  rw [sum_congr rfl h, sum_add_distrib, ← sum_filter, ← sum_filter]
  simp

end PEqualNP.Outside.L_lib_2008

open PEqualNP.Outside.L_lib_2008 in
theorem PEqualNP.Outside.L_lib_2008 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k t budget : Nat), 1 ≤ t → t ≤ 4 →
  let W := Finset (Fin k)
  ∀ B : Finset W, (∀ s ∈ B, s.card = 2 ∨ s.card = 3) →
    (∀ i j : Fin k, i ≠ j → ∃! s : W, s ∈ B ∧ i ∈ s ∧ j ∈ s) →
    let marg := fun (R : Finset W) (i : Fin k) => (R.filter (fun x => i ∈ x)).card
    let keys := fun (P : W → Finset W) =>
      B.biUnion (fun s => (P s).image (fun a => (s,a)))
    (∃ P : W → Finset W, (∀ s ∈ B, ∀ a ∈ P s, a ⊆ s) ∧ (keys P).card ≤ budget ∧
      ∃ read : (Fin k → Nat) → Finset (W × W) → Finset (W × W) → Finset W → Prop,
        ∀ R : Finset W, R.card = 2 →
          ∀ E : Finset (W × W), E ⊆ keys P → E.card < t →
            let yes := ((keys P) \ E).filter (fun q => ∃ x ∈ R, x ∩ q.1 = q.2)
            ∀ C : Finset W, read (marg R) E yes C ↔ (R ∩ C).Nonempty) ↔
      (B.filter (fun s => s.card = 2)).card * t +
      (B.filter (fun s => s.card = 3)).card *
        (if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 7 else 8) ≤ budget := by
  classical
  dsimp only
  intro k t budget ht ht' B sizes covers
  suffices h : (∃ P, (∀ s ∈ B, ∀ a ∈ P s, a ⊆ s) ∧ (keyset B P).card ≤ budget ∧
    ∃ read : (Fin k → Nat) → Finset (Word (Fin k) × Word (Fin k)) →
        Finset (Word (Fin k) × Word (Fin k)) → Finset (Word (Fin k)) → Prop,
      ∀ R : Finset (Word (Fin k)), R.card = 2 →
        ∀ E, E ⊆ keyset B P → E.card < t →
        ∀ C, read (marginals R) E (reports (keyset B P) R E) C ↔ (R ∩ C).Nonempty) ↔
    (B.filter (fun s => s.card = 2)).card * t +
      (B.filter (fun s => s.card = 3)).card *
        (if t = 1 then 3 else if t = 2 then 4 else if t = 3 then 7 else 8) ≤ budget by
    simp only [keyset, marginals, reports, hit] at h
    convert h using 20 <;> first | rfl | (solve | simp only [hit, Finset.ext_iff, Finset.mem_inter]) | exact Subsingleton.elim _ _
  rw [← sum_cost B sizes t]
  constructor
  · rintro ⟨P,hP,hbudget,hread⟩
    have hl := (separation covers P t).mp ((decoder _ _).mp hread)
    rw [key_card] at hbudget
    exact (Finset.sum_le_sum fun s hs =>
      (block_bounds (sizes s hs) ht ht').2 _ (hP s hs) (hl s hs)).trans hbudget
  · intro hbudget
    have hex : ∀ s : Word (Fin k), ∃ P, s ∈ B →
        (∀ a ∈ P, a ⊆ s) ∧ localGood s t P ∧ P.card = cost s.card t := by
      intro s
      by_cases hs : s ∈ B
      · obtain ⟨P,hP,hgood,hcard⟩ := (block_bounds (sizes s hs) ht ht').1
        exact ⟨P,fun _ => ⟨hP,hgood,hcard⟩⟩
      · exact ⟨∅,fun h => (hs h).elim⟩
    choose P hP using hex
    refine ⟨P,fun s hs => (hP s hs).1,?_,(decoder _ _).mpr ?_⟩
    · rw [key_card, Finset.sum_congr rfl (fun s hs => (hP s hs).2.2)]
      exact hbudget
    · exact (separation covers P t).mpr (fun s hs => (hP s hs).2.1)
