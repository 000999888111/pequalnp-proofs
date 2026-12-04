import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_146.Residual

abbrev V := BitVec 16

def a : V := 311

def b : V := 1600

def core : List V := [15,112,1792,4369,546,1092]

def base : Finset V := core.toFinset

def operation (x y z : V) : Prop := z = x &&& y ∨ z = x ||| y


def goals : Finset V := {a, b}

def Live : ℕ → Finset V → Prop
  | 0, s => s = goals
  | k+1, s => Live k s ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r)

lemma live_pad {k l : ℕ} {s : Finset V} (h : Live k s) (hle : k ≤ l) : Live l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma live_first {k : ℕ} {s : Finset V} (h : Live (k+1) s) :
    s = goals ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with h | h
    · rcases ih h with h | ⟨x, y, z, r, hxy, hop, hz, hs, hl⟩
      · exact .inl h
      · exact .inr ⟨x, y, z, r, hxy, hop, hz, hs, .inl hl⟩
    · exact .inr h

lemma live_card {k : ℕ} {s : Finset V} (h : Live k s) : s.card ≤ k+2 := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, _, hz, rfl, h⟩
    · have := ih h
      omega
    · have hzr : z ∉ r := fun hz' => hz (by simp [hz'])
      have h' := ih h
      rw [Finset.card_insert_of_notMem hzr] at h'
      have h₁ := Finset.card_insert_le x (insert y r)
      have h₂ := Finset.card_insert_le y r
      omega



def Separates (u v : Fin 16) (x : V) : Prop :=
  x.getLsbD u.val = true ∧ x.getLsbD v.val = false

lemma op_separates {u v : Fin 16} {x y z : V} (ho : operation x y z) (h : Separates u v z) :
    Separates u v x ∨ Separates u v y := by
  rcases ho with rfl | rfl <;> revert h <;>
    simp only [Separates, BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases x.getLsbD u.val <;> cases x.getLsbD v.val <;>
    cases y.getLsbD u.val <;> cases y.getLsbD v.val <;> simp

lemma live_separates {k : ℕ} {s : Finset V} (u v : Fin 16)
    (g : Separates u v a ∨ Separates u v b) (h : Live k s) : ∃ z ∈ s, Separates u v z := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    rcases g with h | h
    · exact ⟨a, by simp [goals], h⟩
    · exact ⟨b, by simp [goals], h⟩
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, ho, _, rfl, h⟩
    · exact ih h
    · obtain ⟨q, hq, hsep⟩ := ih h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases op_separates ho hsep with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      · exact ⟨q, by simp [hq], hsep⟩




lemma forced_input (x : V) (hx : x ∈ base) :
    ∃ u v, (Separates u v a ∨ Separates u v b) ∧
      ∀ z ∈ base, Separates u v z → z = x := by
  have aux (u v : Fin 16) (x : V)
      (h : ∀ i : Fin 6, Separates u v (core.getD i.val 0) → core.getD i.val 0 = x) :
      ∀ z ∈ base, Separates u v z → z = x := by
    intro z hz hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      using h ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hs)
  simp only [base, core, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 12, by unfold Separates; decide, aux 0 12 _ (by unfold Separates; decide)⟩
  · exact ⟨4, 12, by unfold Separates; decide, aux 4 12 _ (by unfold Separates; decide)⟩
  · exact ⟨8, 12, by unfold Separates; decide, aux 8 12 _ (by unfold Separates; decide)⟩
  · exact ⟨0, 3, by unfold Separates; decide, aux 0 3 _ (by unfold Separates; decide)⟩
  · exact ⟨1, 3, by unfold Separates; decide, aux 1 3 _ (by unfold Separates; decide)⟩
  · exact ⟨2, 3, by unfold Separates; decide, aux 2 3 _ (by unfold Separates; decide)⟩

lemma live_from_core {k : ℕ} {s : Finset V} (hs : s ⊆ base) (h : Live k s) : Live k base := by
  suffices s = base by rwa [this] at h
  apply Finset.Subset.antisymm hs
  intro x hx
  obtain ⟨u, v, g, hu⟩ := forced_input x hx
  obtain ⟨z, hz, hv⟩ := live_separates u v g h
  exact (hu z (hs hz) hv) ▸ hz




end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def cutUV (i : Fin 54) : Fin 16 × Fin 16 :=
  ([(0,3),(0,6),(0,9),(0,10),(0,12),(1,3),(1,6),(1,9),(1,10),(1,12),(2,3),(2,6),(2,9),(2,10),(2,12),(4,3),(4,6),(4,9),(4,10),(4,12),(5,3),(5,6),(5,9),(5,10),(5,12),(8,3),(8,6),(8,9),(8,10),(8,12),(6,0),(6,1),(6,2),(6,3),(6,4),(6,5),(6,8),(6,12),(9,0),(9,1),(9,2),(9,3),(9,4),(9,5),(9,8),(9,12),(10,0),(10,1),(10,2),(10,3),(10,4),(10,5),(10,8),(10,12)] : List (Fin 16 × Fin 16)).getD i.val (0,0)

def semanticCode (x : V) : BitVec 54 :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 54 =>
    x.getLsbD (cutUV i).1.val && !x.getLsbD (cutUV i).2.val))).setWidth 54

lemma semanticCode_spec (x : V) (i : Fin 54) :
    (semanticCode x).getLsbD i.val = true ↔ Separates (cutUV i).1 (cutUV i).2 x := by
  simp only [semanticCode, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos i.isLt, Option.getD_some]
  simp [Separates]

def nibble (x : V) (q : Fin 4) : BitVec 4 := (x >>> (4*q.val)).setWidth 4

def chunk (table : List (List (BitVec 54))) (q : Fin 4) (t : BitVec 4) : BitVec 54 :=
  (table.getD q.val []).getD t.toNat 0

def expand (table : List (List (BitVec 54))) (x : V) : BitVec 54 :=
  chunk table 0 (nibble x 0) ||| chunk table 1 (nibble x 1) |||
    chunk table 2 (nibble x 2) ||| chunk table 3 (nibble x 3)

def tableSource : List (List (BitVec 54)) := [[0,31,992,1023,31744,31775,32736,32767,0,31,992,1023,31744,31775,32736,32767],[0,1015808,32505856,33521664,273804165120,273805180928,273836670976,273837686784,0,1015808,32505856,33521664,273804165120,273805180928,273836670976,273837686784],[0,1040187392,70093866270720,70094906458112,17944029765304320,17944030805491712,18014123631575040,18014124671762432,0,1040187392,70093866270720,70094906458112,17944029765304320,17944030805491712,18014123631575040,18014124671762432],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_0 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 0 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 0) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_1 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 1 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 1) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_2 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 2 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 2) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma source_chunk_3 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableSource 3 t).getLsbD i.val =
      (decide ((cutUV i).1.val / 4 = 3) && t.getLsbD ((cutUV i).1.val % 4)) := by decide +kernel

lemma expand_source (x : V) (i : Fin 54) :
    (expand tableSource x).getLsbD i.val = x.getLsbD (cutUV i).1.val := by
  simp only [expand,BitVec.getLsbD_or,source_chunk_0,source_chunk_1,source_chunk_2,source_chunk_3]
  generalize (cutUV i).1 = v
  fin_cases v <;> simp [nibble]

def tableDestination : List (List (BitVec 54)) := [[0,70644695826432,141289391652864,211934087479296,282578783305728,353223479132160,423868174958592,494512870785024,565157601248289,635802297074721,706446992901153,777091688727585,847736384554017,918381080380449,989025776206881,1059670472033313],[0,1130315133222912,2260630266445824,3390945399668736,69273666,1130315202496578,2260630335719490,3390945468942402,0,1130315133222912,2260630266445824,3390945399668736,69273666,1130315202496578,2260630335719490,3390945468942402],[0,4521260532891648,138547332,4521260671438980,277094664,4521260809986312,415641996,4521260948533644,0,4521260532891648,138547332,4521260671438980,277094664,4521260809986312,415641996,4521260948533644],[0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624,0,9042521619972624]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_0 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 0 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 0) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_1 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 1 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 1) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_2 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 2 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 2) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
lemma destination_chunk_3 : ∀ (t : BitVec 4) (i : Fin 54),
    (chunk tableDestination 3 t).getLsbD i.val =
      (decide ((cutUV i).2.val / 4 = 3) && t.getLsbD ((cutUV i).2.val % 4)) := by decide +kernel

lemma expand_destination (x : V) (i : Fin 54) :
    (expand tableDestination x).getLsbD i.val = x.getLsbD (cutUV i).2.val := by
  simp only [expand,BitVec.getLsbD_or,destination_chunk_0,destination_chunk_1,destination_chunk_2,destination_chunk_3]
  generalize (cutUV i).2 = v
  fin_cases v <;> simp [nibble]

def cutCode (x : V) : BitVec 54 := expand tableSource x &&& ~~~(expand tableDestination x)

lemma cutCode_eq_semantic (x : V) : cutCode x = semanticCode x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let i : Fin 54 := ⟨k,hk⟩
  have spec := semanticCode_spec x i
  change (cutCode x).getLsbD i.val = (semanticCode x).getLsbD i.val
  simp only [cutCode, BitVec.getLsbD_and, BitVec.getLsbD_not, i.isLt,decide_true,
    Bool.true_and,expand_source,expand_destination]
  unfold Separates at spec
  cases h : x.getLsbD (cutUV i).1.val <;> cases h' : x.getLsbD (cutUV i).2.val <;> simp_all

lemma cutCode_spec (x : V) (i : Fin 54) :
    (cutCode x).getLsbD i.val = true ↔ Separates (cutUV i).1 (cutUV i).2 x := by
  rw [cutCode_eq_semantic]
  exact semanticCode_spec x i

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

lemma cut_goals : ∀ i : Fin 54, Separates (cutUV i).1 (cutUV i).2 a ∨
    Separates (cutUV i).1 (cutUV i).2 b := by unfold Separates; decide

def cuts (xs : List V) : BitVec 54 := xs.foldr (fun x s => cutCode x ||| s) 0

lemma cuts_bit (xs : List V) (i : Fin 54) : (cuts xs).getLsbD i.val = true ↔
    ∃ x ∈ xs, Separates (cutUV i).1 (cutUV i).2 x := by
  induction xs with
  | nil => simp [cuts]
  | cons x xs ih =>
    change (cutCode x ||| cuts xs).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, cutCode_spec, ih]
    simp only [List.mem_cons]
    grind

lemma cuts_full {k : ℕ} {xs : List V} (h : Live k xs.toFinset) : cuts xs = BitVec.allOnes 54 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have w := live_separates (cutUV ⟨i,hi⟩).1 (cutUV ⟨i,hi⟩).2 (cut_goals ⟨i,hi⟩) h
  simpa only [BitVec.getElem_allOnes, BitVec.getLsbD_eq_getElem hi]
    using (cuts_bit xs ⟨i,hi⟩).mpr (by simpa using w)

-- The live pool search adapts L_meta_6158.lean at the same pin for two outputs.
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (singles xs).map (fun (y, ys) => (y, x :: ys))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | x :: xs => (singles xs).map (fun (y, ys) => (x, y, ys)) ++
      (pairs xs).map (fun (y, z, ys) => (y, z, x :: ys))

lemma pick_one {α : Type} {x : α} {xs : List α} (hx : x ∈ xs) :
    ∃ r, (x, r) ∈ singles xs ∧ xs.Perm (x :: r) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨ys, by simp [singles], .refl _⟩
    · obtain ⟨r, hm, hp⟩ := ih h
      exact ⟨y :: r, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩),
        (hp.cons y).trans (.swap _ _ _)⟩

lemma pick_two {α : Type} {x y : α} {xs : List α} (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) :
    ∃ r, ((x,y,r) ∈ pairs xs ∨ (y,x,r) ∈ pairs xs) ∧ xs.Perm (x :: y :: r) := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    rcases List.mem_cons.mp hx with h | hx
    · subst z
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hy).resolve_left hne.symm)
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(y,r), hm, rfl⟩)), hp.cons x⟩
    · rcases List.mem_cons.mp hy with h | hy
      · subst z
        obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hx).resolve_left hne)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(x,r), hm, rfl⟩)),
          (hp.cons y).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih hx hy
        refine ⟨z :: r, ?_,
          (hp.cons z).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons x))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(x,y,r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(y,x,r), hm, rfl⟩))

def keeps (x y : V) (r : List V) : List (List V) := [r, x :: r, y :: r, x :: y :: r]

lemma recover {xs r : List V} {x y : V} {s : Finset V}
    (hp : xs.Perm (x :: y :: r)) (hn : xs.Nodup) (hs : xs.toFinset = insert x (insert y s)) :
    ∃ t ∈ keeps x y r, t.Nodup ∧ t.toFinset = s := by
  have hnd := hp.nodup_iff.mp hn
  have hbase : xs.toFinset = insert x (insert y r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have hm : ∀ v, v ∈ r ↔ v ∈ s ∧ v ≠ x ∧ v ≠ y := by
    intro v
    have he : (v ∈ insert x (insert y r.toFinset)) ↔ (v ∈ insert x (insert y s)) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    grind
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
  · refine ⟨x :: y :: r, by simp [keeps], hnd, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨x :: r, by simp [keeps], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [hm]; grind
  · refine ⟨y :: r, by simp [keeps], (List.nodup_cons.mp hnd).2, ?_⟩
    ext v; simp [hm]; grind
  · refine ⟨r, by simp [keeps], (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2, ?_⟩
    ext v; simp [hm]; grind

def terminal (xs : List V) : Bool := xs.contains a && xs.contains b

def leafGate (xs : List V) : Bool :=
  let test := fun (x,y,_) => ((x &&& y) == a || (x ||| y) == a) && xs.contains b ||
                            ((x &&& y) == b || (x ||| y) == b) && xs.contains a
  (pairs xs).any test

def branches (n : ℕ) (xs : List V) : List (List V) :=
  (pairs xs).flatMap fun (x, y, r) =>
    let d := cuts r
    [x &&& y, x ||| y].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.contains z then [] else
      let c := d ||| cutCode z
      let cx := cutCode x
      let cy := cutCode y
      let t := z :: r
      let ok := fun (l : ℕ) (mask : BitVec 54) => l ≤ n + 2 && mask == BitVec.allOnes 54
      (if ok t.length c then [t] else []) ++
      (if ok (t.length+1) (c ||| cx) then [z :: x :: r] else []) ++
      (if ok (t.length+1) (c ||| cy) then [z :: y :: r] else []) ++
      (if ok (t.length+2) (c ||| cx ||| cy) then [z :: x :: y :: r] else [])

lemma live_no_const {n : ℕ} {s : Finset V} (h : Live n s) :
    (0 : V) ∉ s ∧ BitVec.allOnes 16 ∉ s := by
  induction n generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,_,ho,hz,rfl,ht⟩
    · exact ih h
    · have plain (u v w : V) (ho : operation u v w)
          (h : u = 0 ∨ u = BitVec.allOnes 16) : w = u ∨ w = v := by
        rcases h with rfl | rfl
        · rcases ho with rfl | rfl
          · left; simp
          · right; simp
        · rcases ho with rfl | rfl
          · exact .inr BitVec.allOnes_and
          · exact .inl BitVec.allOnes_or
      have hx : x ≠ 0 ∧ x ≠ BitVec.allOnes 16 := by
        constructor <;> intro h <;> apply hz
        · rcases plain x y z ho (.inl h) with rfl | rfl <;> simp
        · rcases plain x y z ho (.inr h) with rfl | rfl <;> simp
      have hy : y ≠ 0 ∧ y ≠ BitVec.allOnes 16 := by
        have hr : operation y x z := by
          simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using ho
        constructor <;> intro h <;> apply hz
        · rcases plain y x z hr (.inl h) with rfl | rfl <;> simp
        · rcases plain y x z hr (.inr h) with rfl | rfl <;> simp
      have hr := ih ht
      refine ⟨?_, ?_⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.1, Ne.symm hy.1, hr.1.2⟩
      · simp only [Finset.mem_insert, not_or] at *
        exact ⟨Ne.symm hx.2, Ne.symm hy.2, hr.2.2⟩

lemma operation_comm {x y z : V} (h : operation x y z) : operation y x z := by
  simpa only [operation, BitVec.and_comm y x, BitVec.or_comm y x] using h

lemma terminal_complete {xs : List V} (h : xs.toFinset = goals) : terminal xs = true := by
  simp only [terminal, Bool.and_eq_true, List.contains_iff_mem, ← List.mem_toFinset, h, goals]
  simp

lemma leaf_complete {xs : List V} (h : Live 1 xs.toFinset) : (terminal xs || leafGate xs) = true := by
  rcases live_first h with h | ⟨x,y,z,r,hxy,hz,hn,hs,ht⟩
  · simp [terminal_complete h]
  change insert z r = goals at ht
  have hmem : z = a ∨ z = b := by
    have : z ∈ goals := ht ▸ Finset.mem_insert_self z r
    simpa [goals] using this
  have hsub : r ⊆ xs.toFinset := by
    rw [hs]; intro v hv; simp [hv]
  have hpair (u v : V) (ho : operation u v z) {rem : List V} (hp : (u,v,rem) ∈ pairs xs) :
      leafGate xs = true := by
    have hab : a ≠ b := by decide
    have aux (q : V) (hq : q ∈ goals) (hn : q ≠ z) : q ∈ xs := by
      apply List.mem_toFinset.mp
      have hr : q ∈ insert z r := ht.symm ▸ hq
      exact hsub ((Finset.mem_insert.mp hr).resolve_left hn)
    apply List.any_eq_true.mpr
    refine ⟨(u,v,rem), hp, ?_⟩
    rcases hmem with rfl | rfl
    · have hb : b ∈ xs := aux b (by simp [goals]) hab.symm
      have ha : u &&& v = a ∨ u ||| v = a := ho.imp Eq.symm Eq.symm
      simp [leafGate, hb, ha, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
    · have ha : a ∈ xs := aux a (by simp [goals]) hab
      have hb : u &&& v = b ∨ u ||| v = b := ho.imp Eq.symm Eq.symm
      simp [leafGate, ha, hb, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem]
  obtain ⟨rem, hp, _⟩ := pick_two (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _))
    (List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y r))) hxy
  rw [Bool.or_eq_true]
  exact .inr (hp.elim (hpair x y hz) (hpair y x (operation_comm hz)))

lemma branches_complete {k : ℕ} {xs : List V} (hn : xs.Nodup) (h : Live (k+1) xs.toFinset) :
    terminal xs = true ∨ ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
  rcases live_first h with h | ⟨x,y,z,s,hxy,ho,hz,hs,ht⟩
  · exact .inl (terminal_complete h)
  have hx : x ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_self x _)
  have hy : y ∈ xs := List.mem_toFinset.mp (hs.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y s))
  obtain ⟨r, hp, hperm⟩ := pick_two hx hy hxy
  have hz' : z ∉ xs := fun h' => hz (List.mem_toFinset.mpr h')
  have hc := live_no_const ht
  have h0 : z ≠ 0 := fun e => hc.1 (e ▸ Finset.mem_insert_self z s)
  have h1 : z ≠ BitVec.allOnes 16 := fun e => hc.2 (e ▸ Finset.mem_insert_self z s)
  have hguard : (z == 0 || z == BitVec.allOnes 16 || xs.contains z) = false := by
    have hz0 : (z == 0) = false := beq_eq_false_iff_ne.mpr h0
    have hz1 : (z == BitVec.allOnes 16) = false := beq_eq_false_iff_ne.mpr h1
    simp only [hz0, hz1, Bool.false_or]
    cases h : xs.contains z
    · rfl
    · exact (hz' (List.contains_iff_mem.mp h)).elim
  have aux (u v : V) (hm : (u,v,r) ∈ pairs xs) (hh : operation u v z)
      (hs : xs.toFinset = insert u (insert v s)) (hp : xs.Perm (u :: v :: r)) :
      ∃ t ∈ branches k xs, t.Nodup ∧ Live k t.toFinset := by
    obtain ⟨t, hkeep, hnd, he⟩ := recover hp hn hs
    have hzt : z ∉ t := fun h' => hz (hs.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (he ▸ List.mem_toFinset.mpr h')))
    have hnd' : (z :: t).Nodup := List.nodup_cons.mpr ⟨hzt,hnd⟩
    have ht' : Live k (z :: t).toFinset := by simpa [he] using ht
    have hlen := live_card ht'
    rw [List.toFinset_card_of_nodup hnd'] at hlen
    have hcuts := cuts_full ht'
    refine ⟨z :: t, ?_, hnd', ht'⟩
    simp only [branches, List.mem_flatMap]
    refine ⟨(u,v,r), hm, z, ?_, ?_⟩
    · simpa [operation] using hh
    simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    simp only [keeps, List.mem_cons, List.not_mem_nil, or_false] at hkeep
    have inIf (l : ℕ) (c : BitVec 54) (w : List V) (hl : l ≤ k+2)
        (hc : c = BitVec.allOnes 54) :
        w ∈ (if (decide (l ≤ k+2) && c == BitVec.allOnes 54) then [w] else []) := by
      have h : (decide (l ≤ k+2) && c == BitVec.allOnes 54) = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true hl, beq_iff_eq.mpr hc⟩
      rw [if_pos h]; exact List.mem_cons_self
    rcases hkeep with h | h | h | h <;> subst t <;>
      simp only [List.mem_append] <;> simp only [List.length_cons] at hlen
    · left; left; left
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| cuts r = _ at hcuts
      simpa only [BitVec.or_comm _ (cutCode z)] using hcuts
    · left; left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode u ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · left; right
      apply inIf _ _ _ (by simpa only [List.length_cons] using hlen)
      change cutCode z ||| (cutCode v ||| cuts r) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
    · right
      apply inIf _ _ _ (by simpa only [List.length_cons, Nat.add_assoc] using hlen)
      change cutCode z ||| (cutCode u ||| (cutCode v ||| cuts r)) = _ at hcuts
      convert hcuts using 1 <;> ac_rfl
  refine .inr (hp.elim (fun h => aux x y h ho hs hperm) (fun h => aux y x h (operation_comm ho) ?_ ?_))
  · rwa [Finset.insert_comm]
  · exact hperm.trans (.swap _ _ _)


abbrev Cut := BitVec 54

def selected (p : Cut) (i : Fin 54) : Prop := p.getLsbD i.val = true

def Owned (s : Finset V) (x : V) (p : Cut) : Prop :=
  x ∈ s ∧ ∀ i, selected p i → ∀ y ∈ s,
    Separates (cutUV i).1 (cutUV i).2 y ↔ y = x

def Mixed (p : Cut) : Prop :=
  (∃ i : Fin 54, i.val < 30 ∧ selected p i) ∧
  (∃ i : Fin 54, 30 ≤ i.val ∧ selected p i)

def Clash (p q : Cut) : Prop :=
  ∃ i j, selected p i ∧ selected q j ∧
    ((cutUV i).1 = (cutUV j).2 ∨ (cutUV j).1 = (cutUV i).2)

lemma clash_symm {p q : Cut} (h : Clash p q) : Clash q p := by
  obtain ⟨i,j,hi,hj,he⟩ := h
  exact ⟨j,i,hj,hi,he.symm⟩

lemma clash_distinct {s : Finset V} {p q : Cut} {x y : V}
    (hp : Owned s x p) (hq : Owned s y q) (hc : Clash p q) : x ≠ y := by
  rintro rfl
  obtain ⟨i,j,hi,hj,hij⟩ := hc
  have h₁ := (hp.2 i hi x hp.1).mpr rfl
  have h₂ := (hq.2 j hj x hq.1).mpr rfl
  rcases hij with h | h
  · exact Bool.noConfusion (h₁.1.symm.trans (h ▸ h₂.2))
  · exact Bool.noConfusion (h₂.1.symm.trans (h ▸ h₁.2))

lemma half_a : ∀ i : Fin 54, 30 ≤ i.val → ¬ Separates (cutUV i).1 (cutUV i).2 a := by
  unfold Separates; decide
lemma half_b : ∀ i : Fin 54, i.val < 30 → ¬ Separates (cutUV i).1 (cutUV i).2 b := by
  unfold Separates; decide

lemma mixed_at_goals {p : Cut} {x : V} (ho : Owned goals x p) (hm : Mixed p) : False := by
  obtain ⟨⟨i,hi,hi'⟩,j,hj,hj'⟩ := hm
  have h : x = a ∨ x = b := by simpa [goals] using ho.1
  rcases h with rfl | rfl
  · exact half_a j hj ((ho.2 j hj' a ho.1).mpr rfl)
  · exact half_b i hi ((ho.2 i hi' b ho.1).mpr rfl)

lemma next_owner {k : ℕ} {x y z w : V} {r : Finset V} {p : Cut}
    (op : operation x y z) (ht : Live k (insert z r))
    (ho : Owned (insert x (insert y r)) w p)
    (keep : w ∉ ({x,y} : Finset V) ∩ r) : ∃ q, Owned (insert z r) q p := by
  have hsub : r ⊆ insert x (insert y r) := by intro q hq; simp [hq]
  have haz (i : Fin 54) (hi : selected p i) (hz : Separates (cutUV i).1 (cutUV i).2 z) :
      w ∈ ({x,y} : Finset V) := by
    rcases op_separates op hz with hz | hz
    · have he := (ho.2 i hi x (by simp)).mp hz
      simp [← he]
    · have he := (ho.2 i hi y (by simp)).mp hz
      simp [← he]
  by_cases hw : w ∈ r
  · refine ⟨w, by simp [hw], fun i hi q hq => ?_⟩
    have he : ¬ Separates (cutUV i).1 (cutUV i).2 z := fun hz =>
      keep (Finset.mem_inter.mpr ⟨haz i hi hz, hw⟩)
    rcases Finset.mem_insert.mp hq with eq | hq
    · rw [eq]
      constructor
      · exact fun h => (he h).elim
      · intro h
        exact (he ((ho.2 i hi z (h ▸ ho.1)).mpr h)).elim
    · exact ho.2 i hi q (hsub hq)
  · refine ⟨z, by simp, fun i hi q hq => ?_⟩
    have hs : Separates (cutUV i).1 (cutUV i).2 z := by
      obtain ⟨v,hv,hs⟩ := live_separates _ _ (cut_goals i) ht
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hs
      · exact (hw (((ho.2 i hi v (hsub hv)).mp hs) ▸ hv)).elim
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simp [hs]
    · constructor
      · intro hs'
        exact (hw (((ho.2 i hi q (hsub hq)).mp hs') ▸ hq)).elim
      · intro e
        exact e ▸ hs

lemma fanout_bound {n : ℕ} {s : Finset V} (h : Live n s) (f : Finset Cut)
    (hc : (↑f : Set Cut).Pairwise Clash)
    (hm : ∀ p ∈ f, Mixed p ∧ ∃ x, Owned s x p) : s.card + f.card ≤ n+2 := by
  classical
  induction n generalizing s f with
  | zero =>
    change s = goals at h
    subst s
    have he : f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨h₁,x,h₂⟩ := hm p hp
      exact mixed_at_goals h₂ h₁
    rw [he]
    decide
  | succ n ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · have := ih h f hc hm
      omega
    · let own : Cut → V := fun p => if hp : p ∈ f then (hm p hp).2.choose else 0
      have own_ok (p : Cut) (hp : p ∈ f) : Owned (insert x (insert y r)) (own p) p := by
        simpa only [own, dif_pos hp] using (hm p hp).2.choose_spec
      let keepers := ({x,y} : Finset V) ∩ r
      let pass := f.filter fun p => own p ∉ keepers
      let pay := f.filter fun p => own p ∈ keepers
      have hpay : pay.card ≤ keepers.card := by
        refine Finset.card_le_card_of_injOn own (fun p hp => (Finset.mem_filter.mp hp).2)
          (fun p hp q hq e => ?_)
        have hp' : p ∈ f := (Finset.mem_filter.mp hp).1
        have hq' : q ∈ f := (Finset.mem_filter.mp hq).1
        by_contra hn
        exact clash_distinct (own_ok p hp') (own_ok q hq') (hc hp' hq' hn) e
      have hparts : pay.card + pass.card = f.card := by
        exact Finset.card_filter_add_card_filter_not (s := f) (fun p => own p ∈ keepers)
      have hnext := ih ht pass
        (fun p hp q hq hn => hc (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hn)
        (fun p hp => by
          obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
          exact ⟨(hm p hp).1, next_owner ho ht (own_ok p hp) hp'⟩)
      have hsize : (insert x (insert y r)).card + keepers.card = r.card+2 := by
        have h := Finset.card_union_add_card_inter ({x,y} : Finset V) r
        simpa [keepers, hxy, Nat.add_comm] using h
      have hzr : z ∉ r := fun h => hz (by simp [h])
      rw [Finset.card_insert_of_notMem hzr] at hnext
      omega

lemma nonzero_bit {m : ℕ} {x : BitVec m} (h : x ≠ 0) :
    ∃ i : Fin m, x.getLsbD i.val = true := by
  by_contra h'
  push_neg at h'
  apply h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  change x[i] = (BitVec.ofNat m 0)[i]
  rw [BitVec.getElem_zero hi, ← BitVec.getLsbD_eq_getElem hi]
  simpa only [Bool.not_eq_true] using h' ⟨i,hi⟩

def low : Cut := 1073741823
def high : Cut := 18014397435740160

def mixedCheck (p : Cut) : Bool := (p &&& low) != 0 && (p &&& high) != 0

lemma low_bit : ∀ i : Fin 54, low.getLsbD i.val = decide (i.val < 30) := by decide
lemma high_bit : ∀ i : Fin 54, high.getLsbD i.val = decide (30 ≤ i.val) := by decide

lemma mixed_sound {p : Cut} (h : mixedCheck p = true) : Mixed p := by
  simp only [mixedCheck, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨i,hi⟩ := nonzero_bit h.1
  obtain ⟨j,hj⟩ := nonzero_bit h.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, low_bit, high_bit, decide_eq_true_eq] at hi hj
  exact ⟨⟨i,hi.2,hi.1⟩,j,hj.2,hj.1⟩

def srcMask (u : Fin 16) : Cut :=
  ([31,992,31744,0,1015808,32505856,273804165120,0,1040187392,70093866270720,17944029765304320,0,0,0,0,0] : List Cut).getD u.val 0

def dstMask (u : Fin 16) : Cut :=
  ([70644695826432,141289391652864,282578783305728,565157601248289,1130315133222912,2260630266445824,69273666,0,4521260532891648,138547332,277094664,0,9042521619972624,0,0,0] : List Cut).getD u.val 0

set_option maxRecDepth 8000 in
lemma src_mask_bit : ∀ (u : Fin 16) (i : Fin 54),
    (srcMask u).getLsbD i.val = decide ((cutUV i).1 = u) := by decide

set_option maxRecDepth 8000 in
lemma dst_mask_bit : ∀ (u : Fin 16) (i : Fin 54),
    (dstMask u).getLsbD i.val = decide ((cutUV i).2 = u) := by decide

def oneClash (p q : Cut) : Bool := (List.finRange 16).any fun u =>
  (p &&& srcMask u) != 0 && (q &&& dstMask u) != 0

def clashCheck (p q : Cut) : Bool := oneClash p q || oneClash q p

lemma one_clash_sound {p q : Cut} (h : oneClash p q = true) : Clash p q := by
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne] at hu
  obtain ⟨i,hi⟩ := nonzero_bit hu.1
  obtain ⟨j,hj⟩ := nonzero_bit hu.2
  simp only [BitVec.getLsbD_and, Bool.and_eq_true, src_mask_bit, dst_mask_bit, decide_eq_true_eq] at hi hj
  exact ⟨i,j,hi.1,hj.1,.inl (hi.2.trans hj.2.symm)⟩

lemma clash_sound {p q : Cut} (h : clashCheck p q = true) : Clash p q :=
  (Bool.or_eq_true_iff.mp h).elim one_clash_sound (fun h => clash_symm (one_clash_sound h))

def suffixes {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: suffixes xs

lemma suffix_mem {α : Type} {x : α} {xs r : List α} (h : (x,r) ∈ suffixes xs) :
    x ∈ xs ∧ r ⊆ xs := by
  induction xs with
  | nil => simp [suffixes] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨by simp, fun z hz => List.mem_cons_of_mem _ hz⟩
    · have hh := ih h
      exact ⟨List.mem_cons_of_mem _ hh.1, fun z hz => List.mem_cons_of_mem _ (hh.2 hz)⟩

def hasClique : ℕ → List Cut → Bool
  | 0, _ => true
  | n+1, ps => (n+1 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      hasClique n (r.filter (clashCheck p)))

lemma has_clique_sound {n : ℕ} {ps : List Cut} (h : hasClique n ps = true)
    (hself : ∀ p ∈ ps, ¬ Clash p p) :
    ∃ f : Finset Cut, f.card = n ∧ (↑f : Set Cut).Pairwise Clash ∧ ∀ p ∈ f, p ∈ ps := by
  induction n generalizing ps with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    simp only [hasClique, Bool.and_eq_true] at h
    obtain ⟨⟨p,r⟩,hr,hc⟩ := List.any_eq_true.mp h.2
    obtain ⟨hp,hsub⟩ := suffix_mem hr
    have hfit (q : Cut) (hq : q ∈ List.filter (clashCheck p) r) : q ∈ ps ∧ Clash p q :=
      ⟨hsub (List.mem_filter.mp hq).1, clash_sound (List.mem_filter.mp hq).2⟩
    obtain ⟨f,hn,hf,hs⟩ := ih hc (fun q hq => hself q (hfit q hq).1)
    have hpf : p ∉ f := fun h' => hself p hp (hfit p (hs p h')).2
    refine ⟨insert p f, by simp [Finset.card_insert_of_notMem hpf, hn], ?_, ?_⟩
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with eq | hU
      · subst u
        exact (hfit _ (hs _ ((Finset.mem_insert.mp hv).resolve_left hne.symm))).2
      · rcases Finset.mem_insert.mp hv with eq | hV
        · subst v
          exact clash_symm (hfit _ (hs _ hU)).2
        · exact hf hU hV hne
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hp
      · exact (hfit _ (hs _ hu)).1

lemma single_perm {α : Type} {xs r : List α} {x : α} (h : (x,r) ∈ singles xs) :
    xs.Perm (x :: r) := by
  induction xs generalizing r with
  | nil => simp [singles] at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | h
    · cases he
      rfl
    · obtain ⟨⟨z,t⟩,ht,he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ((ih ht).cons y).trans (.swap _ _ _)

def uniquePool (xs : List V) : List Cut :=
  ((singles xs).map fun (x,r) => cutCode x &&& ~~~cuts r).filter mixedCheck

lemma unique_pool_sound {xs : List V} {p : Cut} (hp : p ∈ uniquePool xs) :
    Mixed p ∧ ∃ x, Owned xs.toFinset x p := by
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hp
  obtain ⟨⟨x,r⟩,hr,rfl⟩ := List.mem_map.mp hm
  have hperm := single_perm hr
  refine ⟨mixed_sound hc, x, List.mem_toFinset.mpr (hperm.mem_iff.mpr (by simp)), ?_⟩
  intro i hi y hy
  have bit : (cutCode x).getLsbD i.val = true ∧ (cuts r).getLsbD i.val = false := by
    simpa [selected, i.isLt] using hi
  have hsep := (cutCode_spec x i).mp bit.1
  constructor
  · intro h
    rcases List.mem_cons.mp (hperm.mem_iff.mp (List.mem_toFinset.mp hy)) with h' | h'
    · exact h'
    · exact Bool.noConfusion (bit.2.symm.trans ((cuts_bit r i).mpr ⟨y,h',h⟩))
  · rintro rfl
    exact hsep

def tooFew (n : ℕ) (xs : List V) : Bool :=
  (n+2 < xs.length) || hasClique (n+2-xs.length+1) (uniquePool xs)

lemma too_few_sound {n : ℕ} {xs : List V} (nd : xs.Nodup) (h : tooFew n xs = true) :
    ¬ Live n xs.toFinset := by
  intro hl
  have hsize := live_card hl
  rw [List.toFinset_card_of_nodup nd] at hsize
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have : n + 2 < xs.length := of_decide_eq_true h
    omega
  · have hs (p : Cut) (hp : p ∈ uniquePool xs) : ¬ Clash p p := by
      obtain ⟨_,x,hx⟩ := unique_pool_sound hp
      exact fun hc => clash_distinct hx hx hc rfl
    obtain ⟨f,hc,hp,hmem⟩ := has_clique_sound h hs
    have hb := fanout_bound hl f hp (fun p h => unique_pool_sound (hmem p h))
    rw [List.toFinset_card_of_nodup nd, hc] at hb
    omega


def transpose (x : V) : V := (x &&& 33825) ||| ((x &&& 2114) <<< 3) ||| ((x &&& 132) <<< 6) ||| ((x &&& 8) <<< 9) ||| ((x &&& 16912) >>> 3) ||| ((x &&& 8448) >>> 6) ||| ((x &&& 4096) >>> 9)
def transposeIdx (i : Fin 16) : Fin 16 := ([0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15] : List (Fin 16)).getD i.val 0

lemma transpose_bit (x : V) (i : Fin 16) : (transpose x).getLsbD i.val = x.getLsbD (transposeIdx i).val := by
  fin_cases i <;> simp [transpose,transposeIdx,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

def Ren (f : V → V) : Prop :=
  Function.Injective f ∧ f a = a ∧ f b = b ∧
  (∀ x y, f (x &&& y) = f x &&& f y) ∧ (∀ x y, f (x ||| y) = f x ||| f y)

lemma ren_from_idx (f : V → V) (g : Fin 16 → Fin 16) (h : Function.Surjective g)
    (hb : ∀ x i, (f x).getLsbD i.val = x.getLsbD (g i).val)
    (ha : f a = a) (hc : f b = b) : Ren f := by
  refine ⟨?_,ha,hc,?_,?_⟩
  · intro x y he
    apply BitVec.eq_of_getElem_eq
    intro i hi
    obtain ⟨j,hj⟩ := h ⟨i,hi⟩
    have e := congrArg (fun w : V => w.getLsbD j.val) he
    simpa only [hb, hj, BitVec.getLsbD_eq_getElem hi] using e
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_and]
  · intro x y
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simpa only [← BitVec.getLsbD_eq_getElem hi, hb _ ⟨i,hi⟩, BitVec.getLsbD_or]


def allRen : List (V → V) := [id,transpose]

lemma valid_all_ren (f : V → V) (h : f ∈ allRen) : Ren f := by
  simp only [allRen,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨fun _ _ h => h,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · exact ren_from_idx _ _ (by unfold Function.Surjective; decide) transpose_bit (by decide) (by decide)

lemma live_rename {f : V → V} (hf : Ren f) {k : ℕ} {s : Finset V} (h : Live k s) :
    Live k (s.image f) := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    change goals.image f = goals
    simp [goals, hf.2.1, hf.2.2.1]
  | succ k ih =>
    rcases h with h | ⟨x,y,z,r,hxy,ho,hz,rfl,ht⟩
    · exact .inl (ih h)
    · refine .inr ⟨f x,f y,f z,r.image f,fun eq => hxy (hf.1 eq),?_,?_,by simp,?_⟩
      · rcases ho with rfl | rfl
        · exact .inl (hf.2.2.2.1 _ _)
        · exact .inr (hf.2.2.2.2 _ _)
      · intro bad
        obtain ⟨u,hu,e⟩ := Finset.mem_image.mp bad
        exact hz (hf.1 e ▸ hu)
      · simpa only [Finset.image_insert] using ih ht

def encodeWords : List V → ℕ
  | [] => 0
  | x :: xs => (encodeWords xs + 1) * 65536 + x.toNat

lemma encodeWords_injective : Function.Injective encodeWords := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp only [encodeWords] at h; omega
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp only [encodeWords] at h; omega
    | cons y ys =>
      simp only [encodeWords] at h
      have hx : x.toNat < 65536 := x.isLt
      have hy : y.toNat < 65536 := y.isLt
      have eq : x = y := BitVec.eq_of_toNat_eq (by omega)
      have tail := ih (show encodeWords xs = encodeWords ys by omega)
      rw [eq,tail]

def insertWord (x : V) : List V → List V
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertWord x ys

lemma mem_insertWord (w x : V) (xs : List V) : w ∈ insertWord x xs ↔ w = x ∨ w ∈ xs := by
  induction xs with
  | nil => simp [insertWord]
  | cons y ys ih =>
    simp only [insertWord]
    split <;> simp [ih,or_assoc,or_comm,or_left_comm]

def sortedWords : List V → List V
  | [] => []
  | x :: xs => insertWord x (sortedWords xs)

lemma mem_sortedWords (w : V) (xs : List V) : w ∈ sortedWords xs ↔ w ∈ xs := by
  induction xs with
  | nil => simp [sortedWords]
  | cons x xs ih => simp [sortedWords,mem_insertWord,ih]

def pack (xs : List V) : ℕ := encodeWords (sortedWords xs)

lemma pack_eq {xs ys : List V} (h : pack xs = pack ys) : xs.toFinset = ys.toFinset := by
  have eq := encodeWords_injective h
  ext x
  simp only [List.mem_toFinset,←mem_sortedWords x xs,←mem_sortedWords x ys]
  rw [eq]

def index (xs : List (List V)) : Std.TreeSet ℕ :=
  match xs with
  | [] => ∅
  | x :: r => (index r).insert (pack x)

lemma indexed {xs : List (List V)} {key : ℕ} (h : key ∈ index xs) :
    ∃ t ∈ xs, pack t = key := by
  induction xs with
  | nil => exact (Std.TreeSet.not_mem_emptyc h).elim
  | cons t r ih =>
    rw [index, Std.TreeSet.mem_insert] at h
    rcases h with h | h
    · exact ⟨t, by simp, by simpa using h⟩
    · obtain ⟨u,hu,hkey⟩ := ih h
      exact ⟨u, by simp [hu], hkey⟩

def hits (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  allRen.any fun f => t.contains (pack (xs.map f))

lemma hit_sound {n : ℕ} {xs : List V} {tbl : List (List V)}
    (hh : hits (index tbl) xs = true) (h : Live n xs.toFinset) :
    ∃ t ∈ tbl, Live n t.toFinset := by
  obtain ⟨f,hf,ht⟩ := List.any_eq_true.mp hh
  obtain ⟨t,hm,hk⟩ := indexed (Std.TreeSet.contains_iff_mem.mp ht)
  have he := pack_eq hk
  have hl := live_rename (valid_all_ren f hf) h
  have hmap : (xs.map f).toFinset = xs.toFinset.image f := by ext x; simp
  exact ⟨t,hm,by rw [he,hmap]; exact hl⟩

def rejects (k : ℕ) (t : Std.TreeSet ℕ) (xs : List V) : Bool :=
  tooFew k xs ||
    match k with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | _+2 => hits t xs

def stable (n : ℕ) (prev states : List (List V)) : Bool :=
  let t := index prev
  states.all fun xs => decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (branches (k+1) xs).all (rejects (k+1) t)

lemma reject_sound {k : ℕ} {prev : List (List V)} {xs : List V}
    (nd : xs.Nodup) (h : rejects k (index prev) xs = true)
    (hs : ∀ t ∈ prev, ¬ Live k t.toFinset) : ¬ Live k xs.toFinset := by
  intro hl
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact too_few_sound nd h hl
  · cases k with
    | zero =>
      change xs.toFinset = goals at hl
      have hn : (!terminal xs) = true := h
      rw [terminal_complete hl] at hn
      contradiction
    | succ k =>
      cases k with
      | zero =>
        have h' : (!(terminal xs || leafGate xs)) = true := h
        rw [leaf_complete hl] at h'
        contradiction
      | succ k =>
        obtain ⟨t,ht,hl⟩ := hit_sound h hl
        exact hs t ht hl

lemma stable_sound {n : ℕ} {prev states : List (List V)}
    (h : stable n prev states = true)
    (hp : ∀ t ∈ prev, ¬ Live (n-1) t.toFinset) : ∀ t ∈ states, ¬ Live n t.toFinset := by
  intro xs hxs hl
  have h' := List.all_eq_true.mp h _ hxs
  obtain ⟨nd, hnext⟩ := Bool.and_eq_true_iff.mp h'
  have nd' : xs.Nodup := of_decide_eq_true nd
  cases n with
  | zero =>
    change xs.toFinset = goals at hl
    have hn : (!terminal xs) = true := hnext
    rw [terminal_complete hl] at hn
    contradiction
  | succ n =>
    cases n with
    | zero =>
      have hn : (!(terminal xs || leafGate xs)) = true := hnext
      rw [leaf_complete hl] at hn
      contradiction
    | succ k =>
      obtain ⟨hterm, hon⟩ := Bool.and_eq_true_iff.mp hnext
      rcases branches_complete nd' hl with hterm' | ⟨t, ht, hn, hl⟩
      · rw [hterm'] at hterm
        contradiction
      · exact reject_sound hn (List.all_eq_true.mp hon t ht) hp hl

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def layer0 : Array (Array Nat) := #[]

def layer1 : Array (Array Nat) := #[]

def layer2 : Array (Array Nat) := #[#[0x8abb032081998007c4cd0190415d4003e22680eea0c82001f113207770641000f888c039803208038444601c8c190401fe222c0e460c8200ff0701044502730137]]

def layer3 : Array (Array Nat) := #[#[0x888903bb832080108007c44481dd41904008c003e22240e600c8200e2000d1112072706410071000f88890391832080400003444481c8c19040200001222240e460c8200ee001f1112072306410075000f88890391832080388003c1c04111409cc04d000120e02088a04e60262000f0701044502730116002283808222813980828019c1c041114089c05c404de0e02088a044e027000e107010445022301380070,0x889903a0833b83208007c44c81c0419dc1904003e22400ee20e8a0cce006711180771073006470070888c03a0839803338038444601d041c8c199c01fe22300e820c82046000e111180730060100710040888c0391832080388007c44601c8c18040200010222300e020c82046000e11116077307230645007f888b03b883918322803fc44581d041c8c199c01fe222c0e460c8200e2001f11160723060100800040,0x889903bb83a083338007c44c81ddc18041104003e22640eee0c020082001f1132077704410201000f889903bb820081208007c44c81dd41904088c003e22640ee60e8a0cee005f1132077307450677000f889903b9832283208007c44c81dcc19041114003e22640ee20cce0c82001f1132077106470641000f889903b3832080388007c44c81d44199c1904003e22640e8a0ce60c82001f1132074506410273000f,0x899a02ba822081008007c45c8191419040ccc003e22e40c82088a0666001f1134077507710645000f889a03ba822081008007c44d01dcc1d1419dc003e22680ee20e8a0cee001f1134077106450641000f889a03b8832082228007c44c81ddc1dcc1914003e22640eee0ee20c8e001f1132077707710645000f889903bb83a883338007c44c81ddc1d1419cc003e22640eee0e8a0cc2001f1132077707410677000f,0x899a03b8832282ba8007c4cd01d0419dc15d4003e26680e820cce0aea001f1334066706410171000f899a033383208088003844cd01914190405c4003e26680c8a0c82024000e113340645064101100070899a032082b882228007c4cd01904155401c4003e26680c820a8a00e2001f1334064104450171000f899a032082228090003844cd019041114044001c226680c020aea0082001f13340601047501100040,0x45de01c04111409cc04fe2eac0c820446024000e11576133407710641000f8abb03b8832281998007c55d81d44199c0ccc003e2aec088206660402001f1556133406410571000f8aab0320819980388007c55581904088c048001c226700e02088a04e602ff1334117207750641000f]]

def layer4 : Array (Array Nat) := #[#[0x889903a28339813980078000444c81d1419c4199c003c000222640e820e020cee001e00011132074106770667000f0000888c03a08333811800380000444601cc01c04191c01c0000222300e600c02088a00e00001111607230645008000700000888b038082228139801b800041c04111409cc04d0003c0000000222680ee20c8a001e00000001113207730645000f00000000889903b88323800780000000444c81d44199c003c0000000222640e8a0ce6001e00000001113207410677000f,0x899a03a08333808800380000445c81dc419140ccc003c000222700e020cce08a000e000011138070104450273007f0000889a03b883a2833380078000444d01dc419141114003c000222640ee60ee20c8a001e00011132077307450677000f0000889903b983a2833380078000444c81dcc19141114003c000222640ee20e8a0cee001e00011132077107450667002f0000889903b883a2833380078000444c81dc41d14198c003c000222640ee20e820cce001e00011132077106670645000f,0x838083338222809a00388007c1c04111409cc0448008c00120e02088a04e602020068000907010445022301710134000483808222811180b880988003c1c041114088c04d001c400120e02088a0446026200e2000f070104450223011600710022838082228111808280388019800045cd045c81dcc1914003c00022e6822e40ee20c8a001e00011576133407710645000f0000899a03b8832280b88007800044cd01dc41914048001c0000226680ee20c8a022000e000011334074106670171000f,0x888903808320831380388007c44481c04190408c001c4001a22240e020c82044e00e2001f111207010641022300800006888903808320811180400002444481c041904088c01c4001e22240cce0c82064600e2001f11120645064103330071000f888903228320819180388007c444819041554088c01c4003e22240c820a8a044600e2001f11120641044503330071000f888903208222819180388007c4448180415d4088c0104003e22240c0208ea06460082001f07010667044501710134000f,0x888903918322832080400007c44481c8c1914190401c4003e22240e460c8208ea00e2001f11120723064104450080000f888903918320822280388007c44481c8c190401c40040001a22240e460c8200e200200009111207230601008000410006888903918300804000208002444481c8c180401dc0104003e22240e460c0200ea0082001f111207230601007100410007888903918220810080400002444481c84199c190401c4003e22240e200c820c4e00e2001f111207100641022300710006,0x888903a08391833380388003c44481d041914188c01c4003e22240e820c82046000e2000d11120741064102270071000f888903a08320811180400003444481d041904088c0200001222240e820c82044600e2000f11120730066706410071000f888903980323832080388007c44481cc0180401c40104001a22240e4e0c0200e20082001f11120723067706410071000f88890391833a832080388007c44481c8c199c19040200003e22240e460cce0c8200e2001f11120723064706410071000f,0x888903b38320803880108007c44481d941904088c01c4003e22240ea00c82044600e2000d11120747064102230071000f888903a28391832080388007c44481d1419cc19040084003e22240e8a0c820c460100001f11120745064106230071000f888903a28320813980108007c44481d141904088c01c4003e22240e820e600cce00e2000d11120741072706670071000f888903a08391833380400003444481d041c8c199c0200001222240e820e460cce00ee001f11120741072306670075000f,0x888903b883a2833b80118007c44481dc41d14199c00d0003e22240ee20e600c8e00e2000d11120771072706450071000f888903b88391832280400002444481dc41c8c191401d4003e22240ee20cce0c820042001f11120771064706410021000f888903b88322832080118007c44481dc419041114008c003e22240ee20c82044e00e2001f111207710641022300800004888903b38391832080388007c44481d9c1904188c01c4003e22240ece0c82046000e2001f11120767064102230071000f,0x888903bb8320811180388007c44481ddc180411040084003e22240eee0c0200820042001f11120777040102410021000f888903ba83b8832280118007c44481dd41c8c190401c4003e22240eea0c820c4600e2001f11120775044102010023000f888903b983a2833b80180007c44481dcc1d1419dc008c003e22240ee60e8a0cee0042001f11120773072706450071000f888903b98391832280400002444481dcc1c8c191401d4003e22240ee60c8a0c820042001f11120773064104450021000f,0x888b03918380832280400038444581c8c1c04111409cc01fe222c0e460e02088a04e200ff11160723070104450263007f888b03918300822280400038444581c8c180401c40104003e222c0e460882040200e2001f11160701064102230071000f888b03808300811180400020444481ddc1dcc19140084003e22240eee0ee20c8e0042001f11120777077106450021000f888903bb83a2833980108007c44481ddc1d1419840084003e22240eee0e460c8200e2001f11120777064106230071000f,0x888c03918300822280400038444601c8c180401c40104003e22300e200c02044600e2008111180701064102230071000f888c03808300811800388020444601c041804088c02000102222c0f000e02088a04e6004511160773072306450071000f888b03b98380822281398017c44581dc41c8c191401c4003e222c0ee20e02088a0446006f11160771064102230071000f888b03a08391833380388007c44581d041904088c01c4003e222c0e4e0e02088a04e600ff111607230701066700800040,0x889003b88380833382228019c44801d181c9011d4088c01c222400e8a0e4808ea044800e1112007450701066700710033889003a28380822281398019c44801ca01c04111409cc01c222400e460e02088a04e600eb111807710745066702300070888c03b88300822281180038444601d041c8c199c01c4003e22300e820e020cce046000e111180741064102230071000f888c03980380833380388020444601cc01c04111409cc01c222300e460e020cce0100008111180723070104450273007f,0x889903b38300803880208007c44c81d141c8c19dc09cc003e22640e8a0e460cee00e2001f11320745072304750273000f889903a28390833b81398007c44c81d141c0419dc09cc003e22640e8a080204e60482001f11320741070106770667000f889903a08333832080388007c44c81c0419dc18040104003e22640e020cee0a8a04e6001f11320701067704450373000f889903808333832080388007c44801dc81d18199c088c01c222400ee20e8a0cd0044800e1112007710745066702240070,0x889903b98382822281398007c44c81dcc1c0419dc111400be22640ee60e020cee088a001f11320773070104450277000f889903b98222822081008007c44c81dc41d1419dc199c003e22640ee20e8a0cee04e6001f11320771074506770223000f889903b883a2833383308007c44c81dc41d14199c09cc003e22640ee20cce0c020882001f11320771066706010041000f889903b88333822081008007c44c81dc419141904088c003e22640ee20c82088a0446001f11320767074106670071000f,0x889903ba8220811181008007c44c81dcc1dc41d14199c003e22640ee60ee20c8a088a001f11320773074507010677000f889903b983a2833b82228007c44c81dcc1d1419dc09cc003e22640ee60e8a0cee0446001f11320773074506770071000f889903b983a2833b80108007c44c81dcc1d14199c09cc003e22640ee60e8a0cce00e2001f11320773074504750273000f889903b983a2823a81118007c44c81dcc1d14119409cc003e22640ee60e8a088a04e6005f11320773074504450273000f,0x889903bb83b883a283338007c44c81ddc1dc418041114003e22640eee0ee2088a0402001f11320777074504010273000f889903bb8380833b80208007c44c81ddc1c04199c1104003e22640eee0e020cce0082001f11320777070106610445000f889903bb8380822281398017c44c81ddc1c04111409cc003e22640eee0e02088a0482001f11320777070104410273000f889903bb8380822081118007c44c81ddc1804111409cc003e22640eee0c02088a00e2001f11320775077106450223000f],#[0x889a03ba83b8822281008007c44d01dd41c04111409cc003e22680eea0e0208820446001f11340773074504450273000f889a03b98380833b82228007c44d01dc41d14199c0200003e22680ee20e8a0cce00e2001f11340771074504750223000f889a03b883a2822281400007c44d01dc41d14111409cc003e22680ee20e020cee088a001f11340771044504410201000f889a03a28380833b81398007c44d01d141c0419dc01c4003e22680e8a0e0208ea04e6001f11320777077304450201000f,0x899a0300822280b880208007c4cd018041114050401c4003e26680c02088a022000e2008113340575057104450201000f899a02b88222822081008007c4cd015541104080401c4003e26680a8a0882040200e2001f13340445044102010171000f88b903b883a2833381998007c45c81dc4191411140ccc003e22e4088a088206660402001f113807800701044502270070889c03b8838082228113803fc44d81dcc1c04111409cc003e22680f000e02088a04e6000911340777070104450273000f,0x899a038082ba822081118007c4cd01c041514111409cc00fe26680e020a0c088a04e600ff133407010445027301800004899a03808222813980ba8007c4cd01c04111409cc05c4001e26680e02088a04e6022000e9133407010445027301080070899a0380822281398082803fc4cd0199c180405c40104003e26680cce0c02022000e2008113340601057505450071000f899a030082ba822280b88007c4cd0180415d4111401c4003e26680c020a8a00e20082001f133406010475044501100070,0x899a03a08333822280b88007c4cd01d04199c1114044001c226680e820aea08ea0446001f13340741057504450223000f899a0380833b82ba80208007c4cd01c0419dc11d40440010226680e020cce0aea0082001f133407010667047501100040899a03808333822280a0003844cd01c04191415d405c4003e26680e020c8a0aea00e2001f133407010645047501100070899a038082bb022281398007c4cd01c0415d4111409cc003e26680e020aea088a04e2001f13340701057504450263000f,0x899a08b903b8832283208007c4cd045c81dc419041114003e266822400ee20e8a0cce00ff13341112077506410071000f899a088903b3832080388007c4cd044481d14190401c4003e26680ee20e8a0cce02e2001f133407710745066701200070899a03b883a283338088003844cd01dc41914155401c4003e26680ee20c8a0a8a00e2001f13340771064504450171000f899a03b8832282228090003844cd01dc419141114044001c226680ee20aea088a0402001f13340741066705450071000f,0x8aab099a02b8822081008007c555844481c8c190401c4003e2aac0ee20c8a066600e2001f1556077106450223012000708aab03a88333819980388007c55581d44199c088c048001c22aac08820666040200e2001f13380701044502730171000f899c0380822281398088003844ce01c041114089c060005c226700e02088a044e030000e1133807010445022301800070899a08b903ba83b883228007c4cd045c81dd411040804003e266822e40ee60e8a0cee001f13341172077107450677000f,0x8bab03b8832281118090003845cd045c81dcc1d14199c003e2e6822e40ee60c8a088a001f17341172077107450667000f8b9a08b903b8832282228007c5cd044481d14190401c4003e2aec26680ee20e8a0cee001f15761334077104410201000f8abb03b88222819981008007c55d81d4411140ccc088c003e2aec0e02088a066604e6001f15760701044103330223000f8aab099a03b8832080388007c55584cd01d44190401c4003e2aac26680e820c8200e2001f15561334070106410071000f,0x117781112072306410071000f8bbc03808222813980988007c5de01c041114088c050001c22eac2e6822e40ee20cce001f17561112072306410071000f]]

def layer5 : Array (Array Nat) := #[#[0x88990380833b8020800780000000444c81c0419cc1114003c0000000222640e020cce00a2001e000000011132070106470071000f000000008899038083228139800780000000444801d081114088c01c00000000222400e82088c044600e00000000111200741044502240070000000008890038083228112003800000000444801c04111409cc00cc00000002222c0e460c8a00e2001e000000011116070104450273002f00000000888903b983228010800780000000444481dc4191c0084003c0000000222240ee20c8a0046001e000000011112074506730021000f,0x88a0038082228112003800000000444d81c04111409cc003c0000000222680ee2088a0402001e000000011134070106450071000f00000000889903b982228100800780000000444c81dc41d14199c003c0000000222640ee20c8a0446001e000000011132077104450203000f00000000889903a882228111800780000000444c81d14188c01c4003c0000000222640e8a08e20446001e000000011132074504010273000f00000000889903a083338038800780000000444c81d0411d4088c003c0000000222640e82088a04e6001e000000011132072306450071000f,0x888903808222813980188003800041dc41c041114088c04c8003c00020e02088a044602e40264001e000107010445022301710134000f0000838082228111809a00388007800041c041114088c04c801c4003c00020e02088a0446022c010000e0000000011334117207710645000f00000000899a0380832280b880078000000044cd01c041914044001c00000000226680c020a8a00e2001e000000011334060104450171000f00000000899a03008222808800380000000044cd015c411140804003c0000000222e40e02088a04e6007e0000000111400702044502230070,0x888903a083338111804000020000444481d04199c088c01c4001c000222240e600e020c8e00e2000c000111120730060104450071000600008889039383918322803880078000444481c9c1c04191401c4003c000222240e4e0c02088a00e2001e000111120723067106450071000f00008889039183338320803880078000444481c8c1914190401c4003c000222240e460c8a010000e20008000111120723064500750071000f00008889039183208222803880078000444481c8c1804111401c4001c000222240e020c8a044600e2000e0001111207010445027300340004,0x888903a283208311803880078000444481d141904088c01c4003c000222240e8a0c4608e204e6001e000111120741073006670071000f0000888903a08391833b803880078000444481d041c8c199c0200003c000222240e820e460cce00e2001e000111120741072306450071000f0000888903a083908333803880078000444481d0419dc11d408c0003c000222240e820cce0c4600e2001e000111120741066704750230000f0000888903a083338191803880078000444481d04199c08c001c40018000222240e820cce044e00e2001e0001111207410667022300800006,0x888903b383208111803880078000444481d8c1c8c191401c4003c000222240ea20e460cce00e2001e000111120745072306730071000f0000888903a283918338803880078000444481d141c8c198c01c4003c000222240e8a0e460cc200e2001e000111120745072306270071000f0000888903a283398311804000078000444481d1419cc188c01c4003c000222240e8a0ce604e60042001e000111120745067302230071000f0000888903a283388311803880078000444481d14198c188c01c4003c000222240e8a0cc6044600e2001e000111120745066102230071000f,0x888903b983228222801080078000444481dc41d14199c00c0003c000222240ee20e8a0cce0046001e000111120771074506670021000f0000888903b883a28331801080078000444481dc41cc0191c01c4003c000222240ee20e460c8e00e2001e000111120771072306450080000f0000888903b883918322803880078000444481dc4199c19140084003c000222240ee20c8a0c4600e2001e000111120771064504450023000f0000888903b883228199803880078000444481dc419140c8c01c4003c000222240ee20c8a044e00e2001e0001111207710645022300800004,0x888b039183808322803880078000444581c8c1c04111409cc01fc0002222c0e460c8a044600e2001e000111160723060104450071000f0000888b038083338111804000200000444581c041914088c020001c00002222c0e020c8a044600e2001e000111160701044502730227007f0000888b038082228139811180178000444581c04111409cc020000880002222c0e02088a044600e2006e000111120773077106450021000f0000888903b983a2833b801080078000444481dcc1d14199c0084003c000222240ee60e460c8a0100001e000111120773072306450071000f,0x888c03a083338111803880078000444601cc01c04199c111401c0000222300e600e02088a046000e0000111180723060104450071000f0000888c038083338228003880100000444601c04199c111401c400bc000222300e020cce046000e2008000011118070106670223008000400000888c038083228111803880078000444601c041804111408c001c0000222300e02088a04e6046000e0000111180701044502230071002f0000888b03b8838082228113803f8000444581dc41c041114088c00bc0002222c0ee20c8a044600e2001e000111160741066702230071000f,0x8890039183808222813a00388000444801c8c1c04111409d001c0000222400e460e02088a04e600e2000111200702064504450223007000008890038083338222819200380000444801c04199c111401c400cc000222400e020c8c088a044600e0000111200701064504450224007000008890038083228111803880028000444801c0415d81114088c01c0000222400e02088a064804e600e000011120070104450273022800700000889003808222811180b900200000444801c041114088c050801c0000222300ee20e02088a046000e00001111807450701066702300070,0x889003a28380823a811200380000444801d081d041114088c01c0000222400e840e04088a044600e000011120074107020445022300700000889003a083808222811200380000444801ca01c04111408a001c0000222400e480e040cce088a00e0000111200724070204450273007000008890039203808334022280380000444801c901c04199c111401c0000222400e480e02088a04e800e0000111200724070104450273007000008890039183810222813980380000444801c8c1c0419a0111801c0000222400e460e020cce088a00e20001112007230701044602730070,0x8899038082228139811380078000444c81c04111409cc05c4003c000222640e02088a044600e2000e00011120077207460445022300700000889003b903a28222811180380000444801dc41d181118088c01c0000222400ee20e8a088c044600e000011120077107450445022400700000889003b883808222811400380000444801d181c901114088c01c0000222400e8c0e46088c044600e000011120074507240445022400700000889003a283920222811180380000444801d141c8c1118088c01c0000222400e8a0e020cd0044800e00001112007450701066702240070,0x8899038083398222813980078000444c81c0419c4199c1114003c000222640e020cce0c8a00e2001e000111320701066705450071000f00008899038083338228003880030000444c81c04199c111c01c4003c000222640e020cce088a04e6005e000111320701066704450273000f00008899038083338222813880078000444c81c04199c111405c4003c000222640e020cce088a00e6001e000111320701066704450071000700008899038083228222813980078000444c81c041514111409cc003c000222640e02088a06e604e6001e000111320701044502770273000f,0x889903a283808333813980078000444c81d141c04199c01c400bc000222640e8a0e020cce00e2001e000111320745070104750273000f0000889903a283808232813980078000444c81d141c04111409cc00bc000222640e8a0e02088a04e6001e000111320745066706010071000f0000889903a083808333803880078000444c81d041c0411d4088c003c000222640e820e02088a04e6001e000111320723064504450071000f00008899038283808222813980078000444c81c0419dc199c0104003c000222640e020cee088a04e6005e000111320701067704450273000f,0x889903b883808222813180078000444c81dc41c04111408cc003c000222640ee20e02088a044e001e000111320771070104450223001f0000889903b883338300822280078000444c81dc4199c11140804003c000222640ee20c8a088a0446001e000111320767070104450273000f0000889903b383008222803880078000444c81d941c04111409cc003c000222640e8a0e460cce00e2001e000111320745072304450273000f0000889903a283908333803880078000444c81d141c84111409cc003c000222640e8a0e020cee04e6001e000111320745070106770071000f,0x889903b883a2823a811180078000444c81dc41d141194088c003c000222640ee20e8a088a04e6001e000111320771074504450223000f0000889903b883a28220811180078000444c81dc41d041114088c003c000222640ee20e22088a0446001e000111320771071004450273000f0000889903b883828222811180078000444c81dc41c0419dc1114003c000222640ee20e020cce088a005e000111320771070106670445000f0000889903b883808333822080078000444c81dc41c04199c0104003c000222640ee20e020cc6088a001e000111320771070104450273000f],#[0x889a038082228113803880078000444d01c041114088c01c4001c000222640eee0e02088a04e6001e000111320775070104450273000f0000889903ba83808220811180078000444c81dcc1dc411140804003c000222640ee60e8a088a04e6001e000111320773074504450223000f0000889903b98380833b822280078000444c81dcc1c04199c1114003c000222640ee60e02088a04e6001e000111320771074507010667000f0000889903b883a28333822280078000444c81dc41d14199c088c003c000222640ee20e8a0cce00e2001e000111320771074506670021000f,0x889a03b883808333822280078000444d01dc41c0411140a00003c000222680ee20e02088a04e6001e000111340745070106670071000f0000889a03a283808222813980078000444d01c0419dc111409cc003c000222680e020cee088a00e2001e000111340701066704450273000f0000889a038083338222803980078000444d01c04199c111401c400bc000222680e020cce088a00e2001e000111340701066700710045000f0000889a038083228222803880078000444d01c0411d4111409cc003c000222680e02088a04e601000008000111340701044502670071000f,0x88b9038083338222819980078000445c81c0411140ccc09cc003c000222e40e02088a066204e6001e00011172070104450223012000400000889c038083338222803880178000444e01c04199c111401c4003c000222700e02088a044e010000e0000111380701044502270071000f0000889c038082228111804000380000444e01c041114088c01c400bc000222700e02088a044600e2001e000111360771070104450223000f0000889b038082228139811180078000444d01e001c04111409cc003c000222680ee60e02088a04e6001e000111340771074504450223000f,0x899a03808222813180880038000044cd01c041114089c05c4003c000226680e02088a044e022000e000011334070104450223017100070000899a03338300822280b88007800044cd0199c18041114044001c0000226680c020a8a088a00e2001e000113340601044501710071000f000088b903b882228199810080078000445c81ccc1c44199c1114003c000222e40e660e020cee088a001e000111720733070106670445000f000088b9039983808222813980078000445c81cc41c04111409cc003c000222e40e460e020cce088a003e000111720723070104450273001f,0x899a03808322822280b88007800044cd01c0419141114044001c0000226680e020c8a02e200e2001e000113340701057504450273000f0000899a038082b8822281398007800044cd01c0411d4088c04400100000226680e02088a04e60300001e000113340701044502730172000f0000899a03808222813980b88007800044cd01c04111409cc04c4003c000226680e02088a04e6024000e0000113340701044502730110007f0000899a03808222813980880038000044cd01c04111409c405c4003c000226680e02088a04e2022000e0000113340701044502630171000f,0x899a03a28380833380b88007800044cd01d141c04199c044001c0000226680e8a0ae2088a0446001e000113340741044502230171000f0000899a0380833b822280b88007800044cd01c0419dc1114044001c0000226680e020cce0ae2088a001e000113340701066705450171000f0000899a0380833382a280880038000044cd01c04199c111405c8003c000226680e020cce088a02e2001e00011334070106670445012000700000899a03808333822280880038000044cd01c04199c05c40104003c000226680e020cce022000e20080000113340701064505450071000f,0x899c03808222811180b88007800044ce01c041114088c044001c00002266822e40ee20e8a0cce001e000113341172077107010645000f0000899a08b903b8832282228007800044cd045c81dc418041114003c0002266822e40e020cea0c8a001e000113341172070106450475000f0000899a08900380832803228038000044cd044581c04191401c4003c0002266822240e8a0ce600e2001e000113341112074506710071000f0000899a088903a2833180388007800044cd044481d14198401c4003c0002266822240e020c8a00e2000e000113340771044502010171000f,0x8aab099a03a88333803880078000455584cd01d04199c01c4003c00022aac26680e460c8a00e2001e000115561334070106670571000f00008aab099a0380833380b880078000455584cd01c04199c044001c000022aac26680e020c8a00e2001e000115561334070104450273003f00008aab099a02b882228100800780004555844d01c04199c01c4003c00022aac22640e020cce04e6001e000115560751044502230120007000008aab03808220811180900038000044ce044581c04111409cc01fc000226700e02088a044e02e2001e0001133807010445022701100070,0x8b9a088903b8832280388007800045cd044481d1419cc01c4003c00022e680e020cce088a02e2001e000117340701066704450110007000008b9a03808222813980b88007800045cd01c04111409cc044001c000022e2426680cce088a02e2001e000117121334066704450110007000008b8908b903b8832281118007800045c4845c81c8c191401c4003c00022e240ee2088a04460262001e000117120741044502230110007000008abb099a03b88222810080078000455d84cd01c04191401c4003c00022aec0e02088a0446024000e0000115561334077106450071000f,0x888903008222811180a080388007c1c04111409cc088c0448020000120e02088a0446022400e200460009070104450223010100710034000400008bba08890391832280388007800045dc844481c8c191401c4003c00022ee40e8a088a0446024000e0000117561334057104450223000f00008ba908890391833380388007800045cd05c48199c111405c4003c00022e682e240cce088a022000e0000117341172077304450201000f00008b9a08b903b8822281008007800045cd045c81c8c191401c4003c00022e6822e40e020c8a00e2001e000117341112077306450071000f,0x8889038083008111804000208002444481c041804088c01dc0104003e22240e020c02044600ea0082001f11120701060102230071004100078889038082228193813980388007c44481c0411140c8c09cc0200001222240e02088a064604e600ea001f111207010445027302270171000f8889038082228139811180c00002444481c041104088c08040200001222240cce0c02064600e20082001f111206670601022301710041000f8889030082a28111803880208007c4448180411d411140c8c01c4003e22240c02088a064600e20082001f111206010445022301710041000f,0x888903808333823a819180208007c44481c041914188c01c40104003e22240e020c8a08ea064600e2001f111207010645047102230041000f8889038083228220811180388007c44481c041904188c111401c4003e22240e020c8208ea04460082001f111207010641044502230071000f8889038083208111803880080003444481c041904088c01c40040001222240e020c4e0c0200e20082001f111207010623044502410071000f888903808300823a811180208007c44481c04180408c001c40104001a22240e020c02044e00e20082001f1112070106010223008000410006,0x8889038803338320811180388007c44481c40191c1904088c01c4003e22240e200c8a0c82044600e2001f111207100641044502230071000f8889038803138300803880208007c44481c40180411d4088c0104003e22240e200c02044600e20082000d111207070601022300710041000f8889038283008111803880208007c44481c0419dc180401040084003e22240e020cee0aea04460082001f111207010677047503230041000f8889038083338320831180388007c44481c04199c190408c001c4003e22240e020cce0c8200e20042001f111207010667057502230041000f,0x8889039183208222811180388007c44481c8c1904111401c40104003e22240e460c0208ea04460082001f111207230601047500710041000f8889039183008222822080388007c44481c8c18041114020001c4001a22240e460c02088a010000e20009111207230601044500800041000f8889039183008222803b80388007c44481c8c1804111401d401c4003e22240e460c02088a00e20082001f11120723060100710041001000068889039183008038802080080002444481c8c11141004090401c4003e22240e460882040200e200200009111207210667060100710041000f,0x8889039183808222813180400002444481c8c1c041114098c01d4003e22240e460e020882044601000009111207230677060100710041000f8889039183388333832280388007c44481c8c19c41914111401c4003e22240e460cce0c820c0200e2001f111207230667064104450071000f8889039183338320803880208007c44481c8c199c1804110401c4003e22240e460cce0c0201000082001f111207230667060100710041000f8889039183228320822280388007c44481c8c1914180401c40104003e22240e460c820c02088a00e2001f111207230641044504410071000f,0x8889039183808333803b80208007c44481c8c1c04199c01d40104003e22240e460e020cce00e20082000f111207230701064506410071000f8889039183808322804000388002444481c8c1c04191401d401c4003e22240e460e020c82088a00e2001f11120723070104450273008000068889039183808222813980400002c44481c8c1c04111409cc0200001222240e460e02088a04e600ee001f111207230701044502730076000f88890391838082228139803a8007c44481c8c1c04111409cc01c4001e22240e460e02088a04e201000009111207230701044502710075000f],#[0x8889039803338300803880208007c44481ca01c04111409cc01c4003e22240e4e0e0a0882044600e2001f111207270701066700710041000f8889039383808313803880208007c44481c9c1c04111409cc0200003e22240e4e0e02088a04e601000009111207270701044502730075000f8889039383808222813980388007c44481c9c1c04111409c401c4003e22240e4e0e02088a04c600e2001f111207270701044102270071000f8889039383808220811180388007c44481c8c1c04199c190401c4003e22240e460e020cce01000082000d1112072307010667008000410004,0x888903a083338320811800388007c44481d04199c190401c40084003e22240e820cce0a8a044600e2001f111207410667044503230071000f888903a083228320811180388007c44481d0419141104088c01c4003e22240e820c8a0802044600e2001f111207410641047502230071000f888903a08320823a811180208007c44481d0419041114088c01c4003e22240e820c82044600e20020000d1112074106410223007100100004888903a083118300822280388007c44481d04180411d4088c0104003e22240e600e020cce00e20082000d1112073007010445027300710006,0x888903a083918331822280388007c44481d041c8c1914111401c4003e22240e820e460c82088a00e2001f111207410723062304450071000f888903a083918300822280388007c44481d041c8c1114089c01c4003e22240e820e46088a0446010000091112074107100667022300710006888903a08380833b823a81180007c44481d041c04199c188c01c4003e22240e820e020cce08ea0460001f1112074107010667023000710006888903a083808333811380388007c44481d041c04199c088c0200001a22240e820e020cce0446010000091112074107010667022300710007,0x888903a282008120811180388007c44481d041c9c1114089c01c4003e22240e820e4e088a044600e2001f111207410723067706670071000f888903a08391833b823a80388007c44481d041c8c19dc111401c4003e22240e820e460ce00cce00e2001f111207410723067004450071000f888903a083918333832080388007c44481d041c8c199c188c01c4003e22240e820e460cce0c0200e2001f111207410723066704750071000f888903a083918333822280400007c44481d041c8c199c111401c4003e22240e820e460cce00e20020000d1112074107230667007100100004,0x888903a283208311820080388007c44481d14190411c4088c01c4003e22240e8a0c82088a044600e2001f111207450641044102230071000f888903a283208200811180388007c44481d14190409cc088c01c4003e22240e8a0c820482044600e2001f111207450641022300710041000f888903a283118300803880208007c44481d14188c1004090401c4003e22240e8a0c0208ea04460082001f111207450601044102230071000f888903a283008111804000208007c44481d141804088c01c40104003e22240e8a08820482044600e2001f111207450401027302410021000f,0x888903a28380833b813980180007c44481d141c0419dc09cc008c003e22240e8a0e020cee00e20046001f111207450701066700710034000f888903a283808320831180388007c44481d141c0411d409cc008c003e22240e8a0e02088a04e60068001f111207450673064106230071000f888903a283398320811180388007c44481d1419c41914088c01c4003e22240e8a0cce0c82044600e2001f111207450663064102230071000f888903a283308322811180388007c44481d1419841904088c01c4003e22240e8a0c8a0c82044600e2001f111207450641062304450071000f,0x888903a28391833b803880108007c44481d141c8c19cc199c01c4003e22240e8a0e460ce6088a00e2001f111207450723067106670071000f888903a283918338822280388007c44481d141c8c199c198c01c4003e22240e8a0e460cce0cc200e2001f111207450723066304450071000f888903a283918330822280388007c44481d141c8c180401c40104003e22240e8a0e4608ea04e60042001f111207450723047502330071000f888903a28391823a811380388007c44481d141c8c11d4089001c4003e22240e8a0e4608ea044600e2001f111207450723040102410071000f,0x888903b083a28391833380388007c44481d841d141914088c01c4003e22240ea20e460cce088a00e2001f111207510641044502230071000f888903a803a28330811180388007c44481d401d04199c088c01c4001a22240ea00cce0c82044600e2001f111207500641044502230071000f888903a30392023a811180388007c44481d181c8c11d4088c01c4003e22240e8a0e820e460cce00e2001f111207450741064502230071000f888903a28399823a811980388007c44481d141ccc11d4088c01c4003e22240e8a0e4808ea044800e2001f111207450724047502230071000f,0x888903b383208222811180388007c44481d9c1904088c01c40104003e22240ece0c460c0200e20082001f111207670601047502230041000f888903b383008220811180388007c44481d9c180408c001c40104003e22240ece0c02044601000082001f111207670601022300710041000f888903b383008038802080108007c44481d9c10040904088c01c4003e22240eca0e8a0cc2044600e2001f111207630745072306670071000f888903b183a28333811180388007c44481d8c1c8c1914111401c4003e22240ec60cce0c82044600e2001f111207630641044502230071000f,0x888903b88300823a811180208007c44481dc41804111408c001c4001a22240ee20c02088a044e00e2001f1112077106010445022300710007888903b882228220810080118007c44481dc41104088c08040200001222240ece0e8a0ce60c4600e2001f111207670745067302230071000f888903b383a28331811180388007c44481d9c1d141984088c01c4003e22240ece0e820e460cce00e2001f111207670741066702300071000f888903b383a08333803880108007c44481d9c1c8c180401c40104003e22240ece0ce20c8a044600e2001f111207670667064102230071000f,0x888903b883808222811180188003c44481dc4199c1914188c01c4003e22240ee20cce0c82044600e2001f111207710667060104410021000f888903b883338300802080108007c44481dc4191c1904088c01c4003e22240ee20c8a0c82044600e2001f111207710645062304450071000f888903b8832282aa811180388007c44481dc419141514088c01c4003e22240ee20c8a088a066600e2001f111207710645044503230071000f888903b88320823a811180388007c44481dc419041114088c01c4003e22240ee20c82044600e200200009111207710627060104450071000f,0x888903b883918323822280388007c44481dc41c8c1914190401c4003e22240ee20e460c8a08ea00e2001f111207710723064504450080000f888903b883918322822280388007c44481dc41c8c191401c40040001222240ee20e460c82088a00e2001f111207710723060704450071000f888903b883918222810280388007c44481dc41c8c111408040200001222240ee20e200c8e044600e2000d111207710701067704450023000f888903b8838083338222801a0007c44481dc41c041914089c01c4003e22240ee20e020c8a0446010000091112077107010445022300340004,0x888903b883a28333811180400002444481dc41d14199c088c01c4003e22240ee20e8a0cce044600e2000f111207710745066700800023000f888903b883a28333803880118007c44481dc41d141994088c01c4003e22240ee20e8a0ca0044600e2001f111207710745064702230071000f888903b883a28322811180388007c44481dc41d1411d4088c008c003e22240ee20e8a088a05000046001f111207710745044502730023000f888903b88391833a832280388007c44481dc41c8c199c191401c4003e22240ee20e460ca00c8a00e2001f111207710723065004450071000f,0x888903b883a2833b833380108007c44481dc41d1419dc11d408c0003e22240ee20e8a0cee046600e2001f111207710745067702230061000f888903b883a28334011200388007c44481dc41d14199c19840084003e22240ee20e8a0cce0c4600e2001f111207710745066704750230000f888903b883a28333819980388007c44481dc41d14199c0c8c01c4003e22240ee20e8a0cce04e60042001f111207710745066702330071000f888903b883a28333811800388003444481dc41d14199c089c01c4003e22240ee20e8a0cce044800e2001f1112077107450667022300800006,0x888903b983228320811180388007c44481dcc19041114088c01c4003e22240ee40e8c0cce044600e2001f111207720745066702230071000f888903b883b38391832280388007c44481dc41d9c1914088c01c4003e22240ee20eaa0c8a044600e2001f111207710747066702230071000f888903b883a38323811180388007c44481dc41d18199c088c01c4003e22240ee20e8a0e460cee00e2001f111207710745072306670080000f888903b883a28391833380388007c44481dc41d141c8c199c0184003e22240ee20e8a0e460cca00e2001f111207710745072306450071000f,0x888903b983918333832280388007c44481dcc1c8c1914190401c4003e22240ee60e460c8a08ea00e2001f111207730723064504450080000f888903b983918322822280388007c44481dcc1c8c191401c40040001222240ee60e460c82088a00e2001f111207730723044502050071000f888903b983918222810080400002444481dcc1c14111409cc0084003e22240ee60e020cee088a0060001f111207730701067704450023000f888903b98380833b822280108007c44481dcc1c04111409dc0084003e22240ee60e02088a04e600600009111207730701044502730025000f],#[0x888903b983a2833b811800388007c44481dcc1d1419dc088c01c4003e22240ee60e8a0cee00e20042001f111207730745066706230071000f888903b983a28333813980108007c44481dcc1d14199c08c001c4003e22240ee60e8a0cce044600e2001f111207730745066700710021000f888903b983a28332811180388007c44481dcc1d141914088c01c4003e22240ee60e8a08ea04e60042001f111207730745046502730021000f888903b983a28222813980180007c44481dcc1d14111409cc008c003e22240ee60e8a088a04e60042001f111207730723067506450071000f,0x888903ba83228320811180388007c44481dd419041114088c01c4003e22240eea0c820882044600e2001f111207750601047502230041000f888903ba83008111803880208007c44481dcc1dc4191411140084003e22240ee60ece0e460c8a00e2001f111207730767064502230071000f888903b983a28398033380388007c44481dcc1d141c8c19dc01c4003e22240ee60e8a0e460cce0100001f111207730745072306670071000f888903b983a28391833380308007c44481dcc1d141c8c191401c4003e22240ee60e8a0cee088a0042001f111207730745067702730021000f,0x888903bb83808220813980108007c44481ddc180411d4088c0104003e22240eee0c02088a00e20042001f111207770601044102230071000f888903bb83008111803880208007c44481ddc10040904088c01c4003e22240eea0ee60c8a044600e2001f111207750771072306450071000f888903ba83b88328011180388007c44481dd41dc4191c088c01c4003e22240eea0ee20c8a044600e2001f111207750771044502010023000f888903ba83a28339831180388007c44481dd41d14198c088c01c4003e22240eea0e02088a04e60046001f111207750701044102230023000f,0x888903bb83b883a2833380108007c44481ddc1dc4191c088c01c4003e22240eee0ee20c8a044600e2001f111207770745067306230071000f888903bb83a28339811180388007c44481ddc1d141984088c01c4003e22240eee0e8a0842044600e2001f111207770745040102730021000f888903bb8380833b802080108007c44481ddc1c04199c11040084003e22240eee0e020cce00820042001f111207770701066104450021000f888903bb83808222813980180007c44481ddc1c04111409cc008c003e22240eee0e02088a04e60042001f111207770701044502410021000f,0x888b039183808222811180400038444581c8c1c041114088c02000102222c0e460e020882044600e2001f1116070106010445022300800070888b038083008111803880208007c44581c0411140c8c09cc01c4003e222c0e02088a04e6044602e2001f1116070104450273022301100070888b038082208111810080388007c44501dc41d14199c088c01c4003e22280e8a0e4608ea044600e2001f1112078007010445027300230004888903c003228320811180388007c44481e0019041114088c01c4003e22240eee0ee60e460c8a00e2001f111207770773064502230071000f,0x888b039383808222811380400038444581c9c1c041114088c020001c2222c0e460e0a088a0446010000e11116072307010667044500800070888b039183808333803880208007c44581c8c1c041140088c020001c2222c0e460e02088a0500010000e11116072307010445027300800070888b039183808222813980400007c44581c8c1c04111409cc02000012222c0e460e02088a04e600ea001f111607230701044502730071000f888b039183808222813880388007c44581c8c1c041114098c01c4003e222c0e460e02088a0460010000e11116072307010445022700800070,0x888c038083008111803880208007c44581e001c041114088c01c4008a222c0ee60e46088a040200e2001f111607730701044502730021000f888b03b883a28333811180388007c44581dc41c8c1114080401c4003e222c0ee20e020c8a044600e2001f1116077107010445022300800022888b03b883008222811180388007c44581dc41104088c080401c4003e222c0e8a0e4608ea044600e2001f1116074507230445022300800070888b03a283808333811180400038444581d041c8c1114088c01c4003e222c0e820e020cce044600e2001f111607270701044502730071000f,0x8890039183808222813980388002c44801c8c1c041114088c01d801c222400e020cce088a044602e400e111200701054604450273022300708890038082830222813981118038444601dc41d14199c088c01c4003e22300ee20e020cce088a046000e1111807710601044502230071000f888c03a283808333811180400038444601d041c04199c088c01c4003e22300e460e020cce088a010000e1111807230701066700710041000f888c039183808222813980388007c44601c8c1c041114088c020001c222300e200e020cce044600e200811118070106010445022300800070,0x889003b883808334022281120038444801dc41c04199c1114089001c222400e8c0e04088a04e6044600e11120074607010445027302230070889003a28391823a811180388000c44801d141c8c1114088c01c801c222400e8a0e020cce044600e400e11120074507010445027402240070889003a283808222813a01118038444801d141c04111409cc089001c222400e8a0e02088a044600e200671120072407020475044502230070889003920380823a822281120038444801c901c0411d41114088c01c222400e460e020cce088a00e400e11120072307010446044502730070,0x889903a28380833b813980108007c44c81d141c0419dc088c01c4003e22640e8a0e020cce04e600e2001f113207450701047502730223000f889903a283808222813981208007c44c81c8c1c0419dc111409cc003e22640e460e020cee088a00e2001f113207230701047504450273000f889903908380833b822281398007c44c81c401c0419dc111409cc003e22640e020cee0c02088a04e6001f113207010677060104450071000f8899038083338300803880208007c44801dc81c08199c1114088c01c222400ee40e020cce088a044600e11120077107450667022300710001,0x889903b88380833b822281398007c44c81dc41c0419dc1114088c003e22640ee20e020cce0cc2088a001f113207710701066704450273000f889903b883808333822081118007c44c81dc4199c1804111401c4003e22640ee2088a088204460402001f113207670701067704450071000f889903b383808333803880208007c44c81d9c1c04111409cc01c4003e22640e8a0e4608ea044600e2001f113207450723044502730071000f889903a28380833b833380388007c44c81d141c0419dc111409cc003e22640e8a0e020cee04e60446001f113207450701067702730071000f,0x889903b983a28222811180388007c44c81dcc1c0419dc111409cc003e22640ee60e020cee088a0446001f113207730701067704450071000f889903b98380833b822280108007c44c81dcc1c04199c111409cc003e22640ee60e020cce088a00e2001f113207730701047504450273000f889903b98380823a822281118007c44c81dcc1c041194111409cc003e22640ee60e02088a088204e6001f113207730701044504410223000f889903b983808222813980080002444c81dc41d14199c088c01c4003e22640ee20e8a088a04e60446001f113207710701067706670445000f,0x889903bb8380833b822281398007c44c81ddc1c0419dc111401c4003e22640eee0e020cce088a00e2001f113207770701044502730223000f889903bb83808222813980388007c44c81ddc1c04111409cc0084003e22640eee0e02088a044600e2001f113207750773070104450223000f889903ba83b88222811181008007c44c81dd41c04111409cc088c003e22640ee60ee20e8a088a0446001f113207730771070106670445000f889903b983a28380822281398007c44c81dcc1d14111409cc088c003e22640ee60e8a088a04e600e2001f113207730745044502730021000f,0x889a03b883a28222811180388007c44d01dc41c04199c11140200003e22680ee20e020cce088a00e2001f113407710701047504450223000f889a03b883808222822081118007c44d01dc41c041114088c0200001222680e8a0e020cce010000e2001f113407450701047502230071000f889a03a283808222814000388007c44d01d141c04111409cc0200003e22680e8a0e02088a04e600e2001f113207770773070104450273000f889903bb83b98380822281118007c44c81ddc1dc41c04199c1114003e22640eee0ee20e02088a0446001f113207770745070104450273000f,0x88b9089003b88380833382228117c45c844801d141c04111409cc08be22e40ee20e8a088a06660446001f117207710701066704450333000f88b9039983888333822280388007c45c81ccc1c0419dc111401c4003e22e40e660e020cce088a00e2001f117207230701066704450071001f88b9038083338222819980388007c45c81c04199c1114088c048001c222e40e02088a088206660446001f113407800701066704450071000f889a03c003808222811180388002444d01dd41dc41c041114088c003e22680eea0e02088a044600e2001f113407710745044502230080000f,0x899a038082280222813980b88007c4cd01c041140111409cc044001c226680e02088a0882044602e2001f1334070104450273017100100004899a03808222813980880038800244cd01c04111409cc041401c4003e26680e02088a04e6020201000009133407010445022701710071000f899a03808222811180c000b8800244cd01c041114088c060001c4001226680e02088a044602ea02e2001f133407010445022301750071000f899a03808222811180b880388003c4cd01c041114088c044001d401c226680e02088a0446020a010000e1133406670601044501710071000f],#[0x899a038082a2822281398088003844cd01c041514111409cc0200003e26680e020a8a088a04e600e2001f133407010545044502730031000f899a038082a28222813880388007c4cd01c0415141114098c01c4003e26680e020a8a088a044600e2007f133407010545044102230071000f899a038082830222813980388007c4cd01c0414181114088c020001c226680e020a0208ea088a04e6001f133407010475044502730171000f899a0380823a822281398088003844cd01c0411d4111409cc0440003e26680e0208ea088a0460022000e11334070104750445022301100040,0x899a038082ba8222813980388007c4cd01c0415d4111408c005c4003e26680e020aea088a046000e2001f133407010575044502230171000f899a038082ba8222811180388007c4cd01c0415d41114088c0104003e26680e020aea088a040202e2001f133407010575044502010071000f899a038082b88222822081118007c4cd01c041554111409cc01c4003e26680e020aaa0882044600e2001f133407010546044502730071000f899a038082a2823a822281398007c4cd01c04151411d4088c05c4003e26680e020a8a08a004e600e2001f133407010545044502730171000f,0x899a038083338222809880388007c4cd01c04199c11140440020001c226680e020cce088a022000e200c11334070106670445011000710040899a03808322822280b880388007c4cd01c0415d81114088c05c8003e26680e020aec088a044600e2001f133407010575057104450223000f899a038082ba82a2822281398007c4cd01c0415d411d4111409cc003e26680e020aea08ea04460082001f133407010575045002230171000f899a038082ba8228011180388007c4cd01c0415d411140dcc088c003e26680e020aea088a04e60446001f133407010575044502730171000f,0x899a0380833382a2803880208007c4cd01c04199c11d41114044001c226680e020cce088a06e602e2001f133407010667044502730171000f899a03808333822281398088003844cd01c04199c1114060005c4003e26680e020cce088a0300022000e1133407010667044501800071000f899a03808333822280b900388007c4cd01c04199c111405c404c4003e26680e020cce088a02e2022000e1133407010667044501710071000f899a03808333822280b880308007c4cd01c04199c111405c40104003e26680e020cce088a02c200e2001f133407010667044501410071000f,0x899a03a28380833380b880388007c4cd01d141c04199c050401c4003e26680e8a0e02088a04e602e2001f1334074507010445027301100070899a03a082a28222811180388007c4cd01c0419dc15d4111401c4003e26680e020cee08ea088a022000e1133407010677044502730171000f899a0380833b822281398088003844cd01c0419dc111405c401c4003e26680e020cce0aea0a8a00e2001f133407010667057504450171000f899a0380833382ba822280388007c4cd01c04199c15c4111401c4003e26680e020cce0aa2088a00e2001f133407010667054501710071000f,0x899a088903a28300803880208007c4cd044481d141004090401c4003e266822240e820cce0c8200e2001f133411120741064104450071000f899a088903a08300822280388007c4cd044481c04199c190401c4003e266822240e020c8a0c8200e2001f133411120701064104450071000f899a088903808300823a80208007c4cd01dc41d141114088c05c4003e26680ee20e020cce088a02e2001f1334077107010667044501200070899a03b88380833382228088003844cd01dc41c0415d41114088c003e26680ee20aaa088a040200e2001f133407710545044502010071000f,0x899a089003a2838083338040003844cd044801d141c04111409cc01fe266822240eea0ee20c8a00e2001f133411120773074506770071000f899a088903b983a2833380388007c4cd044481dc41d1419dc01c4003e266822240ee20e8a0cce0100001f133411120771074506670071000f899a088903b883a2833280388007c4cd044481dc41d14191401c4003e266822240ee20c8a0c8200e2001f133411120771064104450071000f899a088903b383a0833380388007c4cd044481d9c180401c40104003e266822240ec20e8a0cce00e2001f133411120745074106670071000f,0x899a08b903a28391833380388007c4cd045c81d141c0419dc09cc003e266822e40e8a0e020cee00e2001f133411720745070106670273000f899a08b903a28380833380388007c4cd045c81d141c04191401c4003e266822e40e8a0e0208ea04e6001f133411720745060104450071000f899a08b90380833382a280388007c4cd045c81c04199c11140dc4003e266822e40e020cce088a02e2001f1334117207010667044501100070899a08b9038082ba822281118007c4cd045481d141c04199c01c4003e266822400ee20e8a0cce00e2001f133411200771070106670445007f,0x899a08b903b983a2822281398007c4cd045c81dcc1c0419dc1114003e266822e40ee60e020cce088a001f133411720771074507010667000f899a08b903b883a2833380388007c4cd045c81dc41d1411d4088c003e266822e40ee20e8a088a04e6001f133411720771070106770445000f899a08b903b88380833382228007c4cd045c81dc41c0419941114003e266822e40ee20e020c8a088a001f133411720771070104450227000f899a08b903b88380822281118003c4cd045c81dc4199c18041114003e266822e40ee2088a08820402001f133411720767060104450071000f,0x8aab03b882228199810080388007c55581d4411140ccc088c01c4003e2aac0e02088a066604e600e2001f15560701044502730223012000708aab038082208199811180388007c4dd04cd01c04199c111405c4003e26e826680e020cce088a022000e1137413340701057504450223000f899c08b903b88380822281138007c4ce045c81dc41c041114088c003e26700e02088a044e02e200e2001f133807010445022301710071000f899a08b903bb8380822281398007c4cd045c81dd41dc411140804003e266822e40eea0e02088a04e6001f133411720775070104410223000f,0x8aab099a0380833382b880388007c55584cd01c04199c154401c4003e2aac26680e020cce02e200e2001f155613340701060100710041000f8aab099a038082b8822281398007c55584cd01c0415c41104088c003e2aac26680e02088a04e602e2001f15561334070104450273011000708aab099a03808220810080388007c555844c81dcc1c04111409cc003e2aac22400e460e02088a04e600ff155611120773072306450071000f8aab088903b88391832280388007c555844481d441c8c199c01c4003e2aac22240e820e460cce00e2001f155611120723060100710041000f,0x8abb099a03b88380822081118007c55d84cd01d141c0419dc01c4003e2aec26680e8a0e0208ea04e6001f157611720701044503330223000f8abb089903b98380822281398007c55d81dc41c0411140ccc088c003e2aec0e02088a0666044600e2001f155613341172077107010667000f8aab099a03b883a2833380388007c55584cd01dc41c04191401c4003e2aac26680ee20e02088a0446007f155613340771060104450071000f8aab099a03b88220810080388007c55584cd01d441c04199c01c4003e2aac26680e820e020cce00e2001f155613340710070104450273007f,0x8b89099a08b903b8833382228007c5c484cd0199c111405c401c4003e2e2426680aea088a044602e2001f171213340575044502230071000f8b8908b903b883a2833381118007c5c4845c81dc419141114088c003e2e2422e40e8a0e460cce00e2001f171211720723064504450071000f8b8908b903808228022281398117c5c4845c81c04111409cc089c003e2e24222c0e46088a0446010000e1157613340775070104450273000f8abb099a03b98380822281398007c55d84cd01dc41d1411d4088c003e2aec26680ee20e020cee088a001f157613340771070104450273000f,0x8ba9088903918333822280388007c5cd05c4845c81dc4199c1114003e2e682e240cce088a02e200e2001f173411720773074504450223000f8b9a08b903b98380833382228007c5cd045c81dc41d141114088c003e2e6822e40ee20e020cce088a001f173411720745072306670071000f8b9a08b903a28380833380388007c5cd045c81c8c1914111401c4003e2e6822e40e020c8a088a00e2001f173411120773074506670071000f8b9a088903b98322822280388007c5cd044481dc41d14199c01c4003e2e6822240ee20c8a088a00e2001f173407010667044501710071000f,0x8bb90bab08890391833380388007c5dc844481dd41914088c01c4003e2ee422240e8a0e460cce00e2001f177211120745064502230071000f8bb9088903918322822280388007c5dc81c04199c1114088c048001c22eac2e6822e40ee2088a0446001f175617341172070106670071000f8bab0b9a088903b8833380388007c5d585c4845c81dc4199c088c003e2eac2e2422e40e460cce00e2001f175611120773072306670071000f8bab088903b98391832280388007c5d5844481dc41c8c199c01c4003e2eac22240ee20e460c8a00e2001f175611120745066302230071000f,0x8bbc099a03808222813980b88007c5de04cd01c04111409cc044001c22ef022240e820e460cce00e2001f177811120723060100710041000f8bbc03808222811180b880988007c5de01c041114088c04c401c4003e2ee822240e8a0e460cce00e2001f177411120723064504450071000f]]

def layer6 : Array (Array Nat) := #[#[0x88890380822282108139800780000000444481c04111409cc00d0003c0000000222240e02088a04e6006000080000000111120701044502730025000f00000000888903808222811380b8800780000000444481c041104089c01c4003c0000000222240e0208820446010000080000000111120601044503230071000f00000000000088b9038082228111801f800000000000444d01c04111409cc003c00000000000222640e02088a04e6005e0000000000011132070104450273000f00000000000088900380822281140038000000000000444601c04111408c001c000000000000222240e8a0c4600e2001e0000000000011112072306450071000f,0x88890391832280388008000200000000444481c8c1804111401c4003c0000000222240e46088a048200e2001e0000000111120723044502050071000f0000000088890382822081118038800780000000444481c0419dc01040084003c0000000222240e020ce6088a0042001e0000000111120701066700510021000f0000000088890380832380388010800780000000444481c041914188c01c4003c0000000222240e020c8a064600e2001e0000000111120701064502330071000f0000000088890380832281138038800780000000444481c041914089001c4003c0000000222240e020c8a00e20046001e0000000111120701062700710041000f,0x888903a0822281120038800780000000444481d041114088c020000100000000222240e82088a044600e2001e0000000111120730070106470071000f0000000088890391838083238038800780000000444481c8c1c04191401c4003c0000000222240e460cea0c8a00e2001e0000000111120723066706450071000f0000000088890391832283008038800780000000444481c8c191411d401c4003c0000000222240e460c8a088a00e2001e0000000111120723064502730071000f0000000088890391832281388038800780000000444481c8c1914020001c4003c0000000222240e460c8a00e20082001e0000000111120723064500710021000f,0x888903a2821081118038800780000000444481d14100409cc0084003c0000000222240e84088a044600e2001e0000000111120741072306670071000f00000000888903a0833381180038800780000000444481d04199c01c40084003c0000000222240e820c8a044600e2001e0000000111120741062304450071000f00000000888903a0823a81118038800780000000444481d041194088c01c4003c0000000222240e8208aa044600e2001e0000000111120741044702230071000f00000000888903a0822301118038800780000000444481d04111409cc0084003c0000000222240e82088a046600e2001e0000000111120741044502270071000f,0x888903a2839183008038800780000000444481d141c8c11d409cc003c0000000222240e8a0e420cce00e2001e0000000111120745070106270071000f00000000888903a2833983118038800780000000444481d1419cc088c01c4003c0000000222240e8a0cc6044600e2001e0000000111120745066102230071000f00000000888903a2831183008038800780000000444481d14188c11c401c4003c0000000222240e8a0c4604e600e2001e0000000111120745062300800071000f00000000888903a2831180388020800780000000444481d14188c01c40084003c0000000222240e8a08e2044600e2001e0000000111120745044102230071000f,0x888a03a0822281118038800780000000444501c041914088c01c4003c0000000222240eea0e8a0c4600e2001e0000000111120773072306450071000f00000000888903b9832281118038800780000000444481dc41d14199c0084003c0000000222240ee20e460c8a00e2001e0000000111120771064702230071000f00000000888903b8832281118038800780000000444481dc411140804008c003c0000000222240ece0e8a0c4600e2001e0000000111120767072306450071000f00000000888903a8038083138038800780000000444481d141c8c19dc01c4003c0000000222240e8a0e460c8a00e2001e0000000111120745072306230071000f,0x88900380822281118038801980000000444801c041114088c01c400840000000222300e020cce088a046000e00000000111180701044502230080007000000000888b03a0822281118038800780000000444581c8c1114080401c4003c00000002222c0e020c8a044600e2001e0000000111160701045002230080007000000000888b0380822281398010800780000000444581c041114089c020001c000000002222c0e02088a044602e2001e0000000111160701044502230110007000000000888b0380822281118040003800000000444581c041114088c0200010000000002222c0e02088a044600e2005e0000000111160701044102230071000f,0x88900380833402228111803800000000444801c04199c1114089001c00000000222400e020a8c088a044600e0000000011120070105060445022300700000000088900380823b02228111803800000000444801c0411d41114089001c00000000222400e02088c044600e200800000000111200701044502740224007000000000889003808222813a0111803800000000444801c04111409cc089001c00000000222400e02088a044800e200800000000111200701044502240071002000000000889003808222811180b9003800000000444801c041114088c01d801c00000000222400e02088a044600e4008000000001112007010445022300710041,0x889003b8838082228112003800000000444801d181c081114088c01c00000000222400e8c0e02088a044600e00000000111200745070204450223007000000000889003a2838082228112003800000000444801d041114088c01c400040000000222400e480e04088a044600e0000000011120072407010445022400700000000088900391838102228111803800000000444801c8c1c041114089001c00000000222400e040cce088a044600e0000000011120070204750445022300700000000088900381022281398111803800000000444801c081114088c01c401000000000222400e04088a044600e2004000000001112007010668044502240070,0x88990380822281398008000200000000444c81c04111409c4088c003c0000000222640e02088a04c600e2001e0000000111320701044502330071000f0000000088990380822281138038800780000000444c81c041114089001c4003c0000000222640e02088a044602e2001e0000000111320701044502230073000f0000000088990380822281118039000780000000444c81c041114088c01c400bc0000000222640e02088a044600e2003e0000000111320701044502230071000f0000000088990380822281118028800780000000444c81c041114080c01c4003c0000000222400ee40e04088a044600e000000001112007710702044502230070,0x88990380833382228038800780000000444c81c04199c01c40104003c0000000222640e020c8a044600e2001e0000000111320701062304450071000f0000000088990380823a82228139800780000000444c81c0411d4088c0104003c0000000222640e0208e2088a0446001e0000000111320701046504450273000f0000000088990380822381118038800780000000444c81c041118088c01c4003c0000000222640e02088a080204e6001e0000000111320701044502730223000f0000000088990380822281398100800780000000444c81c04111409cc01c400bc0000000222640e02088a04e600e2001e0000000111320701044502730041000f,0x889903b8822281118100800780000000444c81d141c04199c01c4003c0000000222640e8a0e02088a04e6001e0000000111320745040102230071000f00000000889903a0822281118038800780000000444c81c8c1c04111409cc003c0000000222640e46088a040200e2001e0000000111320721070104450273000f0000000088990388822281118038800780000000444c81c401c04111409cc003c0000000222640e04088a044600e2001e0000000111320701067704450273000f0000000088990380833b82228038800780000000444c81c04199c114001c4003c0000000222640e020cce088a04e6001e0000000111320701066704450071002f,0x889a0380822281400038800780000000444d01c04111409cc088c003c0000000222680e02088a04e60100001e0000000111340701044502730071000f00000000889a0380822281180038800780000000444d01c041114088c01cc003c0000000222680e02088a044600e2005e0000000111340701044502230071000f00000000889a0380822281008038800780000000444c81dcc1c04111409cc003c0000000222640ee60e02088a0446001e0000000111320771074504450223000f00000000889903b8838802228111800780000000444c81dc41c04199c1114003c0000000222640ee20e02088a04e6001e0000000111320771070104450223000f,0x88b90380833b82228119800780000000445c81c04199c111408cc003c0000000222e40e020cce088a0446003e0000000111720701044503330223000f0000000088b90380822281988111800780000000445c81c04111409cc08cc003c0000000222e40e02088a04e60446003e0000000111720701044502730031000f0000000088b90380822281198020800780000000445c81c041114088c048001c00000000222e40e02088a044600e2007e0000000111720701044502230041001f0000000088a00380822281118038800080000000444d81c041114088c01c4003c0000000222680ee20e02088a0446001e0000000111340701066704450071000f,0x899a038082228139808800380000000044cd01c04111408c005c4003c0000000226680e02088a0460022000e00000000113340701044502230172000f00000000899a03808222811180b880078000000044cd01c041114080405c4003c0000000226680a02088a040200e2001e0000000111721120070104450273022f0000000088b90889039183228038800780000000445c81ccc1c441114088c003c0000000222e40e660e02088a0466001e0000000111720733070104450223000f0000000088b90398838082228111800780000000445c81c8c1c041114088c007c0000000222e40e220cce088a0446001e0000000111720711044502230041000f,0x8aab038082228111809000380000000044cd045c81dc411140804003c00000002266822e40e020c8a00e2001e0000000113341120070106450071000f00000000899a0890038082228139803f8000000044cd044481dc4191401c4003c00000002266822240e8a0c4600e2001e0000000113341112074506010071000f00000000899a088903a08333803880078000000044cd044481c8c191401c4003c00000002266822240e020c8a00e2001e0000000113340701066705450071000f00000000899a03808333822280b880078000000044cd01c04199c1114044001c00000000226680e020ae2088a0446001e0000000113340701044502730171000f],#[0x8b89099a0222811180b880078000000045c4844c81dc41114088c003c000000022e2422240e460c8a00e2001e00000001171207710445022301200070000000008b8903a282228111808800380000000045c48199c1114088c05c4003c000000022e240cce088a0446022000e00000000117120445022301710041000f000000008b890222811180a0803880078000000045c481114088c044001c40100000000022aec26680e02088a04e6001e0000000115761132070104450273000f000000008aab099a0380832280388007800000004555844c81c04199c01c4003c000000022aac22640e02088a04e6001e0000000115561112072306450071000f,0x88890380822281118038801380078000444481c041114088c01c4008c0014000222240e02088a044600e20042000e0001111206670601044503230071000f0000888903008222811180b880388007800041c041114088c0448020001c40010000000022ee40e02088a0446024000e00000000117561112072306670071000f000000008bab088903918322803880078000000045cd05c481114088c05c4003c000000022e682e24088a0446022000e00000000117341112074506230071000f000000008b9a088903918322803880078000000045cd044481c04191401c4003c000000022e680e02088a044602e2001e00000001173407010445022301100070,0x888903808222811380b8803880078000444481c041114089c01c4009c003c000222240e02088a044e00e20046001e000111120701044502230201007100070000888903808222811180c000b880020000444481c041114088c060001c40010000222240e02088a044603000082001e0001111207010445022301750071000f0000888903808222811180b9002080078000444481c041114088c05c402000010000222240e02088a044602e20082001e0001111207010445022301420071000f0000888903808222811180a0803880078000444481c041114088c01c400d00010000222240e02088a044600e20062000e00011112070104450223007100300006,0x88890380822281398111804000030000444481c04111409cc088c02000014000222240e02088a04e604460100000800011112070104450273022300710007000088890380822281398111803380078000444481c04111409cc088c00c00010000222240e02088a04e60446004a001e0001111207010445027301710021000f000088890380822281398040001180020000444481c04111409c4089c01c4003c000222240e02088a04e20446010000080001111207010445026700710023000f000088890380822281318113803880078000444481c041114098c088c02000010000222240e02088a048a044600e2001e00011112070104450230020100710006,0x88890380822281998139803880078000444481c0411140cc009cc01c4003c000222240e02088a064e044e00e2001e0001111207010445032402730071000f000088890380822281918139803880078000444481c0411140c8c09c401c4003c000222240e02088a064604c600e2001e0001111207010445032302270071000f0000888903808222813b8139801080078000444481c04111409cc08c005c4003c000222240e02088a04e6046000e2000c0001111207010445027302280071000f000088890380822281398113804000078000444481c04111409cc089c02000010000222240e02088a04e6044e00ea001e0001111207010445027302270071000f,0x88890380830082228111803880038000444481c0415d81114088c01c4003c000222240e020aea08ea04460082001e0001111207010575044502230071000f00008889038082ba82228111802080078000444481c0415541104088c01c4003c000222240e020a8a088a04e60042001e0001111207010545044102230071000f00008889038082a082228111803880078000444481c041200111409cc088c0010000222240e0208ea088a04e6046000040001111207010475044502730023000f000088890380823a81918111802080078000444481c0411d4088c05c40104003c000222240e0208ea0446028200e2001e0001111207010471044502730230000f,0x88890380832281118038802280078000444481c041914088c01c400400018000222240e020c8a044600e20020000a00011112070106450223007100100004000088890380832082228111803880078000444481c04189c1804111401c4003c000222240e020c4e088a04e600e2001e0001111207010623047502230041000f000088890380831182388222813980078000444481c04188c111409cc0200003c000222240e020c46088a04e600e2001e0001111207010623044502710071000f000088890380831182228131803880078000444481c04180411d4088c0104003c000222240e020c02088a046000e2000c0001111207010601044502270071000f,0x88890380832a82228111803880078000444481c0419181114088c01c4003c000222240e020c8a0c46088a00e2001e0001111207010645047502230041000f000088890380832282280111803880020000444481c04191411140c8c01c4003c000222240e020c8a088a04e60042001e0001111207010645044502330071000f000088890380832282228112003880078000444481c0419141114088c01c4003c000222240e020c8a088a00e20046001e0001111207010645044102230071000f000088890380832282028111803880078000444481c041914088c05c401c4003c000222240e020c8a0446010000e200080001111207010645022300750071000f,0x88890380833381918038802080078000444481c04199c08c001c401040018000222240e020cce044e00e20082001e0001111207010667022301710041000f0000888903808333811180a0803880078000444481c04199c088c020001040018000222240e020cce04460100008200080001111207010667022300770041000f00008889038083338111803a802080078000444481c04199c088c01c40104001c000222240e020cce00e2008a0046001e0001111207010665044102230071000f000088890380833183118222803880078000444481c04198c111408c001c4003c000222240e020cc6088a044600e2001e0001111207010661044502230071000f,0x88890380833382228191803880078000444481c04199c111409cc00c0003c000222240e020cce088a04e60046001e0001111207010667044502730021000f00008889038083338222811800b880078000444481c04199c111405c40084003c000222240e020cce088a00e60046001e0001111207010667044500730021000f000088890380833382228038801a00078000444481c04199c111401c400c00018000222240e020cce088a00e2006000040001111207010667044500710027000f000088890380833382228038801180078000444481c04199c111401c40084001c000222240e020cce0882046000e2001e0001111207010667044102230071000f,0x888903808338023a8111802080078000444481c04199c1914188c01c4003c000222240e020cce0c8a00e20042001e0001111207010667062300710041000f000088890380833382a28191803880078000444481c04199c151408c001c4003c000222240e020cce0a8a00e20042001e0001111207010667048002230041000f0000888903808333823a8118002080078000444481c04199c11d4088c0144003c000222240e020cce08ea04460082001e0001111207010667047102230041000f000088890380833382280038801080030000444481c04199c111c01c40084003c000222240e020cce088a066600e2001e0001111207010667044503240071000f,0x88890380833b82228191803880078000444481c0419dc111409cc00c0003c000222240e020cee088a04e60046001e0001111207010677044502730021000f000088890380833b82228038801180078000444481c0419dc1104088c01c4003c000222240e020cea08ea04460082001e0001111207010673063004450071000f000088890380833983118222804000078000444481c0419cc188c111401c4003c000222240e020ce608e2088a0460001e0001111207010673044502730021000f000088890380833982228118003880078000444481c0419cc1114088c01c4003c000222240e020ce20c46088a00e2001e0001111207010671044502230061000f,0x88890390832282228111803880078000444481c4419141114088c01c4003c000222240e200e020c8e044600e2000c0001111207100701062700710041000f000088890388033882228111803880078000444481c4019841114088c01c4003c000222240e200c4e0c02088a00e2001e00011112071006010445022300710006000088890382838082208111803880078000444481c0c19141114088c01c4003c000222240e040c8a088a044600e2001e0001111207010680047502230041000f000088890380833b83338020801080078000444481c0419dc1200088c0104003c000222240e020cee08ea04600082001e0001111207010677047502230041000f,0x88890391832282228038801080078000444481c8c1914088c01c400400010000222240e460c0208ea088a00e2001e0001111207230601045004450071000f000088890391830082228139803880078000444481c8c18041114020001c4003c000222240e460c02088a00e200c2001e0001111207230601044500710041000f000088890391830082228038800800030000444481c8c1804111401c400400010000222240e46088a0402010000e200080001111207210701066700710041000f000088890390838082328222813980078000444481c841c04111409cc01c4003c000222240e420e02088a04c600e2001e0001111207210667060104450071000f,0x88890391838082228113803880078000444481c8c1c041114088c01c4001c000222240e460e02088a040a00e2001e0001111207230677060104450071000f000088890391833883008222803880078000444481c8c199c1914180401c4003c000222240e460cce0c0208a000e2001e0001111207230667060104450071000f000088890391833383008038802080078000444481c8c19141804111401c4003c000222240e460c8a08ea044600e2001e0001111207230645044502730071000f000088890391832282228138803880078000444481c8c19141114088c01c4003c000222240e460c8a088a010000e2001e0001111207230645044500710041000f,0x8889039183808222813a003880078000444481c8c1c04111409cc05c4003c000222240e460e02088a04e60100001e00011112072307010445027300800004000088890391838082228139803a80078000444481c8c1c04111409cc01cc003c000222240e460e02088a04e600e4001e0001111207230701044502730071000f000088890391838082228139803080078000444481c8c1c04111409c40200003c000222240e460e02088a04e200e2001e0001111207230701044502670071000f000088890391838082228131804000078000444481c8c1c041114098c01c4003c000222240e460e02088a048200e2001e0001111207230701044502280071000f],#[0x88890391838083280222803880078000444481c8c1c04191c111401c4003c000222240e460e020c8a08ea00e2001e0001111207230701064504450071000f000088890391838083228139803880078000444481c8c1c04191409c401c4003c000222240e460e020c8a010000e2001e0001111207230701064500710041000f000088890391838083228038800800020000444481c8c1c04189c111401c4003c000222240e460e020c0e088a00e2001e0001111207230701047504450263000f000088890391838082328222813980078000444481c8c1c04111809cc01c4003c000222240e460e02088a04ee00e2001e0001111207230701044502740072000f,0x88890391838083338223803880078000444481c8c1c04199c111801c4003c000222240e460e020cce088a02e2001e0001111207230701066704450073000f000088890391838083338222803900078000444481c8c1c04199c111401c4003c000222240e460e020cce088a00e2000e0001111207230701066704410071000f000088890391838083338040002080078000444481c8c1c04199c01c40144003c000222240e460e020cce00e2008a001e0001111207230701066700710041000f000088890391838083328222803880078000444481c8c1c04198c111401c4003c000222240e460e020cc2088a00e2001e0001111207230701065006450071000f,0x88890391838282228139803880078000444481c8c1c141114089c01c4003c000222240e460e0a088a044600e2001e0001111207230702066704450071000f000088890391838102228139803880078000444481c8c1c0419dc111401c4003c000222240e460e020cee00e20082001e0001111207230701067506450071000f0000888903918380833a8222803880078000444481c8c1c0419cc111401c4003c000222240e460e020ce2088a00e2001e0001111207230701066804460071000f000088890391838083340222803880078000444481c8c1c04199c191401c4003c000222240e460e020cce0a8a00e2001e0001111207230701066704550071000f,0x88890394038082228114003880078000444481c9c1c04199c111401c4003c000222240e4e0e020c4e088a00e2001e0001111207270701045002270071000f00008889039383808222813b803880078000444481c9c1c04111409cc01c4003c000222240e4e0e02088a046000e2001e0001111207270701044502270071000f000088890392038103338222803880078000444481c901c08111409cc01c4003c000222240e480e020cd0088a00e2001e0001111207240701066704450071000f00008889039203808222813a003880078000444481c901c04111409cc01c4003c000222240e460e220cce088a00e2001e0001111207230706044502230071000f,0x888903a08222811180b8802080078000444481d041114088c050401c4003c000222240e82088a0446022000e2001e0001111207330711066704450071000f0000888903998380833b8222803880078000444481ccc1c04199c111401c4003c000222240e660e02088a04e600e2001e0001111207310701044502730071000f000088890398038083338222803880030000444481cc01c04199c01c40104003c000222240e600e0208ea088a04e6001e0001111207300701044502730071000f000088890398038082228131803880078000444481cc01c04111408c001c40018000222240e600e02088a044600e2000c0001111207300667060104450071000f,0x888903a0833802228111803880078000444481d04199c11d4088c01c4003c000222240e820cce08ea04460082001e0001111207410667045002230071000f0000888903a0833382228118003880078000444481d04199c1114088c01c4003c000222240e820cce0882044600e2001e000111120741066702230071001000060000888903a0833381118038800800020000444481d04198c1114088c01c4003c000222240e820c8a088a044600e2001e0001111207410641044502230071000f0000888903a0831182228111803880078000444481d0415141114088c01c4003c000222240e820a82088a044600e2001e0001111207410445022301710071000f,0x888903a0838882228111803880078000444481d041c4011d4088c01c4003c000222240e820e20088a044600e2001e0001111207410705044502230071000f0000888903a0838182228111803880078000444481d041c081114088c01c4003c000222240e820e020cce046000e2001e0001111207410701066700710021000f0000888903a0838083118222803880078000444481d041c04111408cc01c4003c000222240e820e02088a044e00e2001e0001111207410701044502240071000f0000888903a0838082228111804000020000444481d0419dc11d4088c01c4003c000222240e820cee08ea04460082001e0001111207410677044502230071000f,0x888903a2822081398111803880078000444481d14100409cc088c01c4003c000222240e8a080204c6044600e2001e0001111207450401024102230071000f0000888903a183a082228111803880078000444481d081d041114088c01c4003c000222240e840e04088a044600e2001e0001111207410730044502230071000f0000888903a0839183808333803880078000444481d041c8c199c111401c4003c000222240e820e460cce00e20082001e0001111207410723044502730071000f0000888903a0839182228131803880078000444481d041c8c111408c001c4003c000222240e820e46088a044600e2001e0001111207410721044502230071000f,0x888903a2833383308111803880078000444481d14199c180401c40084003c000222240e8a0cc6088a044600e2001e0001111207450663044102230071000f0000888903a2833082228111803880078000444481d14188c1804111401c4003c000222240e8a0c4608e2044600e2001e0001111207450623040102730071000f0000888903a2831181118040003880078000444481d14188c088c01c40104003c000222240e8a0c020446010000e2001e0001111207450601022300710061000f0000888903a2830081118038802080078000444481d1415c41114088c01c4003c000222240e8a0aa2088a044600e2001e0001111207450471027302230071000f,0x888903a28380823a8139811800078000444481d141c0411d408cc01c4003c000222240e8a0e0208ea044e00e2001e0001111207450701047502240071000f0000888903a28380823a8111803080078000444481d141c04111409cc00c0003c000222240e8a0e02088a04e60046001e0001111207450701044502730021000f0000888903a2838082208111803880078000444481d1419cc188c111401c4003c000222240e8a0ce60c46080200e2001e0001111207450673047102230071000f0000888903a2833982228111803880078000444481d1419cc1004088c01c4003c000222240e8a0ce604e6044600e2001e0001111207450671044502230071000f,0x888903a28380833b8111803080078000444481d141c0419dc01c40084003c000222240e8a0e020ce60c4600e2001e000111120745070106700223007100060000888903a2838083340112003880078000444481d141c04199c188c01c4003c000222240e8a0e020cce064600e2001e0001111207450701066702330071000f0000888903a2838083338118003880030000444481d141c04199c089c01c4003c000222240e8a0e020cce044800e2001e000111120745070106670223007100070000888903a2838083338038801800078000444481d141c04199c01c4008c003c000222240e8a0e020cce00e20042001e0001111207450701062300710041000f,0x888903a2839182228138803880078000444481d141c8c1114098c01c4003c000222240e8a0e46088a048200e2001e0001111207450723044502330071000f0000888903a2839182228113803880078000444481d141c8c1114089001c4003c000222240e8a0e46088a044600e2001e0001111207450723044102230071000f0000888903a2839182028111803880078000444481d141c8c100409cc01c4003c000222240e8a0e420cce00e20042001e0001111207450721046502230071000f0000888903a2839082228139803880078000444481d141c84111409cc0084003c000222240e8a0e020cee046600e2001e0001111207450701067702300071000f,0x888903a2839183338118003880078000444481d141c8c199c020001c4003c000222240e8a0e460cce00e200c2001e0001111207450723066700710041000f0000888903a2839183338038801080078000444481d141c8c188c111401c4003c000222240e8a0e460c02088a00e2001e0001111207450723047502730071000f0000888903a28391823a8118003880078000444481d141c8c11c4088c01c4003c000222240e8a0e4608ca044600e2001e0001111207450723045502230071000f0000888903a2839182238111803880078000444481d141c8c1118088c01c4003c000222240e8a0e46088a04e60100001e0001111207450723044502730021000f,0x888903a283a0823a8111803880078000444481d141d041140088c01c4003c000222240e8a0e82088a044600e2001e0001111207450741044102230071000f0000888903a2839982228119803880078000444481d141ccc1114088c01c4003c000222240e8a0e600e460cce00e2001e0001111207450724044502240071000f0000888903a2839202228111803880078000444481d141c8c1c0419dc01c4003c000222240e8a0e460e020cce00e2001e0001111207450723070106450071000f0000888903a28391833b8139803880078000444481d141c8c199c188c01c4003c000222240e8a0e460cce0c0200e2001e0001111207450723066702730071000f,0x888903b183a082228118003880078000444481d8c1d041114088c01c4003c000222240ec20e8a088a044600e2001e0001111207610741044502230071000f0000888903aa83a882228111803880078000444481d541ccc1114088c01c4003c000222240eaa0e46088a044600e2001e0001111207510745044502230071000f0000888903a883a082228111803880078000444481d441c8c1114088c01c4003c000222240ea20cce088a044600e2001e0001111207500741047502230071000f0000888903a803a082228111803880078000444481d181c901114088c01c4003c000222240e8c0e46088c044600e2001e0001111207460723044502230071000f,0x888903b8822281118100804000020000444481dc01d041114088c01c4003c000222240ece0e8a08e2044600e2001e0001111207670745044102230071000f0000888903b383a082228111803880078000444481d9c1c8c1c04191401c4003c000222240ece0e460c02088a00e2001e0001111207670701044502730021000f0000888903b3838082208111803880078000444481d9c188c1804111401c4003c000222240ece0c02088a046000e2001e0001111207670601044500710021000f0000888903b3830081118038802080078000444481d941c04111409cc0084003c000222240ec60e8a088a044600e2001e0001111207630741047502230071000f],#[0x888903b8838082208111804000020000444481dc419d41914088c01c4003c000222240ee20cce0c8a044600e2001e0001111207710650064502230071000f0000888903b8832802228111803880078000444481dc4191c1114088c01c4003c000222240ee20c8a0c82044600e2001e0001111207710645047502230071000f0000888903b8832282228111803880078000444481dc419141104088c01c4003c000222240ee20c8a0802044600e2001e000111120771064502230071001000040000888903b8832082228111803880078000444481dc4188c1804111401c4003c000222240ee20c0e088a044600e2001e0001111207710601044502230061000f,0x888903b8838082228139801180078000444481dc41c041114098c0084003c000222240ee20e02088a046000e2000c0001111207710701044502280071000f0000888903b8838082228113804000078000444481dc41c041114089c02000010000222240ee20e02088a044e00ea001e0001111207710701044502270071000f0000888903b8838082228111804000030000444481dc41c041114088c02000014000222240ee20e02088a044601000008000111120771070104450223007100070000888903b8838082228111802000078000444481dc41c041114088c00c00010000222240ee20e02088a0446004a001e0001111207710701044102270071000f,0x888903b8838282228111804000020000444481dc41c141114088c01c4003c000222240ee20e020cce088a0060001e0001111207710701066704450023000f0000888903b8838083338222801080078000444481dc41c04199c11040084003c000222240ee20e020cce00820042001e0001111207710701066304450021000f0000888903b8838083138222803880078000444481dc41c0412001140088c0010000222240ee20e020900088a04460008000111120771070104750445023000020000888903b8838082280113803880078000444481dc41c041140088c02000010000222240ee20e02088a05000046001e0001111207710701044502730030000f,0x888903b883a282228111801180078000444481dc41d0411d4088c01c4003c000222240ee20e82088a044600e2001e0001111207710723070106450071000f0000888903b8839183228222803880078000444481dc41c8c1804111401c4003c000222240ee20e46088a042000e2001e0001111207710710064702230071000f0000888903b8838803228111803880078000444481dc41c40189c111401c4003c000222240ee20e20088a04e60042001e0001111207710710044502270071000f0000888903b8838802228111804000020000444481dc41c1c1114088c01c4003c000222240ee20e0c088a044600e2001e0001111207710705044502270071000f,0x888903b883a283328111803880078000444481dc41d14198c088c01c4003c000222240ee20e8a0c8a044600e2001e0001111207710745062304450071000f0000888903b883a282328111803880078000444481dc41d141154088c01c4003c000222240ee20e8a088e044600e2001e0001111207710745044602230071000f0000888903b883a282228139801080078000444481dc41d14111408cc01c4003c000222240ee20e8a088a044e00e2001e0001111207710745044502240071000f0000888903b883a282228111804000020000444481dc41d141114088c01c4003c000222240ee20e8a088a044600c2001e0001111207710745044502230030000f,0x888903b9832282228111803880078000444481dc81d181114088c01c4003c000222240ee40e8a088a044600e2001e0001111207710755044502230071000f0000888903b883a803338111803880078000444481dc41d4011d4088c01c4003c000222240ee20ea0088a044600e2001e0001111207710747044702230071000f0000888903b883a382228111803880078000444481dc41d181118088c01c4003c000222240ee20e8c088a044600e2001e0001111207710745072306670071000f0000888903b883a283338222801080078000444481dc41d14199c08c001c4003c000222240ee20e8a0cce044600c2001e0001111207710745066700710021000f,0x888903b983a283338111803880078000444481dcc1d1411d4088c01c4003c000222240ee60e8a088a04e60042001e0001111207730745044502300071000f0000888903b983a282228111803880078000444481dcc1d041114088c01c4003c000222240ee60e460e020c8a00e2001e0001111207730723064504450071000f0000888903b9839183008222803880078000444481dcc1c141114088c01c4003c000222240ee60e020cee088a0042001e0001111207730701066704450021000f0000888903b9838082228139801800078000444481dcc1c04111409cc008c003c000222240ee60e02088a044e00e2001e00011112077307010445022300800004,0x888a0380823a82228139811180078000444481e001dc41914088c01c4003c000222240f000e82088a044600e2001e0001111207800701044502730023000f0000888903bb838082228139801080078000444481ddc1c041104088c01c4003c000222240eea0ee20c8a044600e2001e0001111207750745047102230071000f0000888903ba83a282208111803880078000444481dd41d0411d4088c01c4003c000222240eea0e82088a044600e2001e0001111207750741044102230071000f0000888903ba838082208111803880078000444481dcc1dc41914088c01c4003c000222240ee60e8a0e460cce00e2001e0001111207730745067702230071000f,0x888b0380822281138100803880078000444581c041114088c081401c4003c0002222c0e02088a0446040200e2001e0001111607010445022301710071000f0000888b0380822281118040003880110000444581c041114088c01c4008c003c000222280ee20e8a088a044600e2001e0001111407710701047504450223000f0000888a03a2839182228111803880078000444501d141c04199c088c01c4003c000222280e8a0e0208ea044600e2001e0001111407410701044502230071000f0000888a0391838083338222803880078000444501c8c1c04111409cc01c4003c000222280e020cce088a00e20042001e0001111407010645044502230071000f,0x888b0380823a82228139811180078000444581c041140088c080401c4003c0002222c0e02088a0646044600e2001e000111160701044502800223008000700000888b0380822281398118003880078000444581c04111409cc089c01c4003c0002222c0e02088a04e60446010000e00001111607010445027302230080000f0000888b0380822281398111804000020000444581c04111409cc088c01d4003c0002222c0e02088a04e6044600e2001e0001111607010445027302230021000f0000888b0380822281388111803880078000444581c041114098c088c01c4003c0002222c0e02088a04600446010000e000011116070104450227022300800070,0x888b0391838082280111803880078000444581c8c1c04111409cc01c4003c0002222c0e460e02088a046000e2001e0001111607230701044502270071000f0000888b0391838082228111804000380000444581c8c1c041114088c01c4003c0002222c0e460e02088a040200e2001e0001111607230445022302010071000f0000888b0388038082228111804000380000444581c141c041114088c020001c00002222c0e020cce088a0446010000e00001111607010667022300710041000f0000888b0380832282228111803880078000444581c041914088c080401c4003c0002222c0e020c8a044600e2002000080001111607010601044502230071000f,0x888b03b8838082228111804000078000444581dc41c041114088c020000100002222c0ee20e02088a044600ea001e0001111607710701044502230071000f0000888b03b8838082228111801080078000444581dc41c041104088c01c4003c0002222c0ee2088a0446040200e2001e0001111607450723044502230071000f0000888b03a2838083338111803880078000444581d141c0411d4088c01c4003c0002222c0e8a0e02088a0446010000e00001111607410701044502230071000f0000888b0393838082228113803880078000444581c9c1c041114088c01c4003c0002222c0e460e0a088a044600e2001e0001111607230701066704450071000f,0x888c0380833382228111804000380000444601c04199c111401c40084003c000222300e020cce044600e20082001e0001111807010601044502230071000f0000888c0380822281398111803880078000444601c041114088c080401c4003c000222300e02088a044600e20042001e000111160780070104450223008000700000888b03b9838082228111803880078000444581dc41d141114088c01c4003c0002222c0ee20e20088a044600e2001e0001111607710705044502230071000f0000888b03b88380823a8222811180078000444581dc41c041140088c01c4003c0002222c0ee20e02088a044e00e2001e00011116077107010445022300800070,0x889003a2838082228111803900380000444801c8c1c04199c111401c40004000222400e460e02088c088a044600e000011120072307010445027300710001000088900391838082228111803900380000444801c8c1c041114088c01c40014000222400e040e02088a044600e2008000011120070106670445022300720070000088900380832282228111803880008000444801c041118111409cc088c01c0000222400e02088a04e6044600e2000a000111200701044502230201007100050000888c03b8838082228111803880078000444601d141c04199c088c01c4003c000222300e460e020cce088a00e2001e0001111807230701044502230071000f,0x88990380833382228038800800030000444c81c04199c111401c400400008000222640e020c8a088a044600e2001e0001113207010545044502230071000f000088990380823a82228139811180078000444c81c041194111409cc088c003c000222640e02088e088a044600e2001e00011132070104450273022300100004000088990380822281138111803880078000444c81c041114088c05c401c4003c000222640e02088a0446026200e2001e000111320701044502230071001000060000889003b883a282228111803880008000444801dc41c0411181114088c01c0000222400ee20e02088a044600e2000a00011120074507230445022300710001,0x88990382838082228111803880078000444c81c0419dc199c111401c4003c000222640e020cee088a04e60446001e0001113207010677044502730071000f000088990380833b82228139801080078000444c81c0419dc1114088c01c4003c000222640e020ce00cce088a00e2001e0001113207010667060104450071000f000088990380833382280111803880078000444c81c04199c111409cc088c003c000222640e020cce088a04e600e2001e0001113207010667044502730021000f000088990380833382228118003880078000444c81c04199c1114088c01c400bc000222640e020cce088a044600e2001e0001113207010667044502010071000f],#[0x889903a2838082328111803880078000444c81d141c041140088c01c4003c000222640e8a0e02088a04e60446001e0001113207450701044502730071000f0000889903a2838082228139801080078000444c81d141c041114088c01c400bc000222640e8a0e02088a044600e2001e0001113207410701044502230071000f000088990398838082228111803880078000444c81c8c1c04199c111401c4003c000222640e460e02088a04e600e2001e0001113207210701066704450071000f000088990390838082228139803880078000444c81c441c041114088c01c4003c000222640e200e020cce088a00e2001e0001113207100701044502730071000f,0x889903b8838082228139801080078000444c81dc41c041114088c04c4003c000222640ee20e02088a04460100001e0001113207710701044502230071000f0000889903b8838082228111802080078000444c81dc41c041114088c00c4003c000222640ee20e02088a0446002000080001113207670701066704450071000f0000889903b3838082228111803880078000444c81d941c041114088c01c4003c000222640e8a0e46088a044600e2001e0001113207450721044502230071000f0000889903a2838083338222803880078000444c81d141c04199c088c01c4003c000222640e8a0e020cce00e20042001e0001113207450701047502230071000f,0x889903b9838082228139803880078000444c81dcc1c04111409cc0084003c000222640ee60e02088a044600e2001e0001113207710745070104450223000f0000889903b883a282228111803880078000444c81dc41d141114088c0084003c000222640ee20e20088a044600e2001e0001113207710701066704450223000f0000889903b8838083338222803880078000444c81dc41c04199c11140084003c000222640ee20e0208ea088a0446001e0001113207710701046504450223000f0000889903b8838082280222811180078000444c81dc41c0411141104088c003c000222640ee20e02088a04e60446001e0001113207710701044502730071000f,0x889a03a2838082228111803880078000444d01c04199c1114088c01c4003c000222680e020cce088a010000e2001e0001113407010667044500710023000f0000889a0380823a82228111803880078000444d01c04119c1114088c01c4003c000222680e0208a0088a044600e2001e000111340701044502230080007100040000889a0380822281118038802280078000444d01c041114088c01c400400010000222640f000ee20e02088a0446001e0001113207800701044502230071000f0000889903ba83b883808222811180078000444c81dd41c041114088c01c4003c000222640ee60ee20e02088a0446001e0001113207730701044502730223000f,0x88b90398838082228111803880078000445c81c8c1c041114088c01c4007c000222e40e220e020cce088a0446001e0001117207110701044502730223000f000088b90388838082228111802080078000445c81c44199c1114088c01c4003c000222e40e020cee088a046600e2001e0001117207010667044502330071000f000088b903808333822281118038800f8000445c81c0411140ccc088c01c4003c000222e40e02088a0662044600e2001e0001115211120723070106670071000f0000889b0380822281180111803880078000444d01e001c041114088c01c4003c000222680ee20e02088a04460100001e0001113407710701044502230071000f,0x88bb088b038082228139811180078000445c844c81dc41c041114088c003c000222e422400ee20e8a088a0446001e00011172112007230701044502300070000088b90890038083338222811800380000445c844581dc41c041114088c003c000222e4222c0e02088a04e60446001e0001117211120745072306670071000f000088b90889039183808322803880078000445c844481c8c1914111401c4003c000222e422240e460c02088a00e2001e0001117207710701044503330223000f000088b903b8838082228198811180078000445c81ccc1c441114088c01c4003c000222e40e660e02088a046600e2001e0001117207330701044502230071000f,0x899a03808222811800b880388007800044cd01c041114088c060005c4003c000226680e02088a0446030000e2001e0001133407010445022301720071000f0000899a03808222811180b880988007800044cd01c041114088c05c401c4003c000226680e02088a044602e20082001e000113340701044502230171001000040000899a03808222811180a080388007800044cd01c041114088c04c401c4003c000226680e02088a04460220010000e0000113340701044502230110007100400000899a038082228111808800388002000044cd01c041114088c041401c4003c000226680e02088a040202e200e2001e0001133211720771070104450223000f,0x899a038082a30222811180388007800044cd01c04151411d4088c01c4003c000226680e020a8a08a0044600e2001e0001133407010545044502730071000f0000899a038082a28222811800388007800044cd01c0415141114088c05c4003c000226680e020a8a088a044600e2001e0001133407010545044502010071000f0000899a038082830222811180388007800044cd01c041404111409cc01c4003c000226680e0208ea088a044602e2001e0001133407010450044502230171000f0000899a0380822281b9811180b88007800044cd01c04111409cc088c05c4003c000226680e02088a04e602e200e2001e0001133407010445027301100071000f,0x899a088903808222813980388003800044cd044481c041114081401c4003c0002266822240e02088a040200e2000e0001133407710701044502230171000f0000899a03a283808222811180b88007800044cd01d1414041114088c01c4003c000226680e020cce0a8a088a00e2001e0001133407010667050104450071000f0000899a038083338222811180b88007800044cd01c04199c111405c401c4003c000226680e020cce088a022000e2001e0001133407010575044502230171000f0000899a038082ba8222811180388007800044cd01c0415c41114088c01c4003c000226680e020aaa088a044600e2001e0001133407010551044502230071000f,0x899a088903918322822280388007800044cd044481c0419dc11d40104003c0002266822240e020cea0c8a00e2001e0001133411120701067304450071000f0000899a088903808338822280388007800044cd044481c04199c191401c4003c0002266822240e020cce0a8a00e2001e0001133411120701066704750041000f0000899a088903808331822280388007800044cd044481c041984111401c4003c0002266822240e020ca00c8a00e2001e0001133411120701064504750071000f0000899a088903808322822280388007800044cd044481c04191401c4004000100002266822240e02088a04e6010000080001133411120701044502730075000f,0x899a089003808228022281398038000044cd044581c04111409cc01c4003c00022668222c0e02088a040200e2001e0001133411120771074506670071000f0000899a088903b88380832280388007800044cd044481dc41914111401c4003c0002266822240ee20c02088a00e2001e0001133411120767060104450071000f0000899a088903a28391833380388007800044cd044481d141c0419dc01c4003c0002266822240e8a0e020cce00e2001e0001133411120745070106450071000f0000899a088903a28300822280388007800044cd044481d14100409cc01c4003c0002266822240e820e020cce00e2001e0001133411120741066704450071000f,0x899a08b90380823a822281398007800044cd045c81c0411d411140804003c0002266822e40e0208e2088a0446001e0001133411720701044503710223000f0000899a08b903808222811380388007800044cd045c81c041114088c05c4003c0002266822e40e02088a044600e2000e0001133411520701066704450071000f0000899a089903808333822280388007800044cd044801dc41c04111408c001c00002266822400e8a0e020cce00e2001e000113341120071007010667044500700000899a089003880380822281398038000044cd044801c04199c1114020001c00002266822400e020c8a088a00e2001e0001133411200701047504450273000f,0x899a08b903b98380822281118007800044cd045c81dc41d141114088c003c0002266822e40ee20e020cce088a001e0001133411720771070104450273000f0000899a08b903b88380822281180007800044cd045c81dc41c0411140884003c0002266822e40ee20e02088a0402001e0001133411720745070106670071000f0000899a08b903a28380822281398007800044cd045c81c0419dc111409cc003c0002266822e40e020cee088a00e2001e0001133411720701066704450273000f0000899a08b903808333822280388007800044cd045c81c041914111401c4003c0002266822e40e020c46088a00e2001e0001133411720701060104450071000f,0x8aab0889038083338038801180078000455581dc41c041114088c048001c000022aac0e02088a0666044600e2001e0001137413340701044502230171000f000089a008b903b88380822281118007800044ce045d81c041114088c01c4003c0002267022e40e02088a044e00e2001e0001133811720701044502230071000f0000899c088b03808222813980388007800044ce044581c041114088c020001c000022670222c0e02088a040200e2001e0001133811120701044502730071000f0000899a08c003808333822280388007800044cd045d81c041114088c01c4003c0002266822e40eea0e02088a0446001e0001133411720773070104450273000f,0x8aab099a038082208111803880078000455584cd014041114080401c4003c00022aac26240e020c8a044600e2001e0001155611340701044502230071000f00008aab089903b8838082228111800780004555844c81c04199c088c01c4003c00022aac22640e02088a04e60446001e0001155611200701066702230080007000008aab08900380832281118038800780004555844801c04111409cc08c001c000022aac22240ee20c8a044600e2001e0001155611120723070106670071000f00008aab08890391838083228038800780004555844481c8c199c180401c4003c00022aac22240e460c02088a00e2001e0001155611120701066703230071000f,0x8aab099a038083228111803880078000455584cd01c041914080401c4003c00022aac26680e020c02088a00e2001e0001155613340701057104450223000f00008aab099a0380823a8222813980078000455584cd01c04114009cc01c4003c00022aac26680e0208a0040200e2001e0001155613340701044502730080000f00008aab099a038082228139803880078000455584cd01c04111409cc00c4003c00022aac26680e02088a04e200e2001e0001155613340701044502630071000f00008aab099a03808222811180b880078000455584cd01c041114088c01c400fc00022aac26680e02088a044600e2005e0001155613340701044502010071000f],#[0x8abb0890038082228139811180078000455d844801c04111408c0088c01c000022aec22240e020cce044600a2001e0001157213340701047104450223000f00008aab099a08b903808333803880078000455584cd044481c04191401c4003c00022aac26680ee20e020cce00e2001e0001155613340771044502010071000f00008aab099a03a882228111803880078000455584cd01d141c04199c01c4003c00022aac26680e82088a044600e2001e0001155613340723044502010071000f00008aab099a038083338280803880078000455584cd01c04199c01c40144003c00022aac26680e020cce00e20082001e0001155613340701064504450071000f,0x8b89038082228111808800388020000045c48199c1114088c05c401c4003c00022af022680e02088a044600e2001e0001157615561334070106670071000f00008abb099a03b883808222811180078000455d84cd01c0419dc111401c4003c00022aec26680e020cce088a00e2001e0001157613340701047504450273000f00008abb099a038082280111803880078000455d84cd01c04111409cc088c003c00022aec26680e02088a04e600e2001e0001157613340701044502300071000f00008abb099a038082228111803880078000455d84cd01c041114080401c4003c00022aec22640ee20e02088a0446001e0001157611320701044502730223000f,0x8b89088903938222811180388007800045c4844481c8c199c111401c4003c00022e2422240e460cce00e20082001e0001171211120723064504450071000f00008b89088903918222813180388007800045c4844481c8c1114089c01c4003c00022e2422240cce088a064600e2001e0001171211120575044502230071000f00008b8908890222811180b880208007800045c4844481114088c050401c4003c00022e240e020cce088a044602e2001e0001171207010667044502230110007000008b89038082228139811180b88007800045c481c04111409cc088c044001c000022e240e02088a044602e20082001e0001171207010445022301410071000f,0x8b89089003a28222811801118038000045c4844801d141114088c020001c000022e2422400e82088a044600e2001e0001171211200723044502230080007000008b89089003808333822281180038000045c4844801c04111409cc08c001c000022e2422400e02088a0446010000800001171211160771044502230071000f00008b89088b03918222811180388007800045c4844581c041114088c020001c000022e2422240eea0882044600e2001e0001171211120771044502270071000f00008b89088903a28391833380388007800045c4844481d141104088c01c4003c00022e2422240e82088a044600e2001e0001171211120727044502270071000f,0x8b8908b903a28222813981118007800045c4845c81d041114088c01c4003c00022e2422e40e460cce088a00e2001e0001171211720723044502010071000f00008b8908b903828222811180388007800045c4845c81c0419dc1114088c003c00022e2422e40e020c8a044600e2001e0001171211720701044502730230000f00008b8908b903808222813881118007800045c4845c81c041114089c01c4003c00022e2422e40e02088a044600e2005e0001171211520741044502230071000f00008b89089903b88222811180388007800045c4844c81d141114088c01c4003c00022e2422640e020cce088a00e2001e00011712112007710445023002230070,0x8b9a088903a28391833380388007800045cd044481d141c04199c01c4003c00022e6822240e8a08ea044600e2001e0001173411120723064504450071000f00008b9a088903808339822280388007800045cd044481c041914111401c4003c00022e680e02088a044602e200e2001e0001171611160723044502230071000f00008b8b088903918222811180388007800045c48555844481c8c199c01c4003c00022e24266822e40ee2088a0446001e0001171213340545044502230071000f00008b89099a0222811180b880388007800045c4845c81dc41d141114088c003c00022e2422e40ee20cce088a0446001e0001171211720771044502230201000f,0x8bab088903808220811180388007800045d4844801d041114088c01c4003c00022ea422240ec6088a044600e2001e0001175211120750044502230071000f00008ba9088903a28222811180388007800045d4844481d041114088c01c4003c00022ea422240e46088a044600e2001e0001173417121172077104450223000f00008b9a0b890222811180b880388007800045cd045c81dcc1c041114088c003c00022e6822e40ee20e02088a0446001e0001173411720745044502230071000f00008b9a08b903918222810080388007800045cd045c81c04199c111401c4003c00022e6822e40e020c46088a00e2001e0001173411720701044502010071000f,0x8bb9088903a28333811180388007800045d585cd044481c04199c01c4003c00022eac2e2422e40ee2088a0446001e0001175617121112072306670071000f00008bab0aab099a0380833380388007800045d584cd044481c04199c01c4003c00022eac266822240e020c8a00e2001e0001175613340501044502230071000f00008bab089003808322811180388007800045d5844801c04111408c0088c01c000022eac22240ee20c8a044600e2001e0001175611120745044102230071000f00008bab088903918380833380388007800045d5844481c8c1c04191401c4003c00022eac22240e46088a04e600e2001e0001175611120723044502230071000f,0x88890380822281918139803880080002444481c0411140c8c088c020001c4001222240e02088a0646044600ea00e2001f1112070104450273022301710010000488890380822281398111808800388002444481c04111409cc088c041401c4003e22240e02088a044e044602e200e2001f111207010441022302010071001000048889033383008222811180b880388007800045de04cd044481c04191401c4003c00022ef026680e02088a044602e2001e0001177811320701066704450071000f00008bbc089903808222811180388007800045de044481c8c1804111401c4003c00022ee422640ee20e02088a0446001e0001177211120771064502230071000f,0x88890380830081118038802080080002444481c0415d4111409cc088c01c4003e22240e020aea088a0460044600e2001f1112070105550445027302230071000f8889038082a302228139811180388007c44481c04151411d408c0088c01c4003e22240e020a8a088a064604e600e2001f1112070105450445027302300071000f8889038082a282228139811180388007c44481c0415141114098c088c01c4003e22240e020a0c088a04e6044600e2001f1112070104750445032302730071000f88890380823a82228191811800388007c44481c0411d411140c8c088c0104003e22240e0208a0088a064604e600e2001f1112070104450401024102230071000f,0x88890380832282008111803880208007c44481c04190411141104088c01c4003e22240e020c82088a044600e20082001f1112070106230601044500710041000f88890380831182228100803880208007c44481c04180411d41114088c0184003e22240e020c0208ea088a04460082001f1112070106010475022300710041000f88890380830082228220811180388007c44481c0418041114088c020001c4001a22240e020c02088a0446010000e200091112070106010445022300800041000f88890380830082228111803b80388007c44481c0418041114088c01d401c4003e22240e020c02088a044600e20082001f11120701060102230071004100100006,0x88890380833382228191804000388007c44481c04199c11140c8c01c40184003e22240e020cce088a064600e20082001f1112070106670445023001710071000f8889038083338222811180c000388007c44481c04199c1114088c05c801c4003e22240e020cce088a044602e200e2001f1112070106670445022301710061000f8889038083338222811180b880208007c44481c04199c1114088c058401c4003e22240e020cce088a0446028200e2001f1112070106450641044502230071000f88890380832283008111803880208007c44481c04191411c41114088c01c4003e22240e020c8a088a0882044600e2001f1112070106450445022301710071000f,0x88890380833383008118003880208007c44481c04199c1804088c02000104003e22240e020cce0c02044600e20082001f1112070106670601007100410021000f88890380833382ba8222811180388007c44481c04199c15c41114088c01c4003e22240e020cce0aa2088a044600e2001f1112070106670545022301710071000f88890380833382a28111804000388007c44481c04199c1514088c01c40184003e22240e020cce0a8a044600e20082001f1112070106670475044503230071000f8889038083338228011180b880388007c44481c04199c11140dcc0c8c01c4003e22240e020cce088a064604e600e2001f1112070106670445032301710071000f,0x88890382838082228139811800388007c44481c141c04111409cc089c01c4003e22240e0a0e02088a04e60446010000091112070507010445026302230071000f88890380833b8300823a811180208007c44481c0419dc1804111401c40084003e22240e020cee0c02044600e20082001f1112070106770575044502230071000f88890380833b823a8222819180388007c44481c0419dc11140c8c09cc01c4003e22240e020cee088a044602e200e2001f1112070106710645044502230071000f88890380833383208222811180388007c44481c04199c1904088c01c40104003e22240e020cce0c460c0200e20082001f1112070106670601047502230041000f,0x88890391822282008100803880208007c44481c841c0419dc111409cc01c4003e22240e420e020cce088a04e600e2001f1112071007010677047502230041000f888903880380833b8222813980108007c44481c401c04199c11d4088c0104003e22240e200e020cce0882044600e2001f1112071007010667022300710041000688890388038083138222813980388007c44481c401c04111409cc089c01c4003e22240e200e02088a04e60446010000091112071007010445027302230071000688890388033383008111803880208007c44481c4018041114088c01c40104003e22240e0e0e020cce044600e20082001f1112070507010667022300710041000f,0x88890391838082228111804000388002444481c8c1c041114088c02000104001222240e460e02088a044600ee00e2001f1112072307010445022300760071000f88890391838082228111803a80388007c44481c8c1c041114088c01d40104003e22240e460e02088a0402010000e200091112072307010441022300710010000488890391833b83008222813980388007c44481c8c19c4199c1804111401c4003e22240e460cce0c02088a04e600e2001f1112072306670601044500800071000f88890391833383008222803880308007c44481c8c199c1804111401c40104003e22240e460cce0c02044600e20082001f1112072306010445022300710041000f],#[0x88890391838082228139803a80080002444481c8c1c04111409cc01c40114003e22240e460e02088a04e600e20020000d1112072307010445027300710010000588890391838082228139803880080002444481c8c1c04111409c401c40040001222240e460e02088a04ce010000e2001f1112072307010445026300710010000488890391838082228118004000388002444481c8c1c04111408c001d401c4003e22240e460e02088a044e010000e2001f1112072307010445022700800071000488890391838082228113803a80388007c44481c8c1c041114089c01c40104003e22240e460e02088a0446010000e2000d11120723070104450223008000710005,0x88890391838082238222813980388007c44481c8c1c041118111409cc01c4003e22240e460e02088a0886044600e2001f1112072307010445044102730071000f88890391838082228220811800388007c44481c8c1c0411141104088c01c4003e22240e460e02088a080a04e600e2001f111207230701044502800080007100048889039183808222813b813980388007c44481c8c1c04111409dc01d401c4003e22240e460e02088a04e6044e00e2001f1112072307010445027302230080000488890391838082228139804000388002444481c8c1c04111409cc02000114003e22240e460e02088a04e60100002000091112072307010445027300750071000f,0x888903918380823a8222813980108007c44481c8c1c0411d4111409c401c4003e22240e460e0208ea088a04c600e2001f1112072307010475044502330071000f888903918380823a8222811380388007c44481c8c1c0411d41114089001c4003e22240e460e0208ea088a044600e2001f1112072307010475044502230061000f888903918380823a8220811180388007c44481c8c1c0411d4088c01c40114003e22240e460e0208ca088a04e600e2001f1112072307010455044502730071000f88890391838082280222813880388007c44481c8c1c0411401114098c01c4003e22240e460e0208a00446010000e200091112072307010450022300750071000f,0x88890391838083338038802080080002444481c8c1c04198c1114110401c4003e22240e460e020c8a088a04e600e2001f1112072307010645044502710071000f88890391838083228222804000388007c44481c8c1c041914111401c40104003e22240e460e020c46088a00e20082001f1112072307010601044500710041000f88890391838082a28222813980388007c44481c8c1c0411d4114009cc01c4003e22240e460e0208ea08a0046000e2001f1112072307010475044502800273000f888903918380823a8222814000388007c44481c8c1c0411d4111409cc08c0003e22240e460e0208ea088a04e60100001f1112072307010475044502730071000f,0x8889039183808333822280b880388007c44481c8c1c04199c1114020001c4003e22240e460e020cce088a010000e2000d1112072307010667044500800071000488890391838083338222804000308007c44481c8c1c04199c111402000104003e22240e460e020cce088a00ee00e2001f1112072307010667044500750071000f88890391838083338222803980388007c44481c8c1c04199c111401c801c4003e22240e460e020cce088a00e200c2001f1112072307010667044500710051000f88890391838083338222803880208007c44481c8c1c04199c1104088c01c4003e22240e460e020cce010000e2008a001f11120723070106670071004100100006,0x88890391838083388333822280388007c44481c8c1c0419c0199c01c40104003e22240e460e020ce0088a00e20082001f1112072307010667066304450071000f88890391838083338330822280388007c44481c8c1c04199c188c01c40104003e22240e460e020cce0c0200e20082001f1112072307010667047502230041000f8889039183808333823a803880208007c44481c8c1c04199c11c4111401c4003e22240e460e020cce088a088200e2001f1112072307010667044502730080000f88890391838083338222813980388007c44481c8c1c04199c111409cc0184003e22240e460e020cce088a04e200e2001f1112072307010667044502630071000f,0x88890391838282228111804000388007c44481c8c1c141114088c020001c4001222240e460e0a088a044600ea00e2001f1112072307050445022300710041000f888903918381023a8222811180388007c44481c8c1c0419dc199c01c40104003e22240e460e020cee08ea04460082001f1112072307010677047500710041000f888903918380833b8222813980400007c44481c8c1c0419dc111409cc01c4003e22240e460e020cee088a010000e2001f1112072307010677044500710061000f888903918380833b8222803880208007c44481c8c1c0419dc111401c40084003e22240e460e020cea088a04e200e2001f1112072307010673066704450071000f,0x88890393838082228139803880080002444481c9c1c041114089c020001c4003e22240e4e0e02088a044e010000e200091112072707010445022700750071000f88890393838082228113803880208007c44481c9c1c041114088c020001c4003e22240e4e0e02088a0446010000e200091112072707010445022300750071000f88890393838082228111803880208007c44481c901c0811d41114088c01c4003e22240e480e0208ea088a044800e2001f1112072407010475044502230071000f888903918388823a8222811180388007c44481c8c1c141c04111409cc01c4003e22240e460e0a08ea088a044600e2001f1112072307050445027302230071000f,0x888903a0838083228222811180388007c44481d04199c19041114088c01c4003e22240e820cce0c82044600e20082001f1112074106670601022300710041000f888903a0832082228111803880208007c44481d0418041114088c01c40104003e22240e660e2208ea088a044600e2001f1112073307010475044502330071000f888903998380823a8222811180388007c44481cc01c0419dc111409cc01c4003e22240e600e020cce088a04e600e2001f1112072707230701044502730071000f88890393838283808222813980388007c44481c9c1c0411d41114089c01c4003e22240e4e0e0208ea088a044600e2001f1112072707010445027302270071000f,0x888903a2820081118100803880208007c44481d041c8c1c04199c111401c4003e22240e820e460cce088a044600e2001f1112074107230667044500710041000f888903a08391823a8222811180388007c44481d041c8c11401114088c01c4003e22240e820e46088a0882044600e2001f1112074107230445040102230071000f888903a0839182228111803880080002444481d041c40199c1114088c01c4003e22240e820e020cee08ea04460082001f1112074107010667047502230041000f888903a0838083338222811800388007c44481d041c04199c1104088c01c4003e22240e820e020cce044600e20020000d11120741070106670223007100100004,0x888903a2838082228139804000118007c44481d141c04111409cc01c4008c003e22240e8a0e02088a04c6046000e2001f1112074507010445026302230071000f888903a2838082228121811180388007c44481d141c0411140904088c01c4003e22240e8a0e02088a044600e20068001f1112074507010441027302230071000f888903a2838082208118011180388007c44481d141c04101409cc088c01c4003e22240e8a0cce0c02044600e20082001f1112074506010445022300800071000f888903a2830082228111803880308007c44481d1418041114088c01c40104003e22240e8a088a08020482044600e2001f1112074504010273024102230071000f,0x888903a28380823a8131811180388007c44481d141c0411d4088c084001c4003e22240e8a0e0208ea044600e20046001f1112074507010450027302300071000f888903a2838082280131811180388007c44481d141c0411140c8c09cc01c4003e22240e8a0e02088a050000e20046001f1112074507010445027402240071000f888903a283808222813a011180388007c44481d141c04111409cc09040084003e22240e8a0e02088a04e6046600e2001f1112074507010445027302270071000f888903a2838082228139811200388007c44481d141c04111409cc088c0200001222240e8a0e02088a04e6044600e2001f1112074507010445027302230061000f,0x888903a2838083338111803900388007c44481d141c04199c088c01c40184003e22240e8a0e020cce044600e200a2001f1112074507010667022300710041000f888903a2838083338040003880118007c44481d141c04198c1114088c01c4003e22240e8a0e020cc60882044600e2001f1112074507010661044502230071000f888903a2838083228111804000388007c44481d141c041914088c01c40184003e22240e8a0e020c8a044600e20082001f1112074507010623044502730071000f888903a2838083118111803880208007c44481d141c041804088c01c40104003e22240e8a0e0208ea0500044600e2001f1112074507010475027302300071000f,0x888903a283808333823a811180208007c44481d141c04199c1104088c01c4003e22240e8a0e020cce04e6046000e2001f1112074507010667027302230061000f888903a2838083338139803880108007c44481d141c04199c098c088c01c4003e22240e8a0e020cce044602e200e2001f1112074507010667022301410071000f888903a2838083338111804000388007c44481d141c04199c088c020001c4001a22240e8a0e020cce0446010000e200091112074507010667022300800061000f888903a2838083338111804000208007c44481d141c04199c088c01dc01c4003e22240e8a0e020cce044600ea00e2001f1112074507010667022300730071000f,0x888903a2838182228139811180388007c44481d141c08111409cc088c01c4003e22240e8a0e020cee0cce00e20042001f1112074507010677047502300071000f888903a28380833b823a811180208007c44481d141c0419dc111409cc0084003e22240e8a0e020cee04e6046000e2001f1112074507010677027300710021000f888903a28380833b8111804000388007c44481d141c0419dc088c01c40184003e22240e8a0e020cee044600e20082001f1112074507010673062304450071000f888903a2838083398222811180388007c44481d141c0419c0088c01c40104003e22240e8a0e020cce08ea046000e2001f1112074507010667047502230061000f,0x888903a2839182228139803880108007c44481d141c8c1114098c088c01c4003e22240e8a0e46088a0482044600e2001f1112074507230445022301710071000f888903a283918222811180a080388007c44481d141c8c1114088c020001c4003e22240e8a0e46088a0446010000e200091112074507230445022300800041000f888903a2839182228111803a80388007c44481d141c8c1114088c01cc01c4003e22240e8a0e46088a044600e400e2001f1112074507230445022300710061000f888903a2839182228111803880288007c44481d141c8c1114088c01c40104003e22240e8a0e42088a04e6044600e2001f1112074507110445027302230071000f],#[0x888903a28391823a8222811180388007c44481d141c8c11d41084088c01c4003e22240e8a0e4608ea0802044600e2001f1112074507230475027302230071000f888903a28391823a8118011180388007c44481d141c8c11d4088c020001c4003e22240e8a0e4608ea044600e20082001f1112074507230475022300710021000f888903a28391823a8111803880080002444481d141c8c11d4088c01c40040000a22240e8a0e4608ea044600e2002000031112074507230471044502230071000f888903a2839182228220811180388007c44481d141c8c1114100409cc01c4003e22240e8a0e46088a04e6046000e2001f1112074507230445027302230071000f,0x888903a283918380823a811800388007c44481d141c8c1c04114009cc01c4003e22240e8a0e460e02088a04e60100001f1112074507230701044502730071000f888903a2839183808222813880388007c44481d141c8c1c041114098c01c4003e22240e8a0e460e02088a048200e2001f1112074507230701044102230071000f888903a28391833b823a811180388007c44481d141c8c199c11d4088c01c4003e22240e8a0e460cce0446010000e2001f1112074507230667022300710061000f888903a2839183338111803880208007c44481d141c8c120011d4088c01c4003e22240e8a0e460900088a044600e2001f1112074507230475045002230071000f,0x888903a283a083918222811180388007c44481d141d04199c1114088c01c4003e22240e8a0e820cce044600e20082001f1112074507410445027302230071000f888903a283a082228131811180388007c44481d141d0411140904088c01c4003e22240e8a0e82088a0460044600e2001f1112074507300723047502230071000f888903a2839803918222813980388007c44481d141c8c1c4011d4088c01c4003e22240e8a0e460e020cee04e600e2001f1112074507230701066702730071000f888903a2839183808333804000388007c44481d141c8c1c04199c01c40184003e22240e8a0e460e020cce00e20082001f1112074507230701047502730071000f,0x888903b183a282228131811180388007c44481d8c1d04199c1114088c01c4003e22240ec60e460e020cce088a00e2001f1112076307010667044502230071000f888903b083a283338222811180388007c44481d841d14199c088c01c40184003e22240ec20e460e020cce088a00e2001f1112076107100667044502230071000f888903b08380833b8222811180308007c44481d841c04199c111408c001c4003e22240ec20e020cce0882044600e2001f1112075007450723047502230071000f888903a803a083338222811180388007c44481d1c1c04111409cc088c01c4003e22240e8c0e04088a04e6044600e2001f1112074607010445027302230071000f,0x888903b3838083338038802080108007c44481d9c1c0419841114088c01c4003e22240ece0e020c02044600e20082001f1112076707010445032302730071000f888903b3838082228139811800388007c44481d9c1c04111409cc088c01c4003e22240ece0e02088a04e6044600c2001f1112076707010445027300710021000f888903b3838082228131811180388007c44481d9c1c0411140904088c01c4003e22240ece0cce0c02044600e20082001f1112076706010445022300800071000f888903b3830082228111803880308007c44481d9c18041114088c01c40104003e22240eca0e02088a04e6044600e2001f1112076307450723044502230071000f,0x888903b3839803808222813980388007c44481d9c1c8c1c04199c01c40104003e22240ece0e460e02088a04e60100001f1112076707230701044502730071000f888903b3839183808222813880388007c44481d9c1c8c1c041114098c01c4003e22240ece0e460e020882044600e2001f1112076707010677044500710021000f888903b38380833b8111803880208007c44481d9c1c0419c0088c01c40104003e22240ece0e020cce08ea04460082001f1112076707010667044102230071000f888903b3838083338118003880208007c44481d9c1c04199c088c02000104003e22240ece0e020cce044600e200a2001f1112076707010667022300710041000f,0x888903b8833383008220811180388007c44481dc4199c1804088c01c40104003e22240ee20c8a0c82088a044600e2001f1112077106450445044102230071000f888903b8832282228200811180388007c44481dc4190411141104088c01c4003e22240ee20c02088a0882044600e2001f1112077106010445022300710041000f888903b8830082228111803880080003444481dc418041114088c01c40040001222240ee208820446040200e2002000091112076707450723047502230071000f888903b383a282008139811180388007c44481d9c1d041c8c1114088c01c4003e22240ece0e820cce088a044600e2001f1112076707410667022300710041000f,0x888903b883808222813b811380388007c44481dc41c04111409dc088c01c4003e22240ee20e02088a04e6044e00e2001f11120771070104450273022300800004888903b8838082228133811180388007c44481dc41c04111408c0089c01c4003e22240ee20e02088a046004460100000911120771070104450230022300710006888903b8838082228113811180400002444481dc41c041114088c08840200001222240ee20e02088a044604020100000911120771070104450223008000230004888903b8833383118300822280388007c44481dc4199c1804111408c001c4003e22240ee20cce0c02088a044600c2001f1112077106670601044500710021000f,0x888903b8838083338220811180308007c44481dc41c04199c088c02000114003e22240ee20e020cce044600e2008a001f1112077107010665044502230071000f888903b8838083328222811180308007c44481dc41c0419941104088c01c4003e22240ee20e020ca0088a044600e2001f1112077107010647044502230071000f888903b8838083228222811180388007c44481dc41c0419141104088c01c4003e22240ee20e020c8a044600e2002000091112077107010475044502730230000f888903b88380823a8222811801118001444481dc41c0411d41114088c008c003e22240ee20e02088a088204460046001f11120771070104450280022300800004,0x888903b8838083338222811800400007c44481dc41c04199c111408c001c4003e22240ee20e020cce088a046000e2000d1112077107010667044502300061000f888903b8838083338222811380388007c44481dc41c04199c1114089001c4003e22240ee20e020cce088a04460100000d11120771070106670445022300800004888903b8838083338222811180388007c44481dc41c04199c1114088c01c4001e22240ee20e020cce088a044600c2001f1112077107010667044502210061000f888903b8838083338222804000118007c44481dc41c04199c111401c4008c003e22240ee20e020cce0882046000e2001f1112077107010667044102230071000f,0x888903b88380833b8222811980388007c44481dc41c0419dc111408c001c4003e22240ee20e020cee088a044600c2001f1112077107010677044102230071000f888903b8838083380222811180388003444481dc41c0419a01114089001c4003e22240ee20e020cce0cc2088a0042001f1112077107010667062304450071000f888903b883808333823a822281180007c44481dc41c04199c11d4088c0104003e22240ee20e020cce08a0046000e2001f1112077107010667045002230061000f888903b8838083338222819980388007c44481dc41c04199c11140c8c01c4003e22240ee20e020cce088a04e60042001f1112077107010667044502330071000f,0x888903b8838803338222811800388007c44481dc41c40199c1104088c01c4003e22240ee20e200cca088a044600e2001f1112077107100647044502230071000f888903b8838803228222811180388007c44481dc41c40189c1114088c01c4003e22240ee20e200c0e088a044600e2001f1112077107070667044502230071000f888903b8838283338222811180388007c44481dc41c14111409cc088c01c4003e22240ee20e0a088a0460044600e2001f1112077107030667044502230071000f888903b8838103338222811180388007c44481dc41c0419dc199c11140084003e22240ee20e020cee08ea088a0460001f1112077107010677047502230041000f,0x888903b8839383808222811380388007c44481dc41c8c1c40199c111401c4003e22240ee20e460e0a088a044600e2001f1112077107230701067704450071000f888903b8839183808333822280400007c44481dc41c8c1c04199c11140184003e22240ee20e460e020cca088a00e2001f1112077107230701064504450071000f888903b8839183808222811380388007c44481dc41c8c1c041114088c0200001222240ee20e460cce0c02088a00e2001f1112077107230645044502230071000f888903b8839182228100803880080002444481dc41c44199c1114088c01c4003e22240ee20e200cee088a044600e2001f1112077107100667045002230071000f,0x888903b883a283228222811180388007c44481dc41d14188c1114088c01c4003e22240ee20e8a08ea04e6044600e2001f1112077107450475023002230071000f888903b883a282228140011180388007c44481dc41d14111409cc08c001c4003e22240ee20e8a088a04c6044600e2001f1112077107450445024102230071000f888903b883a282228118011180388007c44481dc41d141114088c084001c4003e22240ee20e8a088a044601000046001f1112077107450445022300710023000f888903b883a083338222811180388007c44481dc41d04199c1104088c01c4003e22240ee20e820cc6088a044600e2001f1112077107270705044502230071000f,0x888903b883a283338222811800388007c44481dc41d14199c1104088c01c4003e22240ee20e8a0cce0802044600e2001f1112077107450667027302230071000f888903b883a283338118011180388007c44481dc41d14199c088c020001c4003e22240ee20e8a0cce044600e200c2001f1112077107450667022300710041000f888903b883a283338111803880108007c44481dc41d14199c088c01c40040001a22240ee20e8a0cce044600e20020000911120771074506670223007100100002888903b883a283338111803880080000c44481dc41d1419941114088c01c4003e22240ee20e8a0cc6088a044600e2001f1112077107450661044502230071000f,0x888903b883a283918380833380388007c44481dc41d141c8c199c111401c4003e22240ee20e8a0e46088a04e600e2001f1112077107450723044502300071000f888903b883a283918222811180388007c44481dc41d141c40199c088c01c4003e22240ee20e8a0e020cce044600c2001f1112077107450677066702230071000f888903b883a2833b823a811180388007c44481dc41d1419dc1114088c01c4003e22240ee20e8a0ce00cce044600e2001f1112077107450670044502230071000f888903b883a283338330811180388007c44481dc41d14199c1914088c01c4003e22240ee20e8a0cce08ea044600e2001f1112077107450667045002230071000f],#[0x888903b9838083228222811180388007c44481dcc1c0411d4111409cc08c0003e22240ee60e0208ea088a04e60042001f1112077307010465044502730021000f888903b9838082228220813980108007c44481dcc1c04111409dc088c01c4003e22240ee60e02088a04e6044e00e2001f11120773070104450273022300800004888903b9838082228139801080080002444481dc81c08199c1114088c01c4003e22240ee40e020cce088a044600e2001f1112077107670745066702230071000f888903b883a803a28333811180388007c44481dc41d4019c01114088c01c4003e22240ee20ea00cce08a0044600e2001f1112077107500667044502230071000f,0x888903b9839183228222811180388007c44481dcc1c8c1114080401c40040001222240ee60e0a088a04e6044600e2001f1112077307010677044502730021000f888903b98380833b8222811800388007c44481dcc1c0419dc1114088c01c4003e22240ee60e020cee088a00e20042001f1112077307010677044102230071000f888903b9838083338311822280388007c44481dcc1c04199c111409cc0084003e22240ee60e020cce088a046000e2001f1112077307010667044502230071000f888903b9838083338222811180308007c44481dcc1c04199c111401c40084003e22240ee60e020cce0882044600e2001f1112077307010665044502230071000f,0x888903b983a282228139811800388007c44481dcc1d14111409cc088c01c4003e22240ee60e8a088a04e600e20042001f1112077307450445024102230071000f888903b983a282228118011180388007c44481dcc1d141114088c01c40084003e22240ee60e600e020cce088a00e2001f1112077307230705044502230071000f888903b983918380833b822280388007c44481dcc1c8c1c04199c11140200003e22240ee60e460e020cce088a00e2001f1112077307230701066704450061000f888903b9839183808322822280388007c44481dcc1c8c1c041114089c01c4003e22240ee60e460e02088a0446010000091112077307230667060104450071000f,0x888903ba838082228111803880118007c44481dd41c04110409cc088c01c4003e22240eea0e0208820460044600e2001f1112077307710645044502230071000f888903b983a283980222811180388007c44481dcc1d141c8c1c04199c01c4003e22240ee60e8a0e460cce088a00e2001f1112077307450723044502730071000f888903b983a283918222811800388007c44481dcc1d141c8c1114088c01c4003e22240ee60e8a0cee088a044600e2001f1112077307450677027302230071000f888903b983a283338222811180388007c44481dcc1d14199c09cc088c01c4003e22240ee60e8a08ea04e6044600e2001f1112077307450445028002230071000f,0x888903bb838082228111803880108007c44481ddc1c04110409cc088c01c4003e22240eea0ee20e02088a04460046001f1112077507710645044502230071000f888903ba83b882228111810800388007c44481dd41c8c1c04111409cc01c4003e22240eea0e460e020882044600e2001f1112077507010677047502230041000f888903ba8380833b8111803880208007c44481dd41c04199c11d4088c0104003e22240eea0e020cce0882044600e2001f1112077507010667022300710041000f888903ba838083318222811180388007c44481dd41c04198c1104088c01c4003e22240eea0e02088a04e6046000e2001f1112077507010445026302230071000f,0x888903bb83a282008139811180388007c44481ddc1c8c1c04111409cc01c4003e22240eee0e460e020882044600e2001f1112077707010677047502230041000f888903bb8380833b8222813980108007c44481ddc1c0419dc111401c40084003e22240eee0e020cee044600e20082001f1112077707010667044500710021000f888903bb838083338220811180388007c44481ddc1c04199c088c01c40104003e22240eee0e020cc2088a044600e2001f1112077707010445042102230071000f888903bb838082228139811800388007c44481ddc1c04111409cc088c01c4003e22240eee0e02088a04e600e20042001f1112077707010445024102230071000f,0x888b0391838082228111803880208007c44581c401c04111409cc088c01c4003e222c0e0a0e02088a04e6044600e2001f1114077107010667044502230071000f888a03a2838082228139811180388007c44501c8c1c0411d41114088c01c4003e22240f000ee20e8a0cce044600e2001f1112078007710645044502230071000f888903c0038083338222803880118007c44481e001c04199c1104088c01c4003e22240f000e02088a04e604460100000911120780070104450223007100230004888903bb83b883a28333811180388007c44481ddc1dc41c04199c11140084003e22240eee0e8a0e4608ea044600e2001f1112077707450701044502730021000f,0x888b03b9839183808222811180388007c44581dcc1c04111409cc088c01c4003e222c0ee20e460e02088a044600e2001f1116077107010667044502230071000f888b03b8838082228139811180388007c44581dc41c04111408c0088c01c4003e222c0ee20e02088a044e044600e2001f1116077107010445022302210071000f888b03b8838082228111810080388007c44581d141c04111409cc088c01c4003e222c0e460e0208ea088a044600e2001f1116072307010445027302230071000f888b0391838082228139803880080002444581c8c1c041114088c020001c4003e222c0e460e02088a0446010000e200091116072307010445022300750071000f,0x88b90889039183808222811180400002445c844481c8c199c1804111401c4003e22e422240e020cce088a064600e2001f1172071107010667044502230071000f88a90889039183808333822280388007c44d01d141c041114088c020001c4003e22640ee20e020cce088a044600e2001f1132074507010445027302230071000f889903918380823a8222811180388007c448044481dc41d14199c088c01c4003e224022240e8a0e4608ea044600e2001f11200771070106670445022300710001889003a2838082228139811180388000c44801c8c1c0411d41114088c01c4000622300ee20e020cce088a044600e2001f1116111207230701044502730071000f,0x88b9089003a283918222811180388007c45c844801d141c04199c088c01c4003e22e422400e8a0e02088a04e60446001f1172112007450701044502300223007088b90890039183808333822280388007c45c844581c8c1c041114088c01c4003e22e422240ee20e020cce088a0460001f1172111207450723070106670071000f88b9088903a283808222813981180007c45c844481c9c1c041114089c01c4003e22e422240e460e020cee088a00e2001f1172111207230701066704450080000f88b90889039183808333822280388007c45c844481c8c1c041914111401c4003e22e422240e460e0208ea088a0460001f1172111207230701044502270071000f,0x899a038082ba823a8222811180388007c4cd01c0415d41114088c05c401c4003e26680e020a8a08ea088a044600e2001f1334070105450445027302230071000f899a038082a28222811180b880388007c4cd01c0415141114088c020001c4003e26680e020a8a088a044600e20082001f1334070105450445022300710031000f899a03808280823a8222811180388007c4cd01c0411d41114088c05c401c4003e26680e0208ea088a0446022000e2001f1334070104500445022301710071000f899a038082228139808080388008000244cd01c041114088c05c401c40040001226680e02088a04460202010000e200091172112007710701066704450223000f,0x899a088903a283808222813180388007c4cd044481d141c041114090401c4003e266822240e820e020cce088a00e2001f1334111207050701044502730071000f899a0889038083338300803880208007c4cd044481c04199c11140dc401c4003e266822240e020cce088a02e200e2001f1334111207010601047504450071000f899a0889038083008222803880208007c4cd044481c041514111409cc01c4003e26680ee20e020aaa088a044600e2001f1334077107010545044502230071000f899a03a283808222811180b880388007c4cd01d141c041114088c050401c4003e26680e020cce088a044602e200e2001f1334070105750545044502230071000f,0x899a088903b383808222813980388007c4cd044481d841c04199c111401c4003e266822240e8a0e46088a04e600e2001f1334111207450701067704750071000f899a088903a28380833b813980388007c4cd044481d141c04199c11d401c4003e266822240e8a0e020cce04e600e2001f1334111207450701066700800071000f899a088903a283808333803880308007c4cd044481d141c04199c01c40104003e266822240e8a0e0208ea04e600e2001f1334111207450701047502300071000f899a088903a283808228013980388007c4cd044481d141c04111409cc0200003e266822240e8a0e02088a04e600e2001f1334111207450701044502710071000f,0x899a088903b983808333822280388007c4cd044481dc41d141c04199c01c4003e266822240ee20e8a0cce088a00e2001f1334111207710745044502730071000f899a088903b883a28222811800388007c4cd044481dc41c40199c111401c4003e266822240ee20e020cee088a00e2001f1334111207710701066704450080000f899a088903b883808333822280308007c4cd044481dc41c041994111401c4003e266822240ee20e020c8a088a00e2001f1334111207710701044502270071000f899a088903b88380822281118040000244cd044481dc41c041114088c01c4001e266822240ee20cce0c02088a00e2001f1334111207670701066700710041000f,0x899a08b9038283808222811180388007c4cd045c81c04199c1804111401c4003e266822e40e020cce088a060200e2001f1334117207010545044502230071000f899a08a903a283808222811180388007c4cd044801dc41d141114088c01c4003e266822400ee20e020cce088a00e2001f1334112007710701047504450223000f899a089003a28380823a811180388007c4cd044801d141c04111409cc01c4003e266822400e8a0e02088a0446010000e11334111607710701044502230071000f899a088903bb83808222813980388007c4cd044481dd41c04111409cc01c4003e266822240ee60e8a088a04e600e2001f1334111207730701067704450071000f,0x899a08b903b883808222822081118007c4cd045c81dc41c041114088c00400012266822e40ece0e020cce088a00e2001f1334117207670701044502230071000f899a08b903a283918222811180388007c4cd045c81d141c04199c111401c4003e266822e40e8a0e020cce044600e2001f1334117207450701047502230071000f899a08b903a283808228011180388007c4cd045c81d141c04111409cc088c003e266822e40e8a0e02088a04e600e2001f1334117207450701044502300071000f899a08b903a283808222811180388007c4cd045c81d141c041114080401c4003e266822e40e460e020cce088a00e2001f1334117207100701066704450071000f],#[0x8aab03b8838082228199811180388007c4dd04cd044481d141c04199c01c4003e26e826680e020a8a088a044600e2001f1374111207230701067704450071000f89ba0889039183808333822280388007c4ce044581dc41c041114088c01c4003e267022240ee20e02088a044e00e2001f1334117211120745070106670071000f899a08b903ba83b88380822281118007c4cd045c81dd41c041114088c01c4003e266822e40ee20e8a0e02088a0446001f1334117207710745044502230071000f899a08b903b883808333822281118007c4cd045c81dc41c04199c111401c4003e266822e40ee20e0208ea088a0446001f1334117207710701045004450223000f,0x8aab088903a883918222811180388007c555844481d041c8c1114088c01c4003e2aac22240e460e020cce04e600e2001f1556111207230701066700800071000f8aab0889039183808333803880308007c555844481c8c1c04199c01c40144003e2aac22240e460e020cce00e20082001f1556111207230701045002730071000f8aab0889039183808222813980400007c555844481c8c1c04111409cc01c4003e2aac22240e460e02088a04e200e2001f1556111207230701044502630071000f8aab0889039183808220811180388007c555844481c04199c088c05c401c4003e2aac22240e020c02044600e20082001f1556111207010445032302730071000f,0x8aab099a038803808222811180400038455584cd01c0415c41114088c01c4003e2aac26680e020aa2088a044600e2001f1556133407010501044502730071000f8aab099a0380822281b8811180388007c55584cd01c0411140c0409cc01c4003e2aac26680e02088a044602e200e2001f1556117211120723070106670071000f8aab089003b8838082228118011180384555844801c8c1c04111409cc01c4003e2aac22400e460e02088a0446010000e1155611200710070104450273022300708aab088903b983918380833380388007c555844481dc41c8c1c04199c01c4003e2aac22240ee20e200cce044600e2001f1556111207710701066702230061000f,0x8aab099a03b88380823a822281118007c55584cd01dc41c041140088c01c4003e2aac26680ee20e02088a04e600e2001f1556133407710701044502300071000f8aab099a03b883808222811180400007c55584cd01dc41c041114088c00c4003e2aac26680ee20e02088a044200e2001f1556133407710701044502010071000f8aab099a03b883808220811180388007c55584cd01dc411140c04088c01c4003e2aac26680ea20e02088a044600e2001f1556133407450701047502230071000f8aab099a03a283808222813980388007c55584cd01d041c041114088c01c4003e2aac26680e460e02088a04e600e2001f1556133407100701044502730071000f,0x8b89088903808222813981118040000245c484448199c1114088c05c401c4003e2e240e020cce088a044602e200e2001f1576133411720771070104450223000f8abb099a03ba83808222811180388007c55d84cd01dc41c0411d41114088c003e2aec26680ee20e02088a044600e2001f1576133407450701047502230071000f8abb0889039183808222813980388007c55584cd045c81dc41c041114088c003e2aac266822240ee20e020cce00e2001f1556133407730701044502730071000f8aab099a03b983808222811180388007c55584cd01dc41d141114088c01c4003e2aac26680ee20e20088a044600e2001f1556133407710701066704450071000f,0x8b89088903a282228139811800388007c5c4844481d141114098c088c01c4003e2e2422240e8a088a0482044600e2001f1712111207410667044502230071000f8b890889039183338222813980388007c5c4844481c8c199c1114020001c4003e2e2422240e460cce088a00e200c2001f1712111207230667044500710041000f8b8908890391823a8228011180388007c5c4844481c8c11141104088c01c4003e2e2422240e46088a0446010000e200091712111207230445022300750071000f8b890889038282228139811180388007c5c4844481c04199c11d4088c0104003e2e2422240e020cce0882044600e2001f1712111207010445027302270071000f,0x8b89088903b983918333822280388007c5c4844481dcc199c1114088c01c4003e2e2422240ee20e460cce088a00e2001f1712111207710667045002230071000f8b89088903b883338222811800388007c5c4844481dc4199c1114088c01c4003e2e2422240ee20cce088a044600c2001f1712111207710667044102230071000f8b89088903b883328222811180388007c5c4844481dc419141114088c01c4003e2e2422240ece0e46088a04e600e2001f1712111207670667022300710041000f8b89088903b382228139811180388007c5c4844481d84199c1114088c01c4003e2e2422240e8a0e46088a04e600e2001f1712111207450667022300710041000f,0x8b8908b9038083338228011180388007c5c4845c81c04199c111409cc088c003e2e2422e40e020cce088a046000e2001f1712117207010667044502230071000f8b8908b9038083228222811180388007c5c4845c81c0411d4111409cc088c003e2e2422e40e0208a0088a04e60446001f171211720701045004450230022300708b8908b903808222813981118008000245c4845c81c041114089c088c01c4003e2e2422a40e020cce088a044600e2001f171211200701066704450223008000708b8908900380823a8222813981118007c5c4844801c0411d4111408c0088c01c22e2422400e0208a0088a04e6044600e11712111607010445027302230071000f,0x8b9a088903a283808222813980388007c5c4855d845c81c04111409cc088c003e2e242aac26680ee2088a044600e2001f1712155611720701066702230071000f8b890aab08b903808222813981118007c5c484cd045c81d141114088c01c4003e2e24266822e40e020cce088a00e2001f1712133411120771066704450071000f8b8908b9088903918333822280388007c5c4845c81dc41c04199c1114088c003e2e2422e40e8a0e46088a044600e2001f1712117207450701066702230071000f8b8908b903a283808222813981118007c5c4845c81c8c1c04199c111401c4003e2e2422e40e020cee088a04e60446001f1712117207010677044502230071000f,0x8bab088903b883918222811180388007c5d5844481c8c1c04111409cc01c4003e2ea422240e820cce088a044600e2001f1734171211720745044502230071000f8b9a0b8908b903808333822280388007c5cd05c4844481dc4199c111401c4003e2e6822e40ece0e02088a044600e2001f1734117207450723044502230071000f8b9a08b903a283808222811180388007c5cd045c81c8c1c04199c111401c4003e2e6822240ee60e8a088a044600e2001f1734111207730701066704450071000f8b9a088903b883a28222811180388007c5cd044481dc41c04199c111401c4003e2e6822240ece0e02088a04e600e2001f1734111207450723044502730071000f,0x8bbc0889039183808222813980388007c5de044481c041804088c01c40104003e2ee822240e8a0e46088a044600e2001f1774111207230701066704450071000f8bb90bab088903918222811180388007c5dc85c4844481c8c199c111401c4003e2ee422240ee20c8a088a044600e2001f1772111207450723044502230071000f8bb90889039183808333822280388007c5dc844481c0419141114088c01c4003e2eac2e6822e40e02088a044600e2001f1756173411120771044502230071000f8bab0b8908b903918222811180388007c5d585c4845c81c04199c088c01c4003e2eac2e2422e40e02088a04e60446001f1756111207730723044502230071000f,0x45de04cd045c81dc41c041114088c003e2ef026680e02088a044602e200e2001f1778111207230701066700710041000f]]

def layer7 : Array (Array Nat) := #[#[0x888903808222813980118007800000000000444481c04111409cc0084003c00000000000222240e02088a046000e2000c00000000000111120701044502280071000f000000000000888903808222811380388007800000000000444481c041114088c01c4001c00000000000000022e24088a044602e2001e000000000000000117120445022301100070000000000000000088b903888222811180078000000000000000445c81c04111408cc003c000000000000000222e40e02088a0446003e00000000000000011132070104450273000f0000000000000000889003810222811180380000000000000000444801c041114089001c0000000000000000222240e8a0c4600e2001e00000000000000011112072306450071000f,0x888903a28311822280388007800000000000444481d14188c100401c4003c00000000000222240e8a08e2044600e2001e00000000000111120745044102230071000f000000000000888903a28200811180388007800000000000444481d0411d4088c01c4003c00000000000222240e8208ea04460082001e00000000000111120741044502230071000f000000000000888903918380832280388007800000000000444481c8c1914111401c4003c00000000000222240e460c02088a00e2001e00000000000111120701062704450071000f000000000000888903808311822280388007800000000000444481c0411d4088c0104003c00000000000222240e0208a0044e00e2001e00000000000111120701044502730030000f,0x889903808222813980388007800000000000444c81c04111409cc0084003c00000000000222640e02088a044600e2005e00000000000111320701044502230071000f000000000000889003808223022281118038000000000000444801c041114088c01c801c000000000000222400e02088a044600e2000a00000000000111180701044502230071000f000000000000888b03808228011180388007800000000000444581c041114089c01c4003c000000000002222c0e02088a0446010000e000000000000111160701044502230071000f000000000000888903b88322811180388007800000000000444481d441114088c01c4003c00000000000222240e8a0e460cce00e2001e00000000000111120745070106230071000f,0x8b890222811180b880388007800000000000455584cd01c04199c01c4003c000000000002266822e40e02088a04e6001e000000000001133411200701044502300070000000000000899a0889038083228038800780000000000044cd01c041114088c05c4003c00000000000222e40e220e02088a0446001e00000000000111720711044502230071000f00000000000088b903808222811981118007800000000000445c81c04111408cc01c4003c00000000000222e40e02088a044600e2003e00000000000111720701044502230031000f000000000000889a03808222811180388007800000000000444c81dc41c041114088c003c00000000000222640e020cce088a00e2001e00000000000111320701044502730223000f,0x888903808222811180388020000780000000444481c041114088c01c400d0003c0000000222240e02088a044600e20060001e00000001111207010445022300710030000400000000888903808222811180388018000100000000444481c041114088c01c40094003c0000000222240e02088a044600e20046001e00000001111207010445022300710022000f00000000888903808222811180388010800780000000444481c041114088c01440084003c0000000222240e02088a040200e20046001e00000001111207010441022300710010000400000000888903808202811180388020800780000000000045c4845c81dc41114088c003c0000000000022e240e02088a044602e2001e000000000001171207010445022301100070,0x888903808222811180400038800300000000444481c041114088c020001c400140000000222240e02088a0446010000e2000800000001111207010445022300800041000f00000000888903808222811180400020800200000000444481c041114088c01dc01c4003c0000000222240e02088a044600ec00e2001e00000001111207010445022300750071000f000000008889038082228111803a8020800780000000444481c041114088c01cc0104003c0000000222240e02088a044600e60046001e00000001111207010445022300720041000f00000000888903808222811180388033800780000000444481c041114088c01c4010c003c0000000222240e02088a044600e20084001e00000001111207010445022300710041000f,0x888903808222811800388011800780000000444481c041114089c020001c4003c0000000222240e02088a044e010000e2000800000001111207010445022700750071000f00000000888903808222811380388020800780000000444481c041114089c01c40084003c0000000222240e02088a044800e20082001e00000001111207010445022400710021000f00000000888903808222811180c00038800780000000444481c041114088c05c801c4003c0000000222240e02088a044602e200e2001e00000001111207010445022301710041000f00000000888903808222811180b88008000200000000444481c041114088c050401c4003c0000000222240e02088a0446022000e2000800000001111207010445022301050071000f,0x888903808222813980400011800780000000444481c04111409cc01c400c0003c0000000222240e02088a04e600e20046001e00000001111207010445027300710021000f00000000888903808222813980208010800780000000444481c04111409cc0084004000100000000222240e02088a04ce044600e2001e00000001111207010445026302300071000f00000000888903808222813181118038800780000000444481c041114098c01c40084003c0000000222240e02088a0482044600e2001e00000001111207010445023300710041000f00000000888903808222811980388010800780000000444481c04111408c0089c01c4003c0000000222240e02088a0460044600e2000c000000011112070104450230020100710002,0x888903808222819181398038800780000000444481c0411140c8c08c001c4003c0000000222240e02088a050000e20046001e00000001111207010445027702270071000f00000000888903808222813b81118038800780000000444481c04111409d0089001c4003c0000000222240e02088a04e8044600e2001e00000001111207010445027302330071000f00000000888903808222813981180038800100000000444481c04111409cc089c01c4003c0000000222240e02088a04e6044800e2001e00000001111207010445027302230080000400000000888903808222813981118038800780000000444481c04111409cc088c0184003c0000000222240e02088a04e604460060001e00000001111207010445027302230023000f,0x888903808238822281118038800780000000444481c0411c41114088c0104003c0000000222240e0208ce088a044600e2001e00000001111207010465044502730021000f00000000888903808232822281118038800780000000444481c041194088c01c40104003c0000000222240e0208aa044600e20082001e00000001111207010450022302010071000400000000888903808228011180400038800200000000444481c041140088c01d401c4003c0000000222240e02088e044600e20082001e00000001111207010446022300710041000f00000000888903808222822081118038800780000000444481c0411141084088c01c4003c0000000222240e02088a080204e60042001e00000001111207010445033002230071000f,0x88890380823a822281138038800780000000444481c0411d41114089001c4003c0000000222240e0208ea088a044600e2001e00000001111207010475044502230061000f0000000088890380823a822281118028800780000000444481c0411d41114088c0104003c0000000222240e0208ea0882044600e2001e00000001111207010475040102230041000f0000000088890380823a813981118020800780000000444481c0411d4098c088c0104003c0000000222240e0208ea046004460082001e00000001111207010475022300800041000f0000000088890380823a811180388028000780000000444481c0411d4088c01c40114003c0000000222240e0208ea044600e20082001e00000001111207010475022300410021000f,0x8889038082a8822281118038800780000000444481c0415401114088c01c4003c0000000222240e020a8c088a044600e2001e00000001111207010545044502230071000f00000000888903808283022281118038800780000000444481c04120011d4088c0104003c0000000222240e02090008a0044600e2000800000001111207010480044502230071000400000000888903808240022281118020800780000000444481c0411dc1114088c01c4003c0000000222240e0208ec088a044600e2001e00000001111207010475045002230041000f0000000088890380823a822281398118000780000000444481c0411d4111409cc0084003c0000000222240e0208ea088a046600e2001e000000011112070104750445023000710002,0x888903808322811181080038800780000000444481c041914088c020001c4003c0000000222240e020c8a044600e20082001e00000001111207010645022300710010000400000000888903808322811180388008000100000000444481c0418c0188c111401c4003c0000000222240e020c460c02088a00e2001e00000001111207010623047104450071000f00000000888903808311822281398038800780000000444481c04188c111408c001c4003c0000000222240e020c46088a010000e2001e00000001111207010623044500710041000f00000000888903808311822280388010800780000000444481c0415d41114088c01c4003c0000000222240e020ae2088a044600e2001e00000001111207010555044502230071000f,0x888903808333822280388011800780000000444481c04199c111401c40084003c0000000222240e020cce0882044600e2001e00000001111207010667023000710041000f00000000888903808333811180400020800780000000444481c04199c088c01c40144003c0000000222240e020cce044600e2008a001e00000001111207010667022300710041000f00000000888903808333803880208010800780000000444481c0419941114088c01c4003c0000000222240e020cc6088a044600e2001e00000001111207010661044502230071000f00000000888903808328022281118038800780000000444481c04191c1114088c01c4003c0000000222240e020c8a088a044600e2001e00000001111207010645023002230071000f,0x888903808334022281120038800780000000444481c0419a01114088c01c4003c0000000222240e020cce0c46088a00e2001e00000001111207010667047502230041000f00000000888903808333822801180038800780000000444481c04199c1140088c01c400180000000222240e020cce08a000e20042001e00000001111207010667044503230071000f00000000888903808333822281398010800780000000444481c04199c111408cc01c4003c0000000222240e020cce088a046000e2000c00000001111207010667044502270071000f00000000888903808333822281120038800780000000444481c04199c1114088c01c4003c0000000222240e020cce088a044600e2000e00000001111207010667044500710030000f,0x88890381023a822281118038800780000000444481c08111409cc088c01c4003c0000000222240e04088a044600e20082001e00000001111207020445022300710021000f0000000088890380833b823a81118020800780000000444481c0419dc111409cc0084003c0000000222240e020cee088a046600e2001e00000001111207010677044502300071000f0000000088890380833b822281118038800780000000444481c0419dc1114088c0184003c0000000222240e020cee088a00e20042001e00000001111207010677022300710041000f0000000088890380833a822281118038800780000000444481c0419cc188c111401c4003c0000000222240e020ce6088a044600e2001e000000011112070106700445022300710006],#[0x888903918222810080388020800780000000444481c8c1114080401c4004000100000000222240e420e20088a044600e2001e00000001111207210701066704450071000f00000000888903908380822281398038800780000000444481c44199c1114088c01c4003c0000000222240e2208ea088a044600e2001e00000001111207110445022300710041000f00000000888903888222811180388010800780000000444481c401c04189c111401c4003c0000000222240e200e0208ea04460082001e00000001111207100701044502730021000f00000000888903880380822281138038800780000000444481c401c041114088c01c400180000000222240e0a0e02088a044e00e2001e00000001111207020667044502230071000f,0x888903918380833380388020800780000000444481c8c1c041914111401c4003c0000000222240e460e020c46088a00e2001e00000001111207230701060104450071000f00000000888903918380823a82228139800780000000444481c8c1c0411d4088c0104003c0000000222240e460e02088a050000e2001e00000001111207230701044502730080000f00000000888903918380822281388038800780000000444481c8c1c041114098c01c4003c0000000222240e460e02088a046600e2001e00000001111207230701044502270071000f00000000888903918380822281120038800780000000444481c8c1c041114084001c4003c0000000222240e460cce0c02088a00e2001e00000001111207230645044502230071000f,0x888903a08222811180388008000100000000444481d041114088c01c4004000040000000222240e660e22088a044600e2001e00000001111207330701044502330071000f00000000888903980380833382228038800780000000444481cc01c04111409cc01c4003c0000000222240e600e02088a044600e2001e00000001111207270701044502270071000f00000000888903920381022281118038800780000000444481c901c041114089001c4003c0000000222240e460e22088a044600e2001e00000001111207230705044502230071000f00000000888903918381022281118038800780000000444481c8c1c0419dc111401c4003c0000000222240e460e020ce0088a00e2001e00000001111207230701066704500071000f,0x888903a08333811180388020800780000000444481d0411d41114088c01c4003c0000000222240e8208ea088a04460082001e00000001111207410475022300710041000f00000000888903a08228022281118038800780000000444481d0411141104088c01c4003c0000000222240e82088a0802044600e2001e00000001111207410445027302230071000f00000000888903a08222813181118038800780000000444481d04111408c0088c01c4003c0000000222240e82088a0446010000e2001e00000001111207410445022300800041000f00000000888903a08222811180388028000780000000444481d041114088c01c40104003c0000000222240e82088a044600e20042001e000000011112074104450223007100100004,0x888903a28380822281118038800780000000444481d141c041104088c01c4003c0000000222240e8a0e02080a044600e2001e00000001111207450623044502230071000f00000000888903a2823a820081118038800780000000444481d1411c41114088c01c4003c0000000222240e8a08e20802044600e2001e00000001111207450445044102230071000f00000000888903a28200813981118038800780000000444481d141004088c020001c4003c0000000222240e8a0802044600e20082001e00000001111207450401022300710021000f00000000888903a08391822281118038800780000000444481d041c401114088c01c4003c0000000222240e820e0208ea04460082001e00000001111207410667044502230071000f,0x888903a28391822801118038800780000000444481d141c8c111409cc01c4003c0000000222240e8a0e46088a046000e2001e00000001111207450721044502230071000f00000000888903a28388822281118038800780000000444481d141c0c1114088c01c4003c0000000222240e8a0e04088a044600e2001e00000001111207450701066702300071000f00000000888903a28380833380388010800780000000444481d141c04188c111401c4003c0000000222240e8a0e0208ea04460082001e00000001111207450701045002230071000400000000888903a28380822281398010800780000000444481d141c04111408cc01c4003c0000000222240e8a0e02088a044e00e2001e00000001111207450701044502240071000f,0x888903b383a2820081118038800780000000444481d9c1c04111408c001c4003c0000000222240ece0e02088a044600e2001e00000001111207650701044502230071000f00000000888903b183a0822281118038800780000000444481d541c441114088c01c4003c0000000222240ea00e82088a044600e2001e00000001111207500701044502230071000f00000000888903a80380820281118038800780000000444481d1c1c041114088c01c4003c0000000222240e8c0e04088a044600e2001e00000001111207460701044502230071000f00000000888903a283a0822281118038800780000000444481d141c8c1c04199c01c4003c0000000222240e8a0e460cce088a00e2001e00000001111207450723047502230071000f,0x888903b88381822281118038800780000000444481dc41c081114088c01c4003c0000000222240ee20e020cce088a0042001e00000001111207710701062304450071000f00000000888903b88380823a81118020800780000000444481dc41c041140088c01c400100000000222240ee20e02088a046600e2001e00000001111207710701044502300071000200000000888903b88380822281138038800780000000444481dc41c041114089001c4003c0000000222240ee20e02088a04460100000800000001111207710701044502230061000f00000000888903b88380822281118018000780000000444481dc41c041114088c008c003c0000000222240ee20c8a088a044600e2001e00000001111207710445022302100071000f,0x888a03808222811180388020800780000000444501c041114088c01c40084003c0000000222240eee0e02088a044600e2001e00000001111207750701047502230041000f00000000888903ba8380822081118038800780000000444481dcc1d141114088c01c4003c0000000222240ee60e02088a046000e2001e00000001111207720702044502230071000f00000000888903b883a8022281118038800780000000444481dc41d14199c088c01c4003c0000000222240ee20e8a08ea044600e2001e00000001111207710745045002230071000f00000000888903b883a2822081118038800780000000444481dc41d041114088c01c4003c0000000222240ee20e22088a044600e2001e00000001111207710705044502230071000f,0x888b03808222813981118038800780000000444581c04111408c0088c01c4003c00000002222c0e02088a044e044600e2001e00000001111607010445022302010071000f00000000888b03808222811180400038800780000000444581c041114088c020001c4001000000002222c0e02088a044600ea00e2001e00000001111607010445022300710041000f00000000888b03808222811180388010800780000000444501dc41c041114088c01c4003c0000000222280e8a0e02088a044600e2001e00000001111407230701044502230071000f00000000888a03808333822281118038800780000000444501c0411d41114088c01c4003c0000000222280e02088a04e6044600e2001e00000001111407010445022302010071000f,0x8899038082228111803880080000800000004448044481d041114088c01c4003c0000000222400e8a0e02088a044600e200020000000111200701066704450223007100010000000088900380823a822281118038800080000000444801c04111409cc088c01c400040000000222400e02088a044600e20082000200000001112007010445022300710021000100000000888c03808333822281118038800780000000444581dc41c041114088c01c4003c00000002222c0e8a0e02088a044600e2001e00000001111607230701044502230071000f00000000888b03880380822281118038800780000000444581c141c041114088c01c4003c00000002222c0e020cce088a044600e2001e00000001111607010475044502230071000f,0x889903808232822281118038800780000000444c81c0411401114088c01c4003c0000000222640e02088a0802044600e2001e00000001113207010445027302230071000f00000000889903808222813981118010800780000000444c81c04111409cc01c40084003c0000000222640e02088a0460044600e2001e00000001113207010445022302010071000f00000000889903808222811180400038800780000000444c81c041114088c01c40104003c0000000222640e02088a044600e20062001e00000001113207010445022300710030002000000000889903808222811180388018000780000000444c81c041114088c01c40084003c0000000222640e02088a044600e200200008000000011132070104450223007100100002,0x88b903808222811981118038800780000000445c81c041114088c01c400c4003c00000002228022640e02088a044600e2001e00000001114011120701044502230071000f00000000889a03808222811180400038800780000000444d01c041114088c01c4008c003c00000002226422400e02088a044600e2001e00000001113207710701044502230071000f00000000889903b88380822281118010800780000000444c81d141c041114088c01c4003c0000000222640e460e02088a044600e2001e00000001113207210701044502230071000f00000000889903880380822281118038800780000000444c81c04199c1114088c01c4003c0000000222640e020cce088a00e20042001e00000001113207010475044502230071000f,0x899a0380828082228111803880078000000044cd01c041114088c05c401c4003c0000000226680e02088a0446022000e2001e00000001117611160701044502230071000f0000000088b908990380822281118038800780000000445c844801dc41c041114088c003c0000000222e422400e0208ea088a0446001e00000001117211200701044502730223000f0000000088b908900380822281180111803800000000445c844581c041114088c01c4003c0000000222e422240e020c46088a00e2001e00000001117211120701047502230041000f0000000088b908890380822281398118000780000000445c844481c041114089c01c4003c0000000222e422240e02088a04460100000800000001117207110701044502230071000f,0x899a0890038082228111804000380000000044cd044801c041114080401c4003c000000022668222c0e02088a044600e2001e00000001133411120745070106670071000f00000000899a08890380833b8222803880078000000044cd044481c04199c01c40104003c00000002266822240e020c8a088a00e2001e00000001133411120701062304450071000f00000000899a0889038083008222803880078000000044cd044481c0411d4088c0104003c00000002266822240e02088a04e60100001e00000001133411120701044502710071000f00000000899a0889038082228131803880078000000044cd044481c041114089c01c4003c00000002266822240e02088a044600e2000e00000001133407010545044502230071000f,0x89a008b9038082228111803880078000000044d0044481c04111409cc01c4003c000000022670222c0e02088a044600e2001e00000001133811120701044502270071000f00000000899a08c0038082228111803880078000000044cd045c81dc41c041114088c003c00000002266822e40e020cce088a00e2001e00000001133411720701047504450223000f00000000899a08b9038082228139811180078000000044cd045c81c04111409cc01c4003c00000002266822e40e02088a046000e2001e00000001133411720701044502010071000f00000000899a08a9038082228111803880078000000044cd044c81c041114088c01c4003c00000002266822400e020cce088a00e2001e00000001133411200701044502730071000f],#[0x8aab099a0380833382228038800780000000455584cd01c041140088c01c4003c000000022aac26680e02088a04e600e2001e00000001155613340701044502300071000f000000008aab099a0380822281008038800780000000455584c481c041114088c01c4003c000000022aac22640e02088a044600e2001e000000011556112007100701044502230070000000008aab089003808333811180388007800000004555844801c04111408c0088c01c0000000022aac22400e02088a0446010000e000000001155611120751044502230071000f000000008aab088903a08222811180388007800000004555844481c8c1c04199c01c4003c000000022aac22240e020cce00e20042001e00000001155611120701044102230071000f,0x8b89088903a802228111803880078000000045c4844481d041114088c01c4003c000000022e2422240e60088a044600e2001e00000001171211120723066704450071000f000000008b890889039182228139803880078000000045c4844481c841114088c01c4003c000000022e2422240e0a088a044600e2001e00000001171211120701044502270071000f000000008b89088902a282228111803880078000000045c4844481114088c05c401c4003c000000022e240e02088a044602e200e2001e00000001157613340701044502230071000f000000008abb08990380822281118038800780000000455d844801c041114088c01c4003c000000022aec22240e02088a044600a2001e00000001155613341112070106670071000f,0x8b8908b903a282228111803880078000000045c4845c81c8c1114088c01c4003c000000022e2422e40e0208ea088a0446001e00000001171211720701044502730223000f000000008b8908a9038082228111803880078000000045c4844c81c041114088c01c4003c000000022e2422400ee2088a044600e2001e00000001171211200745044502230071000f000000008b890890039182228111803880078000000045c4844801c0411401114088c01c0000000022e2422400e02088a0460044600e0000000011712112007010445022300800070000000008b89088b038082228111803880078000000045c4844481dd41114088c01c4003c000000022e2422240ee6088a044600e2001e00000001171211120767044502230071000f,0x888903808222811180388022801180078000444481c041114088c01c4008c00400010000222240e02088a044600e200420020000c00000001177211120745044502230071000f000000008bab0890038082228111803880078000000045d5844481dc41114088c01c4003c000000022eac22240e46088a044600e2001e00000001175211120741044502230071000f000000008b9a08b9038082228111803880078000000045cd044481d141114088c01c4003c000000022e6822240e020cce088a00e2001e00000001173411120701062304450071000f000000008b9a0889038082228139803880078000000045cc844c81c041114088c01c4003c000000022e2c222c0e02088a044600e2001e00000001171211720771070104450223000f,0x888903808222811381118040003880078000444481c041114089c088c020001c40010000222240e02088a044e044600ea00e2001e00011112070104450227022300710041000f0000888903808222811381008038800800020000444481c041114088c081401c400400010000222240e02088a04460402010000e200080001111207010445022302010071001000060000888903808222811181008038800800028000444481c041114088c080401c400400010000222240e02088a044602e200e20082001e00011112070104450223017100710021000f0000888903808222811180b88038800800020000444481c041114088c050401c40104003c000222240e02088a0446022000e20082001e000111120701044502230080007100230004,0x888903808222813981118040002280078000444481c04111409cc088c020000400010000222240e02088a04e6044600ea00e2001e0001111207010445027302230075001000040000888903808222813981118038802280078000444481c04111409cc088c01c400400018000222240e02088a04e6044600e20020000a0001111207010445027302230071001000040000888903808222813981118010800800020000444481c04111409c4088c01c400400010000222240e02088a04ce0446010000e2001e00011112070104450263022300710010000400008889038082228118011180b8803880078000444481c04111408c0088c020001c40010000222240e02088a0460044600ea00e2001e00011112070104450230022300710025000f,0x888903808222822081180111803880078000444481c041114101409cc088c01c4003c000222240e02088a080204e6046000e2001e00011112070104450401027302230071000f0000888903808222820081318111803880078000444481c0411140c8c088c01c40104003c000222240e02088a0646044600e20020000800011112070104450301022300710041000f0000888903808222814001118040003880020000444481c04111409dc09cc088c01c4003c000222240e02088a04ee044600ea00e2001e0001111207010445027302300071001000040000888903808222813981138038800800020000444481c04111409cc088c05c401c4003c000222240e02088a04e60446022000e2001e000111120701044502730223008000710004,0x888903808238822281180111803880078000444481c04119c1114088c01c4008c003c000222240e0208ca088a04e6044600e2001e00011112070104650445023002230071000f000088890380822a822281398111803880078000444481c041140111409cc08c001c4003c000222240e0208a0088a04e6044600e2000800011112070104500445026302230071000f0000888903808228022281118100803880020000444481c0411401114088c05c401c4003c000222240e0208a0088a044600e20046001e0001111207010450022302010071001000040000888903808223822281398111803880078000444481c04111c1114088c01c40084003c000222240e02088c088a04e6044600e2001e00011112070104450441027302230071000f,0x88890380823a822801180111803880078000444481c0411d411140a00088c01c4003c000222240e0208ea088a04e6046000e2001e00011112070104750445027302230071000f000088890380823a822281398111802080078000444481c0411d4111409cc088c00400010000222240e0208ea088a04e604460020000400011112070104750445026302230071000f000088890380823a822281318111802080078000444481c0411d4111408c0088c01c40008000222240e0208ea088a046004460082001e00011112070104750445022302100071000f000088890380823a8222811180b8803880078000444481c0411d41114088c044001c4003c000222240e0208ea088a044600e20046001e00011112070104710445027302230071000f,0x888903808300822281118040003880078000444481c0418041114088c01c40184003c000222240e020c02088a044600e20082001e0001111207010601044502230071001000060000888903808300822281118038800800020000444481c0415d415141114088c01c4003c000222240e020aea08ea088a044600e2001e00011112070105750445022301710071000f00008889038082a2823a82228111803880078000444481c041514111409cc088c01c4003c000222240e020a8a088a0460044600e2001e00011112070105450445022301710071000f00008889038082a2822281118040003880078000444481c0415141114088c01c40104003c000222240e020a8a088a044600e20042001e00011112070105010445022300710041000f,0x888903808322822802228111803880078000444481c04191411141004088c01c4003c000222240e020c8a088a04e6044600e2001e00011112070106450445023002230071000f0000888903808322822281118108003880078000444481c0419141114088c020001c4003c000222240e020c8a088a044600e20082001e00011112070106450445022300710021000f0000888903808322822281118038800800020000444481c0419141114088c01c400400008000222240e020c8a088a044600e2002000020001111207010645022302010071001000040000888903808311823882228111803880078000444481c04188c1114100409cc01c4003c000222240e020c46088a0446010000e2001e00011112070106230445022300710041000f,0x888903808333822281118038803080078000444481c04199c1114088c01c40144003c000222240e020cce088a044600e20082001e00011112070106670445022300710030000f0000888903808333822281118038801180078000444481c04199c1114088c01c40084003c000222240e020cce088a010000e20046001e0001111207010667044500710021001000060000888903808333822280388010800800010000444481c04199c1004088c01c40104003c000222240e020cce0446010000e2008a001e0001111207010667022300710041001000060000888903808333811180388020800800020000444481c04198c11141104088c01c4003c000222240e020ca00c8a088a044600e2001e00011112070106450475044502230071000f,0x888903808333822281180040003880078000444481c04199c111408c001c40184003c000222240e020cce088a046000e20082001e00011112070106670445023000710021000f00008889038083338222811180b8803880078000444481c04199c1114088c044001c4003c000222240e020cce088a0446010000e2000c0001111207010667044502230080007100040000888903808333822281118040003080078000444481c04199c1114088c02000104003c000222240e020cce088a044600ee00e2001e00011112070106670445022300750071000f0000888903808333822281118039803880078000444481c04199c1114088c01c801c4003c000222240e020cce088a044600e200e0001e00011112070106670445022300710067000f,0x88890380833382a282228111803880078000444481c04199c12001114088c01c4003c000222240e020cce08ea088a046000e2001e00011112070106670475044502230061000f0000888903808333823a82228111802080078000444481c04199c11d4088c01c40104003c000222240e020cce08e2088a044600e2001e00011112070106670465044502230071000f0000888903808333822801118040003880078000444481c04199c1140088c01c40184003c000222240e020cce08a0044600e20082001e00011112070106670445044102230071000f0000888903808333822281398118003880078000444481c04199c111409cc088c0184003c000222240e020cce088a04e600e20042001e00011112070106670445026302230071000f,0x88890380833a832282228111803880078000444481c0419d411d41114088c01c4003c000222240e020ce60c46088a080200e2001e00011112070106730471044502230071000f0000888903808339822282008111803880078000444481c0419cc111409cc088c01c4003c000222240e020ce00cce088a00e20042001e00011112070106700667022300710041000f0000888903808338023a82228111803880078000444481c0419c01114088c01c40104003c000222240e020cce0cc2088a044600e2001e00011112070106670645044502230071000f0000888903808333831183008222803880078000444481c04199c1804111408c001c4003c000222240e020cce0c02088a00e20042001e00011112070106670601022300710041000f,0x888903810380822281118038802080078000444481c041a0011d41114088c01c4003c000222240e020cee0cce088a00e20042001e00011112070106770667022300710041000f000088890380833b824002228111803880078000444481c0419dc11d4111408c001c4003c000222240e020cee08ea088a044600e2001e00011112070106770475044502230041000f000088890380833b823a81118038802080078000444481c0419dc111409cc08c001c4003c000222240e020cee088a04e6044600e2001e00011112070106770445027300710021000f000088890380833b822281118040003880078000444481c0419dc1114088c01c40184003c000222240e020cee088a044600e20082001e00011112070106770445022300710021000f],#[0x888903880380822281398118003880078000444481c401c04111409cc088c01c4003c000222240e200e02088a04e600e20042001e00011112071007010445026302230071000f0000888903880380822281118040003880020000444481c401c041114088c02000104003c000222240e200e02088a044600ea00e2001e00011112071007010445022300710041000f0000888903880380820281118038802080078000444481c141c0411d41114088c01c4003c000222240e0a0e02088a0460044600e2001e00011112070507010445022300800071000f0000888903828380822281118040003880020000444481c141c041114088c01d401c4003c000222240e0a0e02088a044600e20082001e00011112070307010445022300710041000f,0x888903908380823282228111803880078000444481c841c04111409cc01c40084003c000222240e420e02088a0446010000e2001e00011112072107010445022300710041000f0000888903888380822281118038802080078000444481c401c0419dc1114088c01c4003c000222240e200e020cce088a046000e2001e0001111207100701066704450223007100060000888903880380833382228038801080078000444481c401c04199c088c01c40104003c000222240e200e020c8e088a044600e2001e00011112071007010645044502230071000f0000888903880380823a82228111803880078000444481c401c0411d41114088c0104003c000222240e200e0208ea044600e20082001e00011112071007010445044102230071000f,0x888903918380822281118040003880020000444481c8c1c041114088c02000104003c000222240e460e02088a044600ea00e2001e00011112072307010445022300730071000f0000888903918380822281118039003880078000444481c8c1c041114088c01c40184003c000222240e460e02088a044600e200a2001e00011112072307010445022300710045000f0000888903918380822281118038802080078000444481c8c1c041114088c01c400400018000222240e460e02088a044600e20020000a0001111207230701044502230071001000040000888903918380822281008038802080078000444481c8c1c041114080401c400400010000222240e46088a0446040200e20020000800011112072107010667044500710021000f,0x888903918380822281400040003880078000444481c8c1c04111409cc08c001c4003c000222240e460e02088a04e6010000e2001e00011112072307010445027300710041000f0000888903918380822281398038801080078000444481c8c1c04111409cc01c400400010000222240e460e02088a04e600e2002000040001111207230701044502730071001000010000888903918380822281318111803880078000444481c8c1c041114098c01c40104003c000222240e460e02088a0460010000e2001e00011112072307010445023000710041000f0000888903918380822281180038800800020000444481c8c1c041114089c01c400400010000222240e460e02088a044602e200e2001e00011112072307010445022300800071000f,0x888903918380823a82228139803880078000444481c8c1c0411d4111408c001c4003c000222240e460e0208ea088a04460082001e00011112072307010475022300710041000f0000888903918380823882228111803880078000444481c8c1c0411941114088c01c4003c000222240e460e0208aa088a044600e2001e00011112072307010450044502730071000f0000888903918380822802228118003880078000444481c8c1c041140088c01c400400010000222240e460e02088e088a044600e2001e00011112072307010446044502230071000f0000888903918380822282208111803880078000444481c8c1c0411141014088c01c4003c000222240e460e02088a080204e600e2001e00011112072307010445028002730071000f,0x888903918380833383118222803880078000444481c8c1c04199c1804111401c4003c000222240e460e020cce08ea088a00e2001e00011112072307010667045004450071000f0000888903918380833382228200803880078000444481c8c1c04199c111409cc01c4003c000222240e460e020cce088a046000e2001e00011112072307010667044500800071000f0000888903918380833382228038803080078000444481c8c1c04199c111401c40104003c000222240e460e020cce088a00e20042001e0001111207230701066704450071001000060000888903918380833382228038800800020000444481c8c1c04199c111401c400400008000222240e460e020cce088a00e20020000200011112072307010667022300710041000f,0x888903980380833382228111803880078000444481cc01c0411d41114088c01c4003c000222240e600e02088a04e6046000e2001e00011112073007010445027302230071000f0000888903980380822281118040003880078000444481cc01c041114088c01c40104003c000222240e4e0e02088a044e00e2002000080001111207270701044502230071001000040000888903918388038083338222803880078000444481c8c1c401c04111409cc01c4003c000222240e460e0a088a044600e20020000800011112072307010677066704450071000f0000888903918380833b823a8222803880078000444481c8c1c0419dc111409cc01c4003c000222240e460e020ce00cce088a00e2001e00011112072307010670045004450071000f,0x888903a08380823a81118038802080078000444481d041c0411401114088c01c4003c000222240e820e02088a0882044600e2001e00011112074107010445026302230071000f0000888903a08380822281180111803880078000444481d041c041114088c020001c4003c000222240e820e02088a044601000082001e00011112074107010445022300710050000f0000888903a08380822281118038802080078000444481d041c041114088c01c400400010000222240e820e02088a044600e20020000400011112074106670445022300710041000f0000888903980391838083338222803880078000444481cc01c8c1c04111409cc01c4003c000222240e600e200e02088a04e600e2001e00011112073007010667044502300071000f,0x888903a2838082228111803a803880078000444481d141c041114088c01cc01c4003c000222240e8a0e02088a044600e400e2001e00011112074507010445022300710061000f0000888903a28380822281118038802880078000444481d141c041114088c01c40104003c000222240e8a0e02088a044600e20060001e00011112074507010445022300710023000f0000888903a28380822281118038801080078000444481d141c041004088c01c40104003c000222240e8a088a080204e6044600e2001e00011112074107230445022300710041000f0000888903a08388022281118038802080078000444481d041c04199c088c01c40104003c000222240e820e0208ea088a044600e2001e00011112074107010475044502230041000f,0x888903a28380823882228111803880078000444481d141c04114008c0088c01c4003c000222240e8a0e0208a00446010000e2001e00011112074507010450022300710041000f0000888903a28380822282208111803880078000444481d141c0411140a00088c01c4003c000222240e8a0e02088a04e6046000e2001e00011112074507010445027300710021000f0000888903a28380822281318111803880078000444481d141c0411140904088c01c4003c000222240e8a0e02088a0446042000e2001e00011112074507010445022301710071000f0000888903a283808222811180a0803880078000444481d141c041114088c020001c4003c000222240e8a0e02088a0446010000e2000800011112074507010445022300800041000f,0x888903a28380833381180111803880078000444481d141c04199c088c020001c4003c000222240e8a0e020cce044600e200c2001e00011112074507010667022300710041000f0000888903a28380833381118038800800030000444481d141c04199c088c01c400400010000222240e8a0e020cce044600e20020000400011112074507010645044502230071000f0000888903a28380824002228111803880078000444481d141c0411d41114088c01c4003c000222240e8a0e0208ea088a04460082001e00011112074507010475023002230071000f0000888903a28380823a81118040003880078000444481d141c0411d4088c01c40104003c000222240e8a0e0208ea044600e200200008000111120745070104750223007100100002,0x888903a28391823a82228111803880078000444481d141c8c11401114088c01c4003c000222240e8a0e46088a0802044600e2001e00011112074507230445027302230071000f0000888903a28391822281180111803880078000444481d141c8c1114088c020001c4003c000222240e8a0e46088a044600e20082001e00011112074507230445022300710021000f0000888903a28391822281118038800800020000444481d141c8c1114088c01c400400008000222240e8a0e46088a044600e20020000200011112074507210445022300710021000f0000888903a28380833b82228111803880078000444481d141c0419c01114088c01c4003c000222240e8a0e020cce088a046000e2001e00011112074507010667044500710021000f,0x888903a803a2839182228111803880078000444481d401d041114088c01c40104003c000222240ea00e020ce0088a044600e2001e00011112075007010667044502230071000f0000888903a80380824002228111803880078000444481d401c0411d41114088c01c4003c000222240ea00e02088a04e6044600e2001e00011112075007010445022300800071000f0000888903a80380822281118038802080078000444481d141d041114088c01c40104003c000222240e8a0e600e46088a044600e2001e00011112074507230710044502230071000f0000888903a28391838083338222803880078000444481d141c8c1c04111409cc01c4003c000222240e8a0e460e02088a046000e2001e00011112074507230667044502230071000f,0x888903b38380833802228111803880078000444481d9c1c04199c111408c001c4003c000222240ece0e020cce088a044600e2001e00011112076707010667044500710021000f0000888903b38380833381118038802080078000444481d9c1c0411d41114088c01c4003c000222240ece0e02088a04e6044600e2001e00011112076707010445023002230071000f0000888903b38380822281118040003880078000444481d9c1c041114088c01c40184003c000222240ece0e02088a044600e20082001e00011112076707010445022300710021000f0000888903b28380822281118038801080078000444481d8c1d041114088c01c40104003c000222240ec60e02088a04c6044600e2001e00011112076307010445022300710041000f,0x888903b88380822281118038801800078000444481dc41c041114088c01c4008c003c000222240ee20e02088a044600e20020000c0001111207710701044502230071001000050000888903b88380822281118038800800020000444481dc41c041114088c01040084003c000222240ee20e02088a04460042002000080001111207710701044102230071001000040000888903b88222811181008038800800020000444481dc01c04199c1114088c01c4003c000222240ece0e8a0e46088a044600e2001e00011112076707300701044502230071000f0000888903b38391838083338222803880078000444481d9c1c8c1c04111409cc01c4003c000222240ece0e460e02088a046000e2001e00011112076707010677044502230071000f,0x888903b88380822281398038801080078000444481dc41c041114098c088c01c4003c000222240ee20e02088a0460044600e2001e0001111207710701044502300223007100020000888903b88380822281138038800800020000444481dc41c041114088c084001c4003c000222240ee20e02088a0446010000e2000800011112077107010445022300800045000f0000888903b88380822281118040002080078000444481dc41c041114088c0200008c003c000222240ee20e02088a044601000020000800011112077107010445022300750071000f0000888903b8838082228111803a800800020000444481dc41c041114088c01c40140003c000222240ee20e02088a044600e2008a001e00011112077107010445022300710041000f],#[0x888903b88380823a82228111802080078000444481dc41c0411d41114088c00400010000222240ee20e0208ea088a04460020000400011112077107010475044102230071000f0000888903b88380823a81118038802080078000444481dc41c0411941114088c01c4003c000222240ee20e0208aa088a044600e2001e00011112077107010450044502230071000f0000888903b88380822802228111803880020000444481dc41c041140088c01c400400010000222240ee20e02088e088a044600e2001e00011112077107010446044502230071000f0000888903b88380822282208111803880078000444481dc41c0411141014088c01c4003c000222240ee20e02088a0500044600e2001e00011112077107010445027302300071000f,0x888903b88388022281398111803880078000444481dc41c40111408c0088c01c4003c000222240ee20e20088a044600e20082001e00011112077107100445022300710021000f0000888903b88388022281118038800800020000444481dc41c141114088c01c400400010000222240ee20e020cce088a046000e2001e00011112077107010667044502230061000f0000888903b88380833382228038801080078000444481dc41c04199c1104088c01c4003c000222240ee20e020cce044600e20082001e00011112077107010665044502230071000f0000888903b88380833182228111803880078000444481dc41c0419141114088c01c4003c000222240ee20e020aaa088a044600e2001e00011112077107010545044502230071000f,0x888903b883a2822281118038801080078000444481dc41d141114088c01c400400010000222240ee20e8a088a044600e2002000040001111207710745044502230071001000010000888903b883a0822282208111803880078000444481dc41d041114088c01c40104003c000222240ee20e600e20088a044600e2001e00011112077107230710044502230071000f0000888903b88391838083338222803880078000444481dc41c8c1c04111409cc01c4003c000222240ee20e460e02088a046000e2001e00011112077107100667044502230071000f0000888903b88388023a82228111803880078000444481dc41c4011401114088c01c4003c000222240ee20e20088a0882044600e2001e00011112077107100445040502230071000f,0x888903b883a803a282228111803880078000444481dc41d401c401114088c01c4003c000222240ee20ea008a0088a044600e2001e00011112077107450741044502230071000f0000888903b883a2839182228111803880078000444481dc41d141c401114088c01c4003c000222240ee20e8a0e020882044600e2001e00011112077107450667044502230071000f0000888903b883a2823a82228111803880078000444481dc41d1411401114088c01c4003c000222240ee20e8a088a0882044600e2001e00011112077107450445040102230071000f0000888903b883a2822281398111803880078000444481dc41d14111408c0088c01c4003c000222240ee20e8a088a0446010000e2001e00011112077107450445022300710041000f,0x888903b983a2822281398111803880078000444481dcc1c8c1c04199c111401c4003c000222240ee60e460e02088a04e600e2001e00011112077307230701044502300071000f0000888903b98380833b82228111803880078000444481dcc1c04199c1114088c01c4003c000222240ee60e0208ea088a044600e2001e00011112077307010450044502230071000f0000888903b98380822282208111803880078000444481dcc1c0411140a00088c01c4003c000222240ee60e02088a04e6046000e2001e00011112077307010445027300710021000f0000888903b98380822281180111803880078000444481dcc1c041114088c01c40104003c000222240ee60e02088a044600e20020000800011112077107670745044502230071000f,0x888903ba83b8838802228111803880078000444481dd41dc41c041104088c01c4003c000222240eea0e8a0e46088a044600e2001e00011112077507010677044502230071000f0000888903ba8380833382228111803880078000444481dd41c0412001114088c01c4003c000222240eea0e0208ea088a044600e2001e00011112077507010475044502230041000f0000888903ba8380823a81118038802080078000444481dd41c0411141104088c01c4003c000222240eea0e02088a0460044600e2001e00011112077507010445022300800071000f0000888903ba838082228111803a803880078000444481dd41c041114088c01c40104003c000222240ee60ee20e8a088a044600e2001e00011112077307450723044502230071000f,0x888b03808222811181008038800800020000444481e001dc41d141114088c01c4003c000222240f000e020cce088a044600e2001e00011112078007010475044502230071000f0000888903c00380822282208111803880078000444481e001c04111409cc088c01c4003c000222240f000e02088a0446010000e2000800011112078007010445022300800041000f0000888903c00380822281118038802080078000444481e001c041114088c01c4008c003c000222240f000e02088a044600e20042001e00011112077707010677044502230071000f0000888903bb8380833382228111803880078000444481ddc1c0411d41114088c01c4003c000222240eee0e02088a04e6044600e2001e00011112077507710745044502230071000f,0x88b908890391838082228139803880078000445c844481c8c1c04111408c001c4003c000222e422240e020cce088a046000e2001e000111721112070104450273022300100004000088b9088903808222811180a0803880078000444c81dc41c041114088c01c40084003c000222640e8a0e02088a044600e20042001e00011132070106670445022300710021000f00008890088903b883a2822281118038800780004448044481d141c8c1114088c01c4003c0002224022240e460e020cce088a00e2001e00011120111207230701044502730071000f0000889008890380832282228111803880078000444581dc41c041114088c01c4004000100002222c0e460e02088a044600e200200008000111160701044502730223007100100004,0x899a08890380823a8222811800388007800044cd044481c0411d41114088c0104003c0002266822240e0208a0088a04e600e2001e00011334111207010445040102730071000f0000899a0889038082228139803880080002000044cd044481c041114088c020001c400100002266822240e02088a044600ea00e2001e0001133411120701044502010071001000040000899a038082228111808080388008000200004460044481c04199c1114088c01c4003c000222e422400e8a0e02088a044600e2001e00011172112007230701044502230071000f000088b908900380833382228111803880078000445c844481dc41c041114088c0104003c000222e422240ee20e02088a04460020000800011172111207230701066704450071000f,0x899a088903a283808222813980388007800044cd044481d141c04111408c001c4003c0002266822240e460e020cce088a00e2001e00011334111207230701044502730071000f0000899a0889038803808333822280388007800044cd044481c401c04111409cc01c4003c0002266822240e020cee08ea088a00e2001e00011334111207010677044502730071000f0000899a0889038083338300822280388007800044cd044481c04199c11d4111401c4003c0002266822240e020cce088a04e600e2001e00011334111207010667044500800071000f0000899a0889038083338222803880308007800044cd044481c04199c111401c40104003c0002266822240e020cce088a00e20042001e00011334111207010475044502730071000f,0x899a08b9038803808222811180388007800044cd045c81c04199c1114088c01c4003c0002266822e40e0208ea088a044600e2001e00011334117207010450044502230071000f0000899a08b9038082228200811180388007800044cd045c81c0411140c04088c01c4003c0002266822e40e02088a044600e20020000800011334112007710701044502230071000f0000899a089003a283808222811180388007800044cd044801c0411d41114088c01c4003c0002266822240ee60e02088a04e600e2001e00011334111207710701066704450071000f0000899a088903b883808222813980388007800044cd044481dc41c04111408c001c4003c0002266822240ece0e020cce088a00e2001e00011334111207450701066704450071000f,0x8aab088903808333811180388030800780004555844481c04199c088c01c40144003c00022aac22240e020cce044600e20082001e00011556111207010645044502230071000f00008aab0889038082b8822281118038800780004555844481c0415441114088c01c4003c00022aac22240e02088a04e6046000e2001e00011556111207010445026302230071000f00008aab088903808222811180b88038800780004555844481c041114088c01c4008c003c000226e8266822240e020cce088a00e2001e00011374111207230701044502730071000f0000899a08b9088903808333822280388007800044cd045c81dc41c041114088c01c4003c0002266822e40e8a0e02088a044600e2001e00011334117207230701044502230071000f,0x8aab099a0380822281118038802080078000455584cd01c041114088c01c400c4003c00022aac26680e02088a044600e20042001e00011556131207010445022302010071000f00008aab089003b88380822281118038800780004555844801c8c1c041114088c01c4003c00022aac22400e02088a04e6044600e2001e00011556112007010445022302010071000f00008aab088903b883a2822281118038800780004555844481dc41c401114088c01c4003c00022aac22240ee20e020882044600e2001e00011556111207450723044502230071000f00008aab088903918380833382228038800780004555844481c8c1c04111409cc01c4003c00022aac22240e460e02088a046000e2001e00011556111207010667022300800071000f,0x8abb08890380833382228111803880078000455d844481c04111408c0088c01c4003c00022aac26e826680e02088a044600e2001e00011556133411720701044502230071000f00008aab099a0889038082228139803880078000455584cd01dc41c041114088c01c4003c00022aac26680e8a0e02088a044600e2001e00011556133407230701044502230071000f00008aab099a0388038082228111803880078000455584cd01c0414041114088c01c4003c00022aac26680e0208ea088a044600e2001e00011556133407010445030102230071000f00008aab099a0380822281398111803880078000455584cd01c041114088c080401c4003c00022aac26680e02088a0446010000e2001e00011556133407010445022300710051000f,0x8b890889038802228111803880208007800045c4844481c04199c111408c001c4003c00022e2422240e020cce088a00e20042001e00011712111207010667022300710041000f00008b8908890380823a8222811180208007800045c4844481c0411141104088c01c4003c00022e2422240e02088a04e6046000e2001e00011712111207010445026302230071000f00008b890889038082228111804000388002000045c4844481c041114088c02000104003c00022e2422240e02088a044600ea00e2001e00011712111207010445022300710041000f00008abb0aab099a038082228111803880078000455d84cd045c81c041114088c01c4003c00022aec26680e0208ea088a044600e2001e00011576111207010677044502230071000f,0x8b89088903a282228111804000388007800045c4844481d141114088c01c40104003c00022e2422240e8a088a044600e20042001e00011712111207410445022300710041000f00008b890889039183808333822280388007800045c4844481c8c1c04111409cc01c4003c00022e2422240e460cce088a044600e2001e00011712111207230475044502230071000f00008b890889039182280222811180388007800045c4844481c8c111409cc088c01c4003c00022e2422240e46088a0446010000e2001e00011712111207230445022300710041000f00008b890889039182228111803880080002000045c4844481c40199c1114088c01c4003c00022e2422240e2008ea088a044600e2001e00011712111207100445027302230071000f],#[0x8b89088903b883918222811180388007800045c4844481dc4199c1114088c01c4003c00022e2422240ee208ea088a044600e2001e00011712111207710450044502230071000f00008b89088903b882228220811180388007800045c4844481dc4111408c0088c01c4003c00022e2422240ee2088a044600e20082001e00011712111207710445022300710021000f00008b89088903b882228111803880080002000045c4844481d9c1c8c1114088c01c4003c00022e2422240ece0cce088a044600e2001e00011712111207450723044502230071000f00008b89088903a283338222811180388007800045c4844481d1411d41114088c01c4003c00022e2422240e8a088a04e6044600e2001e00011712111207450445023002230071000f,0x8b8908b9038082280222811180388007800045c4845c81c04111409cc088c01c4003c00022e2422e40e02088a0460044600e2001e00011712117207010445022302010071000f00008b8908b9038082228111803880208007800045c4845c81c041114088c01c40084003c00022e2422e40e02088a044600e20020000800011712115207010445022300710041000f00008b890890038083338222811180388007800045c4844801c0411d41114088c01c4003c00022e2422400e02088a04e6044600e2001e00011712112007010445022300710041000f00008b89088903ba83b88222811180388007800045c4844481dd411d41114088c01c4003c00022e2422240ee60e46088a044600e2001e00011712111207710745044502230071000f,0x8b9a08b9039183808222811180388007800045cd044481d141c8c1114088c01c4003c00022e6822240e460e020cce088a00e2001e00011734111207230701044502730071000f00008b9a08890380823a8222811180388007800045c4855d845c81c041114088c01c4003c00022e242aac26680e02088a044600e2001e00011712155611720701044502230071000f00008b890aab088903b88222811180388007800045c48555844481c8c1114088c01c4003c00022e24266822e40e02088a044600e2001e00011712133411120701066704450071000f00008b8908b903a283808222811180388007800045c4845c81c8c1c041114088c01c4003c00022e2422e40e020cce088a044600e2001e00011712117207010475044502230071000f,0x8bab0b8908b903808222811180388007800045d585c4844481dc41114088c01c4003c00022eac2e2422240e46088a044600e2001e00011756155613340701044502230071000f00008bab0aab088903918222811180388007800045d5844481dc41d141114088c01c4003c00022eac22240e8a0e46088a044600e2001e00011756111207010667044502230071000f00008bab0889038083228222811180388007800045d5844481c04111408c0088c01c4003c00022ea422240e82088a044600e20082001e00011752111207010445022300710041000f00008b9a0b8908b903808222811180388007800045cd05c4844481dc41114088c01c4003c00022e682e2422240e8a088a044600e2001e00011734171211120701066704450071000f,0x888903880380822281398111803880080002444481c141c04111409cc088c01c40040001222240e020cce0c02088a0446010000e2001f11120701066706010445022300710061000f888903808333830082228111803880208007c44481c0411141004088c080401c40104003e22240e02088a04e60446020200e20020000800011778133411720701044502230071000f00008bbc099a088903808222813980388007800045de044481c8c1c04199c111401c4003c00022ef022240e020cce088a00e20042001e00011778111207010667022300710041000f00008bb90b89088903a28222811180388007800045dc85c4844481c8c1114088c01c4003c00022ee422240ee20e8a088a044600e2001e00011772111207010667044502230071000f,0x888903918380822281398111803880080002444481c8c1c041114088c020001c40114003e22240e460e02088a0446010000e200200009111207230701044502230075007100100004888903918380822281118038802080080002444481c401c0419dc11d41114088c01c4003e22240e200e020cee088a04e6044600e2001f11120710070106670475044502230071000f888903880380833382228139811180388007c44481c401c04199c1114088c020001c4003e22240e200e020cce088a044600e200c2001f11120710070106670445022300710041000f888903880380823a82228139811180388007c44481c401c0411d4111408c0088c01c4003e22240e200e0208a0088a04e6044600e2001f11120710070104450405027302230071000f,0x888903918380824002280222811180388007c44481c8c1c0411d411401114088c01c4003e22240e460e0208ea088a0842044600e2001f11120723070104750445040102230071000f888903918380823a82228139811180388007c44481c8c1c0411d4111408c0088c01c4003e22240e460e0208ea088a0446010000e2001f11120723070104750445022300710041000f888903918380823a82228111803880108007c44481c8c1c0411d41114088c01c40040001222240e460e0208ea088a044600e200200005111207230701047504450223007100100001888903918380822802228139811180388007c44481c8c1c0411401114088c020001c4003e22240e460e0208a0088a044600e20082001f11120723070104450401022300710041000f,0x888903a28380822281398111803880080000c44481d141c041114098c088c01c40104003e22240e8a0e02088a04600446010000e2001f11120745070104450230022300710041000f888903a28380822281118100803880208007c44481d141c041114088c020001c4008c003e22240e820e020cce088a044600e20082001f11120730072307010475044502230071000f888903980380823a82228118011180388007c44481c8c1c401c0411d41114088c01c4003e22240e460e020cee08ea088a044600e2001f11120723070106670475044502230071000f888903918380833382228111804000388007c44481c8c1c04199c1114088c01c40184003e22240e460e020cce088a044600e20082001f11120723070104800475044502230071000f,0x888903a28380833382228111804000388007c44481d141c04199c1114088c01c40184003e22240e8a0e020cce088a044600e20082001f11120745070104750445027302230071000f888903a28380823a82228118011180388007c44481d141c041140111409cc088c01c4003e22240e8a0e02088a080204e6044600e2001f11120745070104450280027302230071000f888903a28380822281400111804000388007c44481d141c04111409cc0904088c01c4003e22240e8a0e02088a04e60460044600e2001f11120745070104450273022300800071000f888903a28380822281398111803880208007c44481d141c04111409cc088c01c40084003e22240e8a0e02088a04e6044600e200200009111207450701044502730223007100100002,0x888903b383808333823a8222811180388007c44481d9c1c04199c111409cc088c01c4003e22240ece0e020cce088a0446010000e2001f11120767070106670445022300710061000f888903b38380833382228111803880208007c44481d841c04199c1114088c01c40184003e22240ea00e8a0e02088a04e6044600e2001f11120750070104500445027302230071000f888903a283918380823a8222811180388007c44481d141c8c1c041114088c020001c4003e22240e8a0e460e02088a044600e20082001f11120745071007010445027302230071000f888903a28380833b823a8222811180388007c44481d141c0419dc111409cc088c01c4003e22240e8a0e020cce08ea088a044600e2001f11120745070106670445027302230071000f,0x888903b88380823a82228139811180388007c44481dc41c0411d4111408c0088c01c4003e22240ee20e0208a0088a04e6044600e2001f11120771070104500445023002230071000f888903b88380822282208139811180388007c44481dc41c041114110408c0088c01c4003e22240ee20e02088a04e6044600e200200009111207710701044502300223007100100004888903b88380822281138111803880080002444481dc41c041114088c088401c40040001222240ee20e02088a0446040200e20020000911120767074507010445027302230071000f888903b383918380823a8222811180388007c44481d9c1c8c1c041114088c020001c4003e22240ece0e460e02088a044600e200c2001f11120767072307010445022300710041000f,0x888903b88380833383308222811180388007c44481dc41c04199c11d41114088c01c4003e22240ee20e020cce08a0088a044600e2001f11120771070106670445044102230071000f888903b88380833382228200811180388007c44481dc41c04199c111409cc088c01c4003e22240ee20e020cce088a0460044600e2001f11120771070106670445022300800071000f888903b88380833382228111803880308007c44481dc41c04199c1114088c01c40104003e22240ee20e020cce088a044600e20042001f111207710701066704450223007100100006888903b88380833382228111803880080002444481dc41c04199c1114088c01c40040000a22240ee20e020cce088a044600e20020000311120771070106630445044102230071000f,0x888903b98380833382228139811180388007c44481dcc1c0411d4111409cc088c01c4003e22240ee60e0208a0088a04e6044600e2001f11120773070104450441027302230071000f888903b98380822281398111803880080002444481dc41d9c1c04199c1114088c01c4003e22240ee20e8a0e020cce088a044600e2001f11120771074507010445023002230071000f888903b88391838082280222811180388007c44481dc41c8c1c0411141104088c01c4003e22240ee20e460e02088a044600e20020000911120771071007010667044502230071000f888903b88380833b83338222811180388007c44481dc41c0419dc11d41114088c01c4003e22240ee20e020ce00cce088a044600e2001f11120771070106700450044502230071000f,0x888903c003b8838083338222811180388007c44481e001c04199c1114088c020001c4003e22240eee0ee20e020cce088a044600e2001f11120777074507010445027302230071000f888903bb83918380823a8222811180388007c44481ddc1c0419dc11d41114088c01c4003e22240eee0e020cee088a04e6044600e2001f11120775077107010445023002230071000f888903ba8380833b823a8222811180388007c44481dd41c04199c11d41114088c01c4003e22240eea0e0208ea088a04e6044600e2001f11120775070104750445023002230071000f888903b98391838082280222811180388007c44481dcc1c8c1c0411141104088c01c4003e22240ee60e460e02088a044600e20020000911120773070106770445027302230071000f,0x8b8908890380823a82228118011180388007c5c4844481c041140111409cc088c01c4003e2e2422240e02088a04e6044600e20020000915561112077107010445023002230071000f8aab08890391838082228111804000388007c555844481c8c1c041114088c01c40144003e2aac22240e460e02088a044600e20082001f15561112071007010445027302230071000f899a088903b883808222811180388008000244cd044481d141c041114088c020001c4003e266822240e8a0e02088a044600e20082001f11721112074507010445023002230071000f88b9088903918380822281118038800800024448044481dc41c04199c1114088c01c4003e224022240e8a0e02088a04e6044600e2001f11201112072307010475044502230071000f,0x45c4844481c04199c1114088c020001c4003e2e2422240e020cce088a044600e200c2001f17121112070106670445022300710041000f]]

def layer8 : Array (Array Nat) := #[#[0x88990380822281118038800780000000444801c041114088c01c4000400000002222c0e02088a044600e2001e0000000111140701044502230071000f00000000888903a2820081118038800780000000444481d041114088c01c4003c0000000222240e22088a044600e2001e0000000111120702044502230071000f0000000088890380831182228038800780000000444481c0411d4088c0104003c0000000222240e0208a0044600e200080000000111120701044502730021000f0000000088890380822281198038800780000000444481c04111408c001c400080000000222240e02088a044e00e2001e0000000111120701044502240071000f,0x88890380822281118040003880020000444481c041114088c02000104003c000222240e02088a044600ea00e2001e0001111207010445022300730071000f000088890380822281118039003880078000444481c041114088c01c40184003c000222240e02088a044600e200a2001e0001111207010445022300710050000f000088890380822281118038802280078000444481c041114088c01c40104003c000222240e02088a044600e20060001e0001111207010445022300710023000f000088890380822281118038801080078000444481c041114088c01c400400018000222240e02088a044600e20020000a00011112070104450223007100100004,0x88890380822802228111803880020000444481c041140088c01c400400010000222240e02088e088a044600e2001e0001111207010446044502230071000f000088890380822282208111803880078000444481c0411141014088c01c4003c000222240e02088a0802044600e2001e0001111207010445028002230071000f000088890380822281398118003880078000444481c04111409cc01c40084003c000222240e02088a04c6044600e2001e00011112070104450230022300710002000088890380822281138038800800020000444481c041114088c084001c4003c000222240e02088a044602e200e2001e0001111207010445022301100071000f,0x88890391838082228139803880078000444481c8c1c04111408c001c4003c000222240e020cee088a044600e2001e0001111207010670044502230071000f000088890380833382228118003880078000444481c04199c111401c40084003c000222240e020cce044600e20082001e0001111207010645044502230071000f000088890380831182228200803880078000444481c0415141114088c01c4003c000222240e020900088a044600e2001e0001111207010475044502230041000f000088890380823a81118038802080078000444481c0411c41114088c01c4003c000222240e0208ca088a044600e2001e0001111207010455044502230071000f,0x899a088903808222813980388007800044cd044481c04111408c001c4003c0002230022240e02088a044600e2001e0001117211200701044502230071000f000088990380822281118038801080078000444581c041114088c01c400400010000222240f000e02088a044600e2001e0001111207710745044502230071000f0000888903b8838802228111803880078000444481d9c1c041114088c01c4003c000222240ea00e02088a044600e2001e0001111207450723044502230071000f0000888903a2822282008111803880078000444481d041114088c01c40104003c000222240e600e02088a044600e2001e0001111207230701066704450071000f,0x88890380822281118038802080080000c44481c041114088c01c400c00084003e22240e02088a044600e20042002000091112070104450223007100210010000288890380822281118038801080080000800045c4845c81c041114088c01c4003c00022e2422400e02088a044600e2001e0001171211120771044502230071000f00008b89088903a28222811180388007800045c4844481c8c1114088c01c4003c00022e2422240e20088a044600e2001e0001155613340701044502230071000f00008aab089003808222811180388007800044cd045c81c041114088c01c4003c0002266822400e02088a044600e2001e0001133411120701066704450071000f,0x88890380822281180111803880080002444481c041114089c088c01c40040001222240e02088a0446040200e20082001f1112070104450223020100710010000488890380822281118100803880080001444481c041114088c040401c40040001222240e02088a0446010000e2008a001f1112070104450223008000710041000f88890380822281118040003880118007c44481c041114088c020001c40084003e22240e02088a0446010000e2002000091112070104450223007500710010000488890380822281118038802800208007c44481c041114088c01c401040084003e22240e02088a044600e200820020000911120701044502230071004100100002,0x88890380822282008111804000388007c44481c0411141004088c01c40104003e22240e02088a0802044600e20042001f1112070104450280027302230071000f88890380822281400111804000388007c44481c04111409cc08c0088c01c4003e22240e02088a04e60446010000e2001f1112070104450273022300710041000f88890380822281398111803880108007c44481c04111409cc088c01c40040001222240e02088a04e6044600e2002000051112070104450273022300710010000188890380822281318111803880208007c44481c04111408c0088c020001c4003e22240e02088a0460044600e20082001f1112070104450230022300710021000f,0x88890380823a82228118011180388007c44481c0411d41114088c020001c4003e22240e0208ea088a044600e20082001f1112070104750445022300710021000f88890380823a82228111803880080002444481c0411d41114088c01c40040000a22240e0208ea088a044600e2002000031112070104710445040102230071000f88890380823282228111803880108007c44481c041140111409cc088c01c4003e22240e0208a0088a0460044600e2001f1112070104500445022300800071000f88890380822802228111803880208007c44481c0411401114088c01c40084003e22240e02088a080204e6044600e2001f1112070104450401023002230071000f,0x88890380833382228200811180388007c44481c04199c111409cc088c01c4003e22240e020cce088a0460044600e2001f1112070106670445022300800071000f88890380833382228111803880308007c44481c04199c1114088c01c40104003e22240e020cce088a044600e20042001f1112070106670445022300710010000688890380833382228111803880080002444481c04199c1114088c01c40040000a22240e020cce088a044600e2002000031112070104800475044502230071000f88890380824002280222811180388007c44481c0411d411401114088c01c4003e22240e0208ea088a0802044600e2001f1112070104750445027302230071000f,0x88890388038082280222811180388007c44481c401c0411141014088c01c4003e22240e200e02088a04e6044600e2001f1112071007010445023002230071000f88890388038082228111804000388007c44481c401c041114088c01c40104003e22240e200e02088a044600e20042001f1112071007010445022300710010000488890382838082228111803880080002444481c0419dc199c1114088c01c4003e22240e020cee08ea088a044600e2001f1112070106770445027302230071000f88890380833803338222811180388007c44481c0419c011401114088c01c4003e22240e020cce08ea088a044600e2001f1112070106670450044502230071000f,0x888903a2838082228111803880108007c44481d141c041114088c01c40040001222240e8a0e02088a044600e20020000511120745070104450223007100100001888903a0838082228111803880208007c44481cc01c401c041114088c01c4003e22240e600e02088a0460044600e2001f1112072307010475044502230071000f88890391838082280222811180388007c44481c8c1c04111408c0088c01c4003e22240e460e02088a0446010000e2001f1112072307010445022300710041000f88890391838082228111803880080002444481c8c1c041114088c01c40040000a22240e200e020cce088a044600e2001f1112071007010475044502230071000f,0x888903b8838082228111803880080002444481dc41c041114088c01c40040000a22240ece0e8a0e02088a044600e2001f1112076707010667044502230071000f888903a803a283808222811180388007c44481d401c401c041114088c01c4003e22240ea00e0208a0088a044600e2001f1112074507100701044502230071000f888903a2838083338222811180388007c44481d141c0411d41114088c01c4003e22240e8a0e0208a0088a044600e2001f1112074507010445040102230071000f888903a2838082228139811180388007c44481d141c04111408c0088c01c4003e22240e8a0e02088a0446010000e2001f1112074507010445022300710041000f,0x88a90889038082228111803880208007c448044481d141c041114088c01c4003e224022240e020cce088a044600e2001f1120111207010475044502230071000f88900889038082228139811180388007c448044481c041114088c01c40104003e224022240e02088a044600e20042001f1112078007010445022300800071000f888903ba8380823a8222811180388007c44481dc41c04199c1114088c01c4003e22240ee20e0208ea088a044600e2001f1112077107010450044502230071000f888903b8838082228220811180388007c44481dc41c04111408c0088c01c4003e22240ee20e02088a0446010000e2001f1112077107010445022300710041000f,0x8b890889038082228111803880208007c5c4844481c041114088c01c4004000122aec22240e0208ea088a044600e2001f1556111207100701044502230071000f8aab0889038083338222811180388007c555844481c0411d41114088c01c4003e2aac22240e02088a0460044600e2001f1556111207010445022300800071000f8aab0889038082228111803880288007c555844481c041114088c01c40104003e266822240e02088a0446010000e2001f1334111207010445022300710041000f899a0889038082228111803880080002445c844481c04111408c0088c01c4003e22e422240e02088a044600e20082001f11721112070104450223007100100004,0x8bbc0889038083338222811180388007c5c4844481c0411401114088c01c4003e2e2422240e02088a0460044600e2001f1712111207010445022300800071000f]]

def layer9 : Array (Array Nat) := #[#[0x4448044481c041114088c01c4003e22240e8a0e02088a044600e2001f111207100701044502230071000f8889038083338222811180388007c44481c0411d41114088c01c4003e22240e0208a0088a044600e2001f111207010445040102230071000f8889038082228139811180388007c44481c04111408c0088c01c4003e22240e02088a0446010000e2001f111207010445022300710041000f8889038082228111803880108007c44481c041114088c01c40040001222240e02088a044600e2002000051112070104450223007100100001]]

def layer10 : Array (Array Nat) := #[#[0x111120701044502230071000f]]

def widths : Array Nat := #[1,1,65,81,97,113,129,145,129,113,97]

def counts : Array Nat := #[0,0,8,91,373,1272,2483,1523,244,15,1]

def tables : Array (Array (Array Nat)) := #[layer0,layer1,layer2,layer3,layer4,layer5,layer6,layer7,layer8,layer9,layer10]

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def poolCount (n : Nat) := counts.getD n 0

def codeAt (n i : Nat) : Nat :=
  let width := widths.getD n 1
  let block := ((tables.getD n #[]).getD (i >>> 8) #[]).getD ((i >>> 4) &&& 15) 0
  (block >>> ((i%16)*width)) &&& ((1 <<< width)-1)

def unpackState : Nat → Nat → List V
  | 0, _ => []
  | fuel+1, key =>
    if key = 0 then [] else
      BitVec.ofNat 16 key :: unpackState fuel (key/65536-1)

def stateAt (n i : Nat) : List V := unpackState 16 (codeAt n i)

def lookupBound (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      if test mid then lookupBound test fuel lo mid
      else lookupBound test fuel (mid+1) hi
    else lo

def locate (n key : Nat) : Nat :=
  lookupBound (fun i => decide (key ≤ codeAt n i)) 16 0 (poolCount n)

lemma unpack_encode (xs : List V) (fuel : Nat) (h : xs.length ≤ fuel) :
    unpackState fuel (encodeWords xs) = xs := by
  induction fuel generalizing xs with
  | zero =>
    have e : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      have bound : x.toNat < 65536 := x.isLt
      let t := encodeWords xs
      have pos : (t+1)*65536 + x.toNat ≠ 0 := by omega
      have tail : ((t+1)*65536 + x.toNat)/65536 - 1 = t := by omega
      have head : BitVec.ofNat 16 ((t+1)*65536 + x.toNat) = x := by
        apply BitVec.eq_of_toNat_eq
        change ((t+1)*65536+x.toNat) % 65536 = x.toNat
        omega
      change unpackState (n+1) ((t+1)*65536+x.toNat) = x :: xs
      rw [unpackState, if_neg pos, tail, head, ih xs (by simpa using h)]

lemma insert_length (x : V) (xs : List V) : (insertWord x xs).length = xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertWord]; split <;> simp [ih]

lemma sorted_length (xs : List V) : (sortedWords xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [sortedWords,insert_length,ih]

lemma equal_state {xs : List V} {n i : Nat} (len : xs.length ≤ 16)
    (eq : pack xs = codeAt n i) : xs.toFinset = (stateAt n i).toFinset := by
  rw [stateAt, ← eq, pack, unpack_encode _ _ (by simpa [sorted_length] using len)]
  ext w
  simp only [List.mem_toFinset,mem_sortedWords]

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def compactHit (n : ℕ) (xs : List V) : Bool :=
  decide (xs.length ≤ 16) && allRen.any fun f =>
    let key := pack (xs.map f)
    let i := locate n key
    decide (i < poolCount n) && key == codeAt n i

def LayerDead (n : ℕ) : Prop :=
  ∀ i, i < poolCount n → ¬ Live n (stateAt n i).toFinset

lemma compactHit_sound {n : ℕ} {xs : List V}
    (hit : compactHit n xs = true) (dead : LayerDead n) : ¬ Live n xs.toFinset := by
  intro live
  obtain ⟨len,hit⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨f, hf, ok⟩ := List.any_eq_true.mp hit
  obtain ⟨hi, eq⟩ := Bool.and_eq_true_iff.mp ok
  let i := locate n (pack (xs.map f))
  have here : i < poolCount n := of_decide_eq_true hi
  have same : (xs.map f).toFinset = (stateAt n i).toFinset :=
    equal_state (by simpa using (of_decide_eq_true len : xs.length ≤ 16)) (eq_of_beq eq)
  have renamed := live_rename (valid_all_ren f hf) live
  have map_set : (xs.map f).toFinset = xs.toFinset.image f := by ext x; simp
  exact dead i here (by rw [← same, map_set]; exact renamed)

def compactReject (n : ℕ) (xs : List V) : Bool :=
  tooFew n xs ||
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => compactHit (k+2) xs

lemma compactReject_sound {n : ℕ} {xs : List V} (nd : xs.Nodup)
    (ok : compactReject n xs = true) (dead : LayerDead n) : ¬ Live n xs.toFinset := by
  intro live
  rcases Bool.or_eq_true_iff.mp ok with few | other
  · exact too_few_sound nd few live
  · cases n with
    | zero =>
      change (!terminal xs) = true at other
      rw [terminal_complete live] at other
      contradiction
    | succ n =>
      cases n with
      | zero =>
        change (!(terminal xs || leafGate xs)) = true at other
        rw [leaf_complete live] at other
        contradiction
      | succ k => exact compactHit_sound other dead live

def certRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (branches (k+1) xs).all (compactReject (k+1))

lemma certRow_sound {n i : ℕ} (ok : certRow n i = true)
    (prev : 0 < n → LayerDead (n-1)) : ¬ Live n (stateAt n i).toFinset := by
  intro live
  obtain ⟨nd, checked⟩ := Bool.and_eq_true_iff.mp ok
  have distinct : (stateAt n i).Nodup := of_decide_eq_true nd
  cases n with
  | zero =>
    change (!terminal (stateAt 0 i)) = true at checked
    rw [terminal_complete live] at checked
    contradiction
  | succ n =>
    cases n with
    | zero =>
      change (!(terminal (stateAt 1 i) || leafGate (stateAt 1 i))) = true at checked
      rw [leaf_complete live] at checked
      contradiction
    | succ k =>
      obtain ⟨notTerm, children⟩ := Bool.and_eq_true_iff.mp checked
      rcases branches_complete distinct live with term | ⟨ys, hys, nd', live'⟩
      · rw [term] at notTerm
        contradiction
      · exact compactReject_sound nd' (List.all_eq_true.mp children ys hys)
          (prev (by omega)) live'

def certBlock (n start count : ℕ) : Bool :=
  (List.range count).all fun j => certRow n (start+j)

def RowsChecked (n lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → certRow n i = true

lemma checkedChunk {n start count : ℕ} (h : certBlock n start count = true) :
    RowsChecked n start (start+count) := by
  intro i hlo hhi
  have hj : i-start ∈ List.range count := List.mem_range.mpr (by omega)
  have ok := List.all_eq_true.mp h (i-start) hj
  simpa only [Nat.add_sub_of_le hlo] using ok

lemma checkedJoin {n lo mid hi : ℕ} (left : RowsChecked n lo mid)
    (right : RowsChecked n mid hi) : RowsChecked n lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact left i hlo h
  · exact right i (by omega) hhi

lemma deadZero (checked : RowsChecked 0 0 (poolCount 0)) : LayerDead 0 := by
  intro i hi
  exact certRow_sound (checked i (Nat.zero_le _) hi) (by omega)

lemma deadSucc {n : ℕ} (prev : LayerDead n)
    (checked : RowsChecked (n+1) 0 (poolCount (n+1))) : LayerDead (n+1) := by
  intro i hi
  exact certRow_sound (checked i (Nat.zero_le _) hi) (fun _ => prev)

lemma initialExclusion (dead : LayerDead 10) (indexOk : 0 < poolCount 10)
    (same : pack (stateAt 10 0) = pack core) : ¬ Live 10 base := by
  intro live
  exact dead 0 indexOk (by rw [pack_eq same]; exact live)

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def cutUnion : List Cut → Cut
  | [] => 0
  | c :: cs => c ||| cutUnion cs

lemma cutUnion_map (xs : List V) : cutUnion (xs.map cutCode) = cuts xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cutUnion, cuts, ih]

-- One backward pass records the union strictly to the right of each wire.
def cacheTails : List Cut → Cut × List (Cut × Cut)
  | [] => (0,[])
  | c :: cs =>
    let t := cacheTails cs
    (c ||| t.1, (c,t.1) :: t.2)

lemma cacheTails_union (cs : List Cut) : (cacheTails cs).1 = cutUnion cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih => simp [cacheTails, cutUnion, ih]

def cachePrivate (pre : Cut) : List (Cut × Cut) → List Cut
  | [] => []
  | (c,tail) :: more => (c &&& ~~~(pre ||| tail)) :: cachePrivate (pre ||| c) more

lemma cachePrivate_spec (xs : List V) (pre : Cut) :
    cachePrivate pre (cacheTails (xs.map cutCode)).2 =
      (singles xs).map (fun (x,r) => cutCode x &&& ~~~(pre ||| cuts r)) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, cacheTails, cachePrivate, cacheTails_union, cutUnion_map,
      singles, List.map_map, Function.comp_def, ih]
    congr 1
    apply List.map_congr_left
    rintro ⟨y,r⟩ _
    change _ &&& ~~~((pre ||| cutCode x) ||| cuts r) = _ &&& ~~~(pre ||| (cutCode x ||| cuts r))
    rw [BitVec.or_assoc]

def cachedFew (n : ℕ) (cs : List Cut) : Bool :=
  (n+2 < cs.length) || hasClique (n+2-cs.length+1)
    ((cachePrivate 0 (cacheTails cs).2).filter mixedCheck)

lemma cachedFew_spec (n : ℕ) (xs : List V) : cachedFew n (xs.map cutCode) = tooFew n xs := by
  have pool : cachePrivate 0 (cacheTails (xs.map cutCode)).2 =
      (singles xs).map (fun (x,r) => cutCode x &&& ~~~cuts r) := by
    rw [cachePrivate_spec]
    apply List.map_congr_left
    rintro ⟨x,r⟩ _
    exact congrArg (fun c : Cut => cutCode x &&& ~~~c) (BitVec.zero_or : 0 ||| cuts r = cuts r)
  simp only [cachedFew, tooFew, uniquePool, List.length_map, pool]

abbrev Tagged := V × Cut
def tag (x : V) : Tagged := (x,cutCode x)

lemma singles_map {α β : Type} (f : α → β) (xs : List α) :
    singles (xs.map f) = (singles xs).map (fun (x,r) => (f x, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

lemma pairs_map {α β : Type} (f : α → β) (xs : List α) :
    pairs (xs.map f) = (pairs xs).map (fun (x,y,r) => (f x, f y, r.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, pairs, ih, singles_map, List.map_map, List.map_append]; rfl

def taggedBranchesUsing (make : V → Tagged) (n : ℕ) (xs : List Tagged) : List (List Tagged) :=
  (pairs xs).flatMap fun (x,y,r) =>
    let d := cutUnion (r.map Prod.snd)
    [x.1 &&& y.1, x.1 ||| y.1].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.any (fun w => z == w.1) then [] else
      let wz := make z
      let c := d ||| wz.2
      let t := wz :: r
      let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
      (if ok t.length c then [t] else []) ++
      (if ok (t.length+1) (c ||| x.2) then [wz :: x :: r] else []) ++
      (if ok (t.length+1) (c ||| y.2) then [wz :: y :: r] else []) ++
      (if ok (t.length+2) (c ||| x.2 ||| y.2) then [wz :: x :: y :: r] else [])

def taggedBranches := taggedBranchesUsing tag

lemma tag_contains (xs : List V) (z : V) :
    (xs.map tag).any (fun w => z == w.1) = xs.contains z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.any_cons, List.contains_cons, ih]; rfl

lemma taggedBranches_spec (n : ℕ) (xs : List V) :
    taggedBranches n (xs.map tag) = (branches n xs).map (List.map tag) := by
  simp only [taggedBranches, taggedBranchesUsing, branches, pairs_map, List.flatMap_map, List.map_flatMap]
  apply congrArg (fun f => (pairs xs).flatMap f)
  funext p
  obtain ⟨x,y,r⟩ := p
  simp only [List.map_map]
  apply congrArg (fun f => [x &&& y, x ||| y].flatMap f)
  funext z
  rw [tag_contains]
  split
  · rfl
  · have ec : cutUnion (r.map (Prod.snd ∘ tag)) = cuts r := cutUnion_map r
    have sndTag (v : V) : (tag v).2 = cutCode v := rfl
    simp only [List.map_append, List.length_cons, List.length_map, ec, sndTag]
    split <;> split <;> split <;> split <;> rfl

def taggedReject (hitFirst : Bool) (n : ℕ) (xs : List Tagged) : Bool :=
  let v := xs.map Prod.fst
  let f := fun _ : Unit => cachedFew n (xs.map Prod.snd)
  let h := fun _ : Unit =>
    match n with
    | 0 => !terminal v
    | 1 => !(terminal v || leafGate v)
    | k+2 => compactHit (k+2) v
  if hitFirst then h () || f () else f () || h ()

lemma tagFst (xs : List V) : (xs.map tag).map Prod.fst = xs := by
  rw [List.map_map]
  exact List.map_id xs

lemma tagSnd (xs : List V) : (xs.map tag).map Prod.snd = xs.map cutCode := by
  rw [List.map_map]; rfl

lemma taggedReject_spec (first : Bool) (n : ℕ) (xs : List V) :
    taggedReject first n (xs.map tag) = compactReject n xs := by
  rcases n with _ | (_ | k) <;> cases first <;>
    simp only [taggedReject, compactReject, tagFst, tagSnd, cachedFew_spec,
      Bool.false_eq_true, ↓reduceIte, Bool.or_comm]

def cachedRow (hitFirst : Bool) (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (taggedBranches (k+1) (xs.map tag)).all (taggedReject hitFirst (k+1))

lemma cachedRow_eq (first : Bool) (n i : ℕ) : cachedRow first n i = certRow n i := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [cachedRow, certRow, taggedBranches_spec, List.all_map, Function.comp_def,
        taggedReject_spec]

def cachedBlock (first : Bool) (n start count : ℕ) : Bool :=
  (List.range count).all (fun j => cachedRow first n (start+j))

lemma cachedChunk {first : Bool} {n start count : ℕ}
    (h : cachedBlock first n start count = true) : RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, cachedBlock, cachedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

def packedNibble (k : ℕ) (t : BitVec 4) : Cut × Cut :=
  let v := k >>> (108*t.toNat)
  (BitVec.ofNat 54 v, BitVec.ofNat 54 (v >>> 54))

def pkNib0 : ℕ := 0xf0f0f084210840000000007fff0e0e0e084210840000000007fe00d0d0d084210840000000007c1f0c0c0c084210840000000007c000b0b0b0842108400000000003ff0a0a0a0842108400000000003e009090908421084000000000001f080808084210840000000000000070707000000000000000007fff060606000000000000000007fe0050505000000000000000007c1f040404000000000000000007c000303030000000000000000003ff0202020000000000000000003e001010100000000000000000001f000000000000000000000000000
lemma pkNib0_ok : ∀ t : BitVec 4, packedNibble pkNib0 t =
    (chunk tableSource 0 t, chunk tableDestination 0 t) := by decide +kernel

def pkNib1 : ℕ := 0x303030108421080003fc1ff8000202020108421080003fc1f00000101010108421080003fc00f8000000000108421080003fc0000000303030000000000000001ff8000202020000000000000001f000001010100000000000000000f8000000000000000000000000000000303030108421080003fc1ff8000202020108421080003fc1f00000101010108421080003fc00f8000000000108421080003fc0000000303030000000000000001ff8000202020000000000000001f000001010100000000000000000f8000000000000000000000000000000
lemma pkNib1_ok : ∀ t : BitVec 4, packedNibble pkNib1 t =
    (chunk tableSource 1 t, chunk tableDestination 1 t) := by decide +kernel

def pkNib2 : ℕ := 0x4040406318c633fffc03e0000000000006318c633fffc00000000040404042108423fc0003e00000000000042108423fc000000000004040402108421003fc03e0000000000002108421003fc00000000040404000000000000003e0000000000000000000000000000000004040406318c633fffc03e0000000000006318c633fffc00000000040404042108423fc0003e00000000000042108423fc000000000004040402108421003fc03e0000000000002108421003fc00000000040404000000000000003e000000000000000000000000000000000
lemma pkNib2_ok : ∀ t : BitVec 4, packedNibble pkNib2 t =
    (chunk tableSource 2 t, chunk tableDestination 2 t) := by decide +kernel

def pkNib3 : ℕ := 0x808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000808080842108400000000000000000000000000000000000000000
lemma pkNib3_ok : ∀ t : BitVec 4, packedNibble pkNib3 t =
    (chunk tableSource 3 t, chunk tableDestination 3 t) := by decide +kernel

def packedCut (x : V) : Cut :=
  let a := packedNibble pkNib0 (nibble x 0)
  let b := packedNibble pkNib1 (nibble x 1)
  let c := packedNibble pkNib2 (nibble x 2)
  let d := packedNibble pkNib3 (nibble x 3)
  (a.1 ||| b.1 ||| c.1 ||| d.1) &&& ~~~(a.2 ||| b.2 ||| c.2 ||| d.2)

lemma packedCut_ok (x : V) : packedCut x = cutCode x := by
  simp only [packedCut, pkNib0_ok, pkNib1_ok, pkNib2_ok, pkNib3_ok, cutCode, expand]

def expandedOne (p q : Cut) : Bool :=
  (((p &&& 31) != 0 && (q &&& 70644695826432) != 0) || (((p &&& 992) != 0 && (q &&& 141289391652864) != 0) || (((p &&& 31744) != 0 && (q &&& 282578783305728) != 0) || (((p &&& 0) != 0 && (q &&& 565157601248289) != 0) || (((p &&& 1015808) != 0 && (q &&& 1130315133222912) != 0) || (((p &&& 32505856) != 0 && (q &&& 2260630266445824) != 0) || (((p &&& 273804165120) != 0 && (q &&& 69273666) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 1040187392) != 0 && (q &&& 4521260532891648) != 0) || (((p &&& 70093866270720) != 0 && (q &&& 138547332) != 0) || (((p &&& 17944029765304320) != 0 && (q &&& 277094664) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 9042521619972624) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || (((p &&& 0) != 0 && (q &&& 0) != 0) || false))))))))))))))))

lemma expandedOne_ok (p q : Cut) : oneClash p q = expandedOne p q := by rfl

def packedClash (p q : Cut) : Bool := expandedOne p q || expandedOne q p

lemma packedClash_eq (p : Cut) : packedClash p = clashCheck p := by
  funext q
  simp only [packedClash, clashCheck, expandedOne_ok]

def packedClique : ℕ → List Cut → Bool
  | 0, _ => true
  | 1, ps => !ps.isEmpty
  | n+2, ps => (n+2 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      packedClique (n+1) (r.filter (packedClash p)))

lemma packedClique_ok : ∀ n ps, packedClique n ps = hasClique n ps
  | 0, _ => rfl
  | 1, [] => rfl
  | 1, p :: ps => by simp [packedClique, hasClique, suffixes]
  | n+2, ps => by
    simp only [packedClique, hasClique]
    congr 1
    apply congrArg (fun f => (suffixes ps).any f)
    funext t
    obtain ⟨p,r⟩ := t
    rw [packedClash_eq, packedClique_ok (n+1)]
    rfl

lemma any_mixed (cs : List Cut) :
    cs.any mixedCheck = !(cs.filter mixedCheck).isEmpty := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases h : mixedCheck c <;> simp [h, ih]

def packedFew (n : ℕ) (cs : List Cut) : Bool :=
  let l := cs.length
  if n+2 < l then true else
  let privateCuts := cachePrivate 0 (cacheTails cs).2
  if n+2 = l then privateCuts.any mixedCheck else
    packedClique (n+2-l+1) (privateCuts.filter mixedCheck)

lemma packedFew_eq (n : ℕ) (cs : List Cut) : packedFew n cs = cachedFew n cs := by
  simp only [packedFew, cachedFew]
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp only [h, decide_false, Bool.false_or]
    split
    · rename_i heq
      simp only [heq, Nat.sub_self, Nat.zero_add, ← packedClique_ok, packedClique, any_mixed]
    · rw [packedClique_ok]

def packedTag (x : V) : Tagged := (x,packedCut x)

lemma packedTag_eq : packedTag = tag := by
  funext x
  simp only [packedTag, tag, packedCut_ok]

def packedReject (n : ℕ) (xs : List Tagged) : Bool :=
  packedFew n (xs.map Prod.snd) ||
    match n with
    | 0 => !terminal (xs.map Prod.fst)
    | 1 => !(terminal (xs.map Prod.fst) || leafGate (xs.map Prod.fst))
    | k+2 => compactHit (k+2) (xs.map Prod.fst)

lemma packedReject_eq (n : ℕ) (xs : List Tagged) :
    packedReject n xs = taggedReject false n xs := by
  rcases n with _ | (_ | k) <;>
    simp only [packedReject, taggedReject, packedFew_eq, Bool.false_eq_true, ↓reduceIte]

def packedRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs &&
      (taggedBranchesUsing packedTag (k+1) (xs.map packedTag)).all (packedReject (k+1))

lemma packedRow_eq (n i : ℕ) : packedRow n i = certRow n i := by
  rw [← cachedRow_eq false]
  rcases n with _ | (_ | k) <;> simp only [packedRow, cachedRow, packedTag_eq,
    taggedBranches, funext (packedReject_eq _)]

def packedBlock (n start count : ℕ) : Bool := (List.range count).all (fun j => packedRow n (start+j))

lemma packedChunk {n start count : ℕ} (h : packedBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, packedBlock, packedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

namespace PEqualNP.Outside.L_clb_146.Residual

abbrev Coverage := Cut × Cut

def coverAdd (c : Cut) (v : Coverage) : Coverage := (c ||| v.1, (c &&& v.1) ||| v.2)

def coverCount : List Cut → Coverage
  | [] => (0,0)
  | c :: cs => coverAdd c (coverCount cs)

lemma cover_union (cs : List Cut) : (coverCount cs).1 = cutUnion cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [coverCount, coverAdd, cutUnion, ih]

lemma cover_twice (cs : List Cut) (i : Fin 54) :
    (coverCount cs).2[i.val] = true → (coverCount cs).1[i.val] = true := by
  induction cs with
  | nil => simp [coverCount]
  | cons c cs ih =>
    simp only [coverCount, coverAdd, BitVec.getElem_or, BitVec.getElem_and, Bool.or_eq_true,
      Bool.and_eq_true]
    tauto

lemma cover_swap (x y : Cut) (v : Coverage) : coverAdd y (coverAdd x v) = coverAdd x (coverAdd y v) := by
  apply Prod.ext <;> apply BitVec.eq_of_getElem_eq <;> intro i hi <;>
    simp only [coverAdd, BitVec.getElem_or, BitVec.getElem_and] <;>
    cases x[i] <;> cases y[i] <;> simp

lemma cover_perm {xs ys : List Cut} (h : xs.Perm ys) : coverCount xs = coverCount ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [coverCount, ih]
  | swap x y cs => exact cover_swap x y (coverCount cs)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma cover_single (c : Cut) (cs : List Cut) :
    c &&& ~~~(coverCount (c::cs)).2 = c &&& ~~~(cutUnion cs) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h := cover_twice cs ⟨i,hi⟩
  simp only [coverCount, coverAdd, ← cover_union, BitVec.getElem_and, BitVec.getElem_or,
    BitVec.getElem_not]
  cases ec : c[i] <;> cases eu : (coverCount cs).1[i] <;>
    cases ed : (coverCount cs).2[i] <;> simp_all

lemma singles_first {α : Type} (cs : List α) : (singles cs).map Prod.fst = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [singles, List.map_cons, List.map_map]
    exact congrArg (c :: ·) ih

lemma cover_private (xs : List V) :
    (xs.map cutCode).map (fun c => c &&& ~~~(coverCount (xs.map cutCode)).2) =
    cachePrivate 0 (cacheTails (xs.map cutCode)).2 := by
  rw [cachePrivate_spec]
  conv_lhs => arg 2; arg 2; rw [← singles_first xs]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  rintro ⟨x,r⟩ h
  have hz : (0 : Cut) ||| cuts r = cuts r := BitVec.zero_or
  rw [hz]
  rw [cover_perm ((single_perm h).map cutCode)]
  exact (cover_single (cutCode x) (r.map cutCode)).trans (by rw [cutUnion_map])

def sharedFew (n : ℕ) (cs : List Cut) (dup : Cut) : Bool :=
  let l := cs.length
  if n+2 < l then true else
  if n+2 = l then cs.any (fun c => mixedCheck (c &&& ~~~dup)) else
    packedClique (n+2-l+1) ((cs.map (fun c => c &&& ~~~dup)).filter mixedCheck)

lemma sharedFew_eq (n : ℕ) (xs : List V) :
    sharedFew n (xs.map cutCode) (coverCount (xs.map cutCode)).2 = packedFew n (xs.map cutCode) := by
  simp only [sharedFew, packedFew]
  split
  · rfl
  · split
    · rw [← cover_private]
      simp only [List.any_map, Function.comp_def]
    · rw [cover_private]

def withCover (xs : List Tagged) : List Tagged × Coverage := (xs,coverCount (xs.map Prod.snd))

def sharedBranches (n : ℕ) (xs : List Tagged) : List (List Tagged × Coverage) :=
  (pairs xs).flatMap fun (x,y,r) =>
    let d := coverCount (r.map Prod.snd)
    [x.1 &&& y.1, x.1 ||| y.1].flatMap fun z =>
      if z == 0 || z == BitVec.allOnes 16 || xs.any (fun w => z == w.1) then [] else
      let wz := packedTag z
      let c := d.1 ||| wz.2
      let t := wz :: r
      let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
      (if ok t.length c then [(t,coverAdd wz.2 d)] else []) ++
      (if ok (t.length+1) (c ||| x.2) then [(wz :: x :: r, coverAdd wz.2 (coverAdd x.2 d))] else []) ++
      (if ok (t.length+1) (c ||| y.2) then [(wz :: y :: r, coverAdd wz.2 (coverAdd y.2 d))] else []) ++
      (if ok (t.length+2) (c ||| x.2 ||| y.2) then
        [(wz :: x :: y :: r, coverAdd wz.2 (coverAdd x.2 (coverAdd y.2 d)))] else [])

lemma sharedBranches_eq (n : ℕ) (xs : List Tagged) :
    sharedBranches n xs = (taggedBranchesUsing packedTag n xs).map withCover := by
  simp only [sharedBranches, taggedBranchesUsing, List.map_flatMap]
  apply congrArg (fun f => (pairs xs).flatMap f)
  funext t
  obtain ⟨x,y,r⟩ := t
  apply congrArg (fun f => [x.1 &&& y.1, x.1 ||| y.1].flatMap f)
  funext z
  split
  · rfl
  · simp only [List.map_append, cover_union]
    split <;> split <;> split <;> split <;> rfl

def sharedReject (n : ℕ) (p : List Tagged × Coverage) : Bool :=
  sharedFew n (p.1.map Prod.snd) p.2.2 ||
    match n with
    | 0 => !terminal (p.1.map Prod.fst)
    | 1 => !(terminal (p.1.map Prod.fst) || leafGate (p.1.map Prod.fst))
    | k+2 => compactHit (k+2) (p.1.map Prod.fst)

lemma sharedReject_eq (n : ℕ) (xs : List V) :
    sharedReject n (withCover (xs.map tag)) = taggedReject false n (xs.map tag) := by
  rw [← packedReject_eq]
  rcases n with _ | (_ | k) <;> simp only [sharedReject, withCover, packedReject, tagSnd, sharedFew_eq]

def sharedRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (sharedBranches (k+1) (xs.map packedTag)).all (sharedReject (k+1))

lemma sharedRow_eq (n i : ℕ) : sharedRow n i = certRow n i := by
  rcases n with _ | (_ | k)
  · rfl
  · rfl
  · simp only [sharedRow, certRow, sharedBranches_eq, packedTag_eq]
    have eq (l : List V) : taggedBranchesUsing tag (k+1) (l.map tag) =
        (branches (k+1) l).map (List.map tag) := taggedBranches_spec _ _
    simp only [eq, List.all_map, Function.comp_def, sharedReject_eq, taggedReject_spec]

def sharedBlock (n start count : ℕ) : Bool := (List.range count).all (fun j => sharedRow n (start+j))

lemma sharedChunk {n start count : ℕ} (h : sharedBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock, sharedBlock, sharedRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual

-- Gate semantics and compression adapt PEqualNP.Outside.L_clb_162 and L_clb_160
-- at ddc2c5d9926dcd1454db39685d7294202a38246b.
namespace PEqualNP.Outside.L_clb_146.Muted

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
abbrev Signal := BitVec 18
abbrev V := Signal
def core : List V := [65551,240,3840,61440,135441,8738,17476,34952]
abbrev src := core
def base : Finset V := core.toFinset
def a : V := 311
def b : V := 65224
abbrev posWord := a
abbrev negWord := b
def mix (op : Bool) (a b : Signal) := if op then a ||| b else a &&& b
def useful (a : Signal) : Prop := a ≠ 0 ∧ a ≠ BitVec.allOnes 18
theorem onesRA (a : Signal) : a &&& 262143 = a := BitVec.and_allOnes
theorem onesLA (a : Signal) : 262143 &&& a = a := BitVec.allOnes_and
theorem onesRO (a : Signal) : a ||| 262143 = 262143 := BitVec.or_allOnes
theorem onesLO (a : Signal) : 262143 ||| a = 262143 := BitVec.allOnes_or


def gateWord (g : Gate) (w : List Signal) : Signal :=
  let vals := g.inputs.map (fun i => w.getD i 0)
  match vals with
  | [] => match g.op with | .and => BitVec.allOnes 18 | _ => 0
  | [a] => a
  | a::b::_ => mix (match g.op with | .or => true | _ => false) a b
def advance (w : List Signal) (g : Gate) := w ++ [gateWord g w]
def gated (g : Gate) := (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2
theorem lookupMem (w : List Signal) (i : Nat) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases hi : i < w.length
  · right; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem ..
  · left; exact List.getD_eq_default _ _ (by omega)

theorem newGate (w : List Signal) (g : Gate) (hg : gated g) (nz : useful (gateWord g w))
    (fresh : gateWord g w ∉ w) :
    ∃ op a b, a ∈ w ∧ b ∈ w ∧ useful a ∧ useful b ∧
      gateWord g w = mix op a b ∧ gateWord g w ≠ a ∧ gateWord g w ≠ b := by
  rcases g with ⟨kind,args⟩
  obtain ⟨op,len⟩ := hg
  change args.length ≤ 2 at len
  change kind = .and ∨ kind = .or at op
  cases args with
  | nil =>
    rcases op with rfl | rfl <;> simp [gateWord,useful] at nz
  | cons i rest =>
    cases rest with
    | nil =>
      have h := lookupMem w i
      change useful (w.getD i 0) at nz
      change w.getD i 0 ∉ w at fresh
      exact (nz.1 (h.resolve_right fresh)).elim
    | cons j rest =>
      have rem : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      let a := w.getD i 0; let b := w.getD j 0
      let tag := match kind with | .or => true | _ => false
      have value : gateWord ⟨kind,[i,j]⟩ w = mix tag a b := rfl
      have ma : a ∈ w := by
        rcases lookupMem w i with h | h
        · change a = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · rcases lookupMem w j with e | e
            · exact (nz.1 e).elim
            · exact (fresh e).elim
        · exact h
      have mb : b ∈ w := by
        rcases lookupMem w j with h | h
        · change b = 0 at h
          rcases op with rfl | rfl <;> simp [mix,tag,h] at value <;> rw [value] at nz fresh
          · exact (nz.1 rfl).elim
          · exact (fresh ma).elim
        · exact h
      have neA : gateWord ⟨kind,[i,j]⟩ w ≠ a := fun eq => fresh (eq ▸ ma)
      have neB : gateWord ⟨kind,[i,j]⟩ w ≠ b := fun eq => fresh (eq ▸ mb)
      have ua : useful a := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.zero_and)
          · exact neB (value.trans BitVec.zero_or)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neB (value.trans BitVec.allOnes_and)
          · exact nz.2 (value.trans BitVec.allOnes_or)
      have ub : useful b := by
        constructor
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact nz.1 (value.trans BitVec.and_zero)
          · exact neA (value.trans BitVec.or_zero)
        · intro e
          rw [e] at value
          rcases op with rfl | rfl
          · exact neA (value.trans BitVec.and_allOnes)
          · exact nz.2 (value.trans BitVec.or_allOnes)
      exact ⟨tag,a,b,ma,mb,ua,ub,value,neA,neB⟩


def atRow (i : Fin 18) (w : Signal) := w.getLsbD i.val
theorem srcRows : ∀ u v : Fin 4, src.map (atRow ⟨4*u.val+v.val,by omega⟩) = oneEach u v := by decide
theorem mapGet (ws : List Signal) (j : Nat) (i : Fin 18) :
    (ws.map (atRow i)).getD j false = atRow i (ws.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ws[j]? <;> simp [atRow]
theorem advanceRow (w : List Signal) (i : Fin 18) (g : Gate) (hg : gated g) :
    atRow i (gateWord g w) =
      g.op.eval (g.inputs.map fun j => (w.map (atRow i)).getD j false) := by
  obtain ⟨op,len⟩ := hg
  rcases g with ⟨op',args⟩
  change op' = .and ∨ op' = .or at op
  change args.length ≤ 2 at len
  have ones : ∀ r : Fin 18, atRow r (BitVec.allOnes 18) = true := by decide
  have z : atRow i 0 = false := by simp [atRow]
  have aa (a b : Signal) : atRow i (a &&& b) = (atRow i a && atRow i b) := BitVec.getLsbD_and
  have oo (a b : Signal) : atRow i (a ||| b) = (atRow i a || atRow i b) := BitVec.getLsbD_or
  cases args with
  | nil => rcases op with rfl | rfl
           · exact ones i
           · exact z
  | cons a rest =>
    cases rest with
    | nil => rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval]
    | cons b rest =>
      have e : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      subst rest
      rcases op with rfl | rfl <;> simp only [List.map_cons,List.map_nil,mapGet] <;> simp [gateWord,GateOp.eval,mix,aa,oo]

def evalStep (w : List Bool) (g : Gate) := w ++ [g.op.eval (g.inputs.map (fun j => w.getD j false))]
theorem foldRow (gs : List Gate) (w : List Signal) (i : Fin 18) (h : ∀ g ∈ gs, gated g) :
    (gs.foldl advance w).map (atRow i) = gs.foldl evalStep (w.map (atRow i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,List.foldl_cons,ih _ (fun a ha => h _ (List.mem_cons_of_mem _ ha))]
    simp [advance,evalStep,advanceRow w i g (h _ (by simp))]
theorem monoGated (C : Circuit) (h : Monotone2 C) : ∀ g ∈ C.gates, gated g := by
  intro g hg; obtain ⟨op,len⟩ := h _ hg
  exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using op,len⟩
theorem evalWord (C : Circuit) (mono : Monotone2 C) (u v : Fin 4) :
    atRow ⟨4*u.val+v.val,by omega⟩ ((C.gates.foldl advance src).getD C.output 0) =
    C.eval (oneEach u v) := by
  rw [← mapGet,foldRow _ _ _ (monoGated _ mono),srcRows]
  rfl
theorem posTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ posWord = (311 : Nat).testBit (4*u.val+v.val) := by decide
theorem negTable : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ negWord = !(311 : Nat).testBit (4*u.val+v.val) := by decide


def operation (x y z : V) : Prop := z = x &&& y ∨ z = x ||| y

def Made : ℕ → Finset V → Prop
  | 0, av => av = base
  | n+1, av => ∃ t x y z, Made n t ∧ x ∈ t ∧ y ∈ t ∧ operation x y z ∧ av = insert z t


lemma tape_program (gs : List Gate) (mono : ∀ g ∈ gs, gated g)
    (w : List Signal) (n : ℕ) (av : Finset V) (made : Made n av)
    (covers : ∀ x ∈ w, useful x → x ∈ av) :
    ∃ m t, m ≤ n + gs.length ∧ Made m t ∧
      ∀ x ∈ gs.foldl advance w, useful x → x ∈ t := by
  induction gs generalizing w n av with
  | nil => exact ⟨n, av, by simp, made, covers⟩
  | cons g gs ih =>
    have legal := mono g (by simp)
    let z := gateWord g w
    have tail := fun x hx => mono x (List.mem_cons_of_mem g hx)
    by_cases fresh : useful z ∧ z ∉ w
    · obtain ⟨op,x,y,hx,hy,ux,uy,value,_,_⟩ := newGate w g legal fresh.1 fresh.2
      have mixop : operation x y z := by
        change operation x y (gateWord g w)
        rw [value]
        cases op <;> simp [operation,mix]
      have nz : Made (n+1) (insert z av) :=
        ⟨av,x,y,z,made,covers x hx ux,covers y hy uy,mixop,rfl⟩
      have cover' (q) (hq : q ∈ advance w g) (uq : useful q) : q ∈ insert z av := by
        rcases (show q ∈ w ∨ q=z by simpa [advance,z] using hq) with old | rfl
        · exact Finset.mem_insert_of_mem (covers q old uq)
        · exact Finset.mem_insert_self ..
      obtain ⟨m,t,hm,made',covered⟩ := ih tail _ _ _ nz cover'
      exact ⟨m,t,by simp only [List.length_cons]; omega,made',covered⟩
    · have cover' (q) (hq : q ∈ advance w g) (uq : useful q) : q ∈ av := by
        rcases (show q ∈ w ∨ q=z by simpa [advance,z] using hq) with old | eq
        · exact covers q old uq
        · rw [eq] at uq ⊢
          have old : z ∈ w := by
            by_contra h
            exact fresh ⟨uq,h⟩
          exact covers z old uq
      obtain ⟨m,t,hm,made',covered⟩ := ih tail _ _ _ made cover'
      exact ⟨m,t,by simp only [List.length_cons]; omega,made',covered⟩

def goals : Finset V := {a, b}

def Live : ℕ → Finset V → Prop
  | 0, s => s = goals
  | k+1, s => Live k s ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r)

lemma live_pad {k l : ℕ} {s : Finset V} (h : Live k s) (hle : k ≤ l) : Live l s := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma live_first {k : ℕ} {s : Finset V} (h : Live (k+1) s) :
    s = goals ∨ ∃ x y z r, x ≠ y ∧ operation x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ Live k (insert z r) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with h | h
    · rcases ih h with h | ⟨x, y, z, r, hxy, hop, hz, hs, hl⟩
      · exact .inl h
      · exact .inr ⟨x, y, z, r, hxy, hop, hz, hs, .inl hl⟩
    · exact .inr h

lemma live_card {k : ℕ} {s : Finset V} (h : Live k s) : s.card ≤ k+2 := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    decide
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, _, hz, rfl, h⟩
    · have := ih h
      omega
    · have hzr : z ∉ r := fun hz' => hz (by simp [hz'])
      have h' := ih h
      rw [Finset.card_insert_of_notMem hzr] at h'
      have h₁ := Finset.card_insert_le x (insert y r)
      have h₂ := Finset.card_insert_le y r
      omega

lemma compress {n k : ℕ} {av t : Finset V} (hm : Made n av) (ht : t ⊆ av) (hl : Live k t) :
    ∃ s ⊆ base, Live (n+k) s := by
  induction n generalizing k av t with
  | zero =>
    change av = base at hm
    exact ⟨t, hm ▸ ht, by simpa using hl⟩
  | succ n ih =>
    obtain ⟨p, x, y, z, hp, hx, hy, hop, rfl⟩ := hm
    by_cases hsub : t ⊆ p
    · obtain ⟨s, hs, h⟩ := ih hp hsub hl
      exact ⟨s, hs, live_pad h (by omega)⟩
    have hz : z ∈ t := by
      by_contra hz
      exact hsub (fun u hu => (Finset.mem_insert.mp (ht hu)).resolve_left (fun e => hz (e ▸ hu)))
    have hzp : z ∉ p := fun h => hsub (by simpa [Finset.insert_eq_of_mem h] using ht)
    have hxy : x ≠ y := by
      rintro rfl
      rcases hop with h | h <;> exact hzp (by simpa [h] using hx)
    let r := t.erase z
    have hr : r ⊆ p := fun u hu =>
      (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have hu : insert x (insert y r) ⊆ p := Finset.insert_subset hx (Finset.insert_subset hy hr)
    have htail : Live k (insert z r) := by simpa [r, Finset.insert_erase hz] using hl
    have hstep : Live (k+1) (insert x (insert y r)) :=
      .inr ⟨x, y, z, r, hxy, hop, fun h => hzp (hu h), rfl, htail⟩
    obtain ⟨s, hs, h⟩ := ih hp hu hstep
    exact ⟨s, hs, by rwa [show n+1+k = n+(k+1) by omega]⟩

def Separates (u v : Fin 18) (x : V) : Prop :=
  x.getLsbD u.val = true ∧ x.getLsbD v.val = false

lemma op_separates {u v : Fin 18} {x y z : V} (ho : operation x y z) (h : Separates u v z) :
    Separates u v x ∨ Separates u v y := by
  rcases ho with rfl | rfl <;> revert h <;>
    simp only [Separates, BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases x.getLsbD u.val <;> cases x.getLsbD v.val <;>
    cases y.getLsbD u.val <;> cases y.getLsbD v.val <;> simp

lemma live_separates {k : ℕ} {s : Finset V} (u v : Fin 18)
    (g : Separates u v a ∨ Separates u v b) (h : Live k s) : ∃ z ∈ s, Separates u v z := by
  induction k generalizing s with
  | zero =>
    change s = goals at h
    subst s
    rcases g with h | h
    · exact ⟨a, by simp [goals], h⟩
    · exact ⟨b, by simp [goals], h⟩
  | succ k ih =>
    rcases h with h | ⟨x, y, z, r, _, ho, _, rfl, h⟩
    · exact ih h
    · obtain ⟨q, hq, hsep⟩ := ih h
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rcases op_separates ho hsep with hx | hy
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp, hy⟩
      · exact ⟨q, by simp [hq], hsep⟩


lemma forced_input (x : V) (hx : x ∈ base) :
    ∃ u v, (Separates u v a ∨ Separates u v b) ∧
      ∀ z ∈ base, Separates u v z → z = x := by
  have aux (u v : Fin 18) (x : V)
      (h : ∀ i : Fin 8, Separates u v (core.getD i.val 0) → core.getD i.val 0 = x) :
      ∀ z ∈ base, Separates u v z → z = x := by
    intro z hz hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      using h ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hs)
  simp only [base, core, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, 12, by unfold Separates; decide, aux 0 12 _ (by unfold Separates; decide)⟩
  · exact ⟨4, 12, by unfold Separates; decide, aux 4 12 _ (by unfold Separates; decide)⟩
  · exact ⟨8, 12, by unfold Separates; decide, aux 8 12 _ (by unfold Separates; decide)⟩
  · exact ⟨12, 0, by unfold Separates; decide, aux 12 0 _ (by unfold Separates; decide)⟩
  · exact ⟨0, 3, by unfold Separates; decide, aux 0 3 _ (by unfold Separates; decide)⟩
  · exact ⟨1, 3, by unfold Separates; decide, aux 1 3 _ (by unfold Separates; decide)⟩
  · exact ⟨2, 3, by unfold Separates; decide, aux 2 3 _ (by unfold Separates; decide)⟩
  · exact ⟨3, 0, by unfold Separates; decide, aux 3 0 _ (by unfold Separates; decide)⟩

lemma live_from_core {k : ℕ} {s : Finset V} (hs : s ⊆ base) (h : Live k s) : Live k base := by
  suffices s = base by rwa [this] at h
  apply Finset.Subset.antisymm hs
  intro x hx
  obtain ⟨u, v, g, hu⟩ := forced_input x hx
  obtain ⟨z, hz, hv⟩ := live_separates u v g h
  exact (hu z (hs hz) hv) ▸ hz



end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146.Muted

def bitOp {m : ℕ} (x y z : BitVec m) : Prop := z = x &&& y ∨ z = x ||| y

def projectedLive {m : ℕ} (A B : BitVec m) : ℕ → Finset (BitVec m) → Prop
  | 0, s => s = {A,B}
  | k+1, s => projectedLive A B k s ∨ ∃ x y z r, x ≠ y ∧ bitOp x y z ∧ z ∉ s ∧
      s = insert x (insert y r) ∧ projectedLive A B k (insert z r)

def producible {m : ℕ} (A B : BitVec m) : ℕ → Finset (BitVec m) → Prop
  | 0, s => A ∈ s ∧ B ∈ s
  | k+1, s => producible A B k s ∨ ∃ x ∈ s, ∃ y ∈ s, ∃ z,
      bitOp x y z ∧ producible A B k (insert z s)

lemma producible_grow {m k : ℕ} {A B : BitVec m} {s t : Finset (BitVec m)}
    (h : producible A B k s) (sub : s ⊆ t) : producible A B k t := by
  induction k generalizing s t with
  | zero => exact ⟨sub h.1,sub h.2⟩
  | succ k ih =>
    rcases h with h | ⟨x,hx,y,hy,z,op,h⟩
    · exact .inl (ih h sub)
    · exact .inr ⟨x,sub hx,y,sub hy,z,op,ih h (Finset.insert_subset_insert z sub)⟩

lemma projected_pad {m k n : ℕ} {A B : BitVec m} {s : Finset (BitVec m)}
    (h : projectedLive A B k s) (hn : k ≤ n) : projectedLive A B n s := by
  induction hn with
  | refl => exact h
  | step _ ih => exact .inl ih

lemma extract_projected {m k : ℕ} {A B : BitVec m} {s : Finset (BitVec m)}
    (h : producible A B k s) : ∃ t ⊆ s, projectedLive A B k t := by
  induction k generalizing s with
  | zero =>
    exact ⟨{A,B},Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2),rfl⟩
  | succ k ih =>
    rcases h with h | ⟨x,hx,y,hy,z,op,h⟩
    · obtain ⟨t,sub,h⟩ := ih h
      exact ⟨t,sub,.inl h⟩
    obtain ⟨t,sub,h⟩ := ih h
    by_cases within : t ⊆ s
    · exact ⟨t,within,.inl h⟩
    have fresh : z ∉ s := fun hz => within (by simpa [Finset.insert_eq_of_mem hz] using sub)
    have need : z ∈ t := by
      by_contra hn
      exact within fun u hu => (Finset.mem_insert.mp (sub hu)).resolve_left fun eq => hn (eq ▸ hu)
    let r := t.erase z
    have hr : r ⊆ s := fun u hu =>
      (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
    have pre : insert x (insert y r) ⊆ s := Finset.insert_subset hx (Finset.insert_subset hy hr)
    have diff : x ≠ y := by
      rintro rfl
      rcases op with eq | eq <;> exact fresh (by simpa [eq] using hx)
    exact ⟨_,pre,.inr ⟨x,y,z,r,diff,op,fun hz => fresh (pre hz),rfl, by
      simpa [r,Finset.insert_erase need] using h⟩⟩

def isConst {m : ℕ} (w : BitVec m) : Bool := w == 0 || w == BitVec.allOnes m

def constCount {m : ℕ} (project : V → BitVec m) (s : Finset V) : ℕ :=
  (s.filter (fun w => isConst (project w) = true)).card

def generators {m : ℕ} (project : V → BitVec m) (s : Finset V) : Finset (BitVec m) :=
  (s.image project).filter (fun w => isConst w = false)

lemma const_shape {m : ℕ} {x : BitVec m} : isConst x = true ↔ x = 0 ∨ x = BitVec.allOnes m := by
  simp [isConst]

lemma const_insert_le {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V) :
    constCount p (insert x s) ≤ constCount p s + 1 := by
  unfold constCount
  rw [Finset.filter_insert]
  split
  · exact Finset.card_insert_le ..
  · omega

lemma const_insert_false {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V)
    (non : isConst (p x) = false) : constCount p (insert x s) = constCount p s := by
  simp [constCount,Finset.filter_insert,non]

lemma const_insert_true {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V)
    (fresh : x ∉ s) (yes : isConst (p x) = true) :
    constCount p (insert x s) = constCount p s + 1 := by
  simp [constCount,Finset.filter_insert,yes,Finset.card_insert_of_notMem, fresh]

lemma const_insert_ge {m : ℕ} (p : V → BitVec m) (s : Finset V) (x : V) :
    constCount p s ≤ constCount p (insert x s) := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_insert ..)

lemma generator_mem {m : ℕ} (p : V → BitVec m) {s : Finset V} {x : V}
    (hx : x ∈ s) (non : isConst (p x) = false) : p x ∈ generators p s :=
  Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,non⟩

lemma constant_op {m : ℕ} {x y z : BitVec m} (op : bitOp x y z)
    (someConst : isConst x = true ∨ isConst y = true) :
    isConst z = true ∨ z = x ∨ z = y := by
  rcases someConst with h | h <;> rcases const_shape.mp h with eq | eq <;>
    rcases op with rfl | rfl <;> simp [eq,isConst]

lemma consts_closed {m : ℕ} {x y z : BitVec m} (op : bitOp x y z)
    (cx : isConst x = true) (cy : isConst y = true) : isConst z = true := by
  rcases constant_op op (.inl cx) with h | rfl | rfl
  · exact h
  · exact cx
  · exact cy

lemma project_budget {m n : ℕ} {s : Finset V} (p : V → BitVec m)
    (preserve : ∀ {x y z}, operation x y z → bitOp (p x) (p y) (p z))
    (ha : isConst (p a) = false) (hb : isConst (p b) = false) (live : Live n s) :
    ∃ k, k + constCount p s ≤ n ∧ producible (p a) (p b) k (generators p s) := by
  induction n generalizing s with
  | zero =>
    change s = goals at live
    subst s
    refine ⟨0,by simp [goals,constCount,Finset.filter_insert,ha,hb],?_,?_⟩
    · exact generator_mem p (by simp [goals]) ha
    · exact generator_mem p (by simp [goals]) hb
  | succ n ih =>
    rcases live with h | ⟨x,y,z,r,_,op,fresh,rfl,h⟩
    · obtain ⟨k,c,h⟩ := ih h
      exact ⟨k,by omega,h⟩
    obtain ⟨k,c,h⟩ := ih h
    have hop := preserve op
    let src := insert x (insert y r)
    have hx : x ∈ src := by simp [src]
    have hy : y ∈ src := by simp [src]
    have hr : r ⊆ src := by intro u hu; simp [src,hu]
    have zfresh : z ∉ r := fun hz => fresh (hr hz)
    have next : generators p (insert z r) ⊆ insert (p z) (generators p src) := by
      intro u hu
      obtain ⟨mem,non⟩ := Finset.mem_filter.mp hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (generator_mem p (hr hv) non)
    have baseLe := const_insert_ge p r z
    by_cases cx : isConst (p x) = true <;> by_cases cy : isConst (p y) = true
    all_goals try
      have constant : isConst (p x) = true ∨ isConst (p y) = true := by tauto
      have sub : generators p (insert z r) ⊆ generators p src := by
        intro u hu
        rcases Finset.mem_insert.mp (next hu) with rfl | mem
        · have non := (Finset.mem_filter.mp hu).2
          rcases constant_op hop constant with cz | ez | ez
          · simp_all
          · rw [ez] at non ⊢
            exact generator_mem p hx non
          · rw [ez] at non ⊢
            exact generator_mem p hy non
        · exact mem
      refine ⟨k,?_,producible_grow h sub⟩
    · have zconst := consts_closed hop cx cy
      have eq := const_insert_true p r z zfresh zconst
      have h1 := const_insert_le p (insert y r) x
      have h2 := const_insert_le p r y
      omega
    · have eq := const_insert_false p r y (Bool.eq_false_iff.mpr cy)
      have h1 := const_insert_le p (insert y r) x
      omega
    · have eq := const_insert_false p (insert y r) x (Bool.eq_false_iff.mpr cx)
      have h1 := const_insert_le p r y
      omega
    · have xx := Bool.eq_false_iff.mpr cx
      have yy := Bool.eq_false_iff.mpr cy
      have e1 := const_insert_false p (insert y r) x xx
      have e2 := const_insert_false p r y yy
      refine ⟨k+1,by omega,.inr ⟨p x,generator_mem p hx xx,p y,generator_mem p hy yy,
        p z,hop,producible_grow h next⟩⟩

theorem projected_necessary {m n : ℕ} {s : Finset V} (p : V → BitVec m)
    (preserve : ∀ {x y z}, operation x y z → bitOp (p x) (p y) (p z))
    (ha : isConst (p a) = false) (hb : isConst (p b) = false) (live : Live n s) :
    constCount p s ≤ n ∧ ∃ t ⊆ generators p s,
      projectedLive (p a) (p b) (n - constCount p s) t := by
  obtain ⟨k,c,h⟩ := project_budget p preserve ha hb live
  obtain ⟨t,sub,small⟩ := extract_projected h
  exact ⟨by omega,t,sub,projected_pad small (by omega)⟩

end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146.Muted

open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def MonoAt (i j : ℕ) (w : V) : Prop := w.getLsbD i = true → w.getLsbD j = true

def Orders (w : V) : Prop := MonoAt 16 0 w ∧ MonoAt 16 3 w ∧ MonoAt 17 0 w ∧ MonoAt 17 12 w

lemma monoAt_gate {i j : ℕ} {x y z : V} (op : operation x y z)
    (hx : MonoAt i j x) (hy : MonoAt i j y) : MonoAt i j z := by
  rcases op with rfl | rfl <;>
    simp only [MonoAt,BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true] at * <;> tauto

lemma made_orders {k : ℕ} {s : Finset V} (h : Made k s) : ∀ w ∈ s, Orders w := by
  induction k generalizing s with
  | zero =>
    intro w hw
    change s = base at h
    subst s
    simp only [base,core,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Orders MonoAt <;> decide
  | succ k ih =>
    obtain ⟨s,x,y,z,hm,hx,hy,op,rfl⟩ := h
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | old
    · obtain ⟨x1,x2,x3,x4⟩ := ih hm _ hx
      obtain ⟨y1,y2,y3,y4⟩ := ih hm _ hy
      exact ⟨monoAt_gate op x1 y1,monoAt_gate op x2 y2,monoAt_gate op x3 y3,monoAt_gate op x4 y4⟩
    · exact ih hm _ old

def SamePrefix (w q : V) := ∀ i : Fin 16, w.getLsbD i.val = q.getLsbD i.val

lemma prefix_of_rows {w q : V}
    (h : ∀ u v : Fin 4, atRow ⟨4*u.val+v.val,by omega⟩ w = atRow ⟨4*u.val+v.val,by omega⟩ q) :
    SamePrefix w q := by
  intro i
  have he := h ⟨i.val / 4,by omega⟩ ⟨i.val % 4,by omega⟩
  simpa only [atRow,show 4 * (i.val / 4) + i.val % 4 = i.val by omega] using he

lemma prefix_useful {w q : V} (pr : SamePrefix w q) (zero : ¬ SamePrefix 0 q)
    (one : ¬ SamePrefix (BitVec.allOnes 18) q) : useful w :=
  ⟨fun eq => zero (eq ▸ pr),fun eq => one (eq ▸ pr)⟩

lemma ordered_word {w q : V} (pr : SamePrefix w q) (ord : Orders w) (hq : q=a ∨ q=b) : w=q := by
  obtain ⟨o1,o2,o3,o4⟩ := ord
  have no {i j : ℕ} (o : MonoAt i j w) (hj : w.getLsbD j=false) : w.getLsbD i=false := by
    cases h : w.getLsbD i with
    | false => rfl
    | true => exact False.elim (by have := o h; simp_all)
  have tail : w.getLsbD 16=false ∧ w.getLsbD 17=false := by
    rcases hq with rfl | rfl
    · exact ⟨no o2 (pr 3),no o4 (pr 12)⟩
    · exact ⟨no o1 (pr 0),no o3 (pr 0)⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases old : i<16
  · exact pr ⟨i,old⟩
  · have cases : i=16 ∨ i=17 := by omega
    rcases hq with rfl | rfl <;> rcases cases with rfl | rfl <;> first | exact tail.1 | exact tail.2

lemma augmented_circuit (C : Circuit) (mono : Monotone2 C) (j : ℕ)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    Live C.size base := by
  let w := C.gates.foldl advance src
  have pp : SamePrefix (w.getD C.output 0) a := prefix_of_rows fun u v =>
    (evalWord C mono u v).trans ((pos u v).trans (posTable u v).symm)
  have pn : SamePrefix (w.getD j 0) b := prefix_of_rows fun u v =>
    (evalWord {C with output:=j} mono u v).trans ((neg u v).trans (negTable u v).symm)
  obtain ⟨k,t,small,made,contains⟩ := tape_program C.gates (monoGated C mono) src 0 base rfl
    (fun _ h _ => List.mem_toFinset.mpr h)
  have member (i : ℕ) (good : useful (w.getD i 0)) : w.getD i 0 ∈ t := by
    rcases lookupMem w i with h | h
    · exact (good.1 h).elim
    · exact contains _ h good
  have hp := member _ (prefix_useful pp (by unfold SamePrefix; decide) (by unfold SamePrefix; decide))
  have hn := member _ (prefix_useful pn (by unfold SamePrefix; decide) (by unfold SamePrefix; decide))
  have p := ordered_word pp (made_orders made _ hp) (.inl rfl)
  have n := ordered_word pn (made_orders made _ hn) (.inr rfl)
  have incl : goals ⊆ t := Finset.insert_subset (p ▸ hp) (Finset.singleton_subset_iff.mpr (n ▸ hn))
  obtain ⟨s,sub,h⟩ := compress made incl (show Live 0 goals from rfl)
  exact live_pad (live_from_core sub h) (by simpa [Circuit.size] using small)

def sampleIndex (i : Fin 16) : Option (Fin 18) :=
  if i.val / 4 < 3 ∧ i.val % 4 < 3 then some ⟨i.val,by omega⟩
  else if i.val=3 then some 16 else if i.val=12 then some 17 else none

def project (w : V) : BitVec 16 :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 16 =>
    ((sampleIndex i).map (fun j => w.getLsbD j.val)).getD false)).setWidth 16

lemma project_bit (w : V) (i : Fin 16) : (project w).getLsbD i.val =
    ((sampleIndex i).map (fun j => w.getLsbD j.val)).getD false := by
  simp only [project,BitVec.getLsbD_setWidth,i.isLt,decide_true,Bool.true_and,
    BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp

lemma project_op {x y z : V} (h : operation x y z) : bitOp (project x) (project y) (project z) := by
  rcases h with rfl | rfl
  · left
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [project_bit _ (⟨i,hi⟩ : Fin 16),BitVec.getLsbD_and]
    cases sampleIndex ⟨i,hi⟩ <;> simp
  · right
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [project_bit _ (⟨i,hi⟩ : Fin 16),BitVec.getLsbD_or]
    cases sampleIndex ⟨i,hi⟩ <;> simp

theorem muted_necessary (C : Circuit) (mono : Monotone2 C) (j : ℕ) (size : C.size ≤ 12)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    ∃ t ⊆ ({15,112,1792,4369,546,1092} : Finset (BitVec 16)),
      projectedLive (311 : BitVec 16) 1600 10 t := by
  have live := live_pad (augmented_circuit C mono j pos neg) size
  obtain ⟨_,t,sub,final⟩ := projected_necessary project project_op (by decide) (by decide) live
  have a_eq : project a = 311 := by decide
  have b_eq : project b = 1600 := by decide
  have count : constCount project base = 2 := by decide
  have gens : generators project base = {15,112,1792,4369,546,1092} := by decide
  rw [a_eq,b_eq,count] at final
  exact ⟨t,gens ▸ sub,final⟩

def sparseBase : Finset (BitVec 16) := {15,112,1792,4369,546,1092}

def gapAt (u v : Fin 16) (w : BitVec 16) : Prop :=
  w.getLsbD u.val=true ∧ w.getLsbD v.val=false

lemma gap_parent {u v : Fin 16} {x y z : BitVec 16} (op : bitOp x y z) (gap : gapAt u v z) :
    gapAt u v x ∨ gapAt u v y := by
  rcases op with rfl | rfl <;> unfold gapAt at * <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_eq_true,Bool.or_eq_true,
      Bool.and_eq_false_iff,Bool.or_eq_false_iff] at * <;> tauto

lemma gap_live {k : ℕ} {t : Finset (BitVec 16)} (live : projectedLive (311 : BitVec 16) 1600 k t)
    (u v : Fin 16) (gap : gapAt u v 311) : ∃ w ∈ t, gapAt u v w := by
  induction k generalizing t with
  | zero => change t = {311,1600} at live; exact ⟨311,by simp [live],gap⟩
  | succ k ih =>
    rcases live with live | ⟨x,y,z,r,_,op,_,rfl,h⟩
    · exact ih live
    obtain ⟨w,mem,cover⟩ := ih h
    rcases Finset.mem_insert.mp mem with rfl | old
    · rcases gap_parent op cover with hx | hy
      · exact ⟨x,by simp,hx⟩
      · exact ⟨y,by simp,hy⟩
    · exact ⟨w,by simp [old],cover⟩

lemma all_six {k : ℕ} {t : Finset (BitVec 16)} (sub : t ⊆ sparseBase)
    (live : projectedLive (311 : BitVec 16) 1600 k t) : t = sparseBase := by
  refine Finset.Subset.antisymm sub ?_
  have force (x : BitVec 16) (u v : Fin 16) (gap : gapAt u v 311)
      (unique : ∀ y ∈ sparseBase, gapAt u v y → y=x) : x ∈ t := by
    obtain ⟨w,mem,covers⟩ := gap_live live u v gap
    exact unique w (sub mem) covers ▸ mem
  intro x hx
  simp only [sparseBase,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  case' inl => apply force _ 2 6
  case' inr.inl => apply force _ 5 9
  case' inr.inr.inl => apply force _ 8 12
  case' inr.inr.inr.inl => apply force _ 8 9
  case' inr.inr.inr.inr.inl => apply force _ 5 6
  case' inr.inr.inr.inr.inr => apply force _ 2 3
  all_goals first
    | (intro y hy; simp only [sparseBase,Finset.mem_insert,Finset.mem_singleton] at hy;
       rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold gapAt <;> decide)
    | (unfold gapAt; decide)

theorem muted_full (C : Circuit) (mono : Monotone2 C) (j : ℕ) (size : C.size ≤ 12)
    (pos : Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4*u.val+v.val)) C)
    (neg : Represents (fun u v : Fin 4 => !(311 : ℕ).testBit (4*u.val+v.val)) {C with output:=j}) :
    projectedLive (311 : BitVec 16) 1600 10 sparseBase := by
  obtain ⟨t,sub,live⟩ := muted_necessary C mono j size pos neg
  exact all_six sub live ▸ live

end PEqualNP.Outside.L_clb_146.Muted

namespace PEqualNP.Outside.L_clb_146

lemma residual_of_projected {k : ℕ} {s : Finset (BitVec 16)}
    (h : Muted.projectedLive (311 : BitVec 16) 1600 k s) : Residual.Live k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with h | ⟨x,y,z,r,diff,op,fresh,src,tail⟩
    · exact .inl (ih h)
    · exact .inr ⟨x,y,z,r,diff,op,fresh,src,ih tail⟩

theorem posted_of_residual (excluded : ¬ Residual.Live 10 Residual.base) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧
      PEqualNP.Represents.Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4 * u.val + v.val)) C ∧
      PEqualNP.Represents.Represents (fun u v : Fin 4 => !((311 : ℕ).testBit (4 * u.val + v.val)))
        { C with output := j }) := by
  rintro ⟨C,mono,size,_,j,_,pos,neg⟩
  have h := residual_of_projected (Muted.muted_full C mono j size pos neg)
  have eq : Muted.sparseBase = Residual.base := by decide
  exact excluded (eq ▸ h)

end PEqualNP.Outside.L_clb_146


namespace PEqualNP.Outside.L_clb_146.Residual

-- On the 54 directed tests, the first and second endpoint values
-- propagate through a gate by exactly the same AND or OR as the signal.
abbrev Ends := Cut × Cut
abbrev Signal := Tagged × Ends

def packedEnds (x : V) : Ends :=
  let a := packedNibble pkNib0 (nibble x 0)
  let b := packedNibble pkNib1 (nibble x 1)
  let c := packedNibble pkNib2 (nibble x 2)
  let d := packedNibble pkNib3 (nibble x 3)
  (a.1 ||| b.1 ||| c.1 ||| d.1, a.2 ||| b.2 ||| c.2 ||| d.2)

def signal (x : V) : Signal :=
  let v := packedEnds x
  ((x,v.1 &&& ~~~v.2),v)

lemma signal_tag (x : V) : (signal x).1 = packedTag x := rfl

lemma ends_bits (x : V) (i : Fin 54) :
    (packedEnds x).1.getLsbD i.val = x.getLsbD (cutUV i).1.val ∧
    (packedEnds x).2.getLsbD i.val = x.getLsbD (cutUV i).2.val := by
  simp only [packedEnds,pkNib0_ok,pkNib1_ok,pkNib2_ok,pkNib3_ok]
  exact ⟨expand_source x i,expand_destination x i⟩

def addSignal (isAnd : Bool) (x y : Signal) : Signal :=
  let combine := fun {n : Nat} (a b : BitVec n) => if isAnd then a &&& b else a ||| b
  let z := combine x.1.1 y.1.1
  let p := combine x.2.1 y.2.1
  let q := combine x.2.2 y.2.2
  ((z,p &&& ~~~q),p,q)

lemma ends_and (x y : V) : packedEnds (x &&& y) =
    ((packedEnds x).1 &&& (packedEnds y).1, (packedEnds x).2 &&& (packedEnds y).2) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
  · exact ((ends_bits _ ⟨k,hk⟩).1.trans BitVec.getLsbD_and).trans
      ((congrArg₂ Bool.and (ends_bits x ⟨k,hk⟩).1.symm (ends_bits y ⟨k,hk⟩).1.symm).trans BitVec.getLsbD_and.symm)
  · exact ((ends_bits _ ⟨k,hk⟩).2.trans BitVec.getLsbD_and).trans
      ((congrArg₂ Bool.and (ends_bits x ⟨k,hk⟩).2.symm (ends_bits y ⟨k,hk⟩).2.symm).trans BitVec.getLsbD_and.symm)

lemma ends_or (x y : V) : packedEnds (x ||| y) =
    ((packedEnds x).1 ||| (packedEnds y).1, (packedEnds x).2 ||| (packedEnds y).2) := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk
  · exact ((ends_bits _ ⟨k,hk⟩).1.trans BitVec.getLsbD_or).trans
      ((congrArg₂ Bool.or (ends_bits x ⟨k,hk⟩).1.symm (ends_bits y ⟨k,hk⟩).1.symm).trans BitVec.getLsbD_or.symm)
  · exact ((ends_bits _ ⟨k,hk⟩).2.trans BitVec.getLsbD_or).trans
      ((congrArg₂ Bool.or (ends_bits x ⟨k,hk⟩).2.symm (ends_bits y ⟨k,hk⟩).2.symm).trans BitVec.getLsbD_or.symm)

lemma and_tag (x y : V) : (addSignal true (signal x) (signal y)).1 = packedTag (x &&& y) := by
  rw [← signal_tag]; simp only [addSignal,signal,ends_and]; rfl
lemma or_tag (x y : V) : (addSignal false (signal x) (signal y)).1 = packedTag (x ||| y) := by
  rw [← signal_tag]; simp only [addSignal,signal,ends_or]; rfl

def endBranches (n : ℕ) (xs : List Signal) : List (List Tagged × Coverage) :=
  (pairs xs).flatMap fun (x,y,rs) =>
    let r := rs.map Prod.fst
    let d := coverCount (r.map Prod.snd)
    [addSignal true x y, addSignal false x y].flatMap fun found =>
      let wz := found.1
      let z := wz.1
      if z == 0 || z == BitVec.allOnes 16 || xs.any (fun w => z == w.1.1) then [] else
      let c := d.1 ||| wz.2
      let t := wz :: r
      let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
      (if ok t.length c then [(t,coverAdd wz.2 d)] else []) ++
      (if ok (t.length+1) (c ||| x.1.2) then [(wz :: x.1 :: r, coverAdd wz.2 (coverAdd x.1.2 d))] else []) ++
      (if ok (t.length+1) (c ||| y.1.2) then [(wz :: y.1 :: r, coverAdd wz.2 (coverAdd y.1.2 d))] else []) ++
      (if ok (t.length+2) (c ||| x.1.2 ||| y.1.2) then
        [(wz :: x.1 :: y.1 :: r, coverAdd wz.2 (coverAdd x.1.2 (coverAdd y.1.2 d)))] else [])

lemma endBranches_eq (n : ℕ) (xs : List V) :
    endBranches n (xs.map signal) = sharedBranches n (xs.map packedTag) := by
  simp only [endBranches,sharedBranches,pairs_map,List.flatMap_map]
  apply congrArg (fun f => (pairs xs).flatMap f)
  funext e
  obtain ⟨x,y,r⟩ := e
  simp only [Function.comp_def,List.map_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,and_tag,or_tag,signal_tag,List.any_map]
  rfl

def endRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 => !terminal xs && (endBranches (k+1) (xs.map signal)).all (sharedReject (k+1))

lemma endRow_eq (n i : ℕ) : endRow n i = certRow n i := by
  rw [← sharedRow_eq]
  rcases n with _ | (_ | k) <;> simp only [endRow,sharedRow,endBranches_eq]

def endBlock (n start count : ℕ) := (List.range count).all (fun j => endRow n (start+j))

lemma endChunk {n start count : ℕ} (h : endBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock,endBlock,endRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual


namespace PEqualNP.Outside.L_clb_146.Residual

def pairStep (n : ℕ) (xs : List Signal) (x y : Signal) (rs : List Signal) : Bool :=
  let r := rs.map Prod.fst
  let d := coverCount (r.map Prod.snd)
  let l := rs.length + 1
  let chk := fun (wz : Tagged) =>
    if wz.1 == 0 || wz.1 == BitVec.allOnes 16 || xs.any (fun w => wz.1 == w.1.1) then true else
    let c := d.1 ||| wz.2
    let ok := fun (l : ℕ) (mask : Cut) => l ≤ n+2 && mask == BitVec.allOnes 54
    (!ok l c || sharedReject n (wz::r, coverAdd wz.2 d)) &&
    (!ok (l+1) (c ||| x.1.2) || sharedReject n (wz::x.1::r, coverAdd wz.2 (coverAdd x.1.2 d))) &&
    (!ok (l+1) (c ||| y.1.2) || sharedReject n (wz::y.1::r, coverAdd wz.2 (coverAdd y.1.2 d))) &&
    (!ok (l+2) (c ||| x.1.2 ||| y.1.2) ||
      sharedReject n (wz::x.1::y.1::r,coverAdd wz.2 (coverAdd x.1.2 (coverAdd y.1.2 d))))
  chk (addSignal true x y).1 && chk (addSignal false x y).1

lemma ifAll {α} (p : α → Bool) (b : Bool) (x : α) :
    (if b then [x] else []).all p = (!b || p x) := by cases b <;> simp

lemma stream_eq (n : ℕ) (xs : List Signal) :
    ((pairs xs).all fun (x,y,r) => pairStep n xs x y r) =
    (endBranches n xs).all (sharedReject n) := by
  simp only [endBranches,List.all_flatMap]
  apply congrArg (fun f => (pairs xs).all f)
  funext t
  obtain ⟨x,y,r⟩ := t
  simp only [pairStep,List.all_cons,List.all_nil,Bool.and_true,List.length_cons,List.length_map]
  split <;> split <;>
    simp only [List.all_nil,List.all_append,ifAll,Bool.true_and,Bool.and_true,
      List.length_cons,List.length_map]

def streamRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 =>
      let v := xs.map signal
      !terminal xs && (pairs v).all fun (x,y,r) => pairStep (k+1) v x y r

lemma streamRow_eq (n i : ℕ) : streamRow n i = certRow n i := by
  rw [← endRow_eq]
  rcases n with _ | (_ | k) <;> simp only [streamRow,endRow,stream_eq]

def streamBlock (n start count : ℕ) := (List.range count).all (fun j => streamRow n (start+j))

lemma streamChunk {n start count : ℕ} (h : streamBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock,streamBlock,streamRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual


namespace PEqualNP.Outside.L_clb_146.Residual.Raw

abbrev Wd := V
abbrev C := Nat
abbrev Wire := Wd × C × C × C
abbrev Wire.word (w : Wire) := w.1
abbrev Wire.src (w : Wire) := w.2.1
abbrev Wire.dst (w : Wire) := w.2.2.1
abbrev Wire.cut (w : Wire) := w.2.2.2

def full : C := 18014398509481983
def low : C := 1073741823
def high : C := 18014397435740160
def mkWire (w : Wd) : Wire :=
  let e := packedEnds w
  ⟨w,e.1.toNat,e.2.toNat,(e.1 &&& ~~~e.2).toNat⟩

def rawMixed (a : C) := (a &&& low != 0) && (a &&& high != 0)

def rawOne (p q : C) : Bool :=
  ((p &&& 31 != 0) && (q &&& 70644695826432 != 0)) ||
  ((p &&& 992 != 0) && (q &&& 141289391652864 != 0)) ||
  ((p &&& 31744 != 0) && (q &&& 282578783305728 != 0)) ||
  ((p &&& 1015808 != 0) && (q &&& 1130315133222912 != 0)) ||
  ((p &&& 32505856 != 0) && (q &&& 2260630266445824 != 0)) ||
  ((p &&& 273804165120 != 0) && (q &&& 69273666 != 0)) ||
  ((p &&& 1040187392 != 0) && (q &&& 4521260532891648 != 0)) ||
  ((p &&& 70093866270720 != 0) && (q &&& 138547332 != 0)) ||
  ((p &&& 17944029765304320 != 0) && (q &&& 277094664 != 0))

def rawClique : ℕ → List C → Bool
  | 0,_ => true
  | 1,ps => !ps.isEmpty
  | k+2,ps => (k+2 ≤ ps.length) && (suffixes ps).any (fun (p,r) =>
      rawClique (k+1) (r.filter fun q => rawOne p q || rawOne q p))

def rawCover : List Wire → C × C
  | [] => (0,0)
  | w::ws =>
    let (u,d) := rawCover ws
    (u ||| w.cut,(u &&& w.cut) ||| d)

def rawFew (room : Nat) (undup : C) (ws : List Wire) : Bool :=
  if room == 0 then ws.any (fun w => rawMixed (w.cut &&& undup))
  else rawClique (room+1) (ws.filterMap fun w =>
    let h := w.cut &&& undup
    if rawMixed h then some h else none)

def reject (k room : Nat) (ws : List Wire) (dup : C) : Bool :=
  rawFew room (full ^^^ dup) ws ||
    match k with
    | 0 => !terminal (ws.map Wire.word)
    | 1 => !(terminal (ws.map Wire.word) || leafGate (ws.map Wire.word))
    | n+2 => compactHit (n+2) (ws.map Wire.word)

def checkPair (k l : Nat) (ws : List Wire) (x y : Wire) (r : List Wire) : Bool :=
  let (u,d) := rawCover r
  let check := fun (z : Wd) (src dst : C) =>
    if z == 0 || z == BitVec.allOnes 16 || ws.any (fun w => w.word == z) then true else
    let cz := src &&& (full ^^^ dst)
    let wz : Wire := ⟨z,src,dst,cz⟩
    let c := u ||| cz
    let twice := d ||| (u &&& cz)
    ((c != full) || reject k (k+2-l) (wz::r) twice) &&
    ((k+2 < l+1) || (
      ((c ||| x.cut != full) || reject k (k+1-l) (wz::x::r) (twice ||| (c &&& x.cut))) &&
      ((c ||| y.cut != full) || reject k (k+1-l) (wz::y::r) (twice ||| (c &&& y.cut))) &&
      ((k+2 < l+2) || (c ||| x.cut ||| y.cut != full) ||
        reject k (k-l) (wz::x::y::r) (twice ||| (c &&& (x.cut ||| y.cut)) ||| (x.cut &&& y.cut)))))
  check (x.word &&& y.word) (x.src &&& y.src) (x.dst &&& y.dst) &&
  check (x.word ||| y.word) (x.src ||| y.src) (x.dst ||| y.dst)

def row (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 =>
      let v := xs.map mkWire
      !terminal xs && (pairs v).all fun (x,y,r) => checkPair (k+1) (xs.length-1) v x y r

def block (n start count : ℕ) := (List.range count).all (fun j => row n (start+j))

end PEqualNP.Outside.L_clb_146.Residual.Raw


namespace PEqualNP.Outside.L_clb_146.Residual.Raw

def fromSignal (s : Signal) : Wire := ⟨s.1.1,s.2.1.toNat,s.2.2.toNat,s.1.2.toNat⟩

lemma from_signal (x : V) : fromSignal (signal x) = mkWire x := rfl

lemma cut_eq (p q : Cut) : (p.toNat == q.toNat) = (p == q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

lemma cut_ne (p q : Cut) : (p.toNat != q.toNat) = (p != q) :=
  congrArg Bool.not (cut_eq p q)

lemma cut_not (p : Cut) : full ^^^ p.toNat = (~~~p).toNat := by
  have h : (BitVec.allOnes 54 ^^^ p) = ~~~p := BitVec.allOnes_xor
  rw [← h,BitVec.toNat_xor]
  rfl

lemma mixed_eq (p : Cut) : rawMixed p.toNat = mixedCheck p := by
  unfold rawMixed mixedCheck
  exact congrArg₂ Bool.and
    (cut_ne (p &&& PEqualNP.Outside.L_clb_146.Residual.low) 0)
    (cut_ne (p &&& PEqualNP.Outside.L_clb_146.Residual.high) 0)

lemma one_eq (p q : Cut) : rawOne p.toNat q.toNat = expandedOne p q := by
  have f (a b : Cut) : ((a.toNat &&& b.toNat) != 0) = (a &&& b != 0) :=
    cut_ne (a &&& b) 0
  have z (v : Cut) : ((v &&& 0) != 0) = false := by
    rw [show v &&& (0 : Cut) = 0 from BitVec.and_zero]; decide
  unfold rawOne expandedOne
  simp only [z, Bool.false_and,
    Bool.false_or, Bool.or_false,Bool.or_assoc]
  repeat' first | apply congrArg₂ Bool.or | apply congrArg₂ Bool.and | apply f | rfl

lemma suffixes_map_raw {α β : Type} (f : α → β) (xs : List α) :
    suffixes (xs.map f) = (suffixes xs).map (fun (p,r) => (f p,r.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,suffixes,ih]

lemma clique_eq : ∀ n (ps : List Cut), rawClique n (ps.map BitVec.toNat) = packedClique n ps
  | 0,ps => rfl
  | 1,ps => by simp only [rawClique,packedClique,List.isEmpty_map]
  | n+2,ps => by
    simp only [rawClique,packedClique,List.length_map,suffixes_map_raw,List.any_map]
    congr 1
    apply congrArg (fun f => (suffixes ps).any f)
    funext t
    obtain ⟨p,r⟩ := t
    change rawClique (n+1) ((r.map BitVec.toNat).filter _) = _
    rw [List.filter_map]
    simp only [Function.comp_def,one_eq,clique_eq (n+1)]
    rfl

def toTagged (w : Wire) : Tagged := (w.word,BitVec.ofNat 54 w.cut)

lemma few_eq (k room : ℕ) (cs : List Cut) (dup : Cut)
    (budget : cs.length + room = k+2) :
    (if room == 0 then cs.any (fun c => rawMixed (c.toNat &&& (full ^^^ dup.toNat)))
     else rawClique (room+1) (cs.filterMap fun c =>
       let m := c.toNat &&& (full ^^^ dup.toNat)
       if rawMixed m then some m else none)) = sharedFew k cs dup := by
  have h (c : Cut) : c.toNat &&& (full ^^^ dup.toNat) = (c &&& ~~~dup).toNat := by rw [cut_not]; rfl
  simp only [h,mixed_eq,sharedFew]
  rw [if_neg (by omega : ¬ k+2 < cs.length)]
  by_cases zero : room = 0
  · subst room
    simp_all
  · rw [if_neg (by simpa : ¬ (room == 0) = true),if_neg (by omega : ¬ k+2 = cs.length)]
    rw [show k+2-cs.length+1 = room+1 by omega,← clique_eq]
    congr 1
    clear budget
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.filterMap_cons,List.map_cons,List.filter_cons]
      split <;> simp_all

lemma from_cover (ws : List Signal) :
    rawCover (ws.map fromSignal) =
    ((coverCount (ws.map (fun w => w.1.2))).1.toNat,
     (coverCount (ws.map (fun w => w.1.2))).2.toNat) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,rawCover,coverCount,coverAdd,ih,fromSignal,
      BitVec.toNat_or,BitVec.toNat_and,Nat.or_comm,Nat.and_comm]

lemma from_reject (k room : Nat) (ws : List Signal) (u dup : Cut)
    (budget : ws.length+room=k+2) :
    reject k room (ws.map fromSignal) dup.toNat = sharedReject k (ws.map Prod.fst,(u,dup)) := by
  have eq := few_eq k room (ws.map (fun w => w.1.2)) dup (by simpa using budget)
  have f : rawFew room (full ^^^ dup.toNat) (ws.map fromSignal) =
      sharedFew k ((ws.map Prod.fst).map Prod.snd) dup := by
    simp only [rawFew,List.any_map,List.filterMap_map,List.map_map,Function.comp_def,fromSignal] at eq ⊢
    convert eq using 3 <;> first | rfl | apply List.filterMap_congr; intros; rfl
  unfold reject sharedReject
  rw [f]
  have words : (ws.map fromSignal).map Wire.word = (ws.map Prod.fst).map Prod.fst := by
    simp only [List.map_map]; rfl
  rcases k with _ | (_ | k) <;> simp only [words]

lemma oneMore (c a u d : Cut) :
    (d ||| (u &&& c)) ||| ((u ||| c) &&& a) = (coverAdd c (coverAdd a (u,d))).2 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [coverAdd,BitVec.getElem_and,BitVec.getElem_or]
  cases c[i] <;> cases a[i] <;> cases u[i] <;> cases d[i] <;> rfl

lemma twoMore (c a b u d : Cut) :
    (d ||| (u &&& c)) ||| ((u ||| c) &&& (a ||| b)) ||| (a &&& b) =
      (coverAdd c (coverAdd a (coverAdd b (u,d)))).2 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [coverAdd,BitVec.getElem_and,BitVec.getElem_or]
  cases c[i] <;> cases a[i] <;> cases b[i] <;> cases u[i] <;> cases d[i] <;> rfl

end PEqualNP.Outside.L_clb_146.Residual.Raw


namespace PEqualNP.Outside.L_clb_146.Residual.Raw

def dataGate (k l : Nat) (ws : List Wire) (x y : Wire) (r : List Wire)
    (z : Wire) (u d : Nat) : Bool :=
  if z.word == 0 || z.word == BitVec.allOnes 16 || ws.any (fun w => z.word == w.word) then true else
  let c := u ||| z.cut
  let twice := d ||| (u &&& z.cut)
  if k+2 < l then true else
  ((c != full) || reject k (k+2-l) (z::r) twice) &&
  ((k+2 < l+1) || (
    ((c ||| x.cut != full) || reject k (k+1-l) (z::x::r) (twice ||| (c &&& x.cut))) &&
    ((c ||| y.cut != full) || reject k (k+1-l) (z::y::r) (twice ||| (c &&& y.cut))) &&
    ((k+2 < l+2) || (c ||| x.cut ||| y.cut != full) ||
      reject k (k-l) (z::x::y::r) (twice ||| (c &&& (x.cut ||| y.cut)) ||| (x.cut &&& y.cut)))))

def standardGate (k : Nat) (ws : List Signal) (x y : Signal) (r : List Signal)
    (z : Signal) (u d : Cut) : Bool :=
  let l := r.length+1
  let p := z.1
  let rest := r.map Prod.fst
  let old := (u,d)
  if p.1 == 0 || p.1 == BitVec.allOnes 16 || ws.any (fun w => p.1 == w.1.1) then true else
  let c := u ||| p.2
  let ok := fun (m : ℕ) (cut : Cut) => m ≤ k+2 && cut == BitVec.allOnes 54
  (!ok l c || sharedReject k (p::rest, coverAdd p.2 old)) &&
  (!ok (l+1) (c ||| x.1.2) || sharedReject k (p::x.1::rest,coverAdd p.2 (coverAdd x.1.2 old))) &&
  (!ok (l+1) (c ||| y.1.2) || sharedReject k (p::y.1::rest,coverAdd p.2 (coverAdd y.1.2 old))) &&
  (!ok (l+2) (c ||| x.1.2 ||| y.1.2) || sharedReject k (p::x.1::y.1::rest,
    coverAdd p.2 (coverAdd x.1.2 (coverAdd y.1.2 old))))

lemma plainNot (p : Cut) : (p.toNat != full) = !(p == BitVec.allOnes 54) :=
  cut_ne p (BitVec.allOnes 54)

lemma mergedMore (c a b u d : Cut) :
    (coverAdd c (coverAdd (a ||| b) (u,d))).2 ||| (a &&& b) =
      (coverAdd c (coverAdd a (coverAdd b (u,d)))).2 := by rw [← oneMore,twoMore]

lemma gate_eq (k : Nat) (ws : List Signal) (x y : Signal) (r : List Signal)
    (z : Signal) (u d : Cut) :
    dataGate k (r.length+1) (ws.map fromSignal) (fromSignal x) (fromSignal y)
      (r.map fromSignal) (fromSignal z) u.toNat d.toNat = standardGate k ws x y r z u d := by
  let l := r.length+1
  let c := z.1.2
  let twice := d ||| (u &&& c)
  have b0 := from_reject k (k+2-l) (z::r) (u ||| c) twice
  have b1 := from_reject k (k+1-l) (z::x::r) (u ||| c ||| x.1.2) ((coverAdd c (coverAdd x.1.2 (u,d))).2)
  have b2 := from_reject k (k+1-l) (z::y::r) (u ||| c ||| y.1.2) ((coverAdd c (coverAdd y.1.2 (u,d))).2)
  have b3 := from_reject k (k-l) (z::x::y::r) (u ||| c ||| x.1.2 ||| y.1.2)
    ((coverAdd c (coverAdd x.1.2 (coverAdd y.1.2 (u,d)))).2)
  simp only [List.length_cons,List.map_cons] at b0 b1 b2 b3
  unfold dataGate standardGate
  simp only [List.any_map,Function.comp_def]
  dsimp only [fromSignal]
  by_cases guard : (z.1.1 == 0 || z.1.1 == BitVec.allOnes 16 ||
      ws.any (fun w => z.1.1 == w.1.1)) = true
  · simp only [guard,ite_true]
  simp only [guard,ite_false]
  change (if k+2 < l then _ else _) = _
  by_cases h0 : k+2 < l
  · have a : ¬ r.length+1 ≤ k+2 := by dsimp [l] at h0; omega
    have b : ¬ r.length+1+1 ≤ k+2 := by omega
    have e : ¬ r.length+1+2 ≤ k+2 := by omega
    simp only [h0,ite_true,a,b,e,decide_false,Bool.false_and,Bool.not_false,Bool.true_or,Bool.and_true]
    rfl
  have h0' : r.length+1 ≤ k+2 := by dsimp [l] at h0; omega
  specialize b0 (by dsimp [l]; omega)
  have zz : (coverAdd c (u,d)).2 = twice := by dsimp [coverAdd,twice]; ac_rfl
  have wk : (u ||| c) = (coverAdd c (u,d)).1 := BitVec.or_comm ..
  have c1 : (coverAdd c (coverAdd x.1.2 (u,d))).1 = u ||| c ||| x.1.2 := by dsimp [coverAdd]; ac_rfl
  have c2 : (coverAdd c (coverAdd y.1.2 (u,d))).1 = u ||| c ||| y.1.2 := by dsimp [coverAdd]; ac_rfl
  have c3 : (coverAdd c (coverAdd x.1.2 (coverAdd y.1.2 (u,d)))).1 = u ||| c ||| x.1.2 ||| y.1.2 := by
    dsimp [coverAdd]; ac_rfl
  have r0 : (u ||| c,twice) = coverAdd c (u,d) := Prod.ext wk zz.symm
  have r1 : (u ||| c ||| x.1.2,(coverAdd c (coverAdd x.1.2 (u,d))).2) =
      coverAdd c (coverAdd x.1.2 (u,d)) := Prod.ext c1.symm rfl
  have r2 : (u ||| c ||| y.1.2,(coverAdd c (coverAdd y.1.2 (u,d))).2) =
      coverAdd c (coverAdd y.1.2 (u,d)) := Prod.ext c2.symm rfl
  have r3 : (u ||| c ||| x.1.2 ||| y.1.2,(coverAdd c (coverAdd x.1.2 (coverAdd y.1.2 (u,d)))).2) =
      coverAdd c (coverAdd x.1.2 (coverAdd y.1.2 (u,d))) := Prod.ext c3.symm rfl
  rw [r0] at b0
  rw [r1] at b1
  rw [r2] at b2
  rw [r3] at b3
  dsimp only [fromSignal] at b0 b1 b2 b3
  have join (a b : Cut) : a.toNat ||| b.toNat = (a ||| b).toNat := rfl
  have meet (a b : Cut) : a.toNat &&& b.toNat = (a &&& b).toNat := rfl
  simp only [h0,ite_false,h0',decide_true,Bool.true_and,← show z.1.2 = c from rfl,
    join,meet,plainNot] at *
  have hcase (a : Nat) : decide (k+2 < a) = !(decide (a ≤ k+2)) := by by_cases h : a ≤ k+2 <;> simp_all
  by_cases small : l+1 ≤ k+2
  · specialize b1 (by dsimp [l] at *; omega)
    specialize b2 (by dsimp [l] at *; omega)
    by_cases both : l+2 ≤ k+2
    · specialize b3 (by dsimp [l] at *; omega)
      simp only [l] at small both
      simp only [l,twice,c] at b0 b1 b2 b3
      simp only [l,small,both,hcase,decide_true,Bool.true_and,Bool.not_true,Bool.false_or,
        oneMore,twoMore,mergedMore,b0,b1,b2,b3,Bool.false_eq_true,↓reduceIte,Bool.and_assoc,Bool.or_assoc]
    · simp only [l] at small both
      simp only [l,twice,c] at b0 b1 b2
      simp only [l,small,both,hcase,decide_true,decide_false,Bool.true_and,Bool.false_and,
        Bool.not_false,Bool.not_true,Bool.true_or,Bool.false_or,Bool.and_true,oneMore,b0,b1,b2,
        Bool.false_eq_true,↓reduceIte,Bool.and_assoc,Bool.or_assoc]
  · have both : ¬ l+2 ≤ k+2 := by omega
    simp only [l] at small both
    simp only [l,twice,c] at b0
    simp only [l,small,both,hcase,decide_false,Bool.false_and,Bool.not_false,Bool.true_or,Bool.and_true,b0,
      Bool.false_eq_true,↓reduceIte]

def rawMerge (b : Bool) (x y : Wire) : Wire :=
  let src := if b then x.src &&& y.src else x.src ||| y.src
  let dst := if b then x.dst &&& y.dst else x.dst ||| y.dst
  ⟨if b then x.word &&& y.word else x.word ||| y.word,src,dst,src &&& (full ^^^ dst)⟩

lemma merge_eq (b : Bool) (x y : Signal) :
    rawMerge b (fromSignal x) (fromSignal y) = fromSignal (addSignal b x y) := by
  cases b <;> simp only [rawMerge,addSignal,fromSignal,Bool.false_eq_true,↓reduceIte]
  · rw [show x.2.2.toNat ||| y.2.2.toNat = (x.2.2 ||| y.2.2).toNat from rfl,cut_not]; rfl
  · rw [show x.2.2.toNat &&& y.2.2.toNat = (x.2.2 &&& y.2.2).toNat from rfl,cut_not]; rfl

def rawPair (k : Nat) (ws : List Wire) (x y : Wire) (r : List Wire) : Bool :=
  let l := r.length+1
  let (u,d) := rawCover r
  dataGate k l ws x y r (rawMerge true x y) u d &&
    dataGate k l ws x y r (rawMerge false x y) u d

lemma rawPair_eq (k : Nat) (ws : List Signal) (x y : Signal) (r : List Signal) :
    rawPair k (ws.map fromSignal) (fromSignal x) (fromSignal y) (r.map fromSignal) =
      pairStep k ws x y r := by
  simp only [rawPair,List.length_map,from_cover,merge_eq,gate_eq]
  unfold standardGate pairStep
  simp only [List.map_map,Function.comp_def]

def integerRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 =>
      let ws := xs.map mkWire
      !terminal xs && (pairs ws).all fun (x,y,r) => rawPair (k+1) ws x y r

lemma integerRow_eq (n i : ℕ) : integerRow n i = certRow n i := by
  rw [← streamRow_eq]
  rcases n with _ | (_ | k)
  · rfl
  · rfl
  unfold integerRow streamRow
  have mk (xs : List V) : xs.map mkWire = (xs.map signal).map fromSignal := by
    simp only [List.map_map]; rfl
  simp only [mk,pairs_map,List.all_map,Function.comp_def,rawPair_eq]

def integerBlock (n start count : ℕ) := (List.range count).all (fun j => integerRow n (start+j))

lemma integerChunk {n start count : ℕ} (h : integerBlock n start count = true) :
    RowsChecked n start (start+count) := by
  apply checkedChunk
  simpa only [certBlock,integerBlock,integerRow_eq] using h

end PEqualNP.Outside.L_clb_146.Residual.Raw

namespace PEqualNP.Outside.L_clb_146.Residual.Raw
set_option maxRecDepth 16000 in
def hints0 : Array (Array (Array Nat)) := #[]
set_option maxRecDepth 16000 in
def hints1 : Array (Array (Array Nat)) := #[]
set_option maxRecDepth 16000 in
def hints2 : Array (Array (Array Nat)) := #[#[#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0]]]
set_option maxRecDepth 16000 in
def hints3 : Array (Array (Array Nat)) := #[#[#[0x81,0x0,0x0,0x81,0x81,0x81,0x81,0x0,0x0,0x1e0081,0x5a00181,0x1a080181,0x1a0081,0xde0000281,0x140081,0x13000181],#[0x40081,0x40081,0x40081,0x40081,0x40081,0xc0081,0x80081,0xc080181,0xc0081,0x0,0x80081,0xc0081,0xc0081,0x0,0x100081,0x100081],#[0x100081,0x100081,0x100081,0x100081,0x100081,0x100081,0x100081,0x100081,0x0,0x0,0x100081,0x100081,0x100081,0x100081,0x100081,0x100081],#[0x100081,0x100081,0x100081,0x100081,0x100081,0x100081,0x100081,0x140081,0x140081,0x0,0x0,0x140081,0x140081,0x1c0081,0x0,0x180081],#[0x60081,0x180081,0x60081,0xa0081,0x180081,0x180081,0x180081,0x180081,0x0,0x0,0x0,0x0,0x0,0x180081,0x180081,0x180081],#[0x0,0x81,0xe0081,0x1c0081,0x0,0x1c0081,0x1c0081,0x1c0081,0x0,0x0,0x81]]]
set_option maxRecDepth 16000 in
def hints4 : Array (Array (Array Nat)) := #[#[#[0xc07c0181,0xc8840181,0xcc880181,0xd4900181,0xd89c0181,0xe000f00181,0x180081,0x1a0081,0x500081,0x600081,0x700081,0x640081,0xbc7c0105,0x78c00181,0x0,0x80c80105],#[0x94d00133,0x9400bc0181,0x0,0x0,0x0,0x0,0x98d80106,0x0,0x0,0xd0009c0181,0xdcf00106,0x0,0x16a0081,0x0,0xf80081,0x12c0081],#[0x1300081,0x1200081,0x1240081,0x1280081,0x1600081,0x0,0x0,0xc00014a,0x1000014a,0x1400014a,0x1800014a,0x60081,0x60081,0x1800000c001a0381,0x1016001800000381,0x0],#[0x0,0x220081,0x104320110,0x220081,0xf54c26018a,0x114320110,0x118320110,0x0,0xf80081,0x0,0x1c0081,0x11712010a280291,0x10f1a2c01120290,0x3112010f,0x54f63400000281,0x311e0106],#[0x14b4e3400000290,0x1520081,0x0,0x10306280181,0x1c0081,0x200081,0x15600240181,0x40fe280181,0x582cfe000381,0x30442000280281,0x2c34005c2430000381,0x0,0x280081,0x0,0x0,0x280081],#[0x0,0x0,0x162002c0181,0x0,0x0,0x30000000fe0281,0x340000000156000000600681,0x340081,0x34000001620281,0x0,0x122012a0181,0x12b260181,0x12a0081,0x64fa0000000281,0x0,0x1c0081],#[0x200081,0x255e0106,0x13e48280188,0x13e2c680181,0x313e0106,0x6d5e3400000281,0x0,0x82803c0190,0x0,0x0,0x84863c0185,0x0,0x0,0x1660081,0x0,0xaa8c3c01cc],#[0x0,0x1420081,0x0,0x0,0x12e01320181,0x1320081,0x38dc0108,0x38e00106,0x908a3c0188,0x96943c0187,0x200081,0x4d36280187,0x31360106,0x715a0000340281,0x740081,0xe40081],#[0x7a983c0181,0x9c7e3c0188,0x200081,0x513a280181,0x313a0106,0xa2a0000181,0xe800a20181,0x0,0x38ec0110,0x0,0x0,0x38f00106,0xaeac3c0181,0xb2b43c0181,0xbab83c018a,0x3c0081],#[0x3c0081,0x3c0081,0xc6c43c0181,0xcac83c0181,0xbed03c0187,0xced43c0181,0xc2d83c0181,0x410a0110,0x450a0110,0x45020110,0x44000000400281,0x400081,0x0,0x0,0x0,0x4c0081],#[0x40480106,0x0,0x1220081,0x44480106,0x12e0081,0x0,0x444c0106,0x0,0x44500106,0x116a0105,0x590e0110,0x6054010f,0x54010e005d4a0000000491,0x614a0110,0x5c006000580281,0x580081],#[0x0,0x58680106,0x0,0x606c0106,0x16665260181,0x546c0106,0x6c5c680181,0x0,0x0,0x0,0x0,0xc0081,0x740081,0x0,0x0,0x740081],#[0x0,0x0,0x0,0x948c780187,0x0,0x0,0xb4780105,0x8c947c0181,0xbc780105,0xac80010e,0xa00081,0xa00081,0x0,0xa00081,0xa00081,0xb48c014a],#[0x8cbc0106,0x9894a8018a,0xa8949c000000000381,0xb0940106,0xb4940106,0xb8940106,0x0,0xc400940181,0xa00081,0xa00081,0x0,0xb0980108,0x0,0xa00081,0xa40081,0x0],#[0xa00081,0xa40081,0xa00081,0xa00081,0xa00081,0xa00081,0xa00081,0xa40081,0x0,0x0,0x0,0x0,0x0,0x98d00106,0x0,0xa8b0011f],#[0xa8d00106,0xb40081,0xb40081,0xb00081,0xb00081,0xac0081,0x0,0x0,0xc40081,0xb4bc0106,0xb8bc0106,0xb4c00105,0xc8ac0000000281,0xb0d00108,0xd0000000b80401,0xc4d0bc018a]],#[#[0xb0d80108,0x0,0xe40081,0xe80081,0xecdc0108,0xe40081,0xe40081,0x0,0xe40081,0xe40081,0x0,0xe80081,0xe80081,0xec0081,0x0,0xecf00108],#[0x0,0x196a0105,0x0,0x0,0x40081,0x154f40108,0xf55c0106,0x0,0x110fc0110,0x114fc0110,0x118fc0110,0xfd1c0108,0xfc0081,0x10108014a,0x0,0x105100117],#[0x1000081,0x10514014a,0x1040081,0x1040081,0x1040081,0x12c0081,0x1300081,0xc0081,0x120081,0x0,0x140081,0x0,0x19440116,0x0,0x0,0xfc0081],#[0x0,0x0,0x0,0x0,0x4a0081,0x13c0081,0x13c0081,0x0,0x1004e0106,0x105340106,0x100520105,0x105380105,0x1340081,0x1380081,0x1084e0106,0x111340106],#[0x115340106,0xfd3c0108,0x1084a0106,0x10c6a0106,0x1113c0106,0x1153c0106,0x1193c0106,0x0,0x0,0x0,0x0,0x3a0081,0x1400081,0x740081,0x14111600187,0x129400105],#[0x0,0xa00081,0x1400081,0x1400081,0x1440116,0x40081,0x80081,0x1440081,0x1440081,0x14d540110,0x148720106,0x14d580106,0x1486e0106,0x14d5c0106,0x0,0x1500081],#[0x0,0x0,0x0,0x1600081,0x1540081,0x0,0x1580081,0x1555c0108,0x1600081,0x0,0x0,0x0,0x0,0x0,0x0,0x1640081],#[0x0,0x0,0x168011a,0x1401680181,0x1c0081]]]
set_option maxRecDepth 16000 in
def hints5 : Array (Array (Array Nat)) := #[#[#[0x124c6a0060289,0x148b1dc0187,0x32547800a0289,0x4258810020289,0x29c0081,0xa80200101,0x2ec0081,0x0,0x0,0x0,0x0,0x100081,0xc0081,0x80081,0x40081,0x3400000c63ec0281],#[0x100081,0x81,0x81,0x31c0c000d00440288,0x3c013f000000003240381,0x40081,0x40081,0x80081,0xc0081,0x64d2010003c0000400381,0x35c11040ff0000292,0x58044000036c0288,0x140081,0x43c1a00005410028b,0x4480081,0x0],#[0x0,0x0,0x11c46c0181,0x474004800181,0x48d1f0000181,0x491210000181,0x840081,0x8c0081,0x53c2354c0181,0x284a20141,0x0,0xa82f0180190,0x300b00110,0x0,0x0,0x2e81a0101],#[0x2d01a0101,0x0,0x1100081,0x1cc4d138490015e1300388,0x2080081,0x20834f601cc,0x5c04914c4f1cc02d6,0x128581cc54001741480389,0x1380081,0x554be0101,0x7c4f20101,0x844f60101,0x5925602401cc,0x59a7d02801cc,0x1640081,0x865a08e0187],#[0x8e5b08a0188,0x5c08e0106,0xb1741e8000287,0xe40081,0x960081,0x0,0x9a0081,0x1080081,0x1380081,0x1440081,0x18c520920201,0x1500081,0x160650920188,0x0,0x701c34ad28025d,0x72224695a8024d],#[0x1980081,0x1980081,0x1a00081,0x1a00081,0x1980081,0x24c0003c6703e0286,0x1a00081,0x1a40081,0x0,0x1ac0081,0x1ac0081,0x1ac0081,0x1ac0081,0x1440081,0x1380081,0x1bc7123d4cd2c02db],#[0x7e740820181,0x750820106,0xdc0081,0x380780101,0x1d88b068018c,0x0,0x4094000790460287,0x1380081,0x4f1ec0101,0x1400081,0x571f40101,0x3a120000181,0x4e130000181,0x6c0004e0181,0x0,0x25816200000360289],#[0x1380081,0x4f20c0101,0x56170000181,0x60e7a1c1880087b9c0381,0x9406481032000000301,0xaaa501c0187,0xa9278000700241,0x0,0x2840081,0x0,0x9f4fa0807e0211,0xa050a970860211,0x9a26c0101,0x0,0x0,0xa627c0101],#[0xa20860106,0xa407e0106,0x0,0x0,0x0,0x2c80081,0xab2dc090000290,0x0,0xb150eaa08a0211,0xb32d4ab02c0211,0x0,0x740081,0x2bcae0240201,0x0,0xb30240101,0x5beb402c0008a0286],#[0x2e00081,0x0,0x0,0x0,0x2e80081,0x2e60081,0x2ea0081,0x0,0x0,0x0,0xbc2fc0108,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f40081],#[0x3000081,0x3040081,0x0,0x0,0x2f40081,0x2fa0081,0x2f80081,0x0,0x3040081,0x0,0x30a0081,0x0,0x3080081,0x0,0x0,0x0],#[0x3d8003700181,0xf6310010a,0x3d8003140181,0x580081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x740081,0x0,0x400081,0x380081,0x3c0081],#[0x328f63740181,0x386f73780181,0x320f9030c60000286,0x37cf60000181,0x580081,0x340081,0x340081,0x30c00000c83400d044000000481,0x380081,0xe0000ca000003d80481,0xe1000e1800003dc0481,0x388ca0000181,0x390003280181,0x4c0081,0x500081,0x398173280181],#[0x540081,0x3a8183b00181,0x32c00000003800281,0x4c0081,0xe03380181,0x39417000003340281,0x3d80081,0x3c4cf0000381,0x3d80081,0x3b4d1040163c00289,0x40fd34c0181,0x3f8103540187,0x0,0x0,0x0,0x0],#[0x0,0x480081,0x44f900000000d40000381,0xfa00011000d50000381,0x4c0081,0x500081,0x540081,0x0,0x0,0x0,0x440081,0x480081,0x4c0081,0x54e03640181,0x4c0081,0x3601538c0181]],#[#[0x500081,0x368000540181,0x5cee0000181,0x0,0x0,0x3d800380003740281,0x5c0081,0x3b0eb0600181,0x5c0081,0x60eb3a80181,0xdb3b400064fd0000301,0x3cc003bc0181,0x3d80081,0x0,0x0,0x0],#[0x0,0x1114ba000700241,0x101438010f,0x680081,0x0,0x0,0x0,0x0,0x0,0x1024140108,0x40d1042c0181,0x10c00103000004400481,0x6d024240181,0x4150e4180188,0x41c0081,0x6c0081],#[0x6c0081,0x440004300042c0281,0x64440105,0x0,0x0,0x0,0x0,0x5cb3787001c3,0x0,0x11444c0141,0x740081,0x0,0x0,0x0,0x5940081,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4581e59d150000288,0x12247c0117,0x121000004880281,0x4940081,0x4980081,0xac0081,0x0,0x0,0x2760081],#[0x4c00081,0x2720081,0x4c40081,0x27a0081,0x0,0x2c20081,0x4c9730720181,0x4c80081,0x4cc0081,0x64b00116,0x13a0220110,0x4c80081,0x0,0x8c0081,0x1345080181,0x510004d80181],#[0x514004d40281,0x12507c0101,0x1260800101,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x4f13f0800191,0x0,0x51c0081,0x5240081],#[0x14108d185100221,0x0,0x5280081,0x5280081,0x5280081,0x5280081,0x0,0x0,0x0,0x0,0x0,0x15351024538020f,0x940081,0x14904c0101,0x1575500181,0x5560081],#[0x5540081,0x5580081,0x12c81c0101,0xad8260101,0x15a02a0101,0x0,0x0,0x57c0081,0x0,0x0,0x0,0x0,0x0,0x0,0x5840081,0x5880081],#[0x1630900106,0x2ca0081,0x900081,0x1680900108,0x0,0x760081,0x0,0x940081,0x0,0x0,0x0,0x0,0x0,0x0,0x5a80081,0x940081],#[0x980081,0x940081,0x980081,0x956b0000181,0x996d0000181,0x0,0x0,0x1440081,0x0,0x0,0x1380081,0x1380081,0x2a0b40009c000aa0381,0xa0000002e0a62a00003ca,0x4aa2e000004a202c2,0x4780081],#[0xc91f0f60190,0x310cc014a,0xc40081,0xc9210d40190,0x1261d60110,0xe40081,0x4347f218ec004771e8000490,0x55f2c5620190,0x158562010f,0x0,0x129cae000000281,0x4ae0081,0x440e80110,0x450ce0110,0xd246456005660281,0x47463198000025c000ec0490],#[0x462002a8001211a800000f00491,0x1543d000004620291,0x3e000000000045600000562ac0681,0x12e0081,0x0,0xfc001540046e0281,0xec000003d0ce000d60026000000490000681,0xf000000000f43e00000000002b0369000012800000000d20981,0x1984b12e0190,0x13a0081,0x4b1a00106,0x0,0x17a0081,0x1820081,0x1780081,0x311ea0106],#[0xc87cce40188,0xc31e4d1a0200000421bc04cf,0xf8711603d53a0286,0x72144011a,0x3120a0105,0x212324ec0181,0x202003188d36e0286,0x15435800004660291,0xda000005546a0281,0x5660000000158000000000000000402b40690,0x57a0081,0x104000000057e0281,0x15ed82014a,0x5860081,0x1005758a0190,0x100580000058e0281],#[0x1080081,0xc6329249910c0291,0x12c0081,0x11c0000049114000005526800000000000681,0x46000001580000000154000004a000ae1200881,0x12c0081,0x1140081,0x46592014a,0x13000000470000281,0x26d2f91c01cc,0x1212fabc01ca,0x12c0081,0x1340081,0x1360081,0x0,0x1c0511360181],#[0x0,0x1380081,0x1380081,0x0,0x1440081,0x5a2000000000048000001480481,0x1440081,0x0,0x0,0x0,0x12c0081,0x1440081,0x1500081,0x4832290c0190,0x0,0x271318000181],#[0x0,0x275308000181,0x0,0x0,0x2e40081,0x5960081,0x279328000181,0x9e4ce0181,0x4ca002c00181,0x1ac0081,0x1e80081,0x27d3c9ec01cc,0x1ac0081,0x4417c0106,0x451800106,0x1856780000000001180381]],#[#[0x506a01880011c0281,0x120002c4635060288,0x1cc0081,0x32c8a0110,0x32c8e010f,0x4c60081,0x4c20081,0x4ca0081,0x4ca0081,0x2840081,0x0,0x554720106,0x154645060188,0x32c920110,0xba4ce0281,0x5616000000005a20581],#[0x2c965800000000281,0x2cd67994001580281,0x13a0081,0x1780081,0x168660005c0de000000028800000000000681,0x170b40005d0006c000389b40016c0781,0x6613a0108,0x0,0x709460108,0x5e17a0110,0x17a0081,0x1980081,0x331ea0106,0x1f2355000181,0x2067931c6f34a0281,0x5d1707153e0287],#[0x3a17c0106,0x51342d16620ec02a4,0x51a6350e3c512029c,0x1903d5120181,0x2d5169943e0000286,0x5ae0081,0x0,0x5b60081,0x1015c8015d994029b,0x4d7349880191,0x0,0x0,0x0,0x1ac0081,0x12c0081,0x12c0081],#[0x190a3180491880286,0x190612d800194631280386,0x12c0081,0x4c1880106,0x1340081,0x0,0x0,0x1cc0081,0x12c0081,0x1440081,0x12c0081,0x1340081,0x511500105,0x644d60110,0x644da010f,0x1980081],#[0xc923067326028e,0x1980081,0x1980081,0x52a0081,0x1980081,0x1ae0081,0x1a00081,0x1a00081,0x0,0x0,0x8f19c010e,0x681a20110,0x1a20081,0x1ae0081,0x709ca0108,0x0],#[0x0,0x0,0x1b80081,0x1980081,0x1c00081,0x1c00081,0x1980081,0x8f1a80105,0x901a80105,0x2ec0081,0x4040081,0x1ac0081,0x7e2f0014a,0x7f408014a,0x40c863820181,0x21c0081],#[0x1ac0081,0x0,0x0,0x0,0x0,0x332cc0000181,0x1ac0081,0x12c0081,0x12c0081,0x1440081,0x1440081,0x12c0081,0x1440081,0x12c0081,0x1440081,0x334e3a1401ca],#[0x0,0x2f40081,0x0,0x0,0x1980081,0x1ac0081,0x0,0x2f80081,0x5c20081,0x1b40081,0x6d5be0106,0x1980081,0x6c9420108,0x12c0081,0x1980081,0x0],#[0x7014e0108,0x1c00081,0x12c0081,0x0,0x0,0x1b80081,0x1c00081,0xcf2346f3be02ca,0x1c00081,0x152d320181,0x1c4000000054a0281,0x1c00081,0x22a0081,0x1c80081,0x0,0x22a0081],#[0x0,0x1c00081,0x1cc0081,0x1bcd0252003c202ca,0x7154e0106,0x1cc0081,0x1c00081,0x1c00081,0x1c00081,0x1c80081,0x4967449a0190,0x221041d80188,0x0,0x0,0x2dc0081,0x1460081],#[0x0,0x1d000000750e60000070a9000000000000681,0x709460108,0x1c20081,0x331820106,0x18716574000d00289,0xd464d140188,0xd864d180181,0x0,0x1c20081,0x8f1e00106,0x234001e4d434e0288,0x23800354793560286,0x8f1e40106,0x0,0xbe0081],#[0xbe0081,0xed40cfb3f9ec02a7,0xf47c4fe0188,0x7e2fc0108,0x7f4140108,0x15a9015b9f40291,0x4e73890c7b000028b,0x0,0x0,0x2280081,0x1e87c124a61ec0287,0x12c0081,0x4c1ec0106,0x1340081,0x2280081,0x12c0081],#[0x12c0081,0x1380081,0x1440081,0x14c0081,0x7f418010e,0x41c0081,0x7f4200110,0x1980081,0x1980081,0x1980081,0x0,0x7f424014a,0x4280081,0x0,0x0,0x51e005260181],#[0x149d220181,0x3000081,0x5260081,0x2e117800000000281,0x0,0x35ad60000181,0x0,0x45c0081,0x5b20081,0x0,0x248001e4d735e0288,0x3040081,0x0,0x0,0x5ba0081,0x3bada0000181],#[0x1ac0081,0x0,0x0,0x0,0x0,0x0,0x0,0x1b00081,0x0,0x1b20081,0x1c00081,0x1cc0081,0x0,0x3080081,0x2008f152018a,0x8f2040106],#[0x4480081,0x29cc580000000c4bda0381,0x312dc0000181,0x376dd2140181,0x42c86376018a,0x21c0081,0x316df0000181,0x4ea834ee430000288,0x0,0x912000108,0x124822a08420c0289,0x12c0081,0x4c20c0106,0x1340081,0x912040106,0x1440081]],#[#[0x14c0081,0x32ae02140190,0x2190c32a018e,0x21c0081,0x32ee22140181,0x33ae42140190,0x1980081,0x0,0x362e52140181,0x0,0x5420081,0x366e62140190,0x0,0x3a6e80000181,0x2140081,0x85546014a],#[0x3aaea0000181,0x3b2eb0000181,0x1ac0081,0x0,0x0,0x5a60081,0x2140081,0x5a60081,0x1c00081,0x1cc0081,0x200943b4003220281,0x1c20081,0x1ce0081,0x1ca0081,0x1ce0081,0x0],#[0x884340110,0x4380081,0x1c20081,0x2240081,0x2208b43c0192,0x1c20081,0x1c20081,0x1c20081,0x2280081,0x1c20081,0x8f230010f,0x8d23c014a,0x8f2380108,0x3cef123401cc,0x8d2460110,0x3caf42360181],#[0x3d6f5230018a,0x3daf60000181,0x440003da0181,0x0,0x3e2f82480181,0x2340000094800003f6f90000481,0x3e88e252003fa028c,0x96a3400402fb0000481,0x24c8c3f0003f20281,0x0,0x8f2480106,0x8f24c0105,0x9024c0105,0x8f2500106,0x8f2540106,0x3fc94a50923fe0287],#[0x8f2580106,0x912580106,0x3add20105,0x1660081,0x2e44573800a90000386,0x0,0x0,0x26498476019f,0x15755e0110,0x15855e0110,0x4a60081,0x2609a0000025c0281,0x9b25c0110,0x994820110,0x4d2a02700181,0x2780081],#[0x0,0x0,0x2700081,0x2740081,0x2780081,0x2780081,0x2840081,0x0,0x0,0x0,0x0,0x268a32800188,0x9b2800106,0x0,0x2840081,0x0],#[0x2840081,0x260a350a0191,0xa34d20110,0x51e0081,0x0,0x0,0xa44960110,0x0,0x4de0081,0x260a64fa0190,0x298994e20181,0x51e0081,0x29c004480181,0x264a84ea0188,0xa172aa40181,0x2ac002a8002b8ad000002b00491],#[0xaf2a80110,0x2b55cacc0188,0x2c00081,0x2c8002c00181,0x2c4002d8002b8b30000488,0xaf2c40106,0x2d40050eac2d95c800000000491,0x5220081,0x2dc0081,0xb72e00106,0xb85220181,0xba2ea0110,0x2ea0081,0x0,0x2e40081,0xb92e80181],#[0x0,0x0,0x0,0x2f40081,0x2f80081,0xbb2f0bc89c0295,0x0,0x0,0x0,0x3020081,0x0,0x0,0x0,0x0,0x3000081,0x3040081],#[0x302003000181,0x0,0x3080081,0xd433cc331802ca,0xf13180105,0xf23180105,0x0,0x374f632c0187,0xcc3d8010f,0xcd3740108,0x3d8ce374018c,0xc93d40108,0x328cc38c019c,0x358e53280181,0x360cd3280190,0x32ce1b9c018e],#[0xe8364010e,0xe9338010e,0xf63ac0105,0x3680081,0x334e03300181,0x334e33300190,0x3d80081,0x3e4d033c01ca,0x0,0x36c0034cef34402be,0xf13500106,0xf334c0106,0xf63580106,0xf835c0106,0xd83740108,0x3d8d9374018c],#[0x3680081,0x358d8380019c,0xd8394d60000291,0xdf00112000dc3d80381,0xf336c0108,0xf436c0108,0x3d8e2374018a,0xe33740108,0x374f6390019e,0xe53740108,0x374f63980187,0xe73780108,0x3a00081,0x3a40081,0xf63a80105,0xe0394e30000290],#[0xe7000e23840281,0xe8390010e,0xe9398010e,0xf63b00105,0x3b80081,0x3b80081,0x3d80081,0x3f4f03bc0188,0x0,0x3d80081,0x3dc0081,0x0,0x0,0xf13e40106,0xf13ec0105,0xf23ec0105],#[0xfc3d40108,0xf33f40108,0x3f8fa000ff3e00286,0xf34000108,0xf44000108,0x10e40906404048e,0x0,0x41c0081,0x421024040181,0x4280081,0x4de0081,0x10d4100108,0x1084140108,0x1094140108,0x4280081,0x106425080000290],#[0x10a41c0110,0x4380081,0x10d43c0108,0xa972c440181,0xbc0081,0x1644540108,0x0,0x0,0x0,0x0,0x0,0x0,0x45c0081,0x45c0081,0x0,0x0],#[0x4980081,0x2749c0141,0x4a40081,0x294a80117,0x4ac0081,0x0,0x5502a4b00196,0x2c5560116,0x0,0x49c004b12c8b402c2,0x12b49c014a,0x12c4a5570000281,0x12c001584ac0281,0x1184bc0110,0x0,0x0]],#[#[0x27f382760181,0x0,0x0,0x0,0x4c80081,0x4c80081,0x4b40081,0x1334b4014a,0x1194bc0110,0x4b80081,0x4c00081,0x4c40081,0x12e4c80181,0x4c80081,0x0,0x2860081],#[0x4c80081,0x0,0x0,0x4c80081,0x4cc0081,0x11a4bc0110,0x4c80081,0x12f46c0108,0x505314d40190,0x1365040110,0x4f1394c00181,0x4c80081,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x13b4f40110,0x0,0x0,0x12f4700108,0x4cc0081,0x0,0x1355100117,0x4753e4e00188,0x0,0x0,0x4dc0081],#[0x4780081,0x0,0x4e53f47c019a,0x0,0x0,0x0,0x44e0081,0x0,0xbc0081,0x2960081,0xc00081,0x0,0x0,0x0,0x1204e00106,0x4e54048401ca],#[0x0,0x0,0x0,0x1224e40106,0x1234e40106,0x1244e40106,0x0,0x0,0x0,0x1204e80105,0x1224ec0105,0x1404f00110,0x0,0x0,0x0,0x5240081],#[0x465455040192,0x505464680188,0x12f5040108,0x51c0081,0x5200081,0x5240081,0x5240081,0x439320105,0x1334a5803b8000289,0x5ad280105,0x1db4b1d20188,0x0,0x14a5844f8ee0281,0x52c779d20181,0x5280081,0x5280081],#[0x5280081,0x0,0x88d2c014a,0x14b22e0106,0x14c538000f36314a030b,0x16f4c53c0189,0x5280081,0x0,0x0,0x7e5340141,0x5400081,0x1fe0081,0x544868000181,0x14c54c0106,0x1272ec0105,0xbc5340141],#[0x14d2fc0108,0x5340081,0x0,0x0,0x0,0x0,0x0,0x0,0x4780081,0x0,0x0,0x0,0x0,0x5400081,0xca5440102,0x0],#[0x0,0x53800549185a00286,0x0,0x0,0x0,0x5ac0081,0x0,0x0,0x5400081,0x5400081,0x5400081,0x5400081,0x5b00081,0x0,0xdd5440102,0xe05440102],#[0x5480081,0x0,0x15254c0108,0x3d80081,0x158550014a,0x5540081,0x0,0x0,0x0,0x0,0x0,0x1595900110,0x2ca0081,0x5940081,0x15b5980110,0x5655d59c0192],#[0x5780081,0x5780081,0x5780081,0x5780081,0x5780081,0x2780081,0x0,0x5800081,0x0,0x0,0x57c0081,0x0,0x5800081,0x0,0x0,0x0],#[0x4b40081,0x5800081,0x5800081,0x1635a00110,0x0,0x0,0x5800081,0x0,0x0,0x5940081,0x16459c0108,0x0,0x0,0x0,0x5a40081,0x5a00081],#[0x0,0x5a40081,0x5a40081,0x5940081,0x4c80081,0x0,0x0,0x0,0x0,0x0,0x5ac0081,0x5b00081,0x0,0x0,0x0,0x0],#[0x0,0x5ac0081,0x5b00081,0x5b40081,0x5b8001fe0181,0x5ac0081,0x5b40081,0x5b00081,0x5b80081,0x5b00081,0x5b00081,0x5b80081,0x5b80081,0x0,0x5c40081,0x12c0081],#[0x1980081,0x5c00081,0x0,0x5c00081,0x0,0x0,0x5c40081,0x5c40081,0x5c40081,0x5c40081,0x0,0x12c0081,0x1980081,0x0,0x1c20081,0x0],#[0x12c0081,0x0,0xa5735c801cc,0xac004520181,0x110005d00181,0x17417c0106,0x1282a6011f,0x1734a80117]]]
set_option maxRecDepth 16000 in
def hints6 : Array (Array (Array Nat)) := #[#[#[0x1c00081,0x1580081,0x2342444b20191,0x2dc2a824e0181,0x3404143640181,0x3443463680181,0x46848446c0181,0x0,0x6840006880181,0x8e4e60006987b44e20000960000000000920000690,0x8106820920181,0x5c45c60101,0xbc00780101,0x306bc401030a000028e,0x9640c00c20180201,0x0],#[0x82c6d408a0187,0x4070014a,0x1c0081,0x184572ac80e8021f,0x0,0x1880081,0x6f80001940000201,0x5e03000801cc,0x3406200a01e8,0x3a0380000181,0x1be00e00003c000000cdc06e7180485,0x83468e0960181,0xbe00081,0x7480081,0x7540081,0xd00140d40ecbe802cc],#[0x4004a00c01ca,0x7881780101,0x1c40d4014a,0x1c00081,0x1c00081,0xbec0081,0xbf40081,0xe07880181,0xbfc0081,0xc000081,0x19c0081,0x1a40081,0x1a80f40101,0x0,0x9a53609e0fc0000292,0x200081],#[0x10409e0101,0x0,0x2e04400e0190,0x240081,0x0,0x0,0x0,0x0,0x84c1140101,0x86c0009d00181,0x19a04c00087800e0001d2a4c000066054a,0x108a5087c1040a20293,0x8dc8f00dc12c1308e4000000a548c40000008d93d4114a5465c1280994,0x280081,0x50900000154000ce00520000000595,0x0],#[0x90a0001440000201,0x1500081,0x5605800001cc,0x91c1480101,0x15c0081,0x1580081,0x1580081,0x91c14c0000181,0xa5a0009ee94858a000a14144a580000000005889ec00013814608ae,0x951380a5c150592138c8858c000a5c059b,0xa62cec596a6059495c1380000411,0xa64cf000000015c96013cc8c63804db,0x5760081,0x0,0x0,0x99816c0000181],#[0x1700081,0xc480081,0xc589bc0181,0x6620081,0xc640081,0xa640081,0x74a6c190004c9002a6,0xaa4000c940181,0x8cf8aa80181,0x13841a0000000ca0b04af8ae8bac1c063cb0c1120000000000006680d80b27,0xcfc0000684001ba19819ab6806a1b840205ab,0xcd00bbc0181,0xbe800138c000c0000c6400000d8bf866cd04000000c6411a0000001c4099c,0xc8c0081,0x0,0x0],#[0xd1cd3408e0191,0x1dc2080100181,0x53a1ec09a506d380290,0x50e54ed3c0181,0xd205b85ba0000211,0x5bc5c20101,0xd7c20c0101,0x10db00780181,0xd686220101,0x141fc0001e81f4204da40391,0x52adb40140190,0x20009a0101,0x516552dc80181,0x240de42382242180296,0x0,0x26826ae140180211],#[0x282660181,0x1e2620000181,0x25626edf80181,0x24c258df4252029b,0x7c0081,0x202ac0000181,0x276290e180181,0xe1c27827a0192,0x27e294e200181,0x242720000181,0x2bc286e0c00000000027e0389,0xe0a00029a2ce2920289,0xdec25a2580000211,0x258000df00181,0xe382982c0018a,0xe462ee0101],#[0xe3c29c2c4018a,0x800081,0x282b40181,0x2822a0e34018a,0x28a2d6000e102820289,0x2a4e482ea0190,0x2780081,0x28c0081,0x29429ce0c2d0020b,0x2a02a4e102d8020b,0x2b800002802401e0000200481,0x2c42bc000e202d02e00310,0x2e62ca2cc2ec0290,0xe300081,0x2d62ea2f02d8e340310,0x2862e0e3c0181],#[0x0,0x28ae482f00181,0x300600110,0x3405c0110,0x0,0x3b00081,0x0,0x7e0081,0x3140081,0x3180081,0x7c0081,0x3b40081,0x3b80081,0x3bc0081,0x31c0081,0xecc00000034c0780000003000481],#[0x4435403c0190,0x3c00081,0x3260081,0x30c02c06c018e,0x3200081,0x33c0380500181,0x820081,0x3280081,0x39836c000ed83400281,0x540380108,0x35804803c0191,0x430ee0340370028c,0x580380108,0x2c0400643340290,0x34804ce9c3c835ce4c03c00004cb,0x3743d00108],#[0x3783d40108,0x418ee83403a037c0293,0x32832c0108,0x38003c3d8f38e500298,0xe88e54434e5841c000f3c384ef803cbc605df,0x800081,0xe580081,0x3e40081,0x398388e5c4140281,0x35006c0400190,0xe683904143a00000308,0x4404c0483e80290,0x540580500190,0x50f40000434000e6cf0ce884243840000581,0x380000e8c000000000360068404410334000060b,0x3a406cea44280003a8f1c0640000488],#[0x3f03d00101,0x3e03d8ebc3f4414430031d,0x41040c068eb43cc3acf480381,0x600081,0x3ec0000000004203e8f1406840840c0509,0xed0000f4c06c4204180301,0x41c424ed4eccf0c4352ecef8f5006c059a,0x7007444c0191,0x4540081,0x4580081,0x45c0081,0x0,0x448464474f54000030e,0x5e2f5800044448802cd,0x4600860110,0xf5c4780101],#[0xf7447c4644700211,0xf88f6c48007447c0289,0x48c4900780181,0x8000008207e00007c0481,0x0,0x840081,0xf986040004b02160289,0x0,0x4c80840000181,0x4c00081,0x4cc0081,0x0,0x12f04bc0101,0x4c40081,0x4d00081,0x4d40081],#[0x0,0x4d80081,0x4c40081,0x0,0x4d00081,0x4d40081,0x4d80081,0x64800066c00011a0286,0xfb80081,0x880081,0x106453c58009c0201,0x10705540101,0x10a85580b40191,0x10040081,0x10780081,0x1fafec00111c0006293d856800100c1db1305ca06b8],#[0xff13dd08000052513400056c62c001120518ffc530070b,0x57505d0a0564000088038c,0x10e40004e808d0f80000000010b05685450b400000000114c631264000000000da25780000000000000000000000000f81,0x115409057d0d80010c80010cc0005480010e92686351100004ec08f9,0x11150fc0940187,0x0,0x0,0x117518c0000061820286,0x117c5900000181,0x5940081,0x1020000a11951b40286,0x11b80180101,0x59c0081,0xa06445b05a51e8029d,0x5ad2480a000060d20458003dc,0x12700006040000201]],#[#[0x12900081,0x12980081,0x340081,0x6086000000000000012d80381,0x12ec0081,0x130c0081,0x0,0x0,0x0,0x6540081,0x6580081,0x0,0x22e0081,0x6180006680000281,0x6143e40000181,0x13346240101],#[0x6286300101,0x6340081,0x64463c0000000281,0x64800064000000066c0000381,0x6380081,0x6540081,0x6580081,0x138c0081,0x13900081,0x6653a80108,0x6784f2fce6740a402cd,0x6804e080e0197,0x6940081,0x2f40aa0000281,0xaa0081,0x4940081],#[0x2100081,0xbc000abc0ae0000000006762f40585,0xac06700c00ae0251,0x0,0x2480081,0x0,0x4fa4f6000fe20000281,0x24c0081,0xfd06ae0101,0x0,0xfd85bf2525ba69c0291,0x5c65c2001256fdc0281,0xc40081,0x43c0081,0x4a00081,0x5bf2544fa0190],#[0x4b20081,0x0,0x102e7bc50600050a0310,0x81450a010f,0x4400081,0x102a7c44fe0005020310,0x818502010f,0x4440000000000001d8d1051a0000000007d800000000000103200000009c1,0x2fe2f80000181,0x48c0081,0x1dc0002fa0181,0x4b60081,0x7c80081,0x10367d850e00051e0310,0x50e7dc5220010520310,0x51e7e105a0005160310],#[0x81c51e010f,0x82051e010f,0x10421e08240191,0x8292a6010f,0x8380000002505220290,0x2148404ba0000291,0x131a0081,0xbc8300cc4000306028e,0x0,0x7c20081,0x7ba0081,0x7ce0081,0x7d2254014a,0xfd60081,0x0,0x7d72744b80201],#[0x0,0x0,0x0,0x7100d20110,0xc84968448018f,0x4ce4c20000181,0x62a00062e0181,0x0,0xe702071e0181,0xbda308cc434e0290,0xe67230540191,0x7000000ea81b0680281,0x106c81e0101,0x7140ef0940191,0x83b0a42580181,0x6b00c80c4a700000292],#[0xff6a746c40e402cf,0x2186c8a780f0f960290,0x7287748480ce6e4782c7000115c7460531,0x0,0x0,0x0,0x0,0x1340081,0x6cc0081,0x81c52e0106,0xe505ea806d400002ca,0x11631600000cc00077c0007e40000000006da6d80000000000ce73277e1387e6934858936a8885a730000a8a0eb8,0x1e40081,0x1e425c0181,0x21c0081,0x0],#[0x7e88720d010e0211,0x180ac41e80d47ec57312e03d0,0x5341060110,0x0,0x86916e84e0181,0x19044c014a,0x0,0x2600081,0x0,0x30c3561bc018e,0x6f4a900181,0x6120081,0x1228ba6cc0187,0x6f8aa00000000281,0x2640081,0x0],#[0x1400081,0x1440081,0x0,0x1480081,0x0,0x4500081,0x7f48806b00f80211,0x7f8a926b418a0211,0x18e4de000000a967fd27e6b80000490,0x8840fc0008001ec5831420006bc0497,0x2201005828048891466c003d6,0x0,0x1866905480187,0x88c6c41048305820295,0x4de8441088902240006c8038a,0x69410c0101],#[0x0,0x5aa0081,0x3100ba0000281,0x4540081,0x6160004a80000000000000381,0x3ba0000000003b20000000000000000000003e60681,0x3e62280181,0x970454268accac20291,0x3ba3140000181,0x45c0003ba0181,0x3b63180000181,0x125e0081,0x3c23200000181,0x4600003c20181,0x0,0x0],#[0x26c0081,0xf9c4bc0101,0x3e63280000181,0x61632c22c0181,0x196aa20000181,0xaee19e6cc0188,0x1a6afe0181,0x11064e0000000008940000381,0x134600063e00000000064e0000481,0x3de3300000181,0x0,0x0,0x1148980000181,0x3ea33419801cc,0xab80081,0x13ae66a6cc0185],#[0x0,0x14c0081,0x1500081,0x0,0x33e33c1540181,0x0,0x1580081,0x15c0081,0x0,0x17aa0a6cc0187,0x0,0x464ad0974018a,0x340bccc06cc441602a5,0x978bd0416468cc802dc,0xccc97cbd529a0210,0x0],#[0x1c2bee6cc0181,0x11865200000000089c0000381,0x134e0006420000000006520000481,0x1d234800042ac6acd47180000000499,0x66f3c26cc0181,0x2700081,0x0,0x68e00000080c4e60291,0x72526e0f05ce0213,0x72d2aa0101,0x0,0x0,0x72c5de0101,0xad527a0f45d20213,0x0,0x0],#[0x7400081,0x0,0x0,0x0,0x74011c0101,0xbdd0960d452a0251,0x74c7641f00e400075803ca,0xe40f000075075c7682300000581,0x7887840cc74c000000760001280778a4800000000077007d3,0x7540081,0x760764014a,0x7540081,0x7540081,0x7700081,0x1f40081,0x35035a1bc01ca],#[0x754a080106,0xbf00d4014a,0x0,0xbec0081,0xbec0081,0x12e8ee0181,0x7547a80000007880000000000000581,0x79c0000000013d07b07507940dc7a400000083c000000a480888,0x7900081,0x7900081,0x7907ac0000381,0x7a80e076c0181,0x7b00081,0xadc0081,0x7c80081,0x0],#[0x0,0x7480081,0x0,0x7bc0081,0x0,0x0,0x7c40081,0x0,0x0,0x2740081,0x0,0x0,0x104e00000000100ad581f800109a8245320000000000000a01,0x7d80081,0x62c0081,0x2780081]],#[#[0x27c0081,0x0,0x2800081,0x0,0x0,0xae00081,0x1600081,0x1fcae80e80000007ec7e80381,0x7881200101,0x1a07ec014a,0x19c0081,0x1c00081,0xaec0081,0xaf40081,0xafc0081,0xb000081],#[0xb040081,0x99c1640101,0x9a01680101,0x0,0x7901240101,0x0,0x1740081,0x12860e8040000007940000381,0x7981240101,0x7f40c80101,0x0,0x2840081,0x0,0x6340081,0x0,0x0],#[0x0,0x0,0xb080081,0x0,0x2880081,0x9ac16c0101,0x9b41700101,0x0,0xb0c0081,0x7b012c0101,0x0,0x28c0081,0x0,0x0,0x104a0081,0x0],#[0x0,0x0,0x2900081,0x2940081,0x2980081,0x29c0081,0x2a00081,0x2a40081,0x10720081,0x11ce0081,0x10868285320181,0x108a0081,0x13360081,0x10a20e482c0187,0xe514a8300188,0x10aa0002a80181],#[0x12fe83c0f001cc,0x12e68406060181,0x12f20002340181,0x0,0x0,0x0,0x13000084483c60e0287,0x8452ea0f02380207,0x4c80081,0x4cc0081,0xfa44d00101,0xfa84d40101,0xfac4d80101,0x59a0081,0x0,0x0],#[0x0,0x0,0x8740eb12c0191,0x6ee1146f20181,0x9e00007f2000000850001170a8800086086c946a00736aa60000000da0009340000000011666da0000001380e88,0x9d01228680008580288,0x14485895a0e20217,0x200000b1e00010485018a0000fc0506,0x9e800000000010085400010800000000000000000000023c000ba600000000018e0000001040c81,0x1960081,0xb1e85819e018a,0x61e1105b201ca,0x63e61e014a,0x85c0081,0x860b0abaa1c2021b,0x13b285866a0185],#[0x858c1a1c20181,0x85c0081,0x860c62bfe0181,0x10ae00053e00000054288453a0008a40000000681,0x2ac0081,0x88c8f853e0190,0x0,0x8988b084c0187,0x35c19a3a61be704a4c11cc6a04e1,0x1305ae708a5088c89000003a5,0x2b00081,0x0,0xa9a8f45420191,0x5e60081,0x5f60081,0x0],#[0x11c0081,0x1248c80181,0x8e05a2010f,0x8c80001240181,0x12c8e80000181,0x79c0081,0x8c08b00012840008b537c0008cc0cc0000008e0a548e80008d09d47a00000000000b23,0xa540000008088d48980381,0x13060a0110,0x2b40081,0x2b80081,0x0,0x117aa1a91b178000a1891800013892492c05cc,0x1448fc0000181,0x1508fc0181,0x9040001500201],#[0x1500081,0x0,0x1620081,0x117cc6c91ca2090c00093292013804ae,0x9081400000181,0x90c58e0181,0x9081440106,0x5960081,0x1341589180181,0x15800015013415a0291,0x91c0081,0x9341660106,0x93014e0106,0x93416e0106,0x3ee3601ae0181,0x95400094ca580281],#[0x93416a0105,0x154cec9280187,0x92c15a1580185,0x9341720105,0xa66a629380187,0x93c0081,0x9400081,0x90a0081,0xc04000c06366364cc40481,0x978000c0846c000000cc83660491,0xc0c00097c000000ccc0481,0x0,0x9c42bc0101,0x0,0x9cc0081,0x0],#[0x91c0081,0x3f23741b001cc,0x1b4470974000b2c3f2034a,0x1b80081,0xb340c40101,0xb442c00101,0xb4915a0101,0xfb6b4c24001cc,0xb500081,0xb580081,0xb640081,0xb6c2c40101,0x6660081,0x96c1700105,0x4223801ca01cc,0x0],#[0x0,0xb740081,0xc04c1238800036e0290,0x0,0x0,0x3fa38c1b00181,0x1709800181,0x9841600101,0x9160001680201,0x9840081,0x9880081,0x98c0081,0x9900081,0x9800081,0x0,0x0],#[0xc16000390c043720281,0x12f60081,0x9c22c80101,0x9ca0081,0x9840081,0x9840081,0x1700081,0x9840081,0x984994010e,0x9ac9987540000000281,0x9b40081,0x3fe3949bc000c200001c803cf,0xa100081,0xc4ca10014a,0xc5530a014a,0xc2922a0101],#[0xc500081,0x9b07900181,0xc300009b80181,0xc58c16010e,0xb800081,0xb8c0081,0xb940081,0x9c02cc0101,0x9c42d00101,0x160c5d30a01cb,0x9c80081,0x9cc0081,0x90a00095a0181,0xb1e0081,0x13b20081,0xc1a0081],#[0x9d80081,0x9de2d40101,0x9dc2d80101,0x0,0x0,0x9f0b9e1a60188,0x1749f40181,0x0,0xb220081,0x0,0x0,0xb9e0081,0x0,0xb2a0081,0x0,0x5a60081],#[0x0,0xa0c0081,0x39839acc4018e,0xa1c000c77188a34a38a24a2817ccac0599,0x39c00000042ecb4a1c0000381,0xa292420101,0xa340081,0xc6e0081,0x4323a0cc40190,0xa480081,0xbac0081,0xc960081,0xc6ea5c0181,0xa600081,0x0,0x54a546000180a680281]],#[#[0x0,0x0,0xaa01940101,0xa8400000070600080aab417e00070a000000000000000000d08000c7873ebb91900000000000de0000006dea4316aaa4000000000000a8c000151f,0x18000000018410ec94000000204000000a840000681,0x1941160110,0x1160081,0xa88c941260187,0xa8cc940106,0xab400087e000c7cbbc856000a0687a000d0c17e000000a849e7194000a420011760000be4,0xa88c981760181,0xa88c9c65e0181,0xc9caa40133,0x198cf4ab401bd,0xc94a060105,0x4ee4ea000fc2a680281],#[0x6924ee0101,0x4900081,0x31a2083320000000281,0x5da0081,0x0,0x55654e0010d20000281,0x10de00055a54e0000281,0x5520010d20005560281,0x5560081,0x5560081,0x20c5620000000281,0x11d66265ee0181,0x2dc55a0281,0x2444be0000000000281,0x31e3bc0000181,0xad0b10322474c8402d7],#[0x5d60081,0xb144780101,0x62662200133a0000281,0x6260081,0x4d24c60000181,0x6366320013420000281,0x65a6560013760000281,0xa805660101,0x33a3c41ac0181,0xaac0003aa3c8cd400000000019a000058d,0x3ae3cccd8ab000000019a0389,0x3d23d01b00181,0x47c1b43d2018a,0x1b80081,0x0,0x56255e0011020000281],#[0x5620081,0x0,0x0,0x5ee5ea0012b60000281,0x5ee0081,0x5d63e00000181,0x5f20081,0x7345fa0101,0x738ad41a85fe0217,0xb000081,0xaec19c00000076c0000401,0xb00000000000bac8960000ccae4bed28c000af00013440013acca0af478cae80000000b8b,0xb800007f00181,0x0,0x0,0x4801b43760181],#[0x1b80081,0x0,0xb380081,0x57b13e57eb3c0000292,0xb6c2e00101,0xb4857e0101,0xb740081,0x1ca37ec043f4c2e000030e,0xbb22e40101,0xb380081,0xc260081,0xb380081,0xb640081,0xa0e000000ba8c94b25198000c189d0c94000001182b380009569441380013b00a81,0xc881401ac95695a0307,0xb38000c1d18719ca0e9fa140b1c0488],#[0x1ca000404b7c40a0281,0x1b00081,0xb48b4c1b05b6024b,0x41240c0000181,0xc50b88000000b64000b913889d419d3b4b809a4b62000000000000b941b0000124001348b081640000000e0d,0xb980081,0xbb62e80101,0xba00081,0xba00081,0x0,0x0,0x0,0xba20081,0xbb02ec0101,0xbb42f00101,0x1bc000bb812ed000281],#[0x56e56a00111a0000281,0x56e0081,0xcc8484c08342bd00281,0xcccbc4c0c000bd40281,0x3da4181c80181,0xc46bd6000bd4c44eec00041e1cc41ceee058f,0x0,0xbec1c076c0181,0xc6534cbe878c1bd3c0bf52900000000000000ccbe489e000d04bf00989,0xc487f00000181,0x0,0xc240081,0x0,0x97ec0cf00386424c44000c40c101cce7e0598,0xc389be0101,0x144c211acb1e1c8c380011aac28c1800005ba],#[0x11b31b0000000150000c1ac3c0001ccc34c36000c18c3e07e8,0x1390000c480000001c09d4000c58c30000000b7a1680000000001c9350c54000bfc0013c40001240000000009a8c4cc5c000c201193,0xcf4bbc000aa4000ca41d00386,0xa220081,0xa22000a460181,0xbaa0081,0xc620081,0xa22c880181,0xa620081,0xcf400017e000c9d3b918ec7cca4a4e0011b4a42a520725,0xcaecb60101,0x434f2accc436000ccef280381,0xd100be4880205,0xc60081,0xd0c0fa0101,0x4c20081],#[0x0,0x4540000003b20281,0x0,0x0,0x0,0xd140081,0xd180081,0xd140081,0x4c6fa20181,0xd180081,0x4940081,0xdb8da01d8d3c00049c03ca,0xd245bb2500004f602cc,0x1e40081,0x1e40081,0x0],#[0xd790d6d400000001e00310,0xd451d20110,0xd485060110,0xd4c4fe0110,0x1dc00048c0181,0xd5050e0110,0xd5450e0110,0xd5903e1e00181,0xd5d2a20110,0xd610ee0110,0xd801e0010f,0x0,0xd652660110,0xd28fca0101,0x0,0x62a0081],#[0x1e4d2c1f0d30d9c02f1,0x0,0x0,0x6120081,0xd6cd2cd842001ec0292,0xd3114e1ecd70d8c02c2,0x55ed78d7503e0292,0x12a20005ea0201,0x1f40081,0x1fd002da8000d4c0000311,0xd50d3c0101,0x56a00100ed9052a000d600000010fa1f8000d65126000d70001002d380000a99,0xd400081,0xd440081,0xd60d5c1f80181,0xd680081],#[0x1f0d70d6c0188,0xd740081,0xd80d780101,0xd7c0081,0xd84d8853a0181,0x1132d90000d8c00000057a0000000481,0xd940081,0xd8c1e4dac0187,0xd94d900101,0x204d98546018a,0xd984ea0101,0x2080004900181,0x54e0081,0x54e0081,0x20c00055f0d60000281,0x5ea0006231d20000000000481],#[0x10ee0081,0x20c0081,0x6220081,0x6320081,0x55e0081,0x5ea0081,0xdac57a0101,0x56a0081,0x13dadb80a40187,0x2104940000181,0x21c4b20110,0x214dcd2720005160310,0x21cdbc5cedc0de023000021800004e4,0xdc4dd800023cdbc220000224dd00493,0x22c4a80002280000000000381,0xdc1152220dd4ddc02c2],#[0xdc8dcc6060201,0xdd0dd42302380207,0x24021cde8000ddc0006660000000488,0xf9a0002440005520281,0x25c24e24a0191,0x256dfc250000df20310,0x28ee30000292e000289,0x2702642b22ae0002600481,0xe44000e3ae24e040289,0x2b02660000181,0xdf8dfc25a0201,0xe0ae28278e042740313,0x28c290000000000000000278e000002802740000681,0xe002c8e0a0188,0x284298000000000e040000381,0x2ce2c20002ec000000000e24000e1ae28e1c0000681],#[0x2cc000000e282c82bee2c0000481,0xdf60002dc00026e0281,0x29ae462e40181,0x2ec000e402c2000e262e42e00581,0x4940081,0x49a0081,0x2f80081,0x2fc0081,0x2fc00048c0000000000381,0x3280081,0x3200081,0xedc340f18e70e60028e,0x3303080110,0x3340000003a435030c0310,0x4540000003283140000000000000481,0x32c0000000003280004a80381],#[0x3a831c3340190,0x3200081,0x3240081,0x0,0x3240081,0xeb0e74340e98ee4028d,0x0,0x0,0xe4c3ac360000e50338334000ea839c050d,0x0,0xe78e64f24eb80003400308,0xe5ceecf28e7c344029c,0xf2ce80ef0ebc0210,0xef4e68e84f300228,0xe50ec0ea0348e8cf340328,0x3dc00034c0181]],#[#[0x3e00081,0x0,0x3e40081,0x3c00081,0x38c3d00108,0xe98e60e64414e900000311,0xee4418000394e640281,0x0,0x35400035c0003e80003580481,0x3f03743640181,0x37a3783680181,0xf00000f28000e7c38836839800036c058f,0xe800003803f4430f04f2c3700494,0x3a0000e84000000f08420f3037c000000390000068e,0x0,0x3743f836c0191],#[0x380000e70370e783fce940497,0x37838c40001cc,0x39437c408e74ec8000e780000490,0x40c0081,0x3f000000038838c0291,0xefce94390000e900003944200000490,0x3980081,0xf24000e983a00301,0xea0000000f34e9c39c0381,0x3b40000004903dc0000000481,0x45a0003b80000281,0x3e83c83bc0181,0x3c00081,0x0,0x4ae0081,0x3260081],#[0x0,0xf18eb0eb8ec441402ab,0x3ec000000000000ea43c43cc00000000042c000000ed0eac3e80889,0x0,0x3f83d00108,0xeb83d83fcedc0281,0x4003d40108,0xec0f34ea84043d83c80389,0xf10408418eac000f443a8038f,0x3e00081,0x4000003f837a0281,0xec40003f4ec8404efc0000003fc0481,0x4100081,0xedc000414f24000efcee4039d,0xed8eecf28f0034602a6,0xf2cee0f04000ef00281],#[0xee8ef4000f08f30029b,0xed0428f44000f20f10000000f140488,0xf24f184300191,0xf20000000f44f1c42c0381,0xa80081,0xb80081,0x49443c0181,0x4504400110,0xf6849c444000000f8d0260381,0x0,0x4540081,0xf70f84f604644480334,0x45c0004580181,0x12d6450f64f78f9002c8,0x4600081,0x470f7c480000000000f60000000f5446c000f840000781],#[0xf84000f7cf70f744740313,0xf78f68f804780213,0xf90f8c0ac4880217,0x0,0x65c0081,0x4b40081,0x12e4f9c4b80192,0xfa00081,0xfa40081,0xfa80081,0xfac0081,0x0,0x4cc0081,0x4d00081,0xfa04c00110,0x4c80081],#[0xfa44cc0110,0xfa84cc010f,0xfac0081,0x0,0xfb0fb52e8000000f944dc0381,0x7540081,0x13580013c000089e0286,0x6440006181126680281,0x13600013c4000b7a0286,0x0,0x12580081,0xfbc0081,0x0,0x0,0x0,0x0],#[0x0,0x5345080005810ad0600331,0xfd0fc4fe801ca,0xfc8fd85b8fec4f40301,0x10b10001ea5445284fc04ce,0x10b85100110,0x49f3c851906d0bc0289,0x10c00081,0x4f8000fd45bcfdc0281,0x5005485710690c80281,0x106d0d051c0191,0x10d90713cc4a60213,0xa90dd0a45200243,0x10e0fd80ac5240217,0xfdd0e80b00190,0x10740081],#[0xfecff852500851000000003cb,0x107d011118018e,0x10f10840110,0x10f50880110,0x10900081,0x107056c0101,0x101452d0340181,0x101901d0a40181,0x54102d0611400000000000390,0x103506c0181,0x10705600101,0x10740081,0x109d07c53104503904c00103000004d2,0x104508c0181,0x0,0x10a50500000181],#[0x11040081,0x106d0580000181,0x106d10852c0192,0x108508d14907c00126053000000110c00000000000107400000106106809cf,0x11110880011490640010790690912600515,0x10e10b80101,0x5492680010e115400000111800000000134113c56c0000000010c800110c000fc10bc0000010cc0004e00e86,0x10f40081,0x11085640101,0x4e50fc00000110c0286,0x5740081,0x115857c0101,0x1154580ff51491580290,0x5840081,0x0,0x67a0bc0101],#[0x6aa0081,0x5260c051303afe402ca,0x5980081,0x5e40081,0x8ce12a6085a08a6028d,0x59c0081,0x5880081,0x58c0081,0xadaaf315c1a20213,0x11dc0081,0x0,0x5900081,0x5940081,0x5a40081,0xbdebf315c1c60213,0x5f40081],#[0x11801a2ac71705f80288,0x18219200118d1680297,0x5951780181,0x11e000000000000117c0000381,0x11e91980000000281,0x11ed1a00000000281,0x11f51a80000000281,0x11ad1fcb1a0000000281,0x1200000000000c831880000381,0x12d05a80101,0x11b45ac60088b19012a031a,0x63c5b11980ff164029d,0x5b4b32000b391a80011805880011980001b6000b4322d1c4b3f1a40985,0x5980081,0x5120081,0x0],#[0x7db2960101,0x0,0x11bc2691c001c2,0x50d2960105,0x54c0081,0x11c51bc0101,0x0,0x0,0x11c80081,0x2f520c0102,0x11d51cc0110,0x12100081,0x11d80081,0x0,0x5a00081,0x12451e47da018f],#[0x11e05a80101,0x0,0x13552151e85ac6085a0030d,0x11ed21c0108,0x11f03212340181,0x11f52200108,0x11f923834124c020b,0x123c0011f800036524c0481,0x11f437400000113935c0005b522d2300011e80647,0x5b121464c0187,0x12180081,0x0,0x12204b52240000000000000000003c000051c0000013012440000886,0x11545b45552093645a83d12311d40000520,0x5b43f11580185,0x12340081],#[0x124c41523d30c4b923851c03b2,0x0,0x0,0x4540081,0x69e5260101,0x0,0xfdb0e61d45c80241,0x69e5c80101,0x12580081,0x125c0081,0x0,0x0,0x12692600110,0x12752e40181,0x23a5ccdc60181,0x5d80081],#[0x0,0x12800081,0x0,0x128c0081,0x0,0x73e8a26001320212,0x0,0x1e425c0102,0x0,0x5d40081,0x5d40081,0x0,0x5d80081,0x5e40081,0x5dc0081,0x129c0081],#[0x5e40081,0x0,0x12d45e00181,0x5ec0081,0x0,0x0,0x5e00081,0x0,0x12c00081,0x0,0x0,0x10140081,0x5f06605dd2a80000288,0x12b05e40012d00000288,0x0,0x5f40081]],#[#[0x0,0x12c45f92b00188,0x5fd2c80181,0x12bc5f00101,0x5f40081,0x5f80081,0x12dc5e40101,0x5fc0081,0x12cc60060c0192,0x12b80081,0x0,0x12e00081,0x0,0x1aa0081,0x0,0x0],#[0x0,0x0,0x60860c0110,0x0,0x0,0x13000081,0x0,0x0,0x13112f5014018f,0x0,0x12f93040108,0x12fc60c0108,0x0,0x4380081,0x13740081,0x6100081],#[0x0,0x0,0x6280081,0x62c0081,0x6300081,0x6340081,0x0,0x0,0x13300081,0x0,0x0,0x0,0x13200013ac0000281,0x79065c0101,0x0,0x108e0081],#[0x10920081,0x0,0x90a0081,0x13240013b40000281,0x0,0xa220081,0x1314ffa0101,0x13140081,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x131c0081,0x61864461c0000281,0x0,0x0,0x6193200000181,0x13940081,0x0,0x0],#[0x61d32864c0181,0x13993780108,0x132d3680000181,0x13393300110,0x13300081,0x133c0081,0x0,0x0,0x0,0x134062c0110,0x13553440000000281,0x6380081,0x135800134c0000013c00000381,0x0,0x135d3480000000281,0x13c4000001350b1a0000000000013600581],#[0x64464d3540191,0x0,0x135d3640108,0x13586506480190,0x0,0x64d3693640181,0x65137136c0181,0x13740081,0x64d3a53780181,0x65d37c0181,0x0,0xb260081,0x0,0x0,0x59e0081,0x0],#[0x0,0x0,0x13840081,0x13880081,0x90b3800181,0x9ea9e60101,0x24a0081,0x1e425c0102,0x6600081,0x0,0x0,0x5e40081,0x13940013bc0000281,0x13993a40000181,0x13a139c0000000281,0x13b0b1e1400201],#[0x13b8000000aa40000281,0x0,0x13d00c80101,0x2f40081,0x3100081,0x13cc4f00101,0x5840081,0xfc06900110,0x6d868200000074400069867e68668ed1c00000006ae,0xfe12526a1250fe202cc,0x6acfe86aefea025f,0xd2ad26fecd2069c02dc,0x6a069c000d240006aeff00392,0x6a40081,0xfd2fca6a800002ca,0x6a80000000006a4000000000d286ac0000000000681],#[0x6d06d20008fc74874a6e00390,0x0,0x7ea6fc7c20181,0x0,0x0,0x83aded01c83901e02ce,0x102881a0110,0x103481e0110,0x0,0x1034822010b,0x0,0x83b050df00191,0x105881e0110,0x10740081,0x107c0081,0x6b400000000000000074c71c0000000006d8d2c6c46bc0881],#[0x6b86c40006dc000750000dbc0000000007240000000007200000000006c06c80000b81,0x6e07546ee6cc908028b,0x7586b40110,0x75cf966b926e02cc,0x6bc90c76116329e0289,0xd30764ff70226bc02dd,0x1056768dc06c0ff60292,0x76e0006e06ee6ec91076c0393,0x770c6ca7c77e026a,0x9147e60108,0x6cc0081,0x6f26d06f80190,0x6e86f884c91c7540281,0x7789206e4858026a,0x8589307807860006ec6ea0394,0x6f86ec8646f000002cc],#[0x8f688e0000010ac8aa0317,0x8ae0081,0x6f06ec00089a0008b20481,0x85a78886a9086f80286,0x6ec00094493478c8b60319,0x67d0c0ade0190,0x10c40081,0x6810c8700aca0224,0x10cc0081,0x10d00081,0x10dcdf40110,0x10e125a0110,0x125a0012120181,0x6848706fc0188,0x0,0x0],#[0x10d00081,0x0,0x0,0x0,0x6886fc0106,0x68d0fc7008740260,0x0,0x0,0x11000081,0x1104ae20110,0x11080081,0x80e70110c0188,0xe4caacea6718000a1c74070404d8,0xa20790a8a019a,0x6c12067952ce000a251920497,0x83c6c87080006c4a292060581],#[0xa30ae60106,0x790a3470c0188,0xaa6a3879c0187,0xa3c9547a0ae60210,0x7a89588be6ec6e002a5,0x11180081,0x0,0x6887100105,0x71480f1280181,0xcac7b0718bba025f,0xcb4e50718000ed202ca,0xcb8718be60190,0x81502e0110,0x82503f0420191,0x81d042010f,0x0],#[0x83000071ca9b1420292,0x720000a9e8311460286,0x73000000072929e0281,0x83c73c0000000000000007240000012ce0590,0x12732768400000000290,0x12a20012a60181,0x12a60081,0x12ae0081,0x8a0dc472527e8440291,0x12d20081,0x72928e0106,0x129ae580000181,0x7292920105,0x0,0x0,0x7486ce7540191],#[0x790a2077477c026a,0xa20a8e0106,0x7a00081,0x7900081,0x7952fe76801ca,0x7900081,0x7987ac0000181,0x7b00081,0x68a80c744d347b40291,0x7c506aad90020007ec034c,0x6f67f87b80181,0x7cc0081,0x7d0df8014a,0x7d52e6014a,0x8010628a4000000d387bc0491,0xd3d06e7d80181]],#[#[0xd3c7dd0a601ca,0x106e7e0dc801cc,0x8a80081,0x0,0x1072d4104a0000000281,0x0,0x0,0xd451ce0000181,0x814d487b80007bc0281,0x0,0x818d4c7c00007c40281,0x81cd507cc0007d80281,0x7dc000000000dfc0007d0000000838d500000000681,0x7e0840000dcc7d481c0000381,0x7cc0081,0x820d547d80000000281],#[0x0,0xd5c8280000181,0x7d80081,0xd610860000181,0x100f07f0120181,0x81d012010f,0x0,0x0,0xd652620000181,0x81d0160108,0x6ce0081,0x6ce0081,0x6ce0081,0x0,0xe000081,0x0],#[0x0,0xd693320000181,0x0,0x0,0x0,0x0,0x9840081,0x7760081,0x0,0x9840081,0x9880081,0x98c0081,0x9900081,0x0,0x0,0xe60cc4000994e62028c],#[0x0,0x7cc7d80141,0x0,0x0,0x7cc0081,0x0,0x0,0x0,0x8ac9987e4018a,0x7548b00106,0x7548b80106,0xaf07ec014a,0xaec0081,0xbec0081,0x76c8bc0106,0x80000074c0007f8000000830d6c8c00000000000681],#[0x8040007508440000000000007fc8c4000830dd00681,0x0,0xa7e0081,0x7548c80106,0x9f40081,0x0,0xe040081,0x0,0x7587f80106,0x7fd2ea75c01ca,0x7608cc8000188,0x0,0x114ad708000007640281,0x768000dd480514a0288,0x0,0x13400081],#[0x0,0x0,0x0,0x0,0x13020007e00181,0x76c8c80106,0x0,0x7708d00106,0x774af60106,0x8d4a488080187,0x7908d80106,0x9a40081,0x9a80081,0x7548e00105,0x7908e40105,0x9b00081],#[0x9b80081,0x0,0xbcce649bcede0281,0x7548e80105,0x0,0x0,0x0,0x130e7d47e000003c1,0x7708ec0105,0x774bf60105,0x7b08f07900188,0x9d80081,0x0,0x0,0xd7400104a0181,0x0],#[0x0,0x9840081,0x81d04e0105,0x0,0x9c0e080108,0x9c4e0c0108,0x9dce100108,0x8148308f40010620281,0x82106e014a,0xd7882507201cc,0x8291ce0013320281,0x8f88310660190,0x10720081,0xd7c0081,0x13371ce0181,0xd808200008240281],#[0x10820081,0x0,0x0,0x109e0081,0x109a0081,0x8400000000013020281,0x84000130e0181,0x9c80081,0x9cc0081,0x0,0x90884885801cd,0x92085c0108,0xa20aa60106,0xa380081,0xa3c954afa018c,0x8b86ec6e09d08ba8646ee03c3],#[0x88400000088ca92000a9a000d840006d88c00000681,0x8886dc00000088c890000000000000dd8a9e8a00008c4000000000a960981,0xaa20081,0x132a89521601ca,0x8486e40000181,0x8486e40181,0x73128f2da01cb,0xd886f68a40008c00000000000000008f48a80000690,0x8b00081,0x8bc6ce0000181,0x8e00081,0x8d09840008e80000288,0x7780081,0xc9677caf60181,0x8ac7e49d40181,0x8fc90a9080191],#[0xca8900928018e,0x934982010f,0x914934014a,0x9080081,0x90c0081,0xa209540106,0x0,0x67e90b1e20181,0x90a0081,0x970964e1497202cc,0x8fc0081,0x0,0x0,0x0,0xf54000000000c84974b10968048e,0xf580081],#[0x0,0x0,0x11320011360181,0xe180081,0x11360081,0x0,0xe6ccc0900000e6e0291,0xe1c0081,0xe200081,0xb14f5c014a,0x0,0x0,0x0,0xf60968b1898497402dd,0x0,0x0],#[0x0,0x0,0x9989360110,0x9080081,0x6d00081,0x9089d00106,0x9f80081,0x11820081,0x6e099c99e019a,0x91095a0106,0x6e09a09ae0191,0xb30f64014a,0x908b1e0106,0xb220081,0xb2a0081,0xb46bb0e240181],#[0xc24b520148,0xb5a0081,0xb5efb6014a,0x90d19a0106,0x119e0081,0xb3cd8d15a01ca,0xb4115addc0181,0x11a20081,0x1138b1e0110,0xb4ab3913c0181,0xa0c0081,0xc06c20e74b54ec60281,0x0,0xc29226010e,0x910b1e6ec0181,0x914b820106],#[0xb860081,0xb6136a014a,0x9093b20105,0x6e09b49b60199,0x6e89b40105,0x908c1a0105,0xb70c1e014a,0x9751ae0141,0xc34e80c2ef0a0281,0xc3cc0723e0190,0xc44e88cc4f0e0281,0x914c4a0105,0xb79372014a,0xf16e8cb7c01cc,0x0,0x0],#[0x0,0x0,0x0,0x0,0x0,0x9c298ae2801ca,0x9ca9920148,0x9840081,0x0,0xd900081,0x0,0x0,0x98e0081,0x8fc0081,0x0,0x994e90c049bce72028e]],#[#[0x0,0x11e60081,0x9b47480000000000281,0x9a00006ce0181,0x9849b40108,0x9c09d89c2e2c00000000000000098898a0000681,0xd149929ca0281,0xd9400098c0181,0xe969bee949949bc034a,0x0,0x0,0x0,0x9940081,0x0,0xce40081,0x0],#[0x0,0x0,0x0,0xa0c0081,0xa0c0081,0x11ab22a014a,0xb960081,0x9bcc5a0110,0x9160081,0x9800081,0x0,0x0,0x0,0x7d80081,0x0,0x0],#[0x0,0x9989d40106,0xb889fc014a,0xb900081,0xc500081,0xc58c06010e,0x0,0x12f60081,0x0,0x13b31ea010f,0x9049d00108,0xb1e0081,0xc1a0081,0x9200081,0x934b820106,0x9d40081],#[0xe300081,0xe340081,0x0,0x9e13860106,0x0,0x0,0x121a0081,0x0,0x0,0x9fc0081,0x0,0xb860081,0xa0c0081,0xa100081,0xa0ca00b0ec960281,0xa0c0081],#[0xa100081,0x0,0xa30a3c014a,0xa200081,0xa25242014a,0xa400081,0xa180081,0x0,0xf1ae98cc401cc,0x0,0x0,0x12460081,0x0,0xa48c7a0110,0xa580081,0xa4ce9c000f1e000a1ccd40000000487],#[0xa20c960106,0xc9a0081,0x11b724aa240187,0xa28a5124a0188,0xa2cc960106,0xa30ca20106,0xa213ba0105,0xa20ca60105,0xf22ea00000181,0xc720081,0x0,0x0,0x0,0x7e13120000000000000000381,0xa48a540106,0x81c8413120185],#[0xa380081,0xa3cca20106,0xa540081,0xa60a180000000000281,0x0,0xa68000000692696000000a22d98000000a840000681,0xd9c000a740181,0xde0000a78000a740281,0xc6ca7ca8801cd,0x79aa88000a2e0288,0xc7470e7a60181,0xaa089a0110,0x89a8d60181,0xc7cc788de0187,0xcacaacab40188,0xab4ab0cb0018b],#[0xea8aaccb4eae02ca,0x0,0xa74a78010f,0xab80081,0xda00010bef680000000000381,0xad90cb0fe000ac50b30c26980490,0x10b70ce0010c60000000000381,0x10d71020000000281,0xf9af9e0000000000281,0x11d71d31de0000000281,0x11d60081,0x0,0x10ee0010f20181,0x10f20081,0x0,0x10f60081],#[0x126600126a0181,0xf6cc80a6c0190,0xf70ad0b180181,0xfa6fa20000181,0x0,0xda4876872000ac4ae80000006d8ac80000000686,0x0,0x8cab1caec6ec6e00289,0x6e0b20afc9f60210,0x6e0b24b0137e0210,0x0,0x0,0xb280081,0xb380081,0x11a20081,0x0],#[0x0,0x120a0081,0xf74b2cad0018a,0xb30f780108,0x0,0x0,0xa70b340106,0xb380081,0x114eb3d156018a,0x1156b411520188,0xb44e380108,0xa74b491560188,0x0,0xde4fb2000b4ca780281,0x121e0081,0x133f2e20181],#[0xb500081,0xcc4000eb0b54eb20286,0xb580081,0xb5cfb00108,0x0,0x133e0081,0xa7cb0a0106,0xb613660108,0xb640081,0xcd0000eb4b68eb60286,0xb6ce3c0108,0x13aa0081,0x0,0xb700081,0x12360081,0xb740081],#[0xa7cbfe0105,0xb7936e0108,0xf12ec0b7c0181,0xb980081,0xba00081,0x11de0081,0x0,0xb380081,0xba00081,0x12ba0081,0x12be0081,0x7312872c601cb,0x73128b2ca01ca,0x0,0x0,0x12e20081],#[0x0,0x0,0xba20081,0xad8000adc7446feae8000702da80000000000000681,0x77cbecb088d2ba8029a,0xb080000000007980401,0x7b510ead90fa0000291,0x0,0x7e4b800106,0xb840081,0xb880081,0xb900081,0xb940081,0x0,0xae00081,0x810703112018a],#[0x834703116018a,0xa88a467ae018c,0xaba0081,0xbaaa88b0ab380000287,0xf7cb10b2cb1802ea,0xf80b30b140181,0xb251ca0110,0x11ee0081,0x904b1c0108,0xb380081,0x11f20081,0x0,0x11fe0081,0xc260081,0xb38b640108,0x9349d60106],#[0xa5a9a6b28a88028c,0xa88c889b2b38000038b,0x9fe0081,0xbb0b44000bb2000b46000e40000000000000b980881,0xc24000000000000d18000ba0000000000b520000781,0xb48dacb5a000b3c0281,0xb48000000b4c000000000b5e000ba0b40000000de80000000000a81,0xec8c22c20b54eca0291,0x0,0xb700081,0xb2d1ae0141,0xc2922e0110,0xb54c24c260190,0xb64b660110,0xb660081,0x132eb6123201ca],#[0x134b32e014a,0xc26c520108,0x954ba800094c0000281,0xb68ab4ce80187,0x13b60081,0x0,0xc520081,0x0,0xb7c000000000b700281,0xb880081,0x12de0081,0xb8c0081,0xadc0081,0xb940081,0x99caec8c8018a,0x0]],#[#[0x138a0081,0x139f39a014a,0x13be0081,0xb209ecb1e0281,0xb2aa58000c96ba80289,0xbb0e440108,0xbb4e480108,0xbc8000000bc4cc4000bd8bc0db0000000000ecc0681,0x111e0011220181,0x11220081,0xbc80081,0x71acbced4000e560281,0xed8bcccc4c10e5e028c,0xcc4c14ee0bcce6a029a,0xbc00081,0x6e0bec8ea6ecc1802b9],#[0xc1c0081,0x0,0xbcc000ee4c20eba0281,0x0,0xc240081,0xc292220108,0xcc4ee8bccc2cebe029d,0xc300081,0x0,0xef6ef0c340181,0xc38bcc0108,0xbccc3d23a0188,0xcc4000ef8c40efa0281,0xbd80081,0xbe0be8db4000000712716000bdc0000000007440689,0x77cc60bfc8ee0210],#[0x798bfc0000181,0x112600112abdc7b40292,0x0,0x7e4c480106,0xc4c0081,0xc500081,0xc553060108,0xc58bcc0108,0x0,0xc5d3060108,0x9beefcc04c20e7a0293,0xc291f60110,0x904c180108,0xc34f04c14e860281,0xc38c04010e,0xc3cc051fa0181],#[0x0,0xc38c14010e,0xc38c2c010e,0xb960081,0xc400081,0xc44000c5a0181,0xc500081,0xbe00081,0xc58c04010e,0x8c89a0bec0185,0x0,0xc5d2fa0110,0x8f2cf4a88000ca4bb8c68039a,0xa23202010f,0xa220081,0xc84f84014a],#[0x0,0x0,0xa2ea460106,0xc880081,0xc6cbaa0106,0xa2ebaa0106,0xc70bae0106,0xc6cc620105,0xc70c660105,0xa320081,0x0,0xc9c0081,0xc78a560106,0xc80c90f880192,0xcaecbc010e,0xf26f24cc40181],#[0xca8cc00108,0xf32f2c0000181,0xcc40081,0xcc524e014a,0xce40081,0xce8cd00108,0xcd4cf6cac01ca,0xcd8cf6cb00187,0xf34cd4cb4f4602ca,0xd02caccdc01cc,0xcb4f38cdcf4e02cc,0xcdccbef3c000f520281,0xd06cb8cdc0181,0xcbacb60110,0xcc40081,0xce0cecca80000000290],#[0xcc0f40ce0f42028b,0xce40081,0xf48f4acd0000000000cdacfccd80488,0xcfccf4000cf6ce80286,0x13ca000674000db8f8cd1003cb,0x13da0013ded1067802c9,0xa720081,0xabef900105,0xd088833d60188,0xb360081,0xd140081,0x0,0xd180081,0xd8103e0110,0x12a20081,0xd48d6cd88000d380281],#[0xd54d3c014a,0xd74000d78d58d40034a,0xd5cd44000d680281,0xd54d80d580181,0x100e0081,0xd940081,0x11320081,0xda4000da8d1d0b20289,0x10b60081,0x10d60081,0x11d20081,0x10ee0081,0xd9cdad14e0188,0xda8d350fa0181,0xdb111e014a,0xd34db51260188],#[0x100a0081,0xde13aade4de91520286,0xe08e2ce0a0188,0xe30000000e1a000e1c000e180581,0xe46e40e3ae44e380289,0xe2c0081,0xe411c51c60190,0xe94e64f24edc000e600326,0xe98000ec4e70f24e90e74000f18efce780581,0xec8eb8ee4eb0f24029b,0xf64f58f5cf8000002c2,0x137c0081,0xfa40081,0x0,0x7900081,0x10070760000181],#[0x0,0x0,0x13540013208973ac0281,0x0,0x0,0x0,0x107a0081,0xfb80081,0x135c001324b633b40281,0xfbc0081,0x10060081,0x0,0xfb80081,0xfb80081,0x0,0x0],#[0xfbc0081,0xfc4fe4fd8fda67002c2,0xfe0fd8ff1250fd002cc,0xfec69e0000006aa000000fe4ff0000fe800006ca,0x108cffc0117,0x10090040013160281,0x106d1190100181,0x106d0140108,0x102503106c01ca,0x112d0290690fc00002cd,0x10380081,0x106d0710490411000291,0x10840081,0x106d04c0108,0x10800081,0x10951290980181],#[0x111506909c0190,0x10f00081,0x11380081,0x115913d1340181,0x10211411480192,0x11491450540188,0x82a0081,0x69b2b116d15d16117c03a7,0x7b715c0105,0x13391d52b40185,0x11d80081,0xa6b188a6f168025b,0x103a0081,0xaf31800012c516cac716003af,0x11780081,0x0],#[0x0,0x0,0x9651b80141,0x0,0x0,0x11e40081,0x11c918000117c0281,0x11ed1840000000000281,0x11a49711bc0181,0xb131f11ac018e,0xb920081,0xc0b1f91b0018e,0x12f8c560108,0x96a0081,0x11840081,0xc860081],#[0x118cc931880187,0x12080081,0x120cabc0000181,0x10ba0010e2ac002c2,0x12100081,0x8868cf3452d91612151980391,0x119d2180108,0x121c0081,0xacd1a51c00188,0x11a92200108,0x0,0x0,0x11a9224010e,0x12dcb920108,0x1349230b3e0185,0x1234ad31ac0181],#[0x1238bd31b00181,0x123c97b1b00190,0x12440081,0x124ccca0000181,0x10ba0081,0x11b91bee14fc51bc02c9,0xfe91b80105,0x0,0x0,0x11c51c00108,0x11c51be0110,0x11c80081,0x11dd1cc0110,0x11ed1d8010b,0x12012080106,0x0],#[0x0,0x11fd2340108,0x11e80081,0x11ec0081,0x0,0x12451f52251e4048e,0x11f00081,0x0,0x12291f51e40181,0x11fd1f00110,0x10c11e00105,0x11fc0081,0x0,0x10c52000105,0x12580012100181,0x1204001240ff52fc0286]],#[#[0x0,0x12292200108,0x10d122d2200189,0x12340081,0x122522d2280000290,0x13692300105,0x12440081,0x12412480108,0x0,0x125d0ea014a,0x10e60081,0x0,0x0,0x12600081,0xb160081,0x126d27d2e80192],#[0x0,0x7332b12800000000290,0x12b40081,0x72a0081,0x0,0x0,0x0,0x7dc0012940181,0x0,0x12812840106,0x12880081,0x0,0x0,0x0,0x12840081,0x12880081],#[0x0,0x0,0x13880081,0x13900081,0xdec0081,0xd3d2940102,0xd50dfd2940182,0x0,0x0,0x12b52a40110,0x0,0x0,0x12ac0081,0x12b80081,0x12bd2ac0110,0x10192c00105],#[0x101d2c00105,0x0,0x12c40081,0x10340081,0x0,0x12c80081,0x0,0x12cd2fc0110,0x129d2d80108,0x0,0x12d40081,0x0,0x0,0x13000081,0x0,0x0],#[0x11052dd2d0018a,0x0,0x12dc0081,0x0,0x127530c0105,0x12e00081,0x12e00081,0x0,0x13092f92f40181,0x13000081,0x13093040108,0x106d3100105,0x0,0x13400081,0x13380081,0xffeffb0460000000281],#[0x1318ffe014a,0x0,0x6ccb020106,0x10460081,0x0,0x131508e0000181,0x6ce0081,0x0,0x75537c0106,0x0,0x0,0x0,0x6ee0081,0x8fc0081,0x0,0x0],#[0x908b260106,0x0,0x0,0x0,0xa20c9e0106,0x0,0x13453280110,0x0,0x0,0x0,0x0,0x0,0x0,0x13880081,0x0,0x13900081],#[0xffa0081,0x0,0x0,0x0,0x0,0x0,0x13180081,0x13180081,0x131c0081,0x131c0081,0x0,0x13213553280000281,0x0,0x0,0x0,0x0],#[0x0,0x0,0x13240081,0x0,0x132535d32c0000281,0x13240081,0x132d3640108,0x0,0x133c0081,0x133c0081,0x0,0x0,0x0,0x0,0x0,0x0],#[0x96a0081,0xc860081,0x13493640108,0x13493680110,0x136d350ad2018a,0x13713509760181,0x136136c0108,0x135d3680110,0x13613700110,0x0,0x139d3780108,0x13a13780108,0x0,0xb26858b060181,0x0,0x13880081],#[0x13900081,0x0,0x13953a13980000281,0x13940081,0x139d3a40110,0x13a13a40110,0x6e13ac8e26ed3b002b9,0x13b40081,0x13b40081,0x13b8a888e60187,0x13bc0081,0x13bc0081,0x13c40081,0x13c40081,0x6b13d0d0a0190,0x7c80081],#[0x13d47f53d00281,0xfcd3c93dc0199,0x120c0081]]]
set_option maxRecDepth 16000 in
def hints7 : Array (Array (Array Nat)) := #[#[#[0x4205402e045c1ce0290898088000027010007c06ea,0x450096000023810c08804202a81740488,0x1d0000071800023c00007a03c000011008b04001d40688,0x22412208e041021410808103cc20c04ba,0x14000d86300000000bd082028c16809f05282d80698,0xd406e83880181,0xd7072837c0188,0xe60708380018a,0x10608484540181,0x10808b04280191,0x13c0f70c5000011d09600000510,0x3ae63012580008e00291,0x8fc6380ec801849e02ea,0x90800431d098037202dc,0xde00105300048de40000301,0xde80005320061b100120301],#[0x4066c60000df000053400d00000000481,0x43e64652780008f00291,0x2580047000191,0xdb00040101,0x11e80401e304c19385a803de,0xd9c04e00000007ac5f21da00000003cc02522a87743b81d80eb138408cd,0x2ae00843c202600f80780a81e008000003cc1e0000077c00036800011580967,0x5f41120000da45a80001080cf040e00000008a04122082b904340a245701381640b53,0xaf25a17700dc2d933d2b50b8c5ba00081543d606fb,0x130808e0101,0x19f00825c81de80000921ed37602dc0004c400017800a20729,0x408200193f01060281,0x2fc14600000922838000000000574000000050b377000011e08200193f83e20994,0xa1e0002fd0200a506f00000214de050004a02ac1161f3286800000008fa,0x29500001180181,0x28a14b010c0188],#[0xa8055a04702800000281,0xb38abe0000290b64598051165814059a00000000008b000116a8b486e211800000a00b7c,0xae02f2e502c4bac0292,0x37200003e800000000000006f203b82d896200030d00000ea60837e0000c380005750000000b0000018483de00030c00000000ff1,0x1de0ea872a0630000e340313,0xe949ac0f2a31ce7000038b0000ed41df0000310f000003ab08851920003c81cc80000adf,0x19878238f0000ecc0291,0xf080000681cf0ebc0290,0x3c900001b07a00020000f2c1ad3ca1e983fe05fd,0xf507c2072039c00c0fb0001ed0f540497,0x21a00007f83a41c47b63df00001dc0f607e8000f6000000000001da0881,0x879f10f5800008d0464f6600007900000000fe0909ee81ec0791,0x3001483f105082bc00800020e1024049d,0x2c21453f205102c000a0001f95028049d,0x1fd82a081600521702e00301,0xab09d42807f8400060800081842f05990800586],#[0xfa0a203fd1fb02c48600c505d1034000000051800006e9,0x15c3ef0590c4a0004012c20fe41664272098ff800000000000000003f800000001840be00010600c8b,0xc300010a08320c221880000000000628000b0242c28890cc17e0c4000108c83c00021a90880bde,0x10e487c00028e800086c000003034400f43f0661100196000067031c1ab0d021d80000ad0,0xe300380000181,0x35089c0d922380000301,0x1ae000228800089200006d00000481,0x720378010f,0x44a07011480190,0x44b22683900181,0x121c00000023411b800000000011d000046b23991a41dc58526e000090811107980001d400024592300dff,0x93a00024a92ac22402e8000000af249200003f49480fc2c303e808db,0x12d80081,0x36898e00000013180084d000004140488,0x281940800057b28e14240388,0x1082b394780191],#[0x440216524291147c02c7,0xa4211100014940211,0x15400005512be95a00308,0x803a60110,0xbf00088000000b100000e38000036000000000023706000500240892,0x18e17502b00440290,0x5e030000049824a02e7,0x9484a00000181,0x12900003702500281,0xc80c982520190,0x9c80006220948060348034a,0x2720000000000256000195000000000040280002de0681,0x2743e6800000000000000001846243ec8068266064d,0x0,0x1bc32e1220cbc3202456a90000038000000064400006e3,0x18993b2014a],#[0x2d0bb40000181,0x3d0bf41c001ff,0x5fe0081,0x13b06dd1160181,0x128bbc1c40181,0xca0cc82720190,0x148bc40000181,0x5ea30e0158a557e80290,0x14b8cfd7ec0181,0x6820e45fc00005320292,0xd0c37229f4ddafe911a036a,0xbfc000131800005c00023c400026418900000008c306207540000892,0x13c292700007ac00000000000000000481,0x27a46a80017fc000000000018c62a47980003ae064d,0x23644781d947f800180027c0630000c580681,0x27e48180003ae00046a800000062e60100001b00653],#[0x9404a2b14462a3100000301,0x463095019673b0002c58e32000000000019005cb,0x123ab6a52600000000005200f6c5da3161070a889388ce00000e40b4094c,0x19400012fa34002c00014d80004ac0501,0x52723484a4a4218c1278420000013800056c26d0002db800007ec,0x5703df46a0000000b721250a040000491,0x49c2bc07300005128d80000f856e80497,0x5bb23684a825200026c535203dc,0x9784d01d00181,0x2f13201d40181,0x9b04cc66a01ca,0x994cf60300c683aa0281,0xeb98c99f00190,0x63447ab3e8198025d,0xc6c25c4ba80019f80004f3800043e0542,0x32c0081],#[0x35e0000000000352000000000000000044b80003820681,0xd6898000028a2412235de00390,0x24b2393bd12ea0268,0x9c04c466201ca,0x31133035c01cc,0xbb56402ec02d00000b63e31f1000007603a000355000008ac,0x13a1d118f027a02ca,0x6ac0f907d60192,0x243356951e0188,0x3bd87d00101,0x27c01a0000acc00100e00c033851c0491,0x5e6064000050000000001a051c000048e,0x1421d20ce429202ca,0x3303f06ae0aa00000001bb18f82920499,0x4e999009100181,0x13da6f80000668000d5e1370fe80000481],#[0x92219c0d8850c6740281,0xcf04e80110,0x1f7358074a018a,0x6b10fc07e20192,0x508922000000228ec28000238c0002ac0ef80021946c0000000000072e00000020208f913700011c20000f08001774d640000fe253c10dc,0x4641f9b5981d80211,0x2860002f311ca00023a0001350d0000000007fad681388000496b19146bbe800000000000000000000000000d852a0523c0483c21141,0x36a1b344c8aa800002ca,0x4921fab5a83680211,0x3fe1ffb5b81dc0211,0x466200b5c01e00211,0x3bf08040101,0x476473bbf8496021b,0xcf1909ae40181,0x164c0081,0x16440004908df8538b1e5d60001ae800091000000003f774c0fc1650088e],#[0xa7134a0101,0x1f02960321b4052803c0394,0x1f803c0108,0x5a61a0bb464000000000006040805a194b807a0617,0x330e2c1e40181,0x340e740000181,0x31014a60101,0x553800188400000000001a0644554800043e064d,0x106883c4220181,0x350e340000181,0x360e7c0000181,0x74a0081,0x74c5650000de00005e40a840602e2050b,0x248871d13e0181,0x59202d5ab8bec6900293,0x16582086c8018a],#[0x2a817300000000820001df80000680491,0x370f140000181,0x3130ae60101,0x15c20081,0x141293f00007b400000000000000000481,0x115a3880e78e0958e0310,0x238f1c7000190,0x1e48124700018e,0x5ef80f45a00191,0x78a0001e8b138dcc3741db81b97c204d9,0x83234a02a8fac0000290,0x7e234c20e80000ae0290,0x5361f5b14084e0281,0x18a400021a95cc7e20289,0xa70cea21b90041e803cc,0x53a21db410446020b],#[0xe28724c9001ca,0x21c8001a200000000fd4a780388,0x80d17c42ea5811bc055880e03c5,0x3f1000006203848a1550000a7c0411,0x14b235e10d80015320301,0x8d20f667496bc8ca0297,0x124da1e4950e496d5142034a,0xd4156a00011280015820301,0x5582235598884c9402cd,0x45a22b3262b3c00002cc,0xe11572388113800158e0301,0xaf11dc2bd477aca81f003dd,0x11e465d22dacb85700290,0x1184cc6b3647f0af01f4032f,0x155e0081,0xc0640b2812e492000281],#[0xcca2b80002ce12040281,0x5a6b940000ae120800020694100000481,0x11d59ea2b6677800120c00052f91f56740005280001a064730002cf172c094a,0x640000ac02102a602cc,0x4ce63901c060c5405ac02186b0048a,0x50c8db81100181,0xd992f60101,0x36207e02cc0450db05420315,0x2306d8010f,0x16b03620000be805860401e145011c0481,0xdc14320101,0xc6000035800017800000000000005cf00000000000681,0x1700001e1440e250926c5c43bc0001d08c1003e013034894a000000249000000000000000000b9b,0x2558000084d8a20801c96cc039b,0xb780881ef505b63882494117100880000567,0x56a92740000181],#[0x93a0081,0x16c1838b7667b000136c830a631e224980944e3787000000007eb,0x1071e200002e69744c28031a,0x1079e24000569ab5cc2c031a,0x1ca8241b2092d181000084451621180012580001ca145c606088b,0xd9125c00000024dc72e3042120000000d94290946812400022580000000925,0x78c176c84c0190,0x17300342681948750e9e03a05fc0000001c300002b806f7,0xc1e428057ae69d4002a4,0x2153c68d0a0191,0x858ea201818541620292,0x3ea000000284485c9550000c51d480000002e703fa0691,0x3a9800031a18e2e789a448c03b00003fa0510,0x644ed30003490000c841ba183e54443000012c800060500002bc000bd27540001e40ed12f70001d9a00000000012a6000000000000010e7,0xcac54200005783020288,0x21a26f83406580000000302332313800000000041a95106ec87879200000000a57],#[0xa8c00032d0874658328000275d60604d0,0x8640001863cb00003242a40af80000481,0x7971a148680190,0x54a2343cd01f8020b,0x23e0c692320002a63cd858003e6,0x6d0b0891c54e18e22a5e7403ac,0x9281bc4483d00aa002b6,0xc8302c3359a3c6785f03f41b206f00000c1a0fc2c406e1,0x5bd294863c0001bf00016f80002a90000000b7e7a2000086800000000000000004e02e10000b8888d08e00200db7,0x688346000059043a0288,0xd184320101,0x3d295560101,0x7000000000d780000000003e1d26108c0004a917a80003398b1174034e6580d41d540b325d19dda500cfc,0xf5021a0d60aa80215,0x6bb223402c1fc020b,0x5562353d50200020b],#[0x2ac3d584660188,0x44c00011346ce094293a4e12720321b30000000000293371800008cc,0xab61b8113012c52c2ad37200000001b580c86dc068c,0x73c978c89c0190,0x22902de164bb235f80000680390,0xd92bb485a15703160000b300d0000048b,0x39b8abc0101,0x8149b5c8a80190,0x7ae267cac001d3,0x92c1be4493d78ac402b6,0x6f65eb1b280006db0000000d8e00000000d10ba0003fb00000000001be405c2d100f80cc2d831b03800037500000e76,0x33489840001c2000071000005c80d207a0008480000000bb669542e000093c1c10b10da200000000017b00d3a,0xa685a82040181,0x27904100f40281,0x46c202b98820c0211,0x80a108224b3b0b8602e2]],#[#[0x6ad2374030214020b,0x23823d4cc00191,0xbc84dd92083fe0201,0x19a13ce0101,0x10185b17ac0190,0x2f604020101,0x13f266c1c9029873002d7,0xa785b868a0181,0x3800081,0x344887e0101,0x1ac49308940e13e10000030d,0x488203af70acc020b,0x1d00268750018b,0x0,0x7542a715d800207803e06a00e00000490,0x17bc04201d0dcc78002bd],#[0x77d03e57024f80000001e419f400000037693740003ca0281af877808ba,0x3ae5f617c80004801ea00007640000002fa17c83d80000000000a5c88e00000a00004e22c107a40001e72f98000000000410000010a8,0x19c883c0101,0x88c10c62a0ff8ae80288,0x40260544811d64706020000868a540000a95f1c576822000000000036131580000ad6,0x3f022a3160af0020b,0x7e000020400000003e600010d00000000003ad090cc5a00000014acc4465038d24500002be30400000c8e,0x102598522a1f60000000000000000089cc5c60a15f8000e366233ad80000974,0x612082dc743f4667000000096100000007f0a31000160a45cc224fb8001d740af9,0x18cc0081,0x334809a0101,0x3cc68245b180914000000000000009c1f880018d200063080007e0088f,0x18e044a00010600a8674000164813c0481,0x63916500780a021a00008980390,0x17d18e83cc52c2ad000000033b02898e8000000000000000000000000000000000000000000000103882041e227000000000001e31d9f205a820d0000000000892271a08c1571,0x1d78c80000222000000065a00000f0cb200000014b44ea9b0000085c4522770000918cbc000000000035875e335079c0eef],#[0x1e910f8850018c,0x32e80780101,0x19880a466300000003d80000001f305ac01e00008a4cca895000209c0971,0x1158000cd622c170021c0323,0xae4aae0002cd400000082823f48bc00000033799c4cd80001b319c008d1,0x2e911899cc0190,0x8d41106751198b600288,0x11b0000cec23717102240323,0x8f80000000000000f9e23c11c800000000033d94c000089624248eccfc000341056e0ae7,0x122144e0101,0x1a18a2d50f922841602ca,0x48c51b92389000286,0x344092c4922db00000008a20e50000000050b,0xba81cc45234489300289,0x9e800003d000004a00008a000000006600000000bc0781,0x52000000000017c00000000009ec00000000000d00681],#[0xb82e5000018005600000012b81ac0000000000b740681,0x17600000000000d6c2b606403a00000d800000005d808208cb,0x0,0xf58000b8c0181,0x0,0x6fa49a80003da0241,0x12d915e0760e797f1ca44be54997783f60510,0x23977015ee5620a800096803a8,0x13000006d40320000092e5820b82dc000050e,0x3800b4c160005af92980000390,0x2592d9c09e5b8256020005a039d,0x4be5498894b785c625c00004360494,0x0,0x12e882a0101,0x2601ba897800020b96f888a038c,0x76034680000181],#[0x950d1c73e0000becec200000000000000003e9800000033780001664bc33c80009804b2000000000069b72e3c2c0000004abcce8000000733250095c4b6000000097000000012f800016d9,0x34a878e0101,0x26e081d39e000000271d42a6fa00017193969ff00017180002db17693c000000069600004020d96,0x5b20002ee000079661100034c1a640000000001a5c4e402681e1d88e5e17c8000000d3400013c24784e8000000000000000000015a4d3669d1b50bec5720000000000929176906c9d8000000000000018ec,0x3e02142f00840bc80000fc03de,0x27d00001000002860219a7c0411,0xa1c0880f9800128a0290,0x458001d8e944292148812800085f00000f80006a013e0a205010450001d8c9450001444a000b98,0xd85000146813e0201,0xa240000461490a220291,0x806c38284a4c0253,0x2b696341420201,0xb1a52f29314300000287,0x4c2454a0a0002b73530ae603d2,0x6a48000a2a507532364928e0000000000000d450000001a9cade2dc35140005700000001aa000000017b8dcce3029080000000f9b,0x5720001a1400068400015cdac40481],#[0x35c0b606882ab14e022c0313,0x1530a7400048b8000d140310,0x1588a780006b516d8d180310,0x37502f400000043002f66db2b2b75502c6f62f201f0a686da2b235b0a6a000000000102e0b0e,0x42e0081,0xdd62bf80001460201,0x6e40000aa854028a1a60b28038a,0xc480002f80002ae026800054605a20880000002b500010aa6a03408001bb400028e0d68d4e0de5,0xa9c5424ce958117654c0001a900000517,0x1614b5cddc3489ae82300311,0xd2a6d62c4b778ae40281,0xb0e69334216d1bc00310,0x15c8d0809a6f10000acc6972c580000000510,0x2b941b800058e0001b600700390,0x15b20e05727271698000e041f8380264003a04e2b880010702c00000b2000071c0001bfc57a0001608a7e00000000001480fd7,0x2aecae40101],#[0x7648001c4a0007644428000e6800001f80000000000000b225722c70001c1a57370900000000000001b71c1c00055d385c000ec936e800000000000038900000002c800000000000000001c3800000000000000a50003831c2658f00043081480000000000000e157283b201380007060000000000000000000000070a3840000e1600000000000007080000000000717aaec0000007080000000e2e0000000000e0f0000001c1ae1870f0001c1e00070fb829cd2e0e0003944000399a,0x2cc000086804a00041c8b280386,0x72200014cc554898000000000000039180000007ff0000a840000000000d505a20002b9813c0002d4000000044400000000a80007210000b5800083a2af0850147b,0xb700a300039600000002de0b64dd40000000201cb800000017d8b7c0000000000d08d8f0001a6c0000006c5978800000000016a40000007292524000ad66c59718000149a,0x6aa08d1aac0005c10003980b8004ca,0x170cb88e623569af02380311,0x1ae40006ae000174dcc80481,0x57882995c201cc,0x2b84d640181,0x15de6fa2e400015e65fc575ab94000ad80000b6c0006b21178001ccc08d0,0x35c1750d620190,0x17880002d90001145cf86d449dab6800005330e80000000002fe00000005e02ef17d80000b66,0x1d040081,0x1d280081,0x13460081,0x1545fa05dbb18de20281],#[0x444985a12c018a,0xc18ed80000000de50986918000c340009a913440010d04e500000f261027780000000000000000d7c00083c00000000004a180000000000002550c1060676d000000061684c00009a616d9,0xd14269e0415f05619f8cb003ac,0x1968c480005418000000b090000814d000590,0x1a09e540108,0x36007a521a77c774000000000000000000240000003c00cbceee485bbb00001e78d30001dd400032500000009130000001e60f8c31a079400000030f1a180005fe0000000000159e,0xf5421b9a2023c0201,0x66e1e700a0000cd063677a3bf863290f3102dc400000000000016def360000000000a6810ac84866a0003231a2800000052590edf3c000000000000012c6,0x37a0000000000376000000000000064844d80003860681,0x87268c199bd780000297,0x147a64c109885400002ca,0x3d800a20101,0x3021a61ea00181,0x1a9909af520c29954cb66a70c202d0cb465400043110980708,0xf6621e9aa82400201,0x220bda0d5c018a],#[0x3e8171ef6c01b2e2c8860001a980006aa0003421b30000b8d0000001ed49330f4bdb80000b98,0x43f35c0d15f08029a,0x1b500006fa3420b74000935222986cdd400000019f00006b21adbe980a20929,0x50928eb52cb7069c0000000ddc0407,0x2bfc0012c134216f01000401,0x1fdc5be71582080000007138000000fb80001684000000037167c000000000253dc5200033e00000006b436f8000db85970001a11f741151,0x863000000100800000000000000003fc4000000804000000000000000000000007f83f500000000000001f9a0007e580000000000003f19fa00000001b780000000000000000fce000000000000036fa56400000000000000010097f31a84000fe486900000010060003f4c0000007e88000a3e6a07eb1a680000007e900000006a3000000000000028f02d000061a0003f5cd446b60000000000000000000012000035202b80006a50003fa80000000000000000fe500000021a60000000000000fca0000000000fd5000186c0000007e400000000000002bfc000000000256000069b00000000000000003f24000000000000000000000002bc00000000000000000000003f300000000000000000feb000401c000000000000221900900000000000000002bf80006b77ec00000000000000000000628e,0xb46b457a97195cf00033d08c4d6c04e9,0x100c2249af02440201,0x1b6152a0101,0x1b7000105c02d0001b9600004000000010540002534b5a00083316e814a00036f0000ac20006e7c1580000002ae9b60da80f2f,0x2f6ba261089510001ba0de8a6a7428000000e8783d179c00000083e17a40000000004248bd60bd3,0x42401520101,0x84f00021480181,0xe0419000000002560290,0x5f1c200000181],#[0x38006a41780190,0x70437f43583660211,0x1bfa1a87100e29c2913a034a,0x7023864360e0c021f,0x7043834350e1c020b,0x70e0001c300007120001c2a1ac0481,0xe210d844786ece240288,0x1ca01847760000338348034a,0x1ac0000001c90ed00c40004378e900490,0x77a0634380e580281,0x1df0e9872e3904388198036a,0x10e43911cc0e9c77e0680000e2804f1,0x834ee40d43a300000000000001d1147f0ee3a923241a473c3931d4135409d1,0x7643ac43c8e4073438d1c7800004d0,0x1cd8e4400038d43d0eb40323,0x87b2c5c00072800043f00000003c703380010ec00000000008be52280021d073638d1d70000000000437000073e399000000073000026b83be126f],#[0x4427863b643a8e7c028b,0x43e0ec07483a51db8e80032b,0x7643c40000e9876238d00021b40491,0x10dc3a71e280000201,0x10fe3a843795607600000000eb90ea87243a000000000003500000003a90000ee00003af1d58eb40000001e3a1f40eaa,0xe340008761da80000000001db0f180003b71dc042e0696,0x1e1000000000000021f078687b084c000000000000000000087700000000000000000ee878e0000000f180000000000f140003b90000f010fa00000001810f090a0000efc000524c3d00000003bb00003ca19bb,0xf3c79c06d1e9000000000000004671020001e8937a79a10c8000f300917,0x1a600003700000e808180000000e9000000000000000000002040881,0x1ebc0001140000000f640000820380000000000000000000007103a80000f200000000000b81,0xf720003dc0000f580ec08380000000ed00003b80000003d6c41820c0892,0xf48820000f760003db843c21a0003de9f04f7200000003d821008ca,0xf780003e280001fc0000850000f600000909f1c23e00000044201f8090b,0x11808d1ef80001190001efc0000000001f000007c60001f1c22e7c1000441822c0dca,0x15b82d957784503f20288,0x1a600005a800014c09700002680481],#[0x3207d23ee053826000000000000000481,0xf9c13e09b20c8ffc1a40000000fa004d2,0x2580081,0x0,0x0,0x41a064d01c00009c00000000381,0x2ec1400ae000102000041b055027404cf,0x41d278d0d001c1,0x5f82e415a09e1f8028c0000001f680000593,0x1f995160110,0xa220f900c0181,0xa29f50fd00181,0x80a4212168fd47d63fa000222004c5,0x2b014a0a905e00000281,0x1038a8b3f721182c80291,0x103c15e3ea00000008484161f882a00495],#[0x2ac8643eb443800000041000000001540b31fd1094068c,0x84c40420882c00253,0x160c00041700002c40003fa1f70fcc00088900010480000000000f908500001fb12dc7e040600000000003f51fb80000ede,0x100016c00000000000000000490000802434214830c0004f180000000892,0x41c05c10101804142019058038a,0x41700002e4000406216831510e41520282e8060d,0x41706202f800000005e80000008882080000856412207105481800000000000000bc216104c00043220680000d91,0x84c42421502c20213,0x427000222418241a2100000842000219106c86845e000107485a00021590948520000000f940cb0,0x0,0x10e80000ca06490f00281,0x10dc87043d220a22819a442279433c04b5,0x34c0081,0x34c0081,0x44f06a83600181,0x45022403680190],#[0x112c00045044611300281,0x47b80003b6000000000000111e46f80003ba0601,0x151833789626c83ba0295,0x112e548aa403a00201,0x0,0x2b086d60101,0x11651344d822d03b602de,0x116d1380e8287116e0dc45ca2e143a04a5,0x3a113a4e6a8794ea0301,0x11720081,0x11749b645ba9de28002b5,0x11780081,0x26d117c0101,0x118d14a47024280008ca000000000000046d29b43b406d5,0x48c0001370906000457000000000045980013620f000011c48d2472233000000046d00012188ea8b1453000000000000011bc0000004511184ab20000000000000000452000015d4,0x120891048a00003c514e47923b03a40496],#[0x23ea2a800000000011f0000000454a434000000456000000048300011e000000023da2a516000000000000008b423f000000000007a00000008ad000000115048900000001592,0x48f000046a97248d090a3480392,0x126c6a12ec0185,0x9e81f6c5f84d60207,0x9ea1f3c6004ca0207,0x11844f8a7c03ec000491248c0380401,0x93c1e18eac08a0215,0x126c9800f8004d2a517049327e80000004a307aa2dc0692,0x13049380f900000000288,0x4b1000000092400028514002068d500012a8b0c000000098e00055a00000000004a424a13080d81,0x2b52851760f74680bfe0373,0x98a4a646c8d820207,0x119090e19fd2900004c80000d0e00000024d12981f00000000d0f18c0f5000000000057a0000d0b1bc8c700000000007d5aaf000121000000000000004b525600001487,0x25700009a44ad232e3900381,0xfc25894e60181,0x47292c80de4b280003ec0341],#[0x12cc0004af09ee3981f64b00000000048a,0x134c00000025a00011d24b218ad2d404cc,0x5132c192dc0181,0x47592e00101,0x8f22b013240000fd25f14480000fe26100000599,0x4cb47a14500188,0xa2a4c525f83611ea13da66028404c6,0x133d1ec516052131002d2,0x4be268981e0185,0x4c500000011fa56200002bd1e0000000133462b4b7481134c0000003bcc0009804c800023b91f4000000000000000047694640f9c,0x133c99a903000133899690500000000000000000000000000000000000000006011791fc000000000120000007f23fc9924d1000241caca000000000000000000000009b6000000146c00094c07592309749b206d914c00000026500001d39,0x64134c0102,0x4ae8dd4d948484a602a2,0x12aa6b80009b44d526b24280381,0x0,0x4a136c0102]],#[#[0xe5c000ade4ef2f1644c0385,0x102061c06001ca,0x216271246c23000010d000124457348e24680009280001558000000000248c098e,0x50519bc9440185,0x6711cd816541c0287,0x13a096906349292ce0281,0x27315d8a1c00049380000305,0x13a00081,0x49201f00101,0x4eb2c18000000102000024c0004e92750404061f,0x0,0xa244fe00013e49ea00028024e09dc10328403a406f0,0x93c27814500190,0x24b000000023b13c09f400028a800000093d4a224c000000000013ec00000000013e000000008293d800000049524cc0ee7,0x49f13e4a2e00027d00000301,0x50100012209fa50628ca50003be],#[0x15e8a16333ca280000305,0x244a8680b20201,0x2879438014a,0x1040000000a26510288960c0490,0x28a8000a2800004a2524a2410528b000000051728d94640787,0x1484ab20004a6948c0281,0xaa65274a714a0022d,0x2aa14a00110,0x53023a4000a6812580015180481,0xa9647dca994bc0213,0x0,0x5714b287e00185,0x7a12b052d2ab25bc43495a00026a803c9590000000af81184c3953408bc,0x145e0081,0x257000017bab500002ed53d00015380485,0x0],#[0x258c0081,0x25b80081,0x0,0xa700004b814dc0005360000e340413,0x14f0a7c97429c92be02a7,0xe154000014ed2e457629d14fc0588,0x25c40081,0x14f00081,0x53e00014fc0181,0x15000081,0xa825432a104380236,0x25d40081,0x25f800098e4d095292ee5484bc953d3060004c080000693,0x15280081,0x54c4d195340188,0x133854f2b2041c0201],#[0xaca5524c315400281,0x38d2ac00000181,0x0,0x4c7855a0105,0x1584ab611400000000288,0xac455e4c90c960207,0x2ae95900181,0x2b2158932e56504a15800344,0x108400092b56d0000c3200056b0000000ad856e0002674079a,0x15c46b51184d000000290,0xd6e0081,0x15d80081,0xb7408002d2bf9b8a02aa,0xf2423e3e400004800281,0x38a096847c86c00000000000381,0x18509a10dc01fb],#[0x43800000000000001c5a1908cd0000000000bfe000000000026e8a8bba000009c1,0x12912692b601ca,0x928938014a,0x498b12000097852200012a0000e30b1812800022880681,0x3e79f304e00181,0xa90940014a,0x49671a1238b600000281,0xe340003d4000000024916d093c0000491,0xf280001300b704960281,0x5fe467a34e2a62e20000001192bf21350ea9dd40681,0xb60e380110,0xe3c0081,0x18d09985cab610000000000c0467700011860590,0x33c1702c0646a80005040310,0x60433c85080007771c822ae03cc,0x8b9b02954e97514300004b423e00033d24a605ad],#[0x110c0081,0x30322360110,0x3bca3b200039130392ea034c,0x5bc0a3224200046f00025da9b159d00012ee0592,0x998e48000000304177000014a80004c80781,0x45d52f226892bb048000034c,0x9b0e4c000000305165a00014980004d40781,0xe50272138800000000013a1f400000481,0xa00e54000000305965e00014b80004f40781,0x166e00014c80000000003d530600000001441ca84f80781,0xa2853e00014030697900003cb2ce400000000000004fc0793,0x60e0a5dac40181,0x3078e5800013d0a096660391,0x6102e0dd2a0181,0x6111cc00002865e500022da0390,0x4f400092ac60d8480281],#[0x3be22b200039930991ca034c,0x14e23800000004d4ac591671010004b852ba05cc,0x1754b3c61589c11c40298,0x177873414133f85080290,0x39b2ef80000181,0x30b170a0110,0x20280008520a3985c028e,0x3c0243600039c30c1372034c,0x16f80004c60181,0x58e0944000b1e1481ce963403cc,0x2de96482e118f0a9852404ce,0x4fa1810b18592021b,0x4fc1b20b28596021b,0xd98540010e,0x6a630c91da2d21f8800165e0391,0xc88000c365a1b5391560000000c11302053b],#[0x27f0001aa000000030e076e2cb5a18dd06c80595,0x232b981bbac3c22b8000f58038b,0x3e920146880191,0x1cc8de144c924d87c02cc,0x39e293549e0181,0x10e40081,0x12500025da0000002954000b868a44a854be059d,0x1486a3f5208bd80000281,0x6222a3daec018a,0x5228ab148e0181,0x35e262e0108,0xddf6240fc5cca024b,0x0,0x1894bdb1f8ba09bc6029a,0x43a0c9901e0190,0x1b30a8130601ca],#[0x14006c80108,0x6290dd9af4f0483f21d855003cb,0x220314a89aaabd4de02ec,0x22982a415c2ea98560293,0xad388bb5f11120235,0x158235e1a72a6515e00089280000000491,0x1142f0644e8aa8000034a,0x20ab1e46940181,0x2100c5a6bf328c7e202a5,0x1550000000c4937f00009260381,0xe7c0001fe80018de0000000ab00000481,0x20bb1ec7000190,0xe95700b18194e0216,0x8413601e10018f,0x633485db04018a,0x31aa61e0110],#[0x1738ab80000181,0x5643520001f60ffe0292,0x16584a45c5454856c02ca,0x22a91df5c700022f20291,0x17202b812545588babbd238800048c05a0,0x16688f61aa2a5e3beb3a59800000000491,0x21482b26838000000f6d8b645e4000b3c00000016611586b100008eb03b63733951f00000000000d9ae94670aefc000000000000000045f0004a9c00012d1,0x22b4f9b0000ae19ca0290,0x4571a020101,0x22bcbb00000ae9a120292,0x3e8456c000683c5800000301,0x55e2d85a20b01d98b3e1588000e803ac0002d2800006dc,0x1d70b0856a2dc1600001698ece3cc2d180000000002d0072007fc,0x7600005ad0000588b637680001b08b489112c457c00005ae80016a0b6600000000000005cd00018e00008b700016a4bc40000000000b5800000005d2000000141800000000000000002d659f0001a2800000035100001bab,0x6a30ec8612b540000000c000000000c016840000000d80a1007ca,0xb482850ed13bed485a524bc000044d],#[0x1682d940004a6639361800050c5ab0b196843020000d600000881,0x2cc4bd94392720281,0x1670db0a200181,0x6c836c2890b386da02aa,0x3a2127493e0181,0x2ee26a8bf00004c90001eb800000000000007140881,0x99a0001c60000e00000000000000000000000009be0681,0x3a30bd80000181,0x20449a20001790ef86b47da0000e789c20581,0x780d1e6c512a8000b425af31d05f004a5,0x1e145ec00000016f0000000943932b1d9b1c2e20000ba800007ce,0x24716c2b555120281,0x16c2a7448e0181,0xe5936ab1e85e400035f358800000080f0f209d2061c,0x17d3b59a6200000000016bcb6426780000000581,0x5ec0081],#[0x2778001a62e5f69eb0d45f0038c,0x0,0x2560d8d752b4e19031f000000028c0f5db24066b,0x18734800004ae63f2f00000000000000167c0003a40c686240881,0x634bc218a3488000000000000000031c5e81e6800000018832009600005a000000000a91,0x614f1c936b6b99040281,0x3200003b5c6b00001a4182c00004ca,0x330000000000000000000000000001951f7064c7020000d100000881,0xd100000001a31e706507de0000cb000000000000000000781,0x1938d960003c990f50ce18549d400004c7,0x41c9f886700181,0x43e0ce907201cc,0x23e0000cf00008bd19309000000000002a1c65408ca,0x1a53c3d90cb4225a0001b3003a8,0x191034c6cd3c44b940292,0x1914f2a0003671e320290],#[0xc9914e0151,0xc99182014a,0x1e6a7b08053231b3c02c9,0x3681e830281980c9991c0349,0x1688f451873241b4402c2,0xc99924f474548000000b466d20c4243e05a5,0x24e31ab5a4255c6a0c946d3264c62404c9,0x64b265635a0009398001b500390,0x1b543123a50001e6116964c2d2923204d4,0x1698f3264d45ad23279e18a36b00000496,0x23928b50000001214b7600029c40000490,0x2534f2e94e00000011a9000000170c0000000001dfa0005bb000000000077ac89000033479bb6c8000b9600000000000000000000000efb18c00000000005b7000000000011b000161c90c7c7c5880011720002dc0000c9e0001b0d6f0baa00028f00001ef8,0x45e9f980000181,0xd2600012d9542993000000069c0481,0x1cd8f38000230532a02d8,0x555ca35e7c01ca],#[0xdb474739e19400229,0xfd48431bc3d0a048bda00036d9d20049a,0x670e926524099b7002bb,0xdba8150ce133228074b34285140469,0x12d169cf0f65536f0cea0347,0x1a84b3400000055092e000004ca,0x3d2259e014a,0x555cc6e62201ca,0x0,0x3cb8690fbd7a88c819580326,0xcae7c4ad40978f4c0000e02110044d,0xb527c8b6f8cf2021b,0xb547c9b700694021b,0xf4e6e10d39596025b,0x15963501934c9e64a02cd,0x71ef9b5c5244972c0289],#[0x3068000000ba2000000196535c1ac00017303ce0000001d14bb2000000174800000034600000005a045d8000ecb0000000000b9c5f10000000e9a5e33b70000ed52f30001db2000303800173c17c9,0x77000000000005da00007400005cc00000000001ad1944fe05e828e195508a0a4d,0xb9e2f50b00000ee48ff9200584040f,0x7a0ee65d10d70bd80289,0x0,0x65b1478000f191903a71f82038f,0x1af4d35974b4225f0001b8803a8,0x13519a7b0d46bc020f,0x16033535cd3ab19780287,0x5819fc80000181,0x14886d00108,0x1b694906d8018a,0xa500081,0xa540081,0xe8173db0d46e4020f,0x0],#[0xfe885b000409613c3786624154000049a,0x3318980b4280f8e01b94036b,0x1990f5a00037320420290,0x46fd33e376943b329b9c034c,0x8194289ba102d3fc21857b803fc,0x214905d66640d06f002b7,0x1400de1ba50361450001a1800000042993420586,0x3d8207eb50262334211c034c,0xdd6823ad48da6020f,0x106d825b0d4700020f,0xf626ec0e0959a025b,0x159a3841bb4cae65202cd,0x1c30000dcb0795d90001d5cb9a66a42b00000585,0x75842c1ec80000002ed00008631c31ff1bb405e7,0x135b9acb0d4710020f,0x26a0bf4f640181]],#[#[0x26b00005fe0181,0x19b00005e013619dc8f15dc00000000493,0x1666cf0479b3686ae02f9,0x2ee91eacf23a60000000cdc8ab99780000552,0x8ec8001266cf48b6aaa59bc03cc,0x177c4728ec891ded40310,0x1a04573671110d8de02a9,0xe613ba0110,0x26d00013c20181,0x91080013820201,0x142a0081,0x5e51d380009e733300024a603cf,0x91592193d60190,0x100000024419a93a602cd,0x91692213de0190,0x122262e010f],#[0x2446bd226d270d3f60290,0x15c20000001370000a0900000000000481,0x915af5138e0201,0x916ab853920209,0xb9a4ca00091e8abdeec0308,0x935c8fdef00181,0x918bd05e3272d4220288,0x4eba0080000181,0x137abd02470e4243e0295,0x3dfa51a0101,0x3e0a50e0101,0x22589bc014a,0x2700ea07440181,0x144e0081,0x3eaa0186720181,0x15a074c0108],#[0x10106562b5000109202cd,0x54a7501518ef00000281,0x3da000000000000000000000000000001038000b2560a1d49f0c0005f90adc0000acf,0x10405f2c741f100017bc0317,0xea8c161ef2ff857200022d2fd80000481,0x60c000000000000000007c02bd00000000007b43aa118000000000030017f00981,0x15cafe800048260100000007a01ef000183405d0,0x7c8428271379190c028b,0x7d0c1c00010a8ae4bf600031300000493,0x8583f06443798b9802b6,0x7c8de862832287dc0313,0xc8c1f931540007b61ff33a5bd40490,0x1fa0fc0000c8e62cb43dbd8039a,0x18400005c4aebd7e8dee0002c9d652b25000000080400000000006fec9000000018583f61538000000c40606314a5500ecf,0x9296f825f544ac942172ff07cc048e,0x410920ebf20003e311fa000000000000000087130980006c00000eaa29b2aa6790000000c3066e3261be40000000002296c28475aff000000000000022be00000000022b711e3ab0fe000000000000018101952],#[0x1938a275ff0fe9be802e3,0x340dbf0ab262bb2787f80319,0x3ac11708e0000000302180c0381,0x3ad00008e400000030398180381,0x65d13912fa0191,0x181c0081,0x27310a190c0190,0x1d1cc5d6fe00019400281,0x8ac4640000000f700000000ff98780002020fc80000681,0xc3e3820fd00000281,0x19c800022f34219fc47400000000011008731d7000000000000000000000000001840c1e1fb000000000000000000000000000000000c2e0001008000000000000000000061330887f01b81,0x1d2080a62f1f5c000dfe1bcb12998804ea,0x22913a198c018e,0x1994a2d613318983802cf,0xe0297a800182c97f6321221d2c04ae,0x18600081],#[0x30718d0010d,0x22615b1c080188,0x2b7314857314f20630c88b4038a,0x22e200000031380000001dd8001c600006553819d64c842b80000860d322f700009c40000004ab18f80005f8000187122621200016a60000002d44000000162b0d800014d5,0x43c3dd111987858466b97019d2051a,0x1a1ec3e000000087c00021a339cb0c0481,0x3af00014a200000031098800381,0x18d40081,0xc6c973b8f24600289,0x22a1748b10c4822000018a40397,0x31480004342c5312880c0313,0x2c630d0000000000113000000000000019582d16290001c100790,0x1e591499a00181,0xc5d00032c083600022780008100491,0x31498d458e89138f98cc031a,0x42f08a928e0000000b20c6200033318bd09400000018a4c6600030598cac6c72000000000b25],#[0x308ba817c40286,0x8b00000000000000c8c00010d80007bc000000000046821e000088c0981,0x8700000000000e0c0000000000000000000323887c0681,0x1d80758c7e64c11f192003dd,0x10f875c47c2470001900c9264d1e880000581,0x425a0319880008121658d9003eb,0xec1c84d380000001cf40009190000b30c945f20001a78c7266331f8000cba88b00009d8c7075e00000012b065700000000f6d,0x2564e7a82439c9f284282cd0000000c86722000224cc960000ec9990be600048d80000abd,0x193000000000000000002ce0001928000665000000000051b90a9c8d27f0000c9990400091c474652af96000000193400000044a20980000000ed192d2b400010b97d014cd,0x102a90196787bc020b,0x183400019c32908500000000001e123ee1650000000eb800000026bce48000412a4752b6000168000000000000017d4ccc0000ed88a80006850000000000650000209400065448587c8eb8000333000000000032180001ab8,0x19580081,0x32187700101,0x1dd115195c0181,0xcbe6591110be4f8a0001688000048a,0x7a102e66032d0b480291],#[0x32e87700101,0x7a0c8a00032f00000381,0xc1a22900006f03b6000169998c2ca80d8000000e4a80e80024300000004d7a09ccce5f742f209cd0c00042f00000e27,0x33407740101,0x7b0cd41e833200000286,0x3b1117000000000033719b40381,0x24430c93ee018c,0x20549fdf380188,0x6790000000cfe2381d919e003cc,0x19f076667d00000000281,0x90c48c278000144a0281,0x0,0x947b4294560190,0x263a0081,0x94780009140181,0x949b4289040181],#[0x94c80009080181,0x0,0x61928c5c9c00075f00000000389,0x105294a9030b640207,0x72d3458974018a,0x5e200026b0000e10000000000000000017f800073a0681,0x98cb6100013285ea00026c3480ed000069700000000681,0x0,0xb8c0004eda49c00000000000000000481,0x13fa0081,0x4ff9be800000049a800127e0481,0x1a4c000000449400000027800009a534d72922b40012f7272000130a0895,0x7879399ab000063c983dcac0002ee0f1c00005a9,0x16ceb432dc14b9a480006990f357520000000bec0000692,0xd34000171956b2cd97b800000134d00016f14b2060b,0x0],#[0x34a18f20101,0x1f1257337510d58f65be80f9115a6c0497,0x1d804ea5d23a81a300286,0x2e3276d3fa0281,0x13a8bb80006f234e09cc0310,0x2933508ada0190,0xd3e2973618a800301,0xa8681229815090260293,0x1511f5067e00000010fcd7a4098001ab85322b941f80000781,0x5342a31a0150a0290,0xd580003660b74de400000000000491,0x5d00003799ac40000000001b340490,0x1ac0de82ed3670000d583410000a6c0481,0x6b395d5bd40000001ef8a960006b716bc0000006cf0000d7407ca,0x1ad6dec36b3680b6ad622a88000af20481,0x1b445536f700000000002b9b5d400004c7],#[0x11818f2b699292df000000000000491,0x6d51a18ed40006f90000000d648b3800122e0655,0x2306df400036b80011e74a580000000481,0x37d80000008b216e9b600490,0x4940000004599b640006fc15dcd0854d6b4800048c0692,0x91daf8ad78eb8001f580310,0x2dd395000000000035600000008be3a36574fb08becaec0000002ddb95400000074615e9bf4e320000000af6dfb71993e1a84d4300035640000000000001f6213a6,0xdb40000001ac4db46fe3a3800000073f3a39c6e0000000000d0a57c8c0c5f80005e200035f80000000000001f6508027d356a5780002bf80000000000000001c6800000035d9aa816e5,0x2c0a06000105a2f8a06dba05663471572144058e,0xac0000000000000000000047b531f30754f8000db10826c000000010a66e90001ac4530897000257c0007da0001af000082f000000053e000000227612b8,0x6c10989f6c018e,0xb74000000164db0a0006de3819b28b4300000000000689,0x6bb3710b780201,0x262a0081,0x98ab5e149a0190,0xaaad896e3361c0005730003ef4000e083421654a5c06d3],#[0xb1200070600000000002e9800000070a000000000000000015e4b6a0c81,0xed8df929d38380000292,0x1c24dca2df35f80000281,0x8fbb73a336e146c1253daf404c4,0xde50000000000d80458b609c2d188000000227edd80004d6e6625600003ee1592e3e29f37de3ee58e00000000000f2f,0x71bb6f8b520201,0x1c72e1e0003fdc0000002d580000000481,0x263ee220004c9c00132f55e80000000481,0xe5f6c50000a5efbe00000000000487,0x7e400000000000000000d2a000000000000000035c800000070c0000000000da00001a340000c81,0x6d500005b0fca2a61db9b4403d3,0x7e61560a9854e16e0000d72da46d61e9000005ce,0x506000000211118c0001661d412c075000000000007df8001b94da60000000000e5a6da3610000dc47d68000d36e426a53629fa00000000001c4c124f,0x71436a0000d987e91420000faf34fb631c880002af36d1fe45420000001ce80008c71669b980000001a880000007e28001b700fd3,0x23aa0000000001b9c0000001670000000000000000054471500000000000002565b2ce4600000000000007ea000133ada80004641b591bb285000250a0006c746e4000da6904c6ddb541755,0x2412fd66dd167800002cd],#[0x42ca098d4c01cc,0x154afde905b7080000301,0x26a22ec7f40000000dc429780000000488,0x5d80006e50000a5efec00041b40000481,0x2b5159105054340f95a00000391,0x2e000000000000000000000dea00014e40000002ba000000000070500000005840001f00b5c0ccc,0xa7a0000000000e1c000000000000000070637b0b0c0681,0x6f90000000e0e2bb1dc1bdc03cc,0x1c2000041080010540002aec150b145960001601bfc07ca,0x2cc3a00000d7d00015f1be0e266fe1789c2405d1,0x5826f8000000000071100000000008e7ca4400000055db8a80011898cc96700011f10000001be4e144a680023160006f937c000011ca,0x1c0400082b47c400000070b0a8cb3c04d2,0x6b1000000000000039060d918b0003809b06d816ff418dc3105c82e00000000000001600dba59136b000000000000046680000007dd80009f800000000000000006f216800000006fd0000000196d,0x1c34e042ca38200000291,0x7103791c440281,0x1c400007093869d90e2c0003935c7e0000003889c825ad0003149c1c08d9],#[0x1bd0e2c71341987880289,0x1ed38f9ff00181,0x16b1d70e4a99e00000003e20004250000e32000000000000000042f000000098f0000000ffa71e14c000056c000381182d0700003900000d629610001c74134a,0x3218830ffc72116480000389,0xe4c9349168adc0207,0x8b456e00041da522e4e00016c9ca004d0,0x3969cac0101,0xb8c0081,0x15ea0081,0x99e80015c60181,0x99eccfd5ce0201,0x9a4abf66960191,0x56fccfe0000181,0x56fcd5e0080181,0x0,0x7340001bc80281],#[0xbb80081,0x198600074739e1cfc0288,0x0,0x416a0b0bc80181,0x105d09e432ba40be00301,0x7473a80bec0201,0x3a49d1c014a,0x8e2a68e41a0181,0x3a5a41a0101,0x212b0a40000001d1d0838e2ba4a33d2c67480000be0e960000000000eb800042900000ad6,0x212a0081,0xe9a8d03a9212eea6379cb221580000003b01d3c5e675e3ab21320007450001d5c0b7f,0x4183ac00008678583a78bd00381,0x3a80dce0101,0x2f5483dd4c0188,0x3ab0dce0101],#[0xeae3738001d600286,0x7bc0081,0x2178c1a0003ad00003e49913a40be10bc0000002594ebe1f74d780000000003ae9d280b43,0x2f93229d780188,0xebe94b8ae49040207,0x6f43b200000181,0x0,0xc107720000c7c62e5fe7650000000ea118c80000000693,0xee823930f0000000b0f0000000000eca37318800000690,0x35331220c80006223bb0cd40000881,0xd6cca40003f0a0d8c780481,0xc54b7300018c067e00032e0000ef000000000000000681,0xc580000002dd4f846381a08000cc40003bc00000000681,0x31700016e6ef031818e80000000000000f4c664000000000000000000006860981,0x20fcf2431f2200000fa87820000fc60493,0x160e6404ea800000096f000000000004cc],#[0xcf40081,0x19f8000d080000003c680000000000001dec0681,0xd640081,0xb8100018c80000001ab98a8ef400000000000000681,0x3bf17060147,0x117333318d80000004998000efc0007790000c880681,0x4b7a209e4c6427743ea80000392,0x126a0081,0x45d5e380008eda52cc5403f9,0x121e780000458ddf00281,0x7894bacce51174b88001f5803d2,0xc680000000000c640003300000f0400000000000000681,0x1122000000000111e0000000000000f0688c800112a0681,0x1e792f9893beb930e0293,0x194708031e3cb9f640288,0x3f6a1000000181]],#[#[0xf084c4bd721052fd19c8001f680488,0x3eda42e0101,0x86a65c5ca9939222028b,0x1736f2033d0f44dcc0290,0x34811a48b300b7b39aa8f8803c7,0x3cba232f850000001136495357118cd240561,0xc8c784529ca74c880281,0x2536000524a92cc9402ca,0x12d597c9ac94ba020b,0x1ed302921a9a50d7002b5,0xf2e5ed9a5886a020b,0xcf80081,0x17c66e67ac19f17d6029a,0x2208000000f060001920000000000000092a00000000008c600022a8000e200981,0xc9f00010ec00064a2218000f0c00000000000000681,0x651bd3088a0201],#[0xbc18b43dbc8fa6841570ac00000491,0x45a88faf7135c2f0c568033d,0x2572f8800000016d00000004d30cec5f78bd8b580000000000000000fbe8d50001e5c0000003c30d080000004b31e140005b100000000000000001cba2e800000000000000003ef8000d257bb0001f4ed2734d39e464301e00034840000000000001a5a0000000000000f1200000000000000003b59a7a000000000000000030534ec0000000000000000000276be41d860005d380000002e87,0x1e5c32100032fc60000032800000000007e1000000108634e00006c20895,0x7c94b140000000000001cd600000039e4000fc40000001cda000000000259c00000000000003080000002040f167398001e28321180000000119d34f39c40000000000000000e770000001e5c0000000001ef51ac00000000001c99,0x30dc2b00000000003b70ca40381,0x37a3b740011a30000000ca800030d80000012d576780000000007be42ba5a00008660001dc60000003e920440007728001dce00078f00000006017ac0000000ede7708001e4417cd,0x7700000d92f64350194909c000000214616005e8,0x1801e7af2879c4b49fe4ee232b46b9e9000078f00000000003510002480f9400040980000b10,0x240ef7e0000000d4800077a00000000000003b900000000000001e9400000000000000001910000cacf2279f3d700000000000000c60fde0003cd8000f2b96b000000000055198ea28330d79d0002264f4e79c00013361b9a,0xcc07881abae44cbc0281,0xcd078a4e0c894ccc0281,0x4eaa148cd40181,0xd640081,0x125198cbdf942e026b,0xf8291d8000cd4020f],#[0xf74336272540e025d,0x7be1ac938a0181,0xf8098c9ac955a020b,0x35a3e0a4760192,0x251700092280000000007973e0a4820007be1808000f7e0003dca3680009210001f0000000000000000001ca284cd6c0ef2,0x7fc0d2d86c018a,0x18700007cc0e90696ffa1f5425067204bb,0x1aa000000000000000000007a819d00000000003e500000000003ff9f30f96655195996d2da82549100000007fe3d3e69c43000010880013247c53e700001357,0x1a68001f380181,0x286d4720110,0x0,0x7d20001f446e81eaae6c6ba038b,0x7e30000d540000000000a960003e30000d746906cf8000d100781,0x7e40000dac69200000000007120001ab800000000015440000781,0x3f28f180006d98000d140002a98000d0c0501,0x7e71a39b6f0540001a810ac5970002094d2c05f3],#[0x3f41f640101,0x2326fa80003f500011f37db000129e0481,0x1f70fde00000023e600089ea2c5facfb682b48440000000001a900006d84c880000000007f40000000db1000000236c000000000261200000000015fe0000000c5c0000000000000a86e528988001f680000000001b3a1a87,0xdac0006dbb6d49fc68e7da00000011b8724b961fb05a100000020ca000000417232600000041700000007db00000000000000000000dbb0000001f740000003fb0000fb036f80000000000000001b7218cb,0x3f680000002aabef0d300301,0x3f70aaafc23772e6cb460301,0x359299c000fe055ecc25fd003ce,0x1fc4fec0000001c920281,0x2374e5c0000000000000000000000000000000000000000000001f7cfe200000009680000003f01feb1bd0000001fa00007f63fcdfbc0003530000d5200000041980000000000002012fe00003e9800100000000000000003073f71f940007f40000d045160003ffc00020d4,0x373351da960185,0x1369b366b27fa197141a0311,0x4cf8001326000465400034b00036fcae0e0600000000004e272f00000000000001b5a0d80003543f8dff80000000000a6e0006e0b70ca8706c00000000013500000001c5a0000003fe9ff017dd,0x1fca5b86ccb634dd40286,0x2008af98014d155fa02ca,0x13695ee0105,0xb74000803366cb8c0288],#[0x1768d045f684497e20100319,0xd80bab0001b086fe0003660000f1c00000000000000681,0xda80081,0x2055301895c1593160293,0x4168ff70a280d217a06403cc,0x206d01c4c680020bd3031bcc29800004ac,0x41824320101,0x37a40887b26d45daaecc0000381,0x2a566020181,0x2068cc536e000199a0288,0x20946c88154089fdb2dc0003d75f3200000000006ea0000000000001066000000237c0000000001f07024000000000032036f000206830281346cdeb212fc,0x827c0c0000000819c0d80006e000047000003741ba8000d94000000413a0d4000000470400103181bc0c80000001b241ac0001035,0x1c0b0da0dc0188,0x8270e058700008380de617803b7,0x4303714138848000364000205c00000000020a400000041325bc0009ac0002650000000000209000082000000010740003d8c0006ce00032aa0e524665c000204814d9,0x1ba306a6e9c180db46e027f418800105e72c465e384000000416a0d1064725c1600000002d380000000d43],#[0x7178000ae13402710000dc40009ad0001c0c00072f0001fdf07000000000000001c080020e455d0003764000000995000000105400000000000006ebc1b800119900000020ec15a3,0x33d3fc4da80006edb734abe0388,0x8404220dd40201,0x1d320081,0x8cfc1fa3f20181,0x420a3f20101,0x8450001d366ea3774218be60493,0x4238dd80101,0x75bc230bea0201,0x1d720081,0x83f4c8e6660191,0x4220bde0101,0x4238bde0101,0x3b24a6e0101,0x7438001d160181,0x3a8ccb80101],#[0x1d430090001bb80000006ce8000dd40485,0x8e380000010bd00000021790a60001bda1450a38e3000214e07f7,0x427a17a0101,0xdeb0ac00000021600286,0x10b237a80021680286,0x583a1a04760181,0x583a2100006f8864090e19c03ca,0x964df40105,0x246d61a0105,0x8644328f202340002c2e6c603de,0x9e66be0105,0x21986fa15fac166ba028b,0xf766be0105,0xc520081,0x8691be8a920181,0x3a11c70e3c0181],#[0x39743680007348731cb00000491,0x10e63ac4388ec80003b143800000481,0xef90f20001e08ef40003c4000000000000000000000681,0x5b07ae4e725894f60289,0x49312c32e73dc287d82c038a,0x8e8c4d8f780201,0x89f44280007c0000473c0000381,0x3e325ad1751d489ec43000003cf,0x1fa0fc8014a,0x42a000105000040a2059058822000000103c05ca,0x20f8fca014a,0x0,0x14e800051b2ee45900016620385,0x136f13297d22d932e0286,0x4489170014a,0x44a8556273632800251c0310],#[0x3228c92000214447000000000000022548aa7a7cd6000134e0004c380000000004cb226130489400024a0ac40002a69ec60000000001160000000000226c00000000000006230000001e0e00064300000001906,0x66e8b41aaade63f80281,0x4c200012500000000281,0x2280a81000493d16c96d00044da27804cc,0x117113e50ec4da5ca0313,0x227513e00044f14ff13845d2bb40000481,0x134c0004db800064c0281,0x49a8d08a12c762880000002319189146000095400006cb,0x95a48e094d2480290,0x163a9a45bf80012400347,0x8db8d345552440008a1232c48804d9,0x45192b80004d400022f000049000012440501,0x166a4e12880181,0x118694fa7d12bc0209,0x24c18eebf320980007da0313,0xa28894c62223e0217],#[0x8e20002314c294bf32a5454039b,0x41da5b80000181,0x12e0000775c6322dca024a045e926004b1,0x235d18e4c33bb63380288,0x93b8cba34f1908d826992c803fd,0x2621df263f8df467a324036e,0x28c9f1b1708ca3e5d26003be,0x8d125422ed1dc49a3c0cc3e0392,0x47013191c6362c65a0220344,0x28d1279198826c5c20860326,0x24c027d4b348bd3e20291,0x12d12778da4780c5a02cf,0x4f719e631c98852d19a154cd78000050c,0x1e0a62b00046f80012164a70cfa3c40493,0x24700011b600046223d00481,0x2388d5f000000000117c00000012891860000002384d6500014ce3d400000000004f7266000263800000098f00023700006b2800232c00000000000011cc0002530000e3b000000238c00000000023151840000001ad4000000160c0001e7f],#[0x23289268dd0000c5718c4a328323e804b5,0x9508d0426c67c00000018ae3f4048d,0x132d1b64b644a64f0028c,0x13ba6604feca98d949e800033b00046e238805a3,0x196400000000046d0000f3f00000025009580000000000f970003c740000008d100026480000004748000f279020000000a120003ccde631ae00046f00000008d9254800000079746c000000000026680000000000000c5e0000004a2a37400000024b00000000004c400002259,0x14f0dee38c0008e1333e3809a094409fc00005ec,0x47414f2bff925a58239c037c,0x23951ce46200023991d44b529f40000490,0x12d800000047413a31d2974c7512ca05cb,0x4bb00023f89b04d200023bc03ca,0x8f347692f00196,0x26092f40110,0x8f7480145c0181,0x90148312fc98a5132ffe3e00388,0x4788fc51f890347c9310031a,0x23c00081],#[0x23f099e8fb00023c40281,0x47b23d00008f900023ed20c99747aa3c80004c845900009a2564263a3dd20a00023380000008fc47c000120800000023c800040900023e899c0000000000137a,0x111400094900000000000004831330000904481240483800000011a8088d,0x242131250b3cfdde60291,0x2969af48618d20210,0x90e190de020187,0x13b000000026f84780411,0x9122f364a40191,0x91400013d00181,0x13980081,0x7b9c9680000181,0x7baaf3e4b80191,0x14000081,0x24452327bb99bd40402a6,0xce323450d2811ef20310,0x7bdc90246c0190],#[0x137d1b5941a7424700281,0x0,0x267928e9af4d7a46124c00000015c448b000306245c06d6,0x4e132224640188,0x6f339355c00181,0xbc7240c9b87220301,0x9214a080000181,0x7faca10a040181,0x3d41c6939c0190,0x249000050f1eaa4989670002730e5404d2,0x124c9251d50f680203,0x249c7c23bc00012d20281,0x27693c0011f,0x4f128980000181,0x12744f227b144c034a,0x280a4c800050500013d00310],#[0x281141c0004f700024d40310,0x92f49d93e00181,0x27f9410011f,0x5164a1a4c40190,0x24a800093627824ac0290,0x49a000114e93f28993ec030b,0x49713f0af050349613b8033d,0x11dd25e94100024c002cf,0x94349894100190,0x12684f000024cd28448a28311e40487,0x284800000000000024f400000049d93bc900000000142000000000024e40000004a024f80009414a1000126c00000024dd25a00000024e000000028d800000093f000000000093a000000129294349e000019a9,0x17960081,0x946289942c0191,0x0,0x28a14380110,0x14640081],#[0x83bc14d4680181,0x453a52929694828d14600334,0x25300081,0x14700081,0x14c40081,0x4aa16460101,0x29c93e60281,0x4aa94d80008a480011d200047d800253c0501,0x623caf14ac0181,0x12be979aa414e8024d,0x3b90004ab0000a640002b794c52a25a18000000068b,0x623ca9083e0201,0xb9a30bcb214b40301,0x423aa080000181,0x14ed20196b4be800002ca,0x13e60081],#[0x48c53ea014a,0x24620081,0x24fa0081,0x53729514bc0005574aaa5500381,0x14aca5a0002b4a5600281,0x12aa517a9e25680281,0x636cb1a56c018a,0x255c0081,0x18d6c520004ab98da0286,0x96e4ad8d6a0181,0x9614cf00000281,0x15cd30496d4d394cc028b,0xa880002b500000281,0x40eaa100000181,0x95e4b015ac0201,0x11878f780014f8024b]],#[#[0x8f7caf94fc0181,0x95d2a7a58c00071e8001af318795f35889f805fc,0x1c7a0081,0x4b00a5e0101,0x12c257000014cd35000038866140481,0x4b20dce0101,0x25940081,0x14d0a700002e1c0000281,0x3f7aa180000181,0x0,0x12d697f80015000211,0x4b40000b9b53500007a60301,0x4b625fe0101,0x0,0x7a5cb58642f210000000000f4900000025b80007c23e04d6e00080180025a40000004c425b000099a2a8a5a00d9a,0x255834b0004cfa5b40281],#[0x2a91fc2a649932989b320368,0x25593401c080025bc0289,0x0,0x3a854d40101,0x53d00014e40181,0x971000000095f97329d00000481,0x4b9a5c8014a,0x97429d80000181,0x15100081,0x151800054b4bb25dc0281,0x15140081,0x15380081,0x5502a4951ca985604bd800003bd,0x97d2a425e001cc,0x4c025e8010e,0x97f4bca5e00191],#[0x4c025e80101,0x15293440004c000013040002a8a610ac40004bfa5f930c97d4cd953408e3,0x54c4c2a6080181,0x1548000985000260ca400004c2265c00000000000000694,0x15e931098919140000289,0x5554c526240181,0x2b815580102,0x7c0cc680000181,0x4c6262c0101,0x4c693c00101,0x26380081,0x71180015740181,0x26442ad9af0aa664002a0,0x9ac192de0aabe000000000132800000026580586,0x4d69c4b32099535ed57c00000000026600581,0x159932c9994cc158c02a6],#[0x15f933499b19340000289,0x26700081,0x13349a40d455a00217,0x2694ad099c4cd958002c4,0x15a80081,0x0,0x9255d8010f,0x0,0x5d80081,0x39a5bcc0181,0x1b32ae88038000ba0028d,0x0,0x5782bd93c00187,0x134657c4d580000290,0x801abea6900191,0x13440004d08000afa0004d280000009a300000000690],#[0x640fe91802bfa69c0281,0x1b3afeb2ac8000cf40287,0x25593561af80026a80289,0x5312991b8a0185,0x6186fd9ae43466c00289,0x5840c910d60281,0x58210ca6c00188,0x48f1be61960187,0x9b225c960c0182,0x1632b18000000163c0000002c5962914758fac5e28c06cb,0x2d096acb5e5ef0001686b575afaf7c00000069f0001640075c,0x2f91a94e84786ae8174c034c,0x1734f155f33b89d0c0295,0x5a600017d126f8ffae71d100494,0x19fcb3386d2ef17740293,0x17990dc91080017940281],#[0x5e748b64b20181,0x262e0081,0x24a20081,0x931cd7e47600000000000000381,0x17880006962f524e20286,0x39c24e60156,0x946ca2e6360281,0x1790d0a00000024f60281,0x244f24599faf500000288,0x17acd0c5e400025120281,0x26820005ec491e44e0290,0x180800069700017f8000000336000000067731f800000000000021bc00000000018200005fa00000000c81,0x66d30799e0bfe000301a1c005ca,0x621302a1c8c0e00000019e8c2266f00000000781,0x37d17fcc1200030919040379,0x185000000030a96520006702cf61d000000000000000681],#[0x63934c000000061a2f780000390,0x65d34d18880191,0x18840081,0x25ea0081,0x19ac0000003828000000000315400110467480018a8ce866b80000000981,0x18b200000000021a8d0f000000000000000038319ce0681,0x21d400062b0001a040006710001c1c0481,0x198910e62f443e13c00070833140000490,0x195cd36709316998c02b6,0x5fb2ff9898c6666538518c403fc,0x895b8598c80188,0x18bcccd6664291c30028b,0x1c340081,0x3872150010f,0x1c400081,0x0],#[0x1c480081,0x1d4000069d00017c0e7871332c194004d4,0x38a1cf102665032900000353,0x38aa5271b3901b2a18040353,0x189ef9965838b18a00286,0x1c5cc4f669413d98802f7,0x1c980081,0x0,0x1ca00081,0x2d69cb4d1469c34a1b30037f,0x1be80006af4451b2c0007d50001ae40481,0x3629b160006aa0001a7c0311,0x1ab400072937123ca0290,0x484662a014a,0x3661cac010e,0xd67000000220c00000035b8000d6600000000000000000000000ddc0000001bba0000000001cc000000000000000e81],#[0xde186b0000000000000000000000000035ac000e640000000000dde000000000000000000000000d81,0x1ad10ec6ba8001ac80281,0x82ab78e13ce8282a3788000dff8883a44000db700036da222e9000037f800009dc,0x3729cb0010e,0xd5c00047b400119f6e7464e336048e,0xe0282b36e80011eb74b0000000049c,0x1cb200082cb5b1cb10a082c35000000490,0x35ca43a0141,0x20c00081,0x6e33625640e040003815b1003ac,0x983cb0e63e01ca,0x265edc29a8c4c66160281,0x1d2b06d0003925d720281,0x6a23971b7c0188,0x1b30e760003701a8c0281,0x6a4000264f20b8deb6a9b4c03c3],#[0xd580003a51b30d516b04199ff60487,0x6df3ffdc620281,0x838b545b9506a0004291ba803a1,0xe316eb41d40000281,0x597b5324ce0185,0x72f3909c680181,0x5ff49a632a00071d0001c8c00000000000000581,0x1c340081,0x26860081,0x1aac0081,0x79539d1cdc018a,0x7423b09d540188,0x3a19d400106,0x752483dd100187,0x20fa0007503a39d240288,0x424dd540106],#[0x7623af1d680181,0x1d680081,0x6014a5dd7400000000000000381,0x3b218a00108,0x1ab0d607460001d8c0290,0x16f60000002e2df0cb6f8773ba9e14b105b580000000688,0x7760000000b7d0002db40000005b8800000000000000021e0b8d00000000000981,0x1ddc00000000017020005c880021e400000000000000681,0x1de40000003bd22360007b500021e800000000000000681,0x74a80000000000000000000b8377d000000000077e00021ec000000000000000077c0001ed80b81,0x2e6de4507a97cc4763ba0367,0x1736f5883e2fac0000281,0x98c8001e95313000000261e0481,0x12c796ecade5fa0253,0x1f70f0890bbd723c60290,0x814bee9d2a018a],#[0x7d13b480010845f6bc80000038b,0x1ecf00a0003f180000008843cd6016f340000001ecc0888,0x1e820007b440a21b000000000000000000003f21f0a0681,0x1e600007663cd9e8a0007b700021f00000003f280000681,0x7b83cd8000f560000000000f327673ce9f9910200000000000000003e15e8e0988,0xfce7a14090001025889c44a13c04b7,0x1da0f4c7e83e9a1100288,0x3f49eb40108,0x1e340000003c900011bf000481dfa80481,0x1facef08152dce40a029b,0x20530287a13f6214802b5,0x7a8bf69ea0018a,0x3d45f4ced28453e2dfb80361,0x7f04b6e61b3258004a8c000038a,0x20970297a63f8990a0281,0x7953f99e42f2b8553c81ea403c5],#[0x951c0126aa0181,0xf217f53ca9eac024c,0x7b03215fdc0181,0x1ec90237f83c85eb402a4,0x1726ff47ce2f4a5020289,0x17120000003e68000f8e87d3e30000bf07c32e5c0000688,0x5d0ad56124018a,0x30d254a0108,0x16d6ff86ccb53a3ea02e7,0x1b7af0f7fe3f69b20f0e00036f1ffa0481,0x422de54f198043a71d500310,0xbad000429000000000043f000000000000000010148070002074000000404000000000040480000cca,0x202cbb38182fbe138029a,0x26060081,0x10a483140d20340216,0x10a483240d20580210],#[0x85240e20d00185,0x207800087f0000000baf5d8800208504482800017e00689,0x5dbc2e976a018a,0x18740081,0x26660081,0x0,0x3ace1180106,0x3ace1200105,0x16da000750c1ea3f60289,0x85942da13a0185,0x85c42ee1680181,0x430a150010f,0x860428217c018a,0x215f0aa863431215c02bb,0x8674d9634a0181,0x8663cb61a40185],#[0x442a2080108,0x473227713a8832c5239a0355,0x450221110c8a0c74a3a60371,0x223c000000448164e00059aacee26800000000000000681,0x23d112e00044e23d20281,0x1b1f17e000475a3180291,0x354a3211910004612394035b,0x8d30000000b7f00000000011fc8d400000000000000002390b8f5bb80000000981,0x24c0b2a00049224c20286,0x91e48ca4500181,0x91f48b24680191,0x249523860048b800002ca,0x24f0000000493a3c20281,0x25dc0009700000000b23000000253d2a0953000000006ca,0x9794bce5c40181,0x25c80081],#[0x789cae16852c09584a925d40390,0x25f12c49594b480000290,0x12b4900cba24fa0281]]]
set_option maxRecDepth 16000 in
def hints8 : Array (Array (Array Nat)) := #[#[#[0x80004981525d80000000003bc0002b81a42281a054008d1,0xea0000001ac40c02600000000000018e0002bc0003901a85440000008607480007f00002301920000001060001b80005dc1c84a004400012f6,0xde0160e60005e01c000000000001a2c001e06cc,0x5483e42c44b05e40001560180d80002200000000000000001d015a0911,0x3e80420001ea2720004100121e827000000000000001004000024400000054c1ee0b80ba3ea4121ec0000ecf,0x222600262e45e80fe03cf,0x2a028000000000005a2e846800043a00079800000000000006443e0000002940004140006303ec298002504000114f,0x7c8d03283c80005583240000043100003145f008030c0004743b47540000000af1,0x6203f03f400000000059440000049c00c0000002523f83fc0892,0x4200004b441c00001c4240005a80006040000000000002560e0428099b,0x58c4d80000000004c80004e84bc0000ee0000006b800000000033a0000004b80020006080004ec0000000005004c80004c000080c0000000680000000000004d40000004e00000000000005a40004c405e5ac0000003428e000000033600000032e33200000008e4f823b7,0x400652652400000051c5bc5be00000007607400000051800051a00000000000007807a5105165140000000f94,0xd664c64000064401665800063c650000000654000638648089c,0x6840000220000000006940000006800006606908c467018666c00000000010269868c0007f400009467c67865c09c000000770000000000137c,0x6a00aa6b00080000a800000a0000000000006ae0006ac0006a60006a40ac00000e6b40006b20000000000000ae6a800c1123,0x6bc0000000006c40006c80007346dc0000006f80007c80000c46f47080001320000c80007207180006c88c80100000bc0000c00006f06d40000000006d800000000076c84c0006e070070c0000006c00000007140000000000006e41ef8],#[0xfac00019609016091802c9602f2174c9000006d0,0x178fb091c0a4000164c9403009019a0000009640000002f608d4,0xa0fb49680000348f400002c000c980000009204081c400030219600017c0000001680b92,0x3780000001f06caaea6c8000ae80b2e1c1f200026c13600003813437a0b026e0acc,0x2b60000cc0001140000001540012d80000000009f8000000fb8000000200274e200005c80008f81f400011c0000000006d603c000000a0400000013473a0000000000000000b21bc13eaec0000000000000d272837c9d40001e7f,0x7ca76e204380000000000000000000000fbc4a400000000000000011c1240001f8730000000af00000001308265cce240006be8aa00012c0000007260401493,0x1390360000000ddc0000001dcc20346fc0e280000004c81702a8c9caf406091a2840000000000000480d85,0x14053cca01e4fc436496c2880009a216000000000000000000008ca,0x5a0fc882a28c14002cc,0x118ca400008836820c140000e2c34aaf80002ac06cb,0x2b000035a000afc000000e301dc26c5d000011c140ca800020808a3,0x3bab082240a8e3444e1a20002d411ccac00015000038e14021608a8,0x4560001582d8cb01400000000002220001ce20c39a124e383de000000000b0c00000073e0de0000000000eac,0x11c000c2400000000114ccb40013940009740003a2000944000000b109949aa5b69a600000000023f2240000000000002b423a22c00000015c000000000242e3c258000fd017ed,0x11a07d22dc4d0000de436c792b187bb22282e0000013980ee0007a6cb800000000000016ce40c280d74,0x16c00000000092539c000776b200000000ea7447831a521e0000005d41b42e0c0c000000000000fe477a99c001228e44210094000938cbc000900000980668154c],#[0x75ab2800000019ca0890424000000088e1847747b69840000002f800009d1,0x91422ee5000000030800000090c39200000098877819c0fca0c11c000cc40001412dc0000000000000009101ca00000091421a00093200045200093e00085800000000038a78ab2c0001aa000000a6019000000094c0000000009d80008540009100000000002215,0x7cee54448a108ae00034c0005c0fe814205dd,0xfec1b40001b0098da440492c00004fa,0x73e0d67421c0ff000021c0000000daa180e206cc,0xcdc000f44000000000388000000ff800000014245e00000020c00095000078c00095a0004581d83ce1e00009ac7920009e0000000b413a0b400012e0000000000e5ca20000000140000000000000c300000001bcf,0x2c81ece601f91103d4c3495e0000006ee000bd00bc00000000000000042c6e839e0000000000c2c78206ffc0e96,0x1114e649e80000012e40000380003e0a3400000000020c0000000004a8990c3c0007f91f20000000006250008b20000000000f60000000002cc0013a40007de1f021cbd80000009b4990000000762000db400000000000000074c0000001f1b,0x465004142e68000a380314,0x9b006c27c04e00027e04c0000411,0x3060505340009b82b4d0810c2f2000a4300877e00000007f9,0xd0ca7e000374df4000000140a6e00000000079e110b500000000000000009bc00005606052000000000000027d3a8000c40472346e6c0000000000003540000000000000000000009c0a76000ac800000007000000000000004f00c0000002a44e853880000000000032623e5,0x5669c448e0005fa0ac140bfe5910102d4d103b825000007e8,0x1402549c80000000002d84969cc0010145980e6000000742000c6e00038860600056ed140000c8b,0x101800085a09c2589d004400085e25cd1800006d0,0x85701c0002e01029e41065509dc0517],#[0x5ff024000c0256a59a0009ec2643dc000d242b40698,0x572000432c725b011d0280002b400000000042e00043686a9f40004a6d28000388268000000b600009f0000b60000000000c761162,0xbb0000b640002b4000a003b60000000002780007a207400000000030e53200047638a0000009fc000a8231ea8600000000000011c000000d2c00000000052800024c3c4000e7c00031a18c7,0xc443d0000bdc00000075028c0005ed02c00000028029000000029c000000000000c8715c0684f0442dfcd300ed6,0xe944f40000000003b045e2dc00000047b1612393ac000a1c000000c8ae00a14000000b6cc4800000000000044a00000055405ed34be02d02a0000c8e00014f2,0x8d68de8ce0002e02dc124e9c8db4aeb7805c3,0xc12a48000000866a5ca540002f8a68000000000000a4c000b7ca44780140000000000492000a5800030853d04085c000c06c166020000000005b4000c1aa481661,0xbb4078320018a,0xac4ea0aa8000b90000ea0000000ac0dee0000005a2000ab00005c450aaa4000478000000dda00000000087a00000000060a000aa0000000000000000dde0001420000000000003340000000000000000010480003cc53c00000000000058e000000abd1cc000000b90dea000000000000a9cdf6440000dde000ab8000000aa4dd6000000000000a98000000bbc000000000000dfa0000000000003300000014dc000ab4000c512f034c000e0600038800000000000050e0000000000007a400000000000014024e0580000000004e6000000a9ca940000000000000004ab8,0xba035cf9eb80d415100000000000003d04fc0013b0f6c5c200037000000000105436c7a85c6000c58000000000ad000047c000000000bf0e0800008e000149c,0xf7055c00000038070400000000035c000001514804000ba40013b4bf44305f4000b84000000000000ec00003d471e5ce000000000000000ae0000fa60000ca0c4c5c000c8105c3a40000000000000000000000000000000000000000001fe4,0xb303ac0007ea0000003940000000000004ac76a390000000f7837000000000120a000ec520600000106410ab38000000000000b351f40000000000001c80000005b80008c23e0b3cc64000560000000b88378dc00000013b800003400000000000000000002cb74239b,0x1502b9c24eb988f2000000484ec804df,0x110e000626c69126000488000bd400000000110b122000000bc0be40000003d51060000007acbc40000000003d00000000003e000000119112a634000000000886bcd11eecc24e62a0000001bf0,0x1304d380011f8000000000000000d1c0000008b6cd07660002aa000000752000ccc04a0000002b6000000f04484001094000000574000000f84ccc4651300000005b8cd40006247e20000000000000000001bba,0x8cc000001134000000000a2a000000f880000000000000000011d0000a32000000000000000000d0420c0000002ca001098ce0000000000000038d880000000000000002aa000000000dc846c00000004a000cf00004a80000011fc000000000000ce4000000000000000000000d00000000a2686d4b0000000464000000000d20000000000ce4000001134000a2a000000000000000000ce80000000002b6001134cec000000000000000f080001f0000000000000cf4578a2e000488000000d3c460d0429e0000000012d0000000000000000001308000cf00002ce000000000000a26000d980013e85256],#[0xd50488000000000000054d780003784ad138d44000000000000000000000d4c0000000014b4000000000000000f8c000d600000000000000000000000013ec04cd7c000000001518584000000000000000000d5cd84000000000000444000f8cd480000010371d4000000000000000000d58d70000000000000000000000d9c0000008080000000000000000000000000003b4000f8c000000d6c588000000000000000000484d90000000000000470000000d54dcc00000120000000000000000047c480d7503a8d4000000000000d6d09c00000130c00000000000000000103a870000474000000000000084f0c000526d,0x4acda8db0dac0004a8000dbc87537b37e000db885284a00011c08ce,0x4dd4d40000000640004fca92000000f190a84f44d0dd0f3833e4cc0004f0f480b1d,0x51452c000e1ae1408207c0005285300000593,0x53c000000edc000000000e92001174e8714000000000006c2b6000000000000000000000000000e8e000f940000000000011d8000f3c000f14000000000000000628000000000000001310000ef0000f94000000000000000000000000000efc0000000000014b8000f94e82000ee4000ee0000eec000000000000f005788d8000000000000ef8000000e8a0000005814e4ed4584edc000ed80000000000000000005565740000008e4000616ee0000ef400000000057c000000286000000ee4000ee8084000e8652ee9a00000000000000004aed80000000000000000004b10,0xf1c0000008ee000f1c000140000000000f214e287c61c000000f24000f300008ea000f294da8e60000d81,0x88a000000000f680005b8001156000f65166000000f5c000f60f5400000116ef58000f5114a000880000f7400000063515210de,0x10f90813028432fe00000000080707800000038a36a00000000131917d08507d07000000000000000061c80a00108906c00000000081e0010910a52fa00108d0740fa0000000000000001add,0x150400000000000000000061c000eb60000000870f00000010bc0000000008e80000010c00010b860c0011800000010c90b00000000000000010fc00062800006058a000000000000000eaa5631000000000000006100011b80008f000000000131c0000000000006180011450c060800118055e0010ccea60000000000000011805210d8000eae0007b20000011dc0000000000000010e0000000614000000000eba0003620014e80000000000000010d40000010b40010c40000000000010b800000000000000058d0dc000000000000000eb2ebe0000000000000700000004bbc,0x11b51951b000119c00000002b1a80485,0x11c80006740006651bc0991c06886691c400006d0,0x6e80b80000011e51e871d1e07046fc0006d06cc0b47100000000006ec0994,0x7680007fd21475d20c89600121081a0008487600007640000f208d7,0x7fb2180001240007fe0007ec0453,0x127923c0f12888301727467d400004d9,0x1fe0000000000012300002120008cc00136c7ac0012340007c000000000126000000097a17200000022000128c00000000000000000000127c0000000000000000004620000f400151d22c00003f2407f87d800000079526820297e00083400129400000021bb],#[0x5ca7c40f800000125d290fd67a8000000000000000000fe2000000fda0008400000012800000012480007e400079c0000008d524c38800000000000000128400149000083d2cd26c7b00000000007ac0012d40000005d6001250000001258000000000000225d,0x7c47b817681729c0000f12a07ec0007c07bc892000000001298088b,0x15200000000012b87e80007380000012c40001760000f40012c80b07ec0000007fc0000000007d92b000076c0000012c00012ac94a0007dd2a80007c80000008507d00007e00000000012a40000000012bc0000012b40000008dc7e40007d40d138821fb,0x132881c0008180a53200908208488ec00081532400000000132c00009e5,0x83c0000f935083800135400137400133d3453380000000013613654f135d34882d35936877c00083138d34c85083534133400000000000000000000000014d3,0x13bd3c800083a87d3c40008753c00481,0x141804b4993e00014453dca3e8800000000000008840008b887400089d3d00000013cc0000000000000000000000000000013d80013e42b600000087000086c0000014f40013d42d20015080002868e41b70,0x13f8000000e76e72000000000e7200000053c8f00013f800088800000087c8d80000013f488000000000150c00057e0000000000000014c53fc6125528bc0000008a000000140800000000000006c00000140d404e7a0014001eb5,0xb5e0000003a68880003aeb5a0000000000008e8000000b560000000014214c942800000149c3aa00000000000000142c00010943800144c0000008844820003620014f86048a400141c0000014240014300000014340001de6,0x89c8a40014540008988a00000000008ed45d45889545089000008cd,0x8b946c8dd48c0014fc0000000000000014708c14708bd46946546c0008b14a88b40001080000000000014680014880014cd47547947d48000000148414ec,0x3f01200000000000000001a20006a00006be1a06bc3f20000000981,0x1ceadc0006c000041e00012c0009c80000001240000000006380991,0x1280000000001301a8a461e8fa46c400000000091200095c65c0000000000000ad0,0x6cc0081,0xa960004b86a4000bfc0003f41440000000000000000001501a40002500000000000b81],#[0x158000dd40004bcc0000000000000014800063c0002540000881,0x156c15cdd80004c0000c04000950acc0000009306601ac16c0892,0xaa2000fa86d8000c700006e22800001d82681ec0000004c435c0991,0x1704cc000de1332f1c04eb,0x664c080009715709340000000000001741b0fcc0690,0x978000c2c0000008f8000948c1157466c00000093cfd425c0001b800009ce,0x11953360012466dc7cac7403cb,0x2341fc0008fd33acc15e8000001198fd87ca72cae40009000000881,0xfdd34b19cde80000000004d429004c1,0x1352174e488fc00097c000001578fe00012aaad495417007e1,0x9a600018c18521c00000000121f5249a490c90e18e18000018600000009fc,0xa980001d20000000001c0422000000000c6e00000000032c2660006400991,0x670a9c9160009dd6940000009aa958a4a000906c8418a000000000a9092c0009d092400000000090a0000011bc438000000000000330192000260f9c000000c88929220173f,0x15ec00000043cc8c00043ec8e334aa41d4000000336aa75280000888,0xcc969c000da067493400000092ca5293891898c06d0,0xccd6a00000006789440001c8918c1494800099006d0],#[0xb306e546a76e0009f00391,0x1472da80000000000002944d83701e00015f0a14decb347d2b98000cd00990,0x1bccd49492cf496000b3cdac1355f537205f3,0x15f8f404dcdf0000360af4cd8298a1c0000590,0x216000ce26a80000002240002155fc0000000000009c60003f89c40003fa000000000000000ce00000000e81,0x9ee0000000000009ccce400000000022200021c000000000a256006440992,0x9e49780000016a49800009180000000000000000011f0000000ce821800000157c98d10400000098b72c22c00000122c000a5a99000099953800067ca280000011c000000000098760553c0000000000001e800000000000000000000095d52400000000000000000023e0000000009700000000009757b40000002102ad1,0xbc2bc06f2b46cee000cecb456089f69f40006f006f9,0xab6a2c000cf0bc40000004e029d1081ec3d000000160c07c7,0x11a8cf41f4000bcc00096c7de00134e000001256001272981610000097f,0x96110c000000000000cf8b4d1fe1f200147a7db61421cdb000009c8,0xcfd2d623561d37699c0000397,0x12d31a896cd0162111803c1,0x6f46f600000030e24424851030c0488,0xad8aba24c0002795280005140002a0000e18311580a809ac4e40000991,0x1232518314a840012ae7a2000044f],#[0x12ae7569b43189fc02eb,0xd043c4000e14000a0200031eba8000e16000a88d06a00bac001625232000000a8a9b400123000000000000000000024451c9b631c000121d,0x13f66f800146b42286a0013b63a48aa0518,0xe70df8b544ed5854720002dcf1c9e0b982d00649,0x17025c9d54a6b5cf21493497588e74056c,0x9e8a3c0000014a2000d1ce793936b00000000000014963ac0000881,0x13a7456000000000d200013da0009b16b55440014076600009e48b20013920000000017b973400000000086f23547a000000000000f240013c214958c0013ea8860000011200016280000008ce9e97b60000001b95,0xc7a378c82000712ae8000270000ed2000c7c6fcf4c00007e5,0xbaca8c320524a8a02a9,0x2b95906acd12000cae48e44e000d46ed6ce20000002d43fc08ca,0x4970346482c0000a18001594000d262d8000a24000456e8000008d4,0x1038c18000680000e855982e0a28cc60002bc067f,0x2c8f52ee2bc03d4d5628000000000159c000716d2a700000000cee0981,0xbc4a2d03c000a20e051495a0000e884f8b6806fe,0x1600012c2290e8c175272a040011b00015a5150001362bcc000289276000a380000bea,0xa14000a34128000000000000be9212000000b740000000012c2000000000a18001548bf8000d38e90b9c0002940017bd1540000000000003e0a3c000db91fe9400000000000000000002c000123c0000000000000000013780000000012020015a962c0000000000002cd7500014be00000000148a0015dc0000000000000000000000011fb78e000000000000000000000000c9ea380016b88de0000000008ba35c4],#[0x3dc0016bc0000000000009b1738000d3c00000000029c0000000001f0ef2284f6600000000154c000000000000bd4000000960ce60000000000000015ac000000000000000000000cfb630cef75400157e000000000a34000000be4000bd400000000000158e000000c9ea38000000a2c000000000d6a0000013da000001124001240000000000000000000000be52722c8db2000000000000354c,0xd2e000d6e0002a000047652cef60000015820015b0000000d060888,0x14133ef43e2d15b948a000000f293eab9c2a80649,0x14c60009d54cf4ca2e55bd4c2f2c2dc0518,0x11680000000015c0000bec0011b14b2a042e80014bebf80014bb4b60002e00a45,0x10120004010b20016c4000b080005da0006b0d4400038c0005fa0003b80981,0x102664c000000000000000adc0005e6000606000d48ea56c8b0c0896,0xb20000b10ea83900000000000016cc000d4c684acd042000a6c0917,0xad00000000003c0eacd50394b146060000016d1046ae000069cb243a8000000a70c603900cfb,0xaf0000000d54fbe000b310731ea0000000008f4bc000000000000000000000102a39c0010bf422faa001196adcb4400105e000000000000000ffe0016d5244000708000f50b607220000000011e00001be6,0xbc524800000166d6d8b54000000000000000000000ad97c0d58000000000dd0b68000000000000f54b3400152d634acc0000000000000012f40015e56960005003b0000000fea000b98000000a74eb1550b40b180015c400000000104ab6c1fd5,0xff6000378b1c0016700015300000000017c400169a0000000000015c8b592fc000000000000000f58000a780000000003616dc000bc8b49668000d5cb40000ae80000000000015540000000000000000010600003d963905200000000000124c000000b70b04000000b60b38af4000000000000000eb42915,0x128e00000000000128a36d300b000000000000000000016e0f5d63c0000011b4000ae400000000000000000017c000000000a7c001218364000000000b21674000000001778000aec0000000007ea000bcc000000b18001534000000ad4000000000000000000000b7800000000000000014cb3c000000b24000000000000000d617c800000000000136a000000000b1c0000000000012512ca00179e0000012a3292000eb95cc00000000037cb5d5583adc,0xf60ebcd652ca0001c520a000196b4c0016e4dbcb30000000fc2ae8096d,0x128e3dc000000000000000001254bd56a6360000000d680000000009680000000016be00000039c000af555c00000109ab4cb44000000000000000000000fff6b620907e000001002000fc30ce0000000009c2000000001640b480016e96ae0000000000000000000000001dc0000000010060000000000011ab128000bd4000000f64b4000173c000000000001678335e,0x16ec3b4b645f20010d2ad8d6c0421],#[0xd716f4b54af544343eb78f300013aa8c20696,0x16f8000000f6800109e000b600010a36440000000000010ee00026d71a000be52595d0d0f43e000000d74000000000000000000000b700000000000000000000000000002b000000000171e000000b7537d758000ae800156116c000378000b6c000000000000b6971600109ab783b0be4000000000b9c3dd67d0962905,0x17013ab50ad80f34b9950e0000485,0xd84000000f9800150700eba40003c0f7c000ba0000afd7040000885,0x9c200000000000112c00096913f73ebd110a00000000173a00000000000176400000113711729773373600000126174000172f6491ab1120000003e8000000bd8000d8800111b564001184000bc40000003d01bd4,0xd0ed8c000000000001188001170000000bf83d40003ec000000be0be800164d13200000170800126556974b5d400000000138176800175c000000000bc0000bdd136bed14374600000113a00144774e1a99,0x100f70d18cbf03d8001146000000bf4d9111ebc8f8007f0,0xc08000688c0ca52919538000da0404d9400106806ca,0xc2400068cc2d2de00153c00000040c00000106c06ca,0x1336000000c5c410c3480707000000043400070c00000000000119482611a4a40b15,0x82e00000000091e00082ac44000000c580012f2c2800010c000000000000c4800000000000000134a5a0000000000f1d332c3119c509550da8001322f1cc1d0744153bc000000000e0c18d5,0xc2cf21372dac000000842c294a736e000001558000000079c,0xc650780013735494a2c3c4a400005ca,0x8360000016500000015452e6c680011a8411268000000db0f24c3c00130a00000000136f07c000000000000000001564000000c340017a0000dc496600000154d54132600134f55c000000000000d9800000000000000000000153c000c200000004a80000000000009b93c11a824fb,0x418c1c59c0010812ef35b540c4c04de,0xc205a000149b0894a34a754549e04f0],#[0xc693637a6000ca730b7ae000c440015d8000db80000000011b14ef54841400130600000000130e000000f28001568000c960017aa00108d3120008e749a0015600011b132b54c80b3c4c480000001a3f,0xc5c0008ea8020000012eb558000c6800000000000000000000000000000000000000000000131e0000011b40004acc58000fb20013c800040909155d36a00000000155131b32ec64f31316c61710000d9c000000000000000000000000000000000f980000000000015617b22ff26c001554dbc00149e27f0,0xd48000000cb0ed8651594d142c6000000ce442606ca,0x30aa66000001714d18000000000000000000cb5105744cc8000000000000438c88d94cbc000000cccedc000690a0a000da00013cc00000156c00159800000000178d570000450a0e000000000000c84490a5f574000000d4cce957d1c41fde,0xf54000000001654d58001681584cb8468000000000a12e11108d34f40cf043ccd8000000000000000c8c0013d000000000000091a0017a4000d40000da8000000cd00015c400000050c000d303ce000000458ac20015a0bba000000cdc00158000000158156c000000ee447c00024ea,0x125a7e20000000008520000004613d4ee8cd47ae000000dac00129acf40001252b600000123f386000001242001659589266000000000ca00015a4000000000f5c00000000157800000079a000000000d617ac0004640000000000000016895cc000cbccfc00000123a000000cb80000015754af3560000000000002a4a,0x1482000eec752286cf8f612b6000000c900000004a4d6400110c0015a80a99,0x174c0014ae00000145ad180017be00000000000144a0008b7588d80d200015853c600057d5bc000d1c000000000c9c00171c000ef848000148200000158c0013e20013dd40b4360000000011200015853ae000000000d7000000000000000088b5b8000000484243d,0x15b8000f68d3c0015d8000000000000000000efc0015c00000000000000015a800000000000000000000000048a00000000000000159600000000118a488000000000000000000000000f6a00000000000046c0000000000000000000015a65800000000000000000015aa00000000000000000000000000159cc915a20000015a000000000000118959c0000015db59a000db80000000000013e20015b159c2480000000000000015d00015b15d74af59a000000000d3ad380000015d35d40000000015c2000000d36000000d3400000168d5ac634000000000000c9359600165c0000015ba001590000000000000000000000000d74000000d8e000000000000000000000000000d76d8c0000000014ad5e2000d32000000d30001780000d3f5b4000000000000000001594efe0015b13e159800000000000000000000000000000000000112559800000000000000159400000176d1260000000015a4dbb5e046a00168e46877b3,0xdb538b5dc000dc14aa0311,0x846dc538f0a400002cc,0xaaee28e00000df0e0d3f0000000f18504de55e400091a000000de0f40000e08fc0a92dfc000000e100000010a8000f1d4d01115,0x5660006b50b2564540542ed40000000015fc000ed65900000010b0000000000000000000000000000e36e340ecc,0x56e654000000000000000ed8e3800054b0b4598001600000568000ea4000000000e800000d81,0xe3c000ea85510b8000000000e45604918e84e52544edc00069400000009fc,0x55c55ef4cee10bf0bcee2000ec0ec2000000000f50000f5200000000071a000000000e240000000011e73f654c7193f4000e611e4000000e62e26000001608510000000570572000000ed0ed20000000000005b00001cb5],#[0x10c0000000ea200000160ceb0e8800000000000091a000e56000f55148000e40514f196540013f80005555f80000016340000000017940015ec00000000058c0000015f0e18e70e5c000000000e940000000015ecf1c000000000000ee41f13,0x1150e2000000129f796000000000000000f5c000e9c000f2000000000000000163c518000000000000e40e8d7960008da00000000000000000161ceb8000000e44e75610170000e6800128200165800127e000e400013fd0c55f41740000000013660000007b32c6ee8e4527a0017995e8000000000000000000295b,0xe1c00148e57400162d2160014d97900015f40000005b95f0f050c91ee000000000ebc000000e64e68001154001720000000e780000000000016148f20000012c6000000001400eec00018a000e2aec85615f0000000000f60000000000e4e0008be000ec4e90000001278000000000000259f,0x162a000000000e1560113f770e641d400000000000000140766400000164a000000000000000000000579650000ef36920000000000000016060000000000000016436180000000000010cf69000000160400000160e000000000e6000163200000000000000160d66600000140400000000051c00062a00000162200000000000000160e000001784ece00000000000000000000160e00000057b610001617606000000000001624e69648001614e580016020000000016280016120000015fce2a00000000054c000f08001653630000000000f2760200000000000000000000160d185600e6a000001640000001604f2400000113c00000000160800000000000000000160cf66000e66962000000000000e16000ecc0010cc000000000000000000f6400127c960000000000000000000000000ef0000000f0a000000000000000000000000001620000000e28634000000000000000000000000000000000628000000000e6200000000000000000000127e0000000007dc8,0xe7eef6558000000ef4e7c00055ae180010d1624e1b0d20995,0xe9c5a1628ef8e2948e0000010d8000001442000000001393412000000ec8e700000005500c13,0xf12000000000e9400165af0a000e1c000ef6eccc920000010ef6570dc00165c000c9ef06000f6963000000000055400000140800000162cf0e0002a80000000000000005b652c000000e8964c000000001644efc000000e9ce85657165412001164000000000e94000000f2858a24ff,0x584f74000ecc0000010eee6e000000ea800000000140c000000000000f0c000000000344001644000f756400014e0000000001280000000000000f300010e6ea0000000ec8af50eb4430e0fc2ec4e30f00000eb0000000ec163c0005b400000000163400000172400000163800000163453ab90000000fae0010d200172316c0000002bf9,0x5a0c20001366000e2f65053531ef102f33130e806f1,0x14f6000000001660000f354fef2cf1d0f40000014fa0793,0x14ee00059d0f94f2000c200000000000588,0x16654eb0fce280000014e6f1c000000f3ce2e0000690,0x166cf6d17b72918d670afc000f81670f58000000fae00141400128517e000000f79674f8d18200000115a62e00144e000000000000f98000000000f7d678000000f7000000000000176367c199a,0x1100001182000000f94f54e316905bd17714a00006a8,0x5fd034000ff10b45e16c839a00000000000101400042a0003de0006580981,0x16cc000000b2b1c8698000f760005b779c00000000000106d104001698000000fd0fcc3a2000fa00001116a40016a0001038fa501d0185e800000141c000001204000000000000000000000000000000000000000000000000000000000fe4fd45d4000b7f068600000000000001714000000001694000f9c0010b969cb2efec5dc0000000002e81],#[0xfc800102c000000000b920005ed0751080010a96d800119c000922609424fa80000010c0001055208ff800114800000000000000103cfdc13fb,0x1256fb8000fe56e0000001004001150fdc0012bb2470c4001276fc400009e7,0x6240010952bb6b8000000000afe0000000000000000000000000016a80010c80000000016e40000000005e000000000000000000000110c00000037a00176000000121afac00120e0010780000007e60017b0000000000000af60000000000000011f60009bd502000001486000000000aea0000000000000016a137e0016a12880000012cf203154001720000000000000001004000ff00000000000010000016b03630640000000000000014280000000003cd5,0x10d40000000000010200016a800062c0000000000016acb8600000000060c000b9353200000125e00000000000104c3b752e000000000000fa00000010ac0016f0d7b536b8aa720000000017180000011ac000000000000000608a7a001031084001178000000001314b820000000000010e542c00111c0010584460000011580016c0b8efc00000000000002f71,0x149200000000061000145e0000000010f543a00000000101c0000000000013b308800000000000150200061c0013b600000101800171cfc00017ca00000000000000000000000000000100c0005e80000013ee0011200000000000000000016b40000000000000014c20000013e60000016b141600000000000000000000000024c00000000000087340f7c74873ca0000000016f54300000000000000008d60017c20010d80000008837000014e20013ba3d92,0xd420000000002a4dbf03c000000fad5cb5c60000000010316f80000000000011240000011640000006154340000000000015d2c9a000000000f036b800000000027cd4a00000102c000aeb6bc0000000015ce0000000013e60000000000000000005b6d66000000d5600112a0000011b108cf76f771650dc0000017080000000000000005ec001276d6acaa2ea9,0x172a0010e00016c40000000000000016fc00105a0000000000000011b400000105577f18e000000fb40000000000000000000000000000000017280000000000000000000000016f96f60010640017040000016d20000000000000000005d000000000000037550000170e00000105c0016dc0000000000016f00000000000000000000000000000000017120000006180000000016e96e0000000b976f43760000017240000000000000000011b718c0016f200000000000000177c0010916d96ce00000116f6d00000000000005d200000109f438000000000000000000fb60016de0010560000000016e40000016e60000016e20000000005f40010600000000000010580000000000016fb6d400112a0000016cd09316c0016ec000000000000000000000b940000000000010e2000000000000000000000634000b520000000000017880000000000000017740000000000000000000000000017100000000016c80015036ca0000000010620000000000000000000000010660000012911280016da000000000000000000000b5170600000000109d05e00000000000000000000000000000000000000129370c00035143a000925d,0x115d41a00000168ef8b16918800000175168a000000c9a000f92630000000001170000f96001682000000cab759160f8e00000175d754000000f871b0001686f5200144817ef,0x11a55231a151e78777919803fc,0x6a00000007300000007267240000481,0x91a0000011cf3226b94500000000000000000000000006a47ba0881,0x6a93247c00000000000000007634560000000007fa0009620000009607607c20011d37851d07f80014553260eaa,0x145884800129876400089e6ad7811d732a0011d3212c931da00008ef,0x76a00132f1de8a7788fae0012a27c52180006b145c81d1d520c08b7,0x1800011d91db29e8a08ec6b52151de0012168ee00129c8a20011dc0000017840a97,0xaaf46033e91b4d00281],#[0x1204000242000a5746423b78d1f000075800094f2a47480000000007440a01,0x34275091b46c1c2ab320803d5,0x17900013780007d475c0011f67fc0011f547612000000000147474c0000011f80000007ff37a0000011fa0007d60f13,0x122d22800122400078800019f2a400179c0000007b5220a4e00121c0917,0x1172387cc00079800092733c0009a0aab24878c33a7a9794000000099e,0x7940013452512287bc7ee7ed22a000139799252001346000000000000098a,0x12e133d2f480c000c537a4a40049a,0x844810000000c3ac573417a92f80490,0x12d935f34400017930126b7ad2be81400000126e06c3,0x13788300000000012bf7b13052e40000014d8c22818070f,0x4a62acd0ad9f5da001354f130a2d9a0525,0x83c000af80012f500b71200137d0eb0a34e130cc420733,0x2ec00135d31882135f7a131a04f0,0xdcef92dcb5e3381384000f16d0a04d5,0x88c2fb3cc0008653949db46400000000141d39d7b486091800009e3,0x2633f94513d13ac87946034e9d33b0001424000abe0000013997c00008ac0009df3bd3a000146d3f00014d00001173],#[0x12368913d53fc00139d7c92b339883a054e,0x12b37bd47f3a48753b80000000014280014d81474000014748940b76,0x17b80000013dc89939143147f43287c87f3df47d39207de,0x11af1bb51038400151577e00151804c3]]]
set_option maxRecDepth 16000 in
def hints9 : Array (Array (Array Nat)) := #[#[#[0xb61bca800001b00002000e00001130044800bf002f8b00008de0012b0000000002cba0201123,0x4b03000b245090eace000b4001c18400040000000130001dacc0002e2f40000000000fd2,0x20800014e0059b3cd42180000000000000c81f171740000000017c0025184de3680000000011800000036000001d00015dc0071b81500000034dc00001d8000000004ca2f4ba2c000000000225d,0x43dc200045f801323180000005b410e800000000000000017abb00002a600000ad7318003e800004b00000bc002e8001e8c8012e0000002a50e700a8000000000c4c40f800000000334000099801ddb26280000750013400005c0020acc26000002bde,0x5f00000300000000686b8000000bb00000007e6fa6866aa000000038ed1b400d0114000c0070800c242301b20000600e4d00031398000a000016863001cc00e4000000083001c5de00000943c8d001e0248c,0x1a00050f814a00e3802d40000724a0001f0a0009dd11a9c80017728000000421ec00653395200c100000fe69001249f0000000000028eadd0000f000009c26b60f2000019800000023821f6,0xe1800000070002b0de001da3c992800001c1004014a2d0000000000013a1400005c80004e9001360000000002000002d80000001e89ce20000000243880026007896b840020a74000000000000037800e4e1800f9a4700000000001e0002af5,0x9e000002d0000000f000001d8f20000000007700000ea003ac0000003c45800003b400007c000000000001e200000000000000009e0078000000000002040000000000000000004e0000000007a80001b69e9fc015a00000000000000000000000005100000007b003a801200000218084f00000003f00000f4003e4000000524f4004fc34000000131e600000024200003ac0000740000000a4142b600000030c4d00000004aff,0x4fe20867d48e22000003e00fc0003b1000000000000378580000374060400003fdfa0043c880000004f8c80000000cafe000000017f0,0xf26a0000059c2800009264b1400002d40126002295e5e00000000056f8c005c00000006aee802180a000000000835b95600000000106a0148015e84000014400000000000000002c58f8608000000000780077c0027d7,0x2da000000250000000228ad8e5c04c8300460000000000000029003b4000000000000049113228c00000000059c000040e300000b0080fe00000023daa00000f40089480000000000016546dac011606000000000002d3aea50000066005bc0000000000165001a8d000000022c003ef500000dc4680142000024436e2,0xd65310000d08d000000000000780000264000000000009d000019fa16633a0039000018edd0016200006acf40000000000000000013c9824c00749c000008fd49d801a50028000002b800000000000012e000000136000000000b15180000f3090000000003ac00000025800d1a3269a7000000091a04fa5435c8,0x16200548000000000000000572e800000032000475839b5e000000000e880000aa00151040000558000000002b400ac003a6a9000032823490039e00000014fd5005500150ec00000000000114000000066000075c0026d7,0x32200458000086000000000000015e0044e38000000000017d0000000000000000160060c000048634017c00601180000000000000000000000000000000000000000002f800c0244000000003160000000017abedfaf000bde080000002232c20cd8b30200000015c0000000000010803100000000000000628018c000000000000000000000030997c36f10f8500640018f00605140046e685a0000000004798,0x28800000e0000000dd8014e00db00132000000371b95988134a6d90000000006eb69b50026d46004c08400b2006f000000000000171a]]]
set_option maxRecDepth 16000 in
def hints10 : Array (Array (Array Nat)) := #[#[#[0x5c033540007188003400480098000035c002d20c500205b300008a014017f0]]]
def rankHints : Array (Array (Array (Array Nat))) := #[hints0,hints1,hints2,hints3,hints4,hints5,hints6,hints7,hints8,hints9,hints10]
def hintBits : Array Nat := #[1,1,4,8,10,12,13,12,9,5,1]
end PEqualNP.Outside.L_clb_146.Residual.Raw


namespace PEqualNP.Outside.L_clb_146.Residual.Raw

def lookupRight (n : Nat) := ∀ i, i < poolCount n → locate n (codeAt n i) = i

def rightBlock (n start count : Nat) : Bool := (List.range count).all fun j =>
  locate n (codeAt n (start+j)) == start+j

def RightOn (n lo hi : Nat) := ∀ i, lo ≤ i → i < hi → locate n (codeAt n i) = i

lemma rightChunk {n start count : Nat} (h : rightBlock n start count = true) :
    RightOn n start (start+count) := by
  intro i lo hi
  have q := eq_of_beq (List.all_eq_true.mp h (i-start) (List.mem_range.mpr (by omega)))
  simpa only [Nat.add_sub_of_le lo] using q

lemma rightJoin {n lo m hi : Nat} (a : RightOn n lo m) (b : RightOn n m hi) : RightOn n lo hi := by
  intro i g h
  by_cases low : i < m
  · exact a i g low
  · exact b i (by omega) h

lemma rightOf (n : Nat) (h : RightOn n 0 (poolCount n)) : lookupRight n :=
  fun i hi => h i (Nat.zero_le _) hi

def rankHit (n h pos : Nat) (ws : List Wire) : Bool :=
  let mul := h &&& 127
  let modulus := (h >>> 7) &&& 1023
  let slot := ((pos*mul)%4294967291)%modulus
  let bits := hintBits.getD n 1
  let entryCode := (h >>> (17+bits*slot)) &&& ((1 <<< bits)-1)
  let i := entryCode / 2
  let xs := ws.map Wire.word
  decide (xs.length ≤ 16) && decide (i < poolCount n) &&
    pack (if entryCode % 2 == 0 then xs else xs.map transpose) == codeAt n i

lemma rankHit_of (n h pos : Nat) (ws : List Wire) (ok : rankHit n h pos ws = true)
    (right : lookupRight n) : compactHit n (ws.map Wire.word) = true := by
  unfold rankHit at ok
  dsimp only at ok
  generalize tt : ((h >>> _) &&& _) = entryCode at ok
  obtain ⟨⟨hl,hi⟩,v⟩ := (by simpa only [Bool.and_eq_true_iff] using ok)
  have e := eq_of_beq v
  have rr := right _ (of_decide_eq_true hi)
  unfold compactHit
  apply Bool.and_eq_true_iff.mpr
  refine ⟨hl,List.any_eq_true.mpr ?_⟩
  split at e
  · refine ⟨id,by simp [allRen],?_⟩
    have hh : (ws.map Wire.word).map (fun w => w) = ws.map Wire.word := List.map_id _
    simp only [Function.id_def,hh,e,rr,hi,Bool.true_and,beq_self_eq_true]
  · refine ⟨transpose,by simp [allRen],?_⟩
    simpa only [e,rr,hi,Bool.true_and,beq_self_eq_true]

def rankedReject (k room h pos : Nat) (ws : List Wire) (dup : C) : Bool :=
  rawFew room (full ^^^ dup) ws ||
    match k with
    | 0 => !terminal (ws.map Wire.word)
    | 1 => !(terminal (ws.map Wire.word) || leafGate (ws.map Wire.word))
    | n+2 => rankHit (n+2) h pos ws

lemma rankedReject_of (k room h pos : Nat) (ws : List Wire) (dup : C) (right : lookupRight k)
    (ok : rankedReject k room h pos ws dup = true) : reject k room ws dup = true := by
  rcases k with _ | (_ | k)
  · exact ok
  · exact ok
  · rcases Bool.or_eq_true_iff.mp ok with e | e
    · exact Bool.or_eq_true_iff.mpr (.inl e)
    · exact Bool.or_eq_true_iff.mpr (.inr (rankHit_of _ h pos ws e right))

def rankedGate (k l h pos : Nat) (ws : List Wire) (x y : Wire) (r : List Wire)
    (z : Wire) (u d : Nat) : Bool :=
  if z.word == 0 || z.word == BitVec.allOnes 16 || ws.any (fun w => z.word == w.word) then true else
  let c := u ||| z.cut
  let twice := d ||| (u &&& z.cut)
  if k+2 < l then true else
  ((c != full) || rankedReject k (k+2-l) h pos (z::r) twice) &&
  ((k+2 < l+1) || (
    ((c ||| x.cut != full) || rankedReject k (k+1-l) h (pos+1) (z::x::r) (twice ||| (c &&& x.cut))) &&
    ((c ||| y.cut != full) || rankedReject k (k+1-l) h (pos+2) (z::y::r) (twice ||| (c &&& y.cut))) &&
    ((k+2 < l+2) || (c ||| x.cut ||| y.cut != full) ||
      rankedReject k (k-l) h (pos+3) (z::x::y::r) (twice ||| (c &&& (x.cut ||| y.cut)) ||| (x.cut &&& y.cut)))))

lemma rankedGate_of (k l h pos : Nat) (ws : List Wire) (x y : Wire) (r : List Wire)
    (z : Wire) (u d : Nat) (right : lookupRight k) (ok : rankedGate k l h pos ws x y r z u d = true) :
    dataGate k l ws x y r z u d = true := by
  unfold rankedGate at ok
  unfold dataGate
  split <;> rename_i guard
  · rfl
  simp only [guard,ite_false] at ok
  dsimp only at ok ⊢
  split <;> rename_i size
  · rfl
  simp only [size,ite_false,Bool.and_eq_true_iff,Bool.or_eq_true_iff] at ok ⊢
  have sub := fun room p wires dup => rankedReject_of k room h p wires dup right
  grind only

def rankedPair (k h : Nat) (ws : List Wire) (x y : Wire) (r : List Wire) : Bool :=
  let l := r.length+1
  let (u,d) := rawCover r
  let pos := 8*(65536*x.word.toNat+y.word.toNat)
  rankedGate k l h pos ws x y r (rawMerge true x y) u d &&
    rankedGate k l h (pos+4) ws x y r (rawMerge false x y) u d

def rankedRow (n i : ℕ) : Bool :=
  let xs := stateAt n i
  decide xs.Nodup &&
    match n with
    | 0 => !terminal xs
    | 1 => !(terminal xs || leafGate xs)
    | k+2 =>
      let ws := xs.map mkWire
      let h := (((rankHints.getD (k+2) #[]).getD (i >>> 8) #[]).getD ((i >>> 4) &&& 15) #[]).getD (i &&& 15) 0
      !terminal xs && (pairs ws).all fun (x,y,r) => rankedPair (k+1) h ws x y r

lemma rankedRow_of (n i : Nat) (right : lookupRight (n-1)) (ok : rankedRow n i = true) :
    certRow n i = true := by
  rw [← integerRow_eq]
  rcases n with _ | (_ | k)
  · exact ok
  · exact ok
  · obtain ⟨nd,nt,children⟩ := (by simpa only [rankedRow,Bool.and_eq_true_iff] using ok)
    refine Bool.and_eq_true_iff.mpr ⟨nd,Bool.and_eq_true_iff.mpr ⟨nt,List.all_eq_true.mpr ?_⟩⟩
    rintro ⟨x,y,r⟩ hp
    have ch := List.all_eq_true.mp children (x,y,r) hp
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ch
    exact Bool.and_eq_true_iff.mpr
      ⟨rankedGate_of _ _ _ _ _ _ _ _ _ _ _ right a,rankedGate_of _ _ _ _ _ _ _ _ _ _ _ right b⟩

def rankedBlock (n start count : ℕ) := (List.range count).all (fun j => rankedRow n (start+j))

lemma rankedChunk {n start count : ℕ} (right : lookupRight (n-1)) (ok : rankedBlock n start count = true) :
    RowsChecked n start (start+count) := by
  intro i lo hi
  have p := List.all_eq_true.mp ok (i-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo] using rankedRow_of _ _ right p

end PEqualNP.Outside.L_clb_146.Residual.Raw

namespace PEqualNP.Outside.L_clb_146.Residual
open Raw
abbrev RR := RowsChecked
theorem v0 : RightOn 0 0 0 := rightChunk (count:=0) (by decide +kernel)
theorem q0 : lookupRight 0 := rightOf _ v0
theorem v1 : RightOn 1 0 0 := rightChunk (count:=0) (by decide +kernel)
theorem q1 : lookupRight 1 := rightOf _ v1
theorem v2 : RightOn 2 0 8 := rightChunk (count:=8) (by decide +kernel)
theorem q2 : lookupRight 2 := rightOf _ v2
theorem v3 : RightOn 3 0 91 := rightChunk (count:=91) (by decide +kernel)
theorem q3 : lookupRight 3 := rightOf _ v3
theorem v4 : RightOn 4 0 100 := rightChunk (count:=100) (by decide +kernel)
theorem v5 : RightOn 4 100 200 := rightChunk (count:=100) (by decide +kernel)
theorem v6 : RightOn 4 200 300 := rightChunk (count:=100) (by decide +kernel)
theorem v7 : RightOn 4 300 373 := rightChunk (count:=73) (by decide +kernel)
theorem q4 : lookupRight 4 := rightOf _ (rightJoin (rightJoin v4 v5) (rightJoin v6 v7))
theorem v8 : RightOn 5 0 100 := rightChunk (count:=100) (by decide +kernel)
theorem v9 : RightOn 5 100 200 := rightChunk (count:=100) (by decide +kernel)
theorem va : RightOn 5 200 300 := rightChunk (count:=100) (by decide +kernel)
theorem vb : RightOn 5 300 400 := rightChunk (count:=100) (by decide +kernel)
theorem vc : RightOn 5 400 500 := rightChunk (count:=100) (by decide +kernel)
theorem vd : RightOn 5 500 600 := rightChunk (count:=100) (by decide +kernel)
theorem ve : RightOn 5 600 700 := rightChunk (count:=100) (by decide +kernel)
theorem vf : RightOn 5 700 800 := rightChunk (count:=100) (by decide +kernel)
theorem vg : RightOn 5 800 900 := rightChunk (count:=100) (by decide +kernel)
theorem vh : RightOn 5 900 1000 := rightChunk (count:=100) (by decide +kernel)
theorem vi : RightOn 5 1000 1100 := rightChunk (count:=100) (by decide +kernel)
theorem vj : RightOn 5 1100 1200 := rightChunk (count:=100) (by decide +kernel)
theorem vk : RightOn 5 1200 1272 := rightChunk (count:=72) (by decide +kernel)
theorem q5 : lookupRight 5 := rightOf _ (rightJoin (rightJoin (rightJoin v8 (rightJoin v9 va)) (rightJoin vb (rightJoin vc vd))) (rightJoin (rightJoin ve (rightJoin vf vg)) (rightJoin (rightJoin vh vi) (rightJoin vj vk))))
theorem vl : RightOn 6 0 100 := rightChunk (count:=100) (by decide +kernel)
theorem vm : RightOn 6 100 200 := rightChunk (count:=100) (by decide +kernel)
theorem vn : RightOn 6 200 300 := rightChunk (count:=100) (by decide +kernel)
theorem vo : RightOn 6 300 400 := rightChunk (count:=100) (by decide +kernel)
theorem vp : RightOn 6 400 500 := rightChunk (count:=100) (by decide +kernel)
theorem vq : RightOn 6 500 600 := rightChunk (count:=100) (by decide +kernel)
theorem vr : RightOn 6 600 700 := rightChunk (count:=100) (by decide +kernel)
theorem vs : RightOn 6 700 800 := rightChunk (count:=100) (by decide +kernel)
theorem vt : RightOn 6 800 900 := rightChunk (count:=100) (by decide +kernel)
theorem vu : RightOn 6 900 1000 := rightChunk (count:=100) (by decide +kernel)
theorem vv : RightOn 6 1000 1100 := rightChunk (count:=100) (by decide +kernel)
theorem vw : RightOn 6 1100 1200 := rightChunk (count:=100) (by decide +kernel)
theorem vx : RightOn 6 1200 1300 := rightChunk (count:=100) (by decide +kernel)
theorem vy : RightOn 6 1300 1400 := rightChunk (count:=100) (by decide +kernel)
theorem vz : RightOn 6 1400 1500 := rightChunk (count:=100) (by decide +kernel)
theorem v10 : RightOn 6 1500 1600 := rightChunk (count:=100) (by decide +kernel)
theorem v11 : RightOn 6 1600 1700 := rightChunk (count:=100) (by decide +kernel)
theorem v12 : RightOn 6 1700 1800 := rightChunk (count:=100) (by decide +kernel)
theorem v13 : RightOn 6 1800 1900 := rightChunk (count:=100) (by decide +kernel)
theorem v14 : RightOn 6 1900 2000 := rightChunk (count:=100) (by decide +kernel)
theorem v15 : RightOn 6 2000 2100 := rightChunk (count:=100) (by decide +kernel)
theorem v16 : RightOn 6 2100 2200 := rightChunk (count:=100) (by decide +kernel)
theorem v17 : RightOn 6 2200 2300 := rightChunk (count:=100) (by decide +kernel)
theorem v18 : RightOn 6 2300 2400 := rightChunk (count:=100) (by decide +kernel)
theorem v19 : RightOn 6 2400 2483 := rightChunk (count:=83) (by decide +kernel)
theorem q6 : lookupRight 6 := rightOf _ (rightJoin (rightJoin (rightJoin (rightJoin vl (rightJoin vm vn)) (rightJoin vo (rightJoin vp vq))) (rightJoin (rightJoin vr (rightJoin vs vt)) (rightJoin vu (rightJoin vv vw)))) (rightJoin (rightJoin (rightJoin vx (rightJoin vy vz)) (rightJoin v10 (rightJoin v11 v12))) (rightJoin (rightJoin v13 (rightJoin v14 v15)) (rightJoin (rightJoin v16 v17) (rightJoin v18 v19)))))
theorem v1a : RightOn 7 0 100 := rightChunk (count:=100) (by decide +kernel)
theorem v1b : RightOn 7 100 200 := rightChunk (count:=100) (by decide +kernel)
theorem v1c : RightOn 7 200 300 := rightChunk (count:=100) (by decide +kernel)
theorem v1d : RightOn 7 300 400 := rightChunk (count:=100) (by decide +kernel)
theorem v1e : RightOn 7 400 500 := rightChunk (count:=100) (by decide +kernel)
theorem v1f : RightOn 7 500 600 := rightChunk (count:=100) (by decide +kernel)
theorem v1g : RightOn 7 600 700 := rightChunk (count:=100) (by decide +kernel)
theorem v1h : RightOn 7 700 800 := rightChunk (count:=100) (by decide +kernel)
theorem v1i : RightOn 7 800 900 := rightChunk (count:=100) (by decide +kernel)
theorem v1j : RightOn 7 900 1000 := rightChunk (count:=100) (by decide +kernel)
theorem v1k : RightOn 7 1000 1100 := rightChunk (count:=100) (by decide +kernel)
theorem v1l : RightOn 7 1100 1200 := rightChunk (count:=100) (by decide +kernel)
theorem v1m : RightOn 7 1200 1300 := rightChunk (count:=100) (by decide +kernel)
theorem v1n : RightOn 7 1300 1400 := rightChunk (count:=100) (by decide +kernel)
theorem v1o : RightOn 7 1400 1500 := rightChunk (count:=100) (by decide +kernel)
theorem v1p : RightOn 7 1500 1523 := rightChunk (count:=23) (by decide +kernel)
theorem q7 : lookupRight 7 := rightOf _ (rightJoin (rightJoin (rightJoin (rightJoin v1a v1b) (rightJoin v1c v1d)) (rightJoin (rightJoin v1e v1f) (rightJoin v1g v1h))) (rightJoin (rightJoin (rightJoin v1i v1j) (rightJoin v1k v1l)) (rightJoin (rightJoin v1m v1n) (rightJoin v1o v1p))))
theorem v1q : RightOn 8 0 100 := rightChunk (count:=100) (by decide +kernel)
theorem v1r : RightOn 8 100 200 := rightChunk (count:=100) (by decide +kernel)
theorem v1s : RightOn 8 200 244 := rightChunk (count:=44) (by decide +kernel)
theorem q8 : lookupRight 8 := rightOf _ (rightJoin v1q (rightJoin v1r v1s))
theorem v1t : RightOn 9 0 15 := rightChunk (count:=15) (by decide +kernel)
theorem q9 : lookupRight 9 := rightOf _ v1t
lemma c0 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 0 = true) : RR n i (i+0) := rankedChunk q h
theorem w1u : RR 0 0 0 := c0 q0 (by decide +kernel)
theorem d0 : LayerDead 0 := deadZero w1u
theorem w1v : RR 1 0 0 := c0 q0 (by decide +kernel)
theorem d1 : LayerDead 1 := deadSucc d0 w1v
lemma c8 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 8 = true) : RR n i (i+8) := rankedChunk q h
theorem w1w : RR 2 0 8 := c8 q1 (by decide +kernel)
theorem d2 : LayerDead 2 := deadSucc d1 w1w
theorem w1x : RR 3 0 8 := c8 q2 (by decide +kernel)
theorem w1y : RR 3 8 16 := c8 q2 (by decide +kernel)
theorem w1z : RR 3 16 24 := c8 q2 (by decide +kernel)
theorem w20 : RR 3 24 32 := c8 q2 (by decide +kernel)
theorem w21 : RR 3 32 40 := c8 q2 (by decide +kernel)
theorem w22 : RR 3 40 48 := c8 q2 (by decide +kernel)
theorem w23 : RR 3 48 56 := c8 q2 (by decide +kernel)
theorem w24 : RR 3 56 64 := c8 q2 (by decide +kernel)
theorem w25 : RR 3 64 72 := c8 q2 (by decide +kernel)
theorem w26 : RR 3 72 80 := c8 q2 (by decide +kernel)
theorem w27 : RR 3 80 88 := c8 q2 (by decide +kernel)
lemma c3 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 3 = true) : RR n i (i+3) := rankedChunk q h
theorem w28 : RR 3 88 91 := c3 q2 (by decide +kernel)
theorem d3 : LayerDead 3 := deadSucc d2 (checkedJoin (checkedJoin (checkedJoin w1x (checkedJoin w1y w1z)) (checkedJoin w20 (checkedJoin w21 w22))) (checkedJoin (checkedJoin w23 (checkedJoin w24 w25)) (checkedJoin w26 (checkedJoin w27 w28))))
theorem w29 : RR 4 0 8 := c8 q3 (by decide +kernel)
theorem w2a : RR 4 8 16 := c8 q3 (by decide +kernel)
theorem w2b : RR 4 16 24 := c8 q3 (by decide +kernel)
theorem w2c : RR 4 24 32 := c8 q3 (by decide +kernel)
theorem w2d : RR 4 32 40 := c8 q3 (by decide +kernel)
theorem w2e : RR 4 40 48 := c8 q3 (by decide +kernel)
theorem w2f : RR 4 48 56 := c8 q3 (by decide +kernel)
theorem w2g : RR 4 56 64 := c8 q3 (by decide +kernel)
theorem w2h : RR 4 64 72 := c8 q3 (by decide +kernel)
theorem w2i : RR 4 72 80 := c8 q3 (by decide +kernel)
theorem w2j : RR 4 80 88 := c8 q3 (by decide +kernel)
theorem w2k : RR 4 88 96 := c8 q3 (by decide +kernel)
theorem w2l : RR 4 96 104 := c8 q3 (by decide +kernel)
theorem w2m : RR 4 104 112 := c8 q3 (by decide +kernel)
theorem w2n : RR 4 112 120 := c8 q3 (by decide +kernel)
theorem w2o : RR 4 120 128 := c8 q3 (by decide +kernel)
theorem w2p : RR 4 128 136 := c8 q3 (by decide +kernel)
theorem w2q : RR 4 136 144 := c8 q3 (by decide +kernel)
theorem w2r : RR 4 144 152 := c8 q3 (by decide +kernel)
theorem w2s : RR 4 152 160 := c8 q3 (by decide +kernel)
theorem w2t : RR 4 160 168 := c8 q3 (by decide +kernel)
theorem w2u : RR 4 168 176 := c8 q3 (by decide +kernel)
theorem w2v : RR 4 176 184 := c8 q3 (by decide +kernel)
theorem w2w : RR 4 184 192 := c8 q3 (by decide +kernel)
theorem w2x : RR 4 192 200 := c8 q3 (by decide +kernel)
theorem w2y : RR 4 200 208 := c8 q3 (by decide +kernel)
theorem w2z : RR 4 208 216 := c8 q3 (by decide +kernel)
theorem w30 : RR 4 216 224 := c8 q3 (by decide +kernel)
theorem w31 : RR 4 224 232 := c8 q3 (by decide +kernel)
theorem w32 : RR 4 232 240 := c8 q3 (by decide +kernel)
theorem w33 : RR 4 240 248 := c8 q3 (by decide +kernel)
theorem w34 : RR 4 248 256 := c8 q3 (by decide +kernel)
theorem w35 : RR 4 256 264 := c8 q3 (by decide +kernel)
theorem w36 : RR 4 264 272 := c8 q3 (by decide +kernel)
theorem w37 : RR 4 272 280 := c8 q3 (by decide +kernel)
theorem w38 : RR 4 280 288 := c8 q3 (by decide +kernel)
theorem w39 : RR 4 288 296 := c8 q3 (by decide +kernel)
theorem w3a : RR 4 296 304 := c8 q3 (by decide +kernel)
theorem w3b : RR 4 304 312 := c8 q3 (by decide +kernel)
theorem w3c : RR 4 312 320 := c8 q3 (by decide +kernel)
theorem w3d : RR 4 320 328 := c8 q3 (by decide +kernel)
theorem w3e : RR 4 328 336 := c8 q3 (by decide +kernel)
theorem w3f : RR 4 336 344 := c8 q3 (by decide +kernel)
theorem w3g : RR 4 344 352 := c8 q3 (by decide +kernel)
theorem w3h : RR 4 352 360 := c8 q3 (by decide +kernel)
theorem w3i : RR 4 360 368 := c8 q3 (by decide +kernel)
lemma c5 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 5 = true) : RR n i (i+5) := rankedChunk q h
theorem w3j : RR 4 368 373 := c5 q3 (by decide +kernel)
theorem d4 : LayerDead 4 := deadSucc d3 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w29 w2a) (checkedJoin w2b (checkedJoin w2c w2d))) (checkedJoin (checkedJoin w2e (checkedJoin w2f w2g)) (checkedJoin w2h (checkedJoin w2i w2j)))) (checkedJoin (checkedJoin (checkedJoin w2k (checkedJoin w2l w2m)) (checkedJoin w2n (checkedJoin w2o w2p))) (checkedJoin (checkedJoin w2q (checkedJoin w2r w2s)) (checkedJoin w2t (checkedJoin w2u w2v))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w2w (checkedJoin w2x w2y)) (checkedJoin w2z (checkedJoin w30 w31))) (checkedJoin (checkedJoin w32 (checkedJoin w33 w34)) (checkedJoin w35 (checkedJoin w36 w37)))) (checkedJoin (checkedJoin (checkedJoin w38 (checkedJoin w39 w3a)) (checkedJoin w3b (checkedJoin w3c w3d))) (checkedJoin (checkedJoin w3e (checkedJoin w3f w3g)) (checkedJoin w3h (checkedJoin w3i w3j))))))
theorem w3k : RR 5 0 8 := c8 q4 (by decide +kernel)
theorem w3l : RR 5 8 16 := c8 q4 (by decide +kernel)
theorem w3m : RR 5 16 24 := c8 q4 (by decide +kernel)
theorem w3n : RR 5 24 32 := c8 q4 (by decide +kernel)
theorem w3o : RR 5 32 40 := c8 q4 (by decide +kernel)
theorem w3p : RR 5 40 48 := c8 q4 (by decide +kernel)
theorem w3q : RR 5 48 56 := c8 q4 (by decide +kernel)
theorem w3r : RR 5 56 64 := c8 q4 (by decide +kernel)
theorem w3s : RR 5 64 72 := c8 q4 (by decide +kernel)
theorem w3t : RR 5 72 80 := c8 q4 (by decide +kernel)
theorem w3u : RR 5 80 88 := c8 q4 (by decide +kernel)
theorem w3v : RR 5 88 96 := c8 q4 (by decide +kernel)
theorem w3w : RR 5 96 104 := c8 q4 (by decide +kernel)
theorem w3x : RR 5 104 112 := c8 q4 (by decide +kernel)
theorem w3y : RR 5 112 120 := c8 q4 (by decide +kernel)
theorem w3z : RR 5 120 128 := c8 q4 (by decide +kernel)
theorem w40 : RR 5 128 136 := c8 q4 (by decide +kernel)
theorem w41 : RR 5 136 144 := c8 q4 (by decide +kernel)
theorem w42 : RR 5 144 152 := c8 q4 (by decide +kernel)
theorem w43 : RR 5 152 160 := c8 q4 (by decide +kernel)
theorem w44 : RR 5 160 168 := c8 q4 (by decide +kernel)
theorem w45 : RR 5 168 176 := c8 q4 (by decide +kernel)
theorem w46 : RR 5 176 184 := c8 q4 (by decide +kernel)
theorem w47 : RR 5 184 192 := c8 q4 (by decide +kernel)
theorem w48 : RR 5 192 200 := c8 q4 (by decide +kernel)
theorem w49 : RR 5 200 208 := c8 q4 (by decide +kernel)
theorem w4a : RR 5 208 216 := c8 q4 (by decide +kernel)
theorem w4b : RR 5 216 224 := c8 q4 (by decide +kernel)
theorem w4c : RR 5 224 232 := c8 q4 (by decide +kernel)
theorem w4d : RR 5 232 240 := c8 q4 (by decide +kernel)
theorem w4e : RR 5 240 248 := c8 q4 (by decide +kernel)
theorem w4f : RR 5 248 256 := c8 q4 (by decide +kernel)
theorem w4g : RR 5 256 264 := c8 q4 (by decide +kernel)
theorem w4h : RR 5 264 272 := c8 q4 (by decide +kernel)
theorem w4i : RR 5 272 280 := c8 q4 (by decide +kernel)
theorem w4j : RR 5 280 288 := c8 q4 (by decide +kernel)
theorem w4k : RR 5 288 296 := c8 q4 (by decide +kernel)
theorem w4l : RR 5 296 304 := c8 q4 (by decide +kernel)
theorem w4m : RR 5 304 312 := c8 q4 (by decide +kernel)
theorem w4n : RR 5 312 320 := c8 q4 (by decide +kernel)
theorem w4o : RR 5 320 328 := c8 q4 (by decide +kernel)
theorem w4p : RR 5 328 336 := c8 q4 (by decide +kernel)
theorem w4q : RR 5 336 344 := c8 q4 (by decide +kernel)
theorem w4r : RR 5 344 352 := c8 q4 (by decide +kernel)
theorem w4s : RR 5 352 360 := c8 q4 (by decide +kernel)
theorem w4t : RR 5 360 368 := c8 q4 (by decide +kernel)
theorem w4u : RR 5 368 376 := c8 q4 (by decide +kernel)
theorem w4v : RR 5 376 384 := c8 q4 (by decide +kernel)
theorem w4w : RR 5 384 392 := c8 q4 (by decide +kernel)
theorem w4x : RR 5 392 400 := c8 q4 (by decide +kernel)
theorem w4y : RR 5 400 408 := c8 q4 (by decide +kernel)
theorem w4z : RR 5 408 416 := c8 q4 (by decide +kernel)
theorem w50 : RR 5 416 424 := c8 q4 (by decide +kernel)
theorem w51 : RR 5 424 432 := c8 q4 (by decide +kernel)
theorem w52 : RR 5 432 440 := c8 q4 (by decide +kernel)
theorem w53 : RR 5 440 448 := c8 q4 (by decide +kernel)
theorem w54 : RR 5 448 456 := c8 q4 (by decide +kernel)
theorem w55 : RR 5 456 464 := c8 q4 (by decide +kernel)
theorem w56 : RR 5 464 472 := c8 q4 (by decide +kernel)
theorem w57 : RR 5 472 480 := c8 q4 (by decide +kernel)
theorem w58 : RR 5 480 488 := c8 q4 (by decide +kernel)
theorem w59 : RR 5 488 496 := c8 q4 (by decide +kernel)
theorem w5a : RR 5 496 504 := c8 q4 (by decide +kernel)
theorem w5b : RR 5 504 512 := c8 q4 (by decide +kernel)
theorem w5c : RR 5 512 520 := c8 q4 (by decide +kernel)
theorem w5d : RR 5 520 528 := c8 q4 (by decide +kernel)
theorem w5e : RR 5 528 536 := c8 q4 (by decide +kernel)
theorem w5f : RR 5 536 544 := c8 q4 (by decide +kernel)
theorem w5g : RR 5 544 552 := c8 q4 (by decide +kernel)
theorem w5h : RR 5 552 560 := c8 q4 (by decide +kernel)
theorem w5i : RR 5 560 568 := c8 q4 (by decide +kernel)
theorem w5j : RR 5 568 576 := c8 q4 (by decide +kernel)
theorem w5k : RR 5 576 584 := c8 q4 (by decide +kernel)
theorem w5l : RR 5 584 592 := c8 q4 (by decide +kernel)
theorem w5m : RR 5 592 600 := c8 q4 (by decide +kernel)
theorem w5n : RR 5 600 608 := c8 q4 (by decide +kernel)
theorem w5o : RR 5 608 616 := c8 q4 (by decide +kernel)
theorem w5p : RR 5 616 624 := c8 q4 (by decide +kernel)
theorem w5q : RR 5 624 632 := c8 q4 (by decide +kernel)
theorem w5r : RR 5 632 640 := c8 q4 (by decide +kernel)
theorem w5s : RR 5 640 648 := c8 q4 (by decide +kernel)
theorem w5t : RR 5 648 656 := c8 q4 (by decide +kernel)
theorem w5u : RR 5 656 664 := c8 q4 (by decide +kernel)
theorem w5v : RR 5 664 672 := c8 q4 (by decide +kernel)
theorem w5w : RR 5 672 680 := c8 q4 (by decide +kernel)
theorem w5x : RR 5 680 688 := c8 q4 (by decide +kernel)
theorem w5y : RR 5 688 696 := c8 q4 (by decide +kernel)
theorem w5z : RR 5 696 704 := c8 q4 (by decide +kernel)
theorem w60 : RR 5 704 712 := c8 q4 (by decide +kernel)
theorem w61 : RR 5 712 720 := c8 q4 (by decide +kernel)
theorem w62 : RR 5 720 728 := c8 q4 (by decide +kernel)
theorem w63 : RR 5 728 736 := c8 q4 (by decide +kernel)
theorem w64 : RR 5 736 744 := c8 q4 (by decide +kernel)
theorem w65 : RR 5 744 752 := c8 q4 (by decide +kernel)
theorem w66 : RR 5 752 760 := c8 q4 (by decide +kernel)
theorem w67 : RR 5 760 768 := c8 q4 (by decide +kernel)
theorem w68 : RR 5 768 776 := c8 q4 (by decide +kernel)
theorem w69 : RR 5 776 784 := c8 q4 (by decide +kernel)
theorem w6a : RR 5 784 792 := c8 q4 (by decide +kernel)
theorem w6b : RR 5 792 800 := c8 q4 (by decide +kernel)
theorem w6c : RR 5 800 808 := c8 q4 (by decide +kernel)
theorem w6d : RR 5 808 816 := c8 q4 (by decide +kernel)
theorem w6e : RR 5 816 824 := c8 q4 (by decide +kernel)
theorem w6f : RR 5 824 832 := c8 q4 (by decide +kernel)
theorem w6g : RR 5 832 840 := c8 q4 (by decide +kernel)
theorem w6h : RR 5 840 848 := c8 q4 (by decide +kernel)
theorem w6i : RR 5 848 856 := c8 q4 (by decide +kernel)
theorem w6j : RR 5 856 864 := c8 q4 (by decide +kernel)
theorem w6k : RR 5 864 872 := c8 q4 (by decide +kernel)
theorem w6l : RR 5 872 880 := c8 q4 (by decide +kernel)
theorem w6m : RR 5 880 888 := c8 q4 (by decide +kernel)
theorem w6n : RR 5 888 896 := c8 q4 (by decide +kernel)
theorem w6o : RR 5 896 904 := c8 q4 (by decide +kernel)
theorem w6p : RR 5 904 912 := c8 q4 (by decide +kernel)
theorem w6q : RR 5 912 920 := c8 q4 (by decide +kernel)
theorem w6r : RR 5 920 928 := c8 q4 (by decide +kernel)
theorem w6s : RR 5 928 936 := c8 q4 (by decide +kernel)
theorem w6t : RR 5 936 944 := c8 q4 (by decide +kernel)
theorem w6u : RR 5 944 952 := c8 q4 (by decide +kernel)
theorem w6v : RR 5 952 960 := c8 q4 (by decide +kernel)
theorem w6w : RR 5 960 968 := c8 q4 (by decide +kernel)
theorem w6x : RR 5 968 976 := c8 q4 (by decide +kernel)
theorem w6y : RR 5 976 984 := c8 q4 (by decide +kernel)
theorem w6z : RR 5 984 992 := c8 q4 (by decide +kernel)
theorem w70 : RR 5 992 1000 := c8 q4 (by decide +kernel)
theorem w71 : RR 5 1000 1008 := c8 q4 (by decide +kernel)
theorem w72 : RR 5 1008 1016 := c8 q4 (by decide +kernel)
theorem w73 : RR 5 1016 1024 := c8 q4 (by decide +kernel)
theorem w74 : RR 5 1024 1032 := c8 q4 (by decide +kernel)
theorem w75 : RR 5 1032 1040 := c8 q4 (by decide +kernel)
theorem w76 : RR 5 1040 1048 := c8 q4 (by decide +kernel)
theorem w77 : RR 5 1048 1056 := c8 q4 (by decide +kernel)
theorem w78 : RR 5 1056 1064 := c8 q4 (by decide +kernel)
theorem w79 : RR 5 1064 1072 := c8 q4 (by decide +kernel)
theorem w7a : RR 5 1072 1080 := c8 q4 (by decide +kernel)
theorem w7b : RR 5 1080 1088 := c8 q4 (by decide +kernel)
theorem w7c : RR 5 1088 1096 := c8 q4 (by decide +kernel)
theorem w7d : RR 5 1096 1104 := c8 q4 (by decide +kernel)
theorem w7e : RR 5 1104 1112 := c8 q4 (by decide +kernel)
theorem w7f : RR 5 1112 1120 := c8 q4 (by decide +kernel)
theorem w7g : RR 5 1120 1128 := c8 q4 (by decide +kernel)
theorem w7h : RR 5 1128 1136 := c8 q4 (by decide +kernel)
theorem w7i : RR 5 1136 1144 := c8 q4 (by decide +kernel)
theorem w7j : RR 5 1144 1152 := c8 q4 (by decide +kernel)
theorem w7k : RR 5 1152 1160 := c8 q4 (by decide +kernel)
theorem w7l : RR 5 1160 1168 := c8 q4 (by decide +kernel)
theorem w7m : RR 5 1168 1176 := c8 q4 (by decide +kernel)
theorem w7n : RR 5 1176 1184 := c8 q4 (by decide +kernel)
theorem w7o : RR 5 1184 1192 := c8 q4 (by decide +kernel)
theorem w7p : RR 5 1192 1200 := c8 q4 (by decide +kernel)
theorem w7q : RR 5 1200 1208 := c8 q4 (by decide +kernel)
theorem w7r : RR 5 1208 1216 := c8 q4 (by decide +kernel)
theorem w7s : RR 5 1216 1224 := c8 q4 (by decide +kernel)
theorem w7t : RR 5 1224 1232 := c8 q4 (by decide +kernel)
theorem w7u : RR 5 1232 1240 := c8 q4 (by decide +kernel)
theorem w7v : RR 5 1240 1248 := c8 q4 (by decide +kernel)
theorem w7w : RR 5 1248 1256 := c8 q4 (by decide +kernel)
theorem w7x : RR 5 1256 1264 := c8 q4 (by decide +kernel)
theorem w7y : RR 5 1264 1272 := c8 q4 (by decide +kernel)
theorem d5 : LayerDead 5 := deadSucc d4 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w3k w3l) (checkedJoin w3m w3n)) (checkedJoin (checkedJoin w3o w3p) (checkedJoin w3q (checkedJoin w3r w3s)))) (checkedJoin (checkedJoin (checkedJoin w3t w3u) (checkedJoin w3v (checkedJoin w3w w3x))) (checkedJoin (checkedJoin w3y w3z) (checkedJoin w40 (checkedJoin w41 w42))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w43 w44) (checkedJoin w45 (checkedJoin w46 w47))) (checkedJoin (checkedJoin w48 w49) (checkedJoin w4a (checkedJoin w4b w4c)))) (checkedJoin (checkedJoin (checkedJoin w4d w4e) (checkedJoin w4f (checkedJoin w4g w4h))) (checkedJoin (checkedJoin w4i w4j) (checkedJoin w4k (checkedJoin w4l w4m)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w4n w4o) (checkedJoin w4p (checkedJoin w4q w4r))) (checkedJoin (checkedJoin w4s w4t) (checkedJoin w4u (checkedJoin w4v w4w)))) (checkedJoin (checkedJoin (checkedJoin w4x w4y) (checkedJoin w4z (checkedJoin w50 w51))) (checkedJoin (checkedJoin w52 w53) (checkedJoin w54 (checkedJoin w55 w56))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w57 w58) (checkedJoin w59 (checkedJoin w5a w5b))) (checkedJoin (checkedJoin w5c w5d) (checkedJoin w5e (checkedJoin w5f w5g)))) (checkedJoin (checkedJoin (checkedJoin w5h w5i) (checkedJoin w5j (checkedJoin w5k w5l))) (checkedJoin (checkedJoin w5m w5n) (checkedJoin w5o (checkedJoin w5p w5q))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w5r w5s) (checkedJoin w5t (checkedJoin w5u w5v))) (checkedJoin (checkedJoin w5w w5x) (checkedJoin w5y (checkedJoin w5z w60)))) (checkedJoin (checkedJoin (checkedJoin w61 w62) (checkedJoin w63 (checkedJoin w64 w65))) (checkedJoin (checkedJoin w66 w67) (checkedJoin w68 (checkedJoin w69 w6a))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w6b w6c) (checkedJoin w6d (checkedJoin w6e w6f))) (checkedJoin (checkedJoin w6g w6h) (checkedJoin w6i (checkedJoin w6j w6k)))) (checkedJoin (checkedJoin (checkedJoin w6l w6m) (checkedJoin w6n (checkedJoin w6o w6p))) (checkedJoin (checkedJoin w6q w6r) (checkedJoin w6s (checkedJoin w6t w6u)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w6v w6w) (checkedJoin w6x (checkedJoin w6y w6z))) (checkedJoin (checkedJoin w70 w71) (checkedJoin w72 (checkedJoin w73 w74)))) (checkedJoin (checkedJoin (checkedJoin w75 w76) (checkedJoin w77 (checkedJoin w78 w79))) (checkedJoin (checkedJoin w7a w7b) (checkedJoin w7c (checkedJoin w7d w7e))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w7f w7g) (checkedJoin w7h (checkedJoin w7i w7j))) (checkedJoin (checkedJoin w7k w7l) (checkedJoin w7m (checkedJoin w7n w7o)))) (checkedJoin (checkedJoin (checkedJoin w7p w7q) (checkedJoin w7r (checkedJoin w7s w7t))) (checkedJoin (checkedJoin w7u w7v) (checkedJoin w7w (checkedJoin w7x w7y))))))))
theorem w7z : RR 6 0 8 := c8 q5 (by decide +kernel)
theorem w80 : RR 6 8 16 := c8 q5 (by decide +kernel)
theorem w81 : RR 6 16 24 := c8 q5 (by decide +kernel)
theorem w82 : RR 6 24 32 := c8 q5 (by decide +kernel)
theorem w83 : RR 6 32 40 := c8 q5 (by decide +kernel)
theorem w84 : RR 6 40 48 := c8 q5 (by decide +kernel)
theorem w85 : RR 6 48 56 := c8 q5 (by decide +kernel)
theorem w86 : RR 6 56 64 := c8 q5 (by decide +kernel)
theorem w87 : RR 6 64 72 := c8 q5 (by decide +kernel)
theorem w88 : RR 6 72 80 := c8 q5 (by decide +kernel)
theorem w89 : RR 6 80 88 := c8 q5 (by decide +kernel)
theorem w8a : RR 6 88 96 := c8 q5 (by decide +kernel)
theorem w8b : RR 6 96 104 := c8 q5 (by decide +kernel)
theorem w8c : RR 6 104 112 := c8 q5 (by decide +kernel)
theorem w8d : RR 6 112 120 := c8 q5 (by decide +kernel)
theorem w8e : RR 6 120 128 := c8 q5 (by decide +kernel)
theorem w8f : RR 6 128 136 := c8 q5 (by decide +kernel)
theorem w8g : RR 6 136 144 := c8 q5 (by decide +kernel)
theorem w8h : RR 6 144 152 := c8 q5 (by decide +kernel)
theorem w8i : RR 6 152 160 := c8 q5 (by decide +kernel)
theorem w8j : RR 6 160 168 := c8 q5 (by decide +kernel)
theorem w8k : RR 6 168 176 := c8 q5 (by decide +kernel)
theorem w8l : RR 6 176 184 := c8 q5 (by decide +kernel)
theorem w8m : RR 6 184 192 := c8 q5 (by decide +kernel)
theorem w8n : RR 6 192 200 := c8 q5 (by decide +kernel)
theorem w8o : RR 6 200 208 := c8 q5 (by decide +kernel)
theorem w8p : RR 6 208 216 := c8 q5 (by decide +kernel)
theorem w8q : RR 6 216 224 := c8 q5 (by decide +kernel)
theorem w8r : RR 6 224 232 := c8 q5 (by decide +kernel)
theorem w8s : RR 6 232 240 := c8 q5 (by decide +kernel)
theorem w8t : RR 6 240 248 := c8 q5 (by decide +kernel)
theorem w8u : RR 6 248 256 := c8 q5 (by decide +kernel)
theorem w8v : RR 6 256 264 := c8 q5 (by decide +kernel)
theorem w8w : RR 6 264 272 := c8 q5 (by decide +kernel)
theorem w8x : RR 6 272 280 := c8 q5 (by decide +kernel)
theorem w8y : RR 6 280 288 := c8 q5 (by decide +kernel)
theorem w8z : RR 6 288 296 := c8 q5 (by decide +kernel)
theorem w90 : RR 6 296 304 := c8 q5 (by decide +kernel)
theorem w91 : RR 6 304 312 := c8 q5 (by decide +kernel)
theorem w92 : RR 6 312 320 := c8 q5 (by decide +kernel)
theorem w93 : RR 6 320 328 := c8 q5 (by decide +kernel)
theorem w94 : RR 6 328 336 := c8 q5 (by decide +kernel)
theorem w95 : RR 6 336 344 := c8 q5 (by decide +kernel)
theorem w96 : RR 6 344 352 := c8 q5 (by decide +kernel)
theorem w97 : RR 6 352 360 := c8 q5 (by decide +kernel)
theorem w98 : RR 6 360 368 := c8 q5 (by decide +kernel)
theorem w99 : RR 6 368 376 := c8 q5 (by decide +kernel)
theorem w9a : RR 6 376 384 := c8 q5 (by decide +kernel)
theorem w9b : RR 6 384 392 := c8 q5 (by decide +kernel)
theorem w9c : RR 6 392 400 := c8 q5 (by decide +kernel)
theorem w9d : RR 6 400 408 := c8 q5 (by decide +kernel)
theorem w9e : RR 6 408 416 := c8 q5 (by decide +kernel)
theorem w9f : RR 6 416 424 := c8 q5 (by decide +kernel)
theorem w9g : RR 6 424 432 := c8 q5 (by decide +kernel)
theorem w9h : RR 6 432 440 := c8 q5 (by decide +kernel)
theorem w9i : RR 6 440 448 := c8 q5 (by decide +kernel)
theorem w9j : RR 6 448 456 := c8 q5 (by decide +kernel)
theorem w9k : RR 6 456 464 := c8 q5 (by decide +kernel)
theorem w9l : RR 6 464 472 := c8 q5 (by decide +kernel)
theorem w9m : RR 6 472 480 := c8 q5 (by decide +kernel)
theorem w9n : RR 6 480 488 := c8 q5 (by decide +kernel)
theorem w9o : RR 6 488 496 := c8 q5 (by decide +kernel)
theorem w9p : RR 6 496 504 := c8 q5 (by decide +kernel)
theorem w9q : RR 6 504 512 := c8 q5 (by decide +kernel)
theorem w9r : RR 6 512 520 := c8 q5 (by decide +kernel)
theorem w9s : RR 6 520 528 := c8 q5 (by decide +kernel)
theorem w9t : RR 6 528 536 := c8 q5 (by decide +kernel)
theorem w9u : RR 6 536 544 := c8 q5 (by decide +kernel)
theorem w9v : RR 6 544 552 := c8 q5 (by decide +kernel)
theorem w9w : RR 6 552 560 := c8 q5 (by decide +kernel)
theorem w9x : RR 6 560 568 := c8 q5 (by decide +kernel)
theorem w9y : RR 6 568 576 := c8 q5 (by decide +kernel)
theorem w9z : RR 6 576 584 := c8 q5 (by decide +kernel)
theorem wa0 : RR 6 584 592 := c8 q5 (by decide +kernel)
theorem wa1 : RR 6 592 600 := c8 q5 (by decide +kernel)
theorem wa2 : RR 6 600 608 := c8 q5 (by decide +kernel)
theorem wa3 : RR 6 608 616 := c8 q5 (by decide +kernel)
theorem wa4 : RR 6 616 624 := c8 q5 (by decide +kernel)
theorem wa5 : RR 6 624 632 := c8 q5 (by decide +kernel)
theorem wa6 : RR 6 632 640 := c8 q5 (by decide +kernel)
theorem wa7 : RR 6 640 648 := c8 q5 (by decide +kernel)
theorem wa8 : RR 6 648 656 := c8 q5 (by decide +kernel)
theorem wa9 : RR 6 656 664 := c8 q5 (by decide +kernel)
theorem waa : RR 6 664 672 := c8 q5 (by decide +kernel)
theorem wab : RR 6 672 680 := c8 q5 (by decide +kernel)
theorem wac : RR 6 680 688 := c8 q5 (by decide +kernel)
theorem wad : RR 6 688 696 := c8 q5 (by decide +kernel)
theorem wae : RR 6 696 704 := c8 q5 (by decide +kernel)
theorem waf : RR 6 704 712 := c8 q5 (by decide +kernel)
theorem wag : RR 6 712 720 := c8 q5 (by decide +kernel)
theorem wah : RR 6 720 728 := c8 q5 (by decide +kernel)
theorem wai : RR 6 728 736 := c8 q5 (by decide +kernel)
theorem waj : RR 6 736 744 := c8 q5 (by decide +kernel)
theorem wak : RR 6 744 752 := c8 q5 (by decide +kernel)
theorem wal : RR 6 752 760 := c8 q5 (by decide +kernel)
theorem wam : RR 6 760 768 := c8 q5 (by decide +kernel)
theorem wan : RR 6 768 776 := c8 q5 (by decide +kernel)
theorem wao : RR 6 776 784 := c8 q5 (by decide +kernel)
theorem wap : RR 6 784 792 := c8 q5 (by decide +kernel)
theorem waq : RR 6 792 800 := c8 q5 (by decide +kernel)
theorem war : RR 6 800 808 := c8 q5 (by decide +kernel)
theorem was : RR 6 808 816 := c8 q5 (by decide +kernel)
theorem wat : RR 6 816 824 := c8 q5 (by decide +kernel)
theorem wau : RR 6 824 832 := c8 q5 (by decide +kernel)
theorem wav : RR 6 832 840 := c8 q5 (by decide +kernel)
theorem waw : RR 6 840 848 := c8 q5 (by decide +kernel)
theorem wax : RR 6 848 856 := c8 q5 (by decide +kernel)
theorem way : RR 6 856 864 := c8 q5 (by decide +kernel)
theorem waz : RR 6 864 872 := c8 q5 (by decide +kernel)
theorem wb0 : RR 6 872 880 := c8 q5 (by decide +kernel)
theorem wb1 : RR 6 880 888 := c8 q5 (by decide +kernel)
theorem wb2 : RR 6 888 896 := c8 q5 (by decide +kernel)
theorem wb3 : RR 6 896 904 := c8 q5 (by decide +kernel)
theorem wb4 : RR 6 904 912 := c8 q5 (by decide +kernel)
theorem wb5 : RR 6 912 920 := c8 q5 (by decide +kernel)
theorem wb6 : RR 6 920 928 := c8 q5 (by decide +kernel)
theorem wb7 : RR 6 928 936 := c8 q5 (by decide +kernel)
theorem wb8 : RR 6 936 944 := c8 q5 (by decide +kernel)
theorem wb9 : RR 6 944 952 := c8 q5 (by decide +kernel)
theorem wba : RR 6 952 960 := c8 q5 (by decide +kernel)
theorem wbb : RR 6 960 968 := c8 q5 (by decide +kernel)
theorem wbc : RR 6 968 976 := c8 q5 (by decide +kernel)
theorem wbd : RR 6 976 984 := c8 q5 (by decide +kernel)
theorem wbe : RR 6 984 992 := c8 q5 (by decide +kernel)
theorem wbf : RR 6 992 1000 := c8 q5 (by decide +kernel)
theorem wbg : RR 6 1000 1008 := c8 q5 (by decide +kernel)
theorem wbh : RR 6 1008 1016 := c8 q5 (by decide +kernel)
theorem wbi : RR 6 1016 1024 := c8 q5 (by decide +kernel)
theorem wbj : RR 6 1024 1032 := c8 q5 (by decide +kernel)
theorem wbk : RR 6 1032 1040 := c8 q5 (by decide +kernel)
theorem wbl : RR 6 1040 1048 := c8 q5 (by decide +kernel)
theorem wbm : RR 6 1048 1056 := c8 q5 (by decide +kernel)
theorem wbn : RR 6 1056 1064 := c8 q5 (by decide +kernel)
theorem wbo : RR 6 1064 1072 := c8 q5 (by decide +kernel)
theorem wbp : RR 6 1072 1080 := c8 q5 (by decide +kernel)
theorem wbq : RR 6 1080 1088 := c8 q5 (by decide +kernel)
theorem wbr : RR 6 1088 1096 := c8 q5 (by decide +kernel)
theorem wbs : RR 6 1096 1104 := c8 q5 (by decide +kernel)
theorem wbt : RR 6 1104 1112 := c8 q5 (by decide +kernel)
theorem wbu : RR 6 1112 1120 := c8 q5 (by decide +kernel)
theorem wbv : RR 6 1120 1128 := c8 q5 (by decide +kernel)
theorem wbw : RR 6 1128 1136 := c8 q5 (by decide +kernel)
theorem wbx : RR 6 1136 1144 := c8 q5 (by decide +kernel)
theorem wby : RR 6 1144 1152 := c8 q5 (by decide +kernel)
theorem wbz : RR 6 1152 1160 := c8 q5 (by decide +kernel)
theorem wc0 : RR 6 1160 1168 := c8 q5 (by decide +kernel)
theorem wc1 : RR 6 1168 1176 := c8 q5 (by decide +kernel)
theorem wc2 : RR 6 1176 1184 := c8 q5 (by decide +kernel)
theorem wc3 : RR 6 1184 1192 := c8 q5 (by decide +kernel)
theorem wc4 : RR 6 1192 1200 := c8 q5 (by decide +kernel)
theorem wc5 : RR 6 1200 1208 := c8 q5 (by decide +kernel)
theorem wc6 : RR 6 1208 1216 := c8 q5 (by decide +kernel)
theorem wc7 : RR 6 1216 1224 := c8 q5 (by decide +kernel)
theorem wc8 : RR 6 1224 1232 := c8 q5 (by decide +kernel)
theorem wc9 : RR 6 1232 1240 := c8 q5 (by decide +kernel)
theorem wca : RR 6 1240 1248 := c8 q5 (by decide +kernel)
theorem wcb : RR 6 1248 1256 := c8 q5 (by decide +kernel)
theorem wcc : RR 6 1256 1264 := c8 q5 (by decide +kernel)
theorem wcd : RR 6 1264 1272 := c8 q5 (by decide +kernel)
theorem wce : RR 6 1272 1280 := c8 q5 (by decide +kernel)
theorem wcf : RR 6 1280 1288 := c8 q5 (by decide +kernel)
theorem wcg : RR 6 1288 1296 := c8 q5 (by decide +kernel)
theorem wch : RR 6 1296 1304 := c8 q5 (by decide +kernel)
theorem wci : RR 6 1304 1312 := c8 q5 (by decide +kernel)
theorem wcj : RR 6 1312 1320 := c8 q5 (by decide +kernel)
theorem wck : RR 6 1320 1328 := c8 q5 (by decide +kernel)
theorem wcl : RR 6 1328 1336 := c8 q5 (by decide +kernel)
theorem wcm : RR 6 1336 1344 := c8 q5 (by decide +kernel)
theorem wcn : RR 6 1344 1352 := c8 q5 (by decide +kernel)
theorem wco : RR 6 1352 1360 := c8 q5 (by decide +kernel)
theorem wcp : RR 6 1360 1368 := c8 q5 (by decide +kernel)
theorem wcq : RR 6 1368 1376 := c8 q5 (by decide +kernel)
theorem wcr : RR 6 1376 1384 := c8 q5 (by decide +kernel)
theorem wcs : RR 6 1384 1392 := c8 q5 (by decide +kernel)
theorem wct : RR 6 1392 1400 := c8 q5 (by decide +kernel)
theorem wcu : RR 6 1400 1408 := c8 q5 (by decide +kernel)
theorem wcv : RR 6 1408 1416 := c8 q5 (by decide +kernel)
theorem wcw : RR 6 1416 1424 := c8 q5 (by decide +kernel)
theorem wcx : RR 6 1424 1432 := c8 q5 (by decide +kernel)
theorem wcy : RR 6 1432 1440 := c8 q5 (by decide +kernel)
theorem wcz : RR 6 1440 1448 := c8 q5 (by decide +kernel)
theorem wd0 : RR 6 1448 1456 := c8 q5 (by decide +kernel)
theorem wd1 : RR 6 1456 1464 := c8 q5 (by decide +kernel)
theorem wd2 : RR 6 1464 1472 := c8 q5 (by decide +kernel)
theorem wd3 : RR 6 1472 1480 := c8 q5 (by decide +kernel)
theorem wd4 : RR 6 1480 1488 := c8 q5 (by decide +kernel)
theorem wd5 : RR 6 1488 1496 := c8 q5 (by decide +kernel)
theorem wd6 : RR 6 1496 1504 := c8 q5 (by decide +kernel)
theorem wd7 : RR 6 1504 1512 := c8 q5 (by decide +kernel)
theorem wd8 : RR 6 1512 1520 := c8 q5 (by decide +kernel)
theorem wd9 : RR 6 1520 1528 := c8 q5 (by decide +kernel)
theorem wda : RR 6 1528 1536 := c8 q5 (by decide +kernel)
theorem wdb : RR 6 1536 1544 := c8 q5 (by decide +kernel)
theorem wdc : RR 6 1544 1552 := c8 q5 (by decide +kernel)
theorem wdd : RR 6 1552 1560 := c8 q5 (by decide +kernel)
theorem wde : RR 6 1560 1568 := c8 q5 (by decide +kernel)
theorem wdf : RR 6 1568 1576 := c8 q5 (by decide +kernel)
theorem wdg : RR 6 1576 1584 := c8 q5 (by decide +kernel)
theorem wdh : RR 6 1584 1592 := c8 q5 (by decide +kernel)
theorem wdi : RR 6 1592 1600 := c8 q5 (by decide +kernel)
theorem wdj : RR 6 1600 1608 := c8 q5 (by decide +kernel)
theorem wdk : RR 6 1608 1616 := c8 q5 (by decide +kernel)
theorem wdl : RR 6 1616 1624 := c8 q5 (by decide +kernel)
theorem wdm : RR 6 1624 1632 := c8 q5 (by decide +kernel)
theorem wdn : RR 6 1632 1640 := c8 q5 (by decide +kernel)
theorem wdo : RR 6 1640 1648 := c8 q5 (by decide +kernel)
theorem wdp : RR 6 1648 1656 := c8 q5 (by decide +kernel)
theorem wdq : RR 6 1656 1664 := c8 q5 (by decide +kernel)
theorem wdr : RR 6 1664 1672 := c8 q5 (by decide +kernel)
theorem wds : RR 6 1672 1680 := c8 q5 (by decide +kernel)
theorem wdt : RR 6 1680 1688 := c8 q5 (by decide +kernel)
theorem wdu : RR 6 1688 1696 := c8 q5 (by decide +kernel)
theorem wdv : RR 6 1696 1704 := c8 q5 (by decide +kernel)
theorem wdw : RR 6 1704 1712 := c8 q5 (by decide +kernel)
theorem wdx : RR 6 1712 1720 := c8 q5 (by decide +kernel)
theorem wdy : RR 6 1720 1728 := c8 q5 (by decide +kernel)
theorem wdz : RR 6 1728 1736 := c8 q5 (by decide +kernel)
theorem we0 : RR 6 1736 1744 := c8 q5 (by decide +kernel)
theorem we1 : RR 6 1744 1752 := c8 q5 (by decide +kernel)
theorem we2 : RR 6 1752 1760 := c8 q5 (by decide +kernel)
theorem we3 : RR 6 1760 1768 := c8 q5 (by decide +kernel)
theorem we4 : RR 6 1768 1776 := c8 q5 (by decide +kernel)
theorem we5 : RR 6 1776 1784 := c8 q5 (by decide +kernel)
theorem we6 : RR 6 1784 1792 := c8 q5 (by decide +kernel)
theorem we7 : RR 6 1792 1800 := c8 q5 (by decide +kernel)
theorem we8 : RR 6 1800 1808 := c8 q5 (by decide +kernel)
theorem we9 : RR 6 1808 1816 := c8 q5 (by decide +kernel)
theorem wea : RR 6 1816 1824 := c8 q5 (by decide +kernel)
theorem web : RR 6 1824 1832 := c8 q5 (by decide +kernel)
theorem wec : RR 6 1832 1840 := c8 q5 (by decide +kernel)
theorem wed : RR 6 1840 1848 := c8 q5 (by decide +kernel)
theorem wee : RR 6 1848 1856 := c8 q5 (by decide +kernel)
theorem wef : RR 6 1856 1864 := c8 q5 (by decide +kernel)
theorem weg : RR 6 1864 1872 := c8 q5 (by decide +kernel)
theorem weh : RR 6 1872 1880 := c8 q5 (by decide +kernel)
theorem wei : RR 6 1880 1888 := c8 q5 (by decide +kernel)
theorem wej : RR 6 1888 1896 := c8 q5 (by decide +kernel)
theorem wek : RR 6 1896 1904 := c8 q5 (by decide +kernel)
theorem wel : RR 6 1904 1912 := c8 q5 (by decide +kernel)
theorem wem : RR 6 1912 1920 := c8 q5 (by decide +kernel)
theorem wen : RR 6 1920 1928 := c8 q5 (by decide +kernel)
theorem weo : RR 6 1928 1936 := c8 q5 (by decide +kernel)
theorem wep : RR 6 1936 1944 := c8 q5 (by decide +kernel)
theorem weq : RR 6 1944 1952 := c8 q5 (by decide +kernel)
theorem wer : RR 6 1952 1960 := c8 q5 (by decide +kernel)
theorem wes : RR 6 1960 1968 := c8 q5 (by decide +kernel)
theorem wet : RR 6 1968 1976 := c8 q5 (by decide +kernel)
theorem weu : RR 6 1976 1984 := c8 q5 (by decide +kernel)
theorem wev : RR 6 1984 1992 := c8 q5 (by decide +kernel)
theorem wew : RR 6 1992 2000 := c8 q5 (by decide +kernel)
theorem wex : RR 6 2000 2008 := c8 q5 (by decide +kernel)
theorem wey : RR 6 2008 2016 := c8 q5 (by decide +kernel)
theorem wez : RR 6 2016 2024 := c8 q5 (by decide +kernel)
theorem wf0 : RR 6 2024 2032 := c8 q5 (by decide +kernel)
theorem wf1 : RR 6 2032 2040 := c8 q5 (by decide +kernel)
theorem wf2 : RR 6 2040 2048 := c8 q5 (by decide +kernel)
theorem wf3 : RR 6 2048 2056 := c8 q5 (by decide +kernel)
theorem wf4 : RR 6 2056 2064 := c8 q5 (by decide +kernel)
theorem wf5 : RR 6 2064 2072 := c8 q5 (by decide +kernel)
theorem wf6 : RR 6 2072 2080 := c8 q5 (by decide +kernel)
theorem wf7 : RR 6 2080 2088 := c8 q5 (by decide +kernel)
theorem wf8 : RR 6 2088 2096 := c8 q5 (by decide +kernel)
theorem wf9 : RR 6 2096 2104 := c8 q5 (by decide +kernel)
theorem wfa : RR 6 2104 2112 := c8 q5 (by decide +kernel)
theorem wfb : RR 6 2112 2120 := c8 q5 (by decide +kernel)
theorem wfc : RR 6 2120 2128 := c8 q5 (by decide +kernel)
theorem wfd : RR 6 2128 2136 := c8 q5 (by decide +kernel)
theorem wfe : RR 6 2136 2144 := c8 q5 (by decide +kernel)
theorem wff : RR 6 2144 2152 := c8 q5 (by decide +kernel)
theorem wfg : RR 6 2152 2160 := c8 q5 (by decide +kernel)
theorem wfh : RR 6 2160 2168 := c8 q5 (by decide +kernel)
theorem wfi : RR 6 2168 2176 := c8 q5 (by decide +kernel)
theorem wfj : RR 6 2176 2184 := c8 q5 (by decide +kernel)
theorem wfk : RR 6 2184 2192 := c8 q5 (by decide +kernel)
theorem wfl : RR 6 2192 2200 := c8 q5 (by decide +kernel)
theorem wfm : RR 6 2200 2208 := c8 q5 (by decide +kernel)
theorem wfn : RR 6 2208 2216 := c8 q5 (by decide +kernel)
theorem wfo : RR 6 2216 2224 := c8 q5 (by decide +kernel)
theorem wfp : RR 6 2224 2232 := c8 q5 (by decide +kernel)
theorem wfq : RR 6 2232 2240 := c8 q5 (by decide +kernel)
theorem wfr : RR 6 2240 2248 := c8 q5 (by decide +kernel)
theorem wfs : RR 6 2248 2256 := c8 q5 (by decide +kernel)
theorem wft : RR 6 2256 2264 := c8 q5 (by decide +kernel)
theorem wfu : RR 6 2264 2272 := c8 q5 (by decide +kernel)
theorem wfv : RR 6 2272 2280 := c8 q5 (by decide +kernel)
theorem wfw : RR 6 2280 2288 := c8 q5 (by decide +kernel)
theorem wfx : RR 6 2288 2296 := c8 q5 (by decide +kernel)
theorem wfy : RR 6 2296 2304 := c8 q5 (by decide +kernel)
theorem wfz : RR 6 2304 2312 := c8 q5 (by decide +kernel)
theorem wg0 : RR 6 2312 2320 := c8 q5 (by decide +kernel)
theorem wg1 : RR 6 2320 2328 := c8 q5 (by decide +kernel)
theorem wg2 : RR 6 2328 2336 := c8 q5 (by decide +kernel)
theorem wg3 : RR 6 2336 2344 := c8 q5 (by decide +kernel)
theorem wg4 : RR 6 2344 2352 := c8 q5 (by decide +kernel)
theorem wg5 : RR 6 2352 2360 := c8 q5 (by decide +kernel)
theorem wg6 : RR 6 2360 2368 := c8 q5 (by decide +kernel)
theorem wg7 : RR 6 2368 2376 := c8 q5 (by decide +kernel)
theorem wg8 : RR 6 2376 2384 := c8 q5 (by decide +kernel)
theorem wg9 : RR 6 2384 2392 := c8 q5 (by decide +kernel)
theorem wga : RR 6 2392 2400 := c8 q5 (by decide +kernel)
theorem wgb : RR 6 2400 2408 := c8 q5 (by decide +kernel)
theorem wgc : RR 6 2408 2416 := c8 q5 (by decide +kernel)
theorem wgd : RR 6 2416 2424 := c8 q5 (by decide +kernel)
theorem wge : RR 6 2424 2432 := c8 q5 (by decide +kernel)
theorem wgf : RR 6 2432 2440 := c8 q5 (by decide +kernel)
theorem wgg : RR 6 2440 2448 := c8 q5 (by decide +kernel)
theorem wgh : RR 6 2448 2456 := c8 q5 (by decide +kernel)
theorem wgi : RR 6 2456 2464 := c8 q5 (by decide +kernel)
theorem wgj : RR 6 2464 2472 := c8 q5 (by decide +kernel)
theorem wgk : RR 6 2472 2480 := c8 q5 (by decide +kernel)
theorem wgl : RR 6 2480 2483 := c3 q5 (by decide +kernel)
theorem d6 : LayerDead 6 := deadSucc d5 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w7z w80) (checkedJoin w81 w82)) (checkedJoin (checkedJoin w83 w84) (checkedJoin w85 (checkedJoin w86 w87)))) (checkedJoin (checkedJoin (checkedJoin w88 w89) (checkedJoin w8a (checkedJoin w8b w8c))) (checkedJoin (checkedJoin w8d w8e) (checkedJoin w8f (checkedJoin w8g w8h))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w8i w8j) (checkedJoin w8k w8l)) (checkedJoin (checkedJoin w8m w8n) (checkedJoin w8o (checkedJoin w8p w8q)))) (checkedJoin (checkedJoin (checkedJoin w8r w8s) (checkedJoin w8t (checkedJoin w8u w8v))) (checkedJoin (checkedJoin w8w w8x) (checkedJoin w8y (checkedJoin w8z w90)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin w91 w92) (checkedJoin w93 w94)) (checkedJoin (checkedJoin w95 w96) (checkedJoin w97 (checkedJoin w98 w99)))) (checkedJoin (checkedJoin (checkedJoin w9a w9b) (checkedJoin w9c (checkedJoin w9d w9e))) (checkedJoin (checkedJoin w9f w9g) (checkedJoin w9h (checkedJoin w9i w9j))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin w9k w9l) (checkedJoin w9m (checkedJoin w9n w9o))) (checkedJoin (checkedJoin w9p w9q) (checkedJoin w9r (checkedJoin w9s w9t)))) (checkedJoin (checkedJoin (checkedJoin w9u w9v) (checkedJoin w9w (checkedJoin w9x w9y))) (checkedJoin (checkedJoin w9z wa0) (checkedJoin wa1 (checkedJoin wa2 wa3))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wa4 wa5) (checkedJoin wa6 wa7)) (checkedJoin (checkedJoin wa8 wa9) (checkedJoin waa (checkedJoin wab wac)))) (checkedJoin (checkedJoin (checkedJoin wad wae) (checkedJoin waf (checkedJoin wag wah))) (checkedJoin (checkedJoin wai waj) (checkedJoin wak (checkedJoin wal wam))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wan wao) (checkedJoin wap (checkedJoin waq war))) (checkedJoin (checkedJoin was wat) (checkedJoin wau (checkedJoin wav waw)))) (checkedJoin (checkedJoin (checkedJoin wax way) (checkedJoin waz (checkedJoin wb0 wb1))) (checkedJoin (checkedJoin wb2 wb3) (checkedJoin wb4 (checkedJoin wb5 wb6)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wb7 wb8) (checkedJoin wb9 wba)) (checkedJoin (checkedJoin wbb wbc) (checkedJoin wbd (checkedJoin wbe wbf)))) (checkedJoin (checkedJoin (checkedJoin wbg wbh) (checkedJoin wbi (checkedJoin wbj wbk))) (checkedJoin (checkedJoin wbl wbm) (checkedJoin wbn (checkedJoin wbo wbp))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wbq wbr) (checkedJoin wbs (checkedJoin wbt wbu))) (checkedJoin (checkedJoin wbv wbw) (checkedJoin wbx (checkedJoin wby wbz)))) (checkedJoin (checkedJoin (checkedJoin wc0 wc1) (checkedJoin wc2 (checkedJoin wc3 wc4))) (checkedJoin (checkedJoin wc5 wc6) (checkedJoin wc7 (checkedJoin wc8 wc9)))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wca wcb) (checkedJoin wcc wcd)) (checkedJoin (checkedJoin wce wcf) (checkedJoin wcg (checkedJoin wch wci)))) (checkedJoin (checkedJoin (checkedJoin wcj wck) (checkedJoin wcl (checkedJoin wcm wcn))) (checkedJoin (checkedJoin wco wcp) (checkedJoin wcq (checkedJoin wcr wcs))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wct wcu) (checkedJoin wcv (checkedJoin wcw wcx))) (checkedJoin (checkedJoin wcy wcz) (checkedJoin wd0 (checkedJoin wd1 wd2)))) (checkedJoin (checkedJoin (checkedJoin wd3 wd4) (checkedJoin wd5 (checkedJoin wd6 wd7))) (checkedJoin (checkedJoin wd8 wd9) (checkedJoin wda (checkedJoin wdb wdc)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wdd wde) (checkedJoin wdf wdg)) (checkedJoin (checkedJoin wdh wdi) (checkedJoin wdj (checkedJoin wdk wdl)))) (checkedJoin (checkedJoin (checkedJoin wdm wdn) (checkedJoin wdo (checkedJoin wdp wdq))) (checkedJoin (checkedJoin wdr wds) (checkedJoin wdt (checkedJoin wdu wdv))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wdw wdx) (checkedJoin wdy (checkedJoin wdz we0))) (checkedJoin (checkedJoin we1 we2) (checkedJoin we3 (checkedJoin we4 we5)))) (checkedJoin (checkedJoin (checkedJoin we6 we7) (checkedJoin we8 (checkedJoin we9 wea))) (checkedJoin (checkedJoin web wec) (checkedJoin wed (checkedJoin wee wef))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin weg weh) (checkedJoin wei wej)) (checkedJoin (checkedJoin wek wel) (checkedJoin wem (checkedJoin wen weo)))) (checkedJoin (checkedJoin (checkedJoin wep weq) (checkedJoin wer (checkedJoin wes wet))) (checkedJoin (checkedJoin weu wev) (checkedJoin wew (checkedJoin wex wey))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wez wf0) (checkedJoin wf1 (checkedJoin wf2 wf3))) (checkedJoin (checkedJoin wf4 wf5) (checkedJoin wf6 (checkedJoin wf7 wf8)))) (checkedJoin (checkedJoin (checkedJoin wf9 wfa) (checkedJoin wfb (checkedJoin wfc wfd))) (checkedJoin (checkedJoin wfe wff) (checkedJoin wfg (checkedJoin wfh wfi)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wfj wfk) (checkedJoin wfl wfm)) (checkedJoin (checkedJoin wfn wfo) (checkedJoin wfp (checkedJoin wfq wfr)))) (checkedJoin (checkedJoin (checkedJoin wfs wft) (checkedJoin wfu (checkedJoin wfv wfw))) (checkedJoin (checkedJoin wfx wfy) (checkedJoin wfz (checkedJoin wg0 wg1))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wg2 wg3) (checkedJoin wg4 (checkedJoin wg5 wg6))) (checkedJoin (checkedJoin wg7 wg8) (checkedJoin wg9 (checkedJoin wga wgb)))) (checkedJoin (checkedJoin (checkedJoin wgc wgd) (checkedJoin wge (checkedJoin wgf wgg))) (checkedJoin (checkedJoin wgh wgi) (checkedJoin wgj (checkedJoin wgk wgl)))))))))
theorem wgm : RR 7 0 8 := c8 q6 (by decide +kernel)
theorem wgn : RR 7 8 16 := c8 q6 (by decide +kernel)
theorem wgo : RR 7 16 24 := c8 q6 (by decide +kernel)
theorem wgp : RR 7 24 32 := c8 q6 (by decide +kernel)
theorem wgq : RR 7 32 40 := c8 q6 (by decide +kernel)
theorem wgr : RR 7 40 48 := c8 q6 (by decide +kernel)
theorem wgs : RR 7 48 56 := c8 q6 (by decide +kernel)
theorem wgt : RR 7 56 64 := c8 q6 (by decide +kernel)
theorem wgu : RR 7 64 72 := c8 q6 (by decide +kernel)
theorem wgv : RR 7 72 80 := c8 q6 (by decide +kernel)
theorem wgw : RR 7 80 88 := c8 q6 (by decide +kernel)
theorem wgx : RR 7 88 96 := c8 q6 (by decide +kernel)
theorem wgy : RR 7 96 104 := c8 q6 (by decide +kernel)
theorem wgz : RR 7 104 112 := c8 q6 (by decide +kernel)
theorem wh0 : RR 7 112 120 := c8 q6 (by decide +kernel)
theorem wh1 : RR 7 120 128 := c8 q6 (by decide +kernel)
theorem wh2 : RR 7 128 136 := c8 q6 (by decide +kernel)
theorem wh3 : RR 7 136 144 := c8 q6 (by decide +kernel)
theorem wh4 : RR 7 144 152 := c8 q6 (by decide +kernel)
theorem wh5 : RR 7 152 160 := c8 q6 (by decide +kernel)
theorem wh6 : RR 7 160 168 := c8 q6 (by decide +kernel)
theorem wh7 : RR 7 168 176 := c8 q6 (by decide +kernel)
theorem wh8 : RR 7 176 184 := c8 q6 (by decide +kernel)
theorem wh9 : RR 7 184 192 := c8 q6 (by decide +kernel)
theorem wha : RR 7 192 200 := c8 q6 (by decide +kernel)
theorem whb : RR 7 200 208 := c8 q6 (by decide +kernel)
theorem whc : RR 7 208 216 := c8 q6 (by decide +kernel)
theorem whd : RR 7 216 224 := c8 q6 (by decide +kernel)
theorem whe : RR 7 224 232 := c8 q6 (by decide +kernel)
theorem whf : RR 7 232 240 := c8 q6 (by decide +kernel)
theorem whg : RR 7 240 248 := c8 q6 (by decide +kernel)
theorem whh : RR 7 248 256 := c8 q6 (by decide +kernel)
theorem whi : RR 7 256 264 := c8 q6 (by decide +kernel)
theorem whj : RR 7 264 272 := c8 q6 (by decide +kernel)
theorem whk : RR 7 272 280 := c8 q6 (by decide +kernel)
theorem whl : RR 7 280 288 := c8 q6 (by decide +kernel)
theorem whm : RR 7 288 296 := c8 q6 (by decide +kernel)
theorem whn : RR 7 296 304 := c8 q6 (by decide +kernel)
theorem who : RR 7 304 312 := c8 q6 (by decide +kernel)
theorem whp : RR 7 312 320 := c8 q6 (by decide +kernel)
theorem whq : RR 7 320 328 := c8 q6 (by decide +kernel)
theorem whr : RR 7 328 336 := c8 q6 (by decide +kernel)
theorem whs : RR 7 336 344 := c8 q6 (by decide +kernel)
theorem wht : RR 7 344 352 := c8 q6 (by decide +kernel)
theorem whu : RR 7 352 360 := c8 q6 (by decide +kernel)
theorem whv : RR 7 360 368 := c8 q6 (by decide +kernel)
theorem whw : RR 7 368 376 := c8 q6 (by decide +kernel)
theorem whx : RR 7 376 384 := c8 q6 (by decide +kernel)
theorem why : RR 7 384 392 := c8 q6 (by decide +kernel)
theorem whz : RR 7 392 400 := c8 q6 (by decide +kernel)
theorem wi0 : RR 7 400 408 := c8 q6 (by decide +kernel)
theorem wi1 : RR 7 408 416 := c8 q6 (by decide +kernel)
theorem wi2 : RR 7 416 424 := c8 q6 (by decide +kernel)
theorem wi3 : RR 7 424 432 := c8 q6 (by decide +kernel)
theorem wi4 : RR 7 432 440 := c8 q6 (by decide +kernel)
theorem wi5 : RR 7 440 448 := c8 q6 (by decide +kernel)
theorem wi6 : RR 7 448 456 := c8 q6 (by decide +kernel)
theorem wi7 : RR 7 456 464 := c8 q6 (by decide +kernel)
theorem wi8 : RR 7 464 472 := c8 q6 (by decide +kernel)
theorem wi9 : RR 7 472 480 := c8 q6 (by decide +kernel)
theorem wia : RR 7 480 488 := c8 q6 (by decide +kernel)
theorem wib : RR 7 488 496 := c8 q6 (by decide +kernel)
theorem wic : RR 7 496 504 := c8 q6 (by decide +kernel)
theorem wid : RR 7 504 512 := c8 q6 (by decide +kernel)
theorem wie : RR 7 512 520 := c8 q6 (by decide +kernel)
theorem wif : RR 7 520 528 := c8 q6 (by decide +kernel)
theorem wig : RR 7 528 536 := c8 q6 (by decide +kernel)
theorem wih : RR 7 536 544 := c8 q6 (by decide +kernel)
theorem wii : RR 7 544 552 := c8 q6 (by decide +kernel)
theorem wij : RR 7 552 560 := c8 q6 (by decide +kernel)
theorem wik : RR 7 560 568 := c8 q6 (by decide +kernel)
theorem wil : RR 7 568 576 := c8 q6 (by decide +kernel)
theorem wim : RR 7 576 584 := c8 q6 (by decide +kernel)
theorem win : RR 7 584 592 := c8 q6 (by decide +kernel)
theorem wio : RR 7 592 600 := c8 q6 (by decide +kernel)
theorem wip : RR 7 600 608 := c8 q6 (by decide +kernel)
theorem wiq : RR 7 608 616 := c8 q6 (by decide +kernel)
theorem wir : RR 7 616 624 := c8 q6 (by decide +kernel)
theorem wis : RR 7 624 632 := c8 q6 (by decide +kernel)
theorem wit : RR 7 632 640 := c8 q6 (by decide +kernel)
theorem wiu : RR 7 640 648 := c8 q6 (by decide +kernel)
theorem wiv : RR 7 648 656 := c8 q6 (by decide +kernel)
theorem wiw : RR 7 656 664 := c8 q6 (by decide +kernel)
theorem wix : RR 7 664 672 := c8 q6 (by decide +kernel)
theorem wiy : RR 7 672 680 := c8 q6 (by decide +kernel)
theorem wiz : RR 7 680 688 := c8 q6 (by decide +kernel)
theorem wj0 : RR 7 688 696 := c8 q6 (by decide +kernel)
theorem wj1 : RR 7 696 704 := c8 q6 (by decide +kernel)
theorem wj2 : RR 7 704 712 := c8 q6 (by decide +kernel)
theorem wj3 : RR 7 712 720 := c8 q6 (by decide +kernel)
theorem wj4 : RR 7 720 728 := c8 q6 (by decide +kernel)
theorem wj5 : RR 7 728 736 := c8 q6 (by decide +kernel)
theorem wj6 : RR 7 736 744 := c8 q6 (by decide +kernel)
theorem wj7 : RR 7 744 752 := c8 q6 (by decide +kernel)
theorem wj8 : RR 7 752 760 := c8 q6 (by decide +kernel)
theorem wj9 : RR 7 760 768 := c8 q6 (by decide +kernel)
theorem wja : RR 7 768 776 := c8 q6 (by decide +kernel)
theorem wjb : RR 7 776 784 := c8 q6 (by decide +kernel)
theorem wjc : RR 7 784 792 := c8 q6 (by decide +kernel)
theorem wjd : RR 7 792 800 := c8 q6 (by decide +kernel)
theorem wje : RR 7 800 808 := c8 q6 (by decide +kernel)
theorem wjf : RR 7 808 816 := c8 q6 (by decide +kernel)
theorem wjg : RR 7 816 824 := c8 q6 (by decide +kernel)
theorem wjh : RR 7 824 832 := c8 q6 (by decide +kernel)
theorem wji : RR 7 832 840 := c8 q6 (by decide +kernel)
theorem wjj : RR 7 840 848 := c8 q6 (by decide +kernel)
theorem wjk : RR 7 848 856 := c8 q6 (by decide +kernel)
theorem wjl : RR 7 856 864 := c8 q6 (by decide +kernel)
theorem wjm : RR 7 864 872 := c8 q6 (by decide +kernel)
theorem wjn : RR 7 872 880 := c8 q6 (by decide +kernel)
theorem wjo : RR 7 880 888 := c8 q6 (by decide +kernel)
theorem wjp : RR 7 888 896 := c8 q6 (by decide +kernel)
theorem wjq : RR 7 896 904 := c8 q6 (by decide +kernel)
theorem wjr : RR 7 904 912 := c8 q6 (by decide +kernel)
theorem wjs : RR 7 912 920 := c8 q6 (by decide +kernel)
theorem wjt : RR 7 920 928 := c8 q6 (by decide +kernel)
theorem wju : RR 7 928 936 := c8 q6 (by decide +kernel)
theorem wjv : RR 7 936 944 := c8 q6 (by decide +kernel)
theorem wjw : RR 7 944 952 := c8 q6 (by decide +kernel)
theorem wjx : RR 7 952 960 := c8 q6 (by decide +kernel)
theorem wjy : RR 7 960 968 := c8 q6 (by decide +kernel)
theorem wjz : RR 7 968 976 := c8 q6 (by decide +kernel)
theorem wk0 : RR 7 976 984 := c8 q6 (by decide +kernel)
theorem wk1 : RR 7 984 992 := c8 q6 (by decide +kernel)
theorem wk2 : RR 7 992 1000 := c8 q6 (by decide +kernel)
theorem wk3 : RR 7 1000 1008 := c8 q6 (by decide +kernel)
theorem wk4 : RR 7 1008 1016 := c8 q6 (by decide +kernel)
theorem wk5 : RR 7 1016 1024 := c8 q6 (by decide +kernel)
theorem wk6 : RR 7 1024 1032 := c8 q6 (by decide +kernel)
theorem wk7 : RR 7 1032 1040 := c8 q6 (by decide +kernel)
theorem wk8 : RR 7 1040 1048 := c8 q6 (by decide +kernel)
theorem wk9 : RR 7 1048 1056 := c8 q6 (by decide +kernel)
theorem wka : RR 7 1056 1064 := c8 q6 (by decide +kernel)
theorem wkb : RR 7 1064 1072 := c8 q6 (by decide +kernel)
theorem wkc : RR 7 1072 1080 := c8 q6 (by decide +kernel)
theorem wkd : RR 7 1080 1088 := c8 q6 (by decide +kernel)
theorem wke : RR 7 1088 1096 := c8 q6 (by decide +kernel)
theorem wkf : RR 7 1096 1104 := c8 q6 (by decide +kernel)
theorem wkg : RR 7 1104 1112 := c8 q6 (by decide +kernel)
theorem wkh : RR 7 1112 1120 := c8 q6 (by decide +kernel)
theorem wki : RR 7 1120 1128 := c8 q6 (by decide +kernel)
theorem wkj : RR 7 1128 1136 := c8 q6 (by decide +kernel)
theorem wkk : RR 7 1136 1144 := c8 q6 (by decide +kernel)
theorem wkl : RR 7 1144 1152 := c8 q6 (by decide +kernel)
theorem wkm : RR 7 1152 1160 := c8 q6 (by decide +kernel)
theorem wkn : RR 7 1160 1168 := c8 q6 (by decide +kernel)
theorem wko : RR 7 1168 1176 := c8 q6 (by decide +kernel)
theorem wkp : RR 7 1176 1184 := c8 q6 (by decide +kernel)
theorem wkq : RR 7 1184 1192 := c8 q6 (by decide +kernel)
theorem wkr : RR 7 1192 1200 := c8 q6 (by decide +kernel)
theorem wks : RR 7 1200 1208 := c8 q6 (by decide +kernel)
theorem wkt : RR 7 1208 1216 := c8 q6 (by decide +kernel)
theorem wku : RR 7 1216 1224 := c8 q6 (by decide +kernel)
theorem wkv : RR 7 1224 1232 := c8 q6 (by decide +kernel)
theorem wkw : RR 7 1232 1240 := c8 q6 (by decide +kernel)
theorem wkx : RR 7 1240 1248 := c8 q6 (by decide +kernel)
theorem wky : RR 7 1248 1256 := c8 q6 (by decide +kernel)
theorem wkz : RR 7 1256 1264 := c8 q6 (by decide +kernel)
theorem wl0 : RR 7 1264 1272 := c8 q6 (by decide +kernel)
theorem wl1 : RR 7 1272 1280 := c8 q6 (by decide +kernel)
theorem wl2 : RR 7 1280 1288 := c8 q6 (by decide +kernel)
theorem wl3 : RR 7 1288 1296 := c8 q6 (by decide +kernel)
theorem wl4 : RR 7 1296 1304 := c8 q6 (by decide +kernel)
theorem wl5 : RR 7 1304 1312 := c8 q6 (by decide +kernel)
theorem wl6 : RR 7 1312 1320 := c8 q6 (by decide +kernel)
theorem wl7 : RR 7 1320 1328 := c8 q6 (by decide +kernel)
theorem wl8 : RR 7 1328 1336 := c8 q6 (by decide +kernel)
theorem wl9 : RR 7 1336 1344 := c8 q6 (by decide +kernel)
theorem wla : RR 7 1344 1352 := c8 q6 (by decide +kernel)
theorem wlb : RR 7 1352 1360 := c8 q6 (by decide +kernel)
theorem wlc : RR 7 1360 1368 := c8 q6 (by decide +kernel)
theorem wld : RR 7 1368 1376 := c8 q6 (by decide +kernel)
theorem wle : RR 7 1376 1384 := c8 q6 (by decide +kernel)
theorem wlf : RR 7 1384 1392 := c8 q6 (by decide +kernel)
theorem wlg : RR 7 1392 1400 := c8 q6 (by decide +kernel)
theorem wlh : RR 7 1400 1408 := c8 q6 (by decide +kernel)
theorem wli : RR 7 1408 1416 := c8 q6 (by decide +kernel)
theorem wlj : RR 7 1416 1424 := c8 q6 (by decide +kernel)
theorem wlk : RR 7 1424 1432 := c8 q6 (by decide +kernel)
theorem wll : RR 7 1432 1440 := c8 q6 (by decide +kernel)
theorem wlm : RR 7 1440 1448 := c8 q6 (by decide +kernel)
theorem wln : RR 7 1448 1456 := c8 q6 (by decide +kernel)
theorem wlo : RR 7 1456 1464 := c8 q6 (by decide +kernel)
theorem wlp : RR 7 1464 1472 := c8 q6 (by decide +kernel)
theorem wlq : RR 7 1472 1480 := c8 q6 (by decide +kernel)
theorem wlr : RR 7 1480 1488 := c8 q6 (by decide +kernel)
theorem wls : RR 7 1488 1496 := c8 q6 (by decide +kernel)
theorem wlt : RR 7 1496 1504 := c8 q6 (by decide +kernel)
theorem wlu : RR 7 1504 1512 := c8 q6 (by decide +kernel)
theorem wlv : RR 7 1512 1520 := c8 q6 (by decide +kernel)
theorem wlw : RR 7 1520 1523 := c3 q6 (by decide +kernel)
theorem d7 : LayerDead 7 := deadSucc d6 (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wgm wgn) (checkedJoin wgo (checkedJoin wgp wgq))) (checkedJoin (checkedJoin wgr (checkedJoin wgs wgt)) (checkedJoin wgu (checkedJoin wgv wgw)))) (checkedJoin (checkedJoin (checkedJoin wgx (checkedJoin wgy wgz)) (checkedJoin wh0 (checkedJoin wh1 wh2))) (checkedJoin (checkedJoin wh3 (checkedJoin wh4 wh5)) (checkedJoin wh6 (checkedJoin wh7 wh8))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wh9 (checkedJoin wha whb)) (checkedJoin whc (checkedJoin whd whe))) (checkedJoin (checkedJoin whf (checkedJoin whg whh)) (checkedJoin whi (checkedJoin whj whk)))) (checkedJoin (checkedJoin (checkedJoin whl (checkedJoin whm whn)) (checkedJoin who (checkedJoin whp whq))) (checkedJoin (checkedJoin whr (checkedJoin whs wht)) (checkedJoin whu (checkedJoin whv whw)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin whx (checkedJoin why whz)) (checkedJoin wi0 (checkedJoin wi1 wi2))) (checkedJoin (checkedJoin wi3 (checkedJoin wi4 wi5)) (checkedJoin wi6 (checkedJoin wi7 wi8)))) (checkedJoin (checkedJoin (checkedJoin wi9 (checkedJoin wia wib)) (checkedJoin wic (checkedJoin wid wie))) (checkedJoin (checkedJoin wif (checkedJoin wig wih)) (checkedJoin wii (checkedJoin wij wik))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wil (checkedJoin wim win)) (checkedJoin wio (checkedJoin wip wiq))) (checkedJoin (checkedJoin wir (checkedJoin wis wit)) (checkedJoin wiu (checkedJoin wiv wiw)))) (checkedJoin (checkedJoin (checkedJoin wix (checkedJoin wiy wiz)) (checkedJoin wj0 (checkedJoin wj1 wj2))) (checkedJoin (checkedJoin wj3 (checkedJoin wj4 wj5)) (checkedJoin wj6 (checkedJoin wj7 wj8))))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wj9 (checkedJoin wja wjb)) (checkedJoin wjc (checkedJoin wjd wje))) (checkedJoin (checkedJoin wjf (checkedJoin wjg wjh)) (checkedJoin wji (checkedJoin wjj wjk)))) (checkedJoin (checkedJoin (checkedJoin wjl (checkedJoin wjm wjn)) (checkedJoin wjo (checkedJoin wjp wjq))) (checkedJoin (checkedJoin wjr (checkedJoin wjs wjt)) (checkedJoin wju (checkedJoin wjv wjw))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wjx (checkedJoin wjy wjz)) (checkedJoin wk0 (checkedJoin wk1 wk2))) (checkedJoin (checkedJoin wk3 (checkedJoin wk4 wk5)) (checkedJoin wk6 (checkedJoin wk7 wk8)))) (checkedJoin (checkedJoin (checkedJoin wk9 (checkedJoin wka wkb)) (checkedJoin wkc (checkedJoin wkd wke))) (checkedJoin (checkedJoin wkf (checkedJoin wkg wkh)) (checkedJoin wki (checkedJoin wkj wkk)))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin (checkedJoin wkl (checkedJoin wkm wkn)) (checkedJoin wko (checkedJoin wkp wkq))) (checkedJoin (checkedJoin wkr (checkedJoin wks wkt)) (checkedJoin wku (checkedJoin wkv wkw)))) (checkedJoin (checkedJoin (checkedJoin wkx (checkedJoin wky wkz)) (checkedJoin wl0 (checkedJoin wl1 wl2))) (checkedJoin (checkedJoin wl3 (checkedJoin wl4 wl5)) (checkedJoin wl6 (checkedJoin wl7 wl8))))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wl9 (checkedJoin wla wlb)) (checkedJoin wlc (checkedJoin wld wle))) (checkedJoin (checkedJoin wlf (checkedJoin wlg wlh)) (checkedJoin wli (checkedJoin wlj wlk)))) (checkedJoin (checkedJoin (checkedJoin wll (checkedJoin wlm wln)) (checkedJoin wlo (checkedJoin wlp wlq))) (checkedJoin (checkedJoin wlr (checkedJoin wls wlt)) (checkedJoin wlu (checkedJoin wlv wlw))))))))
theorem wlx : RR 8 0 8 := c8 q7 (by decide +kernel)
theorem wly : RR 8 8 16 := c8 q7 (by decide +kernel)
theorem wlz : RR 8 16 24 := c8 q7 (by decide +kernel)
theorem wm0 : RR 8 24 32 := c8 q7 (by decide +kernel)
theorem wm1 : RR 8 32 40 := c8 q7 (by decide +kernel)
theorem wm2 : RR 8 40 48 := c8 q7 (by decide +kernel)
theorem wm3 : RR 8 48 56 := c8 q7 (by decide +kernel)
theorem wm4 : RR 8 56 64 := c8 q7 (by decide +kernel)
theorem wm5 : RR 8 64 72 := c8 q7 (by decide +kernel)
theorem wm6 : RR 8 72 80 := c8 q7 (by decide +kernel)
theorem wm7 : RR 8 80 88 := c8 q7 (by decide +kernel)
theorem wm8 : RR 8 88 96 := c8 q7 (by decide +kernel)
theorem wm9 : RR 8 96 104 := c8 q7 (by decide +kernel)
theorem wma : RR 8 104 112 := c8 q7 (by decide +kernel)
theorem wmb : RR 8 112 120 := c8 q7 (by decide +kernel)
theorem wmc : RR 8 120 128 := c8 q7 (by decide +kernel)
theorem wmd : RR 8 128 136 := c8 q7 (by decide +kernel)
theorem wme : RR 8 136 144 := c8 q7 (by decide +kernel)
theorem wmf : RR 8 144 152 := c8 q7 (by decide +kernel)
theorem wmg : RR 8 152 160 := c8 q7 (by decide +kernel)
theorem wmh : RR 8 160 168 := c8 q7 (by decide +kernel)
theorem wmi : RR 8 168 176 := c8 q7 (by decide +kernel)
theorem wmj : RR 8 176 184 := c8 q7 (by decide +kernel)
theorem wmk : RR 8 184 192 := c8 q7 (by decide +kernel)
theorem wml : RR 8 192 200 := c8 q7 (by decide +kernel)
theorem wmm : RR 8 200 208 := c8 q7 (by decide +kernel)
theorem wmn : RR 8 208 216 := c8 q7 (by decide +kernel)
theorem wmo : RR 8 216 224 := c8 q7 (by decide +kernel)
theorem wmp : RR 8 224 232 := c8 q7 (by decide +kernel)
theorem wmq : RR 8 232 240 := c8 q7 (by decide +kernel)
lemma c4 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 4 = true) : RR n i (i+4) := rankedChunk q h
theorem wmr : RR 8 240 244 := c4 q7 (by decide +kernel)
theorem d8 : LayerDead 8 := deadSucc d7 (checkedJoin (checkedJoin (checkedJoin (checkedJoin wlx (checkedJoin wly wlz)) (checkedJoin (checkedJoin wm0 wm1) (checkedJoin wm2 wm3))) (checkedJoin (checkedJoin (checkedJoin wm4 wm5) (checkedJoin wm6 wm7)) (checkedJoin (checkedJoin wm8 wm9) (checkedJoin wma wmb)))) (checkedJoin (checkedJoin (checkedJoin (checkedJoin wmc wmd) (checkedJoin wme wmf)) (checkedJoin (checkedJoin wmg wmh) (checkedJoin wmi wmj))) (checkedJoin (checkedJoin (checkedJoin wmk wml) (checkedJoin wmm wmn)) (checkedJoin (checkedJoin wmo wmp) (checkedJoin wmq wmr)))))
theorem wms : RR 9 0 8 := c8 q8 (by decide +kernel)
lemma c7 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 7 = true) : RR n i (i+7) := rankedChunk q h
theorem wmt : RR 9 8 15 := c7 q8 (by decide +kernel)
theorem d9 : LayerDead 9 := deadSucc d8 (checkedJoin wms wmt)
lemma c1 {n i : Nat} (q : lookupRight (n-1)) (h : rankedBlock n i 1 = true) : RR n i (i+1) := rankedChunk q h
theorem wmu : RR 10 0 1 := c1 q9 (by decide +kernel)
theorem d10 : LayerDead 10 := deadSucc d9 wmu
theorem excluded : ¬ Live 10 base := initialExclusion d10 (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_clb_146.Residual
theorem PEqualNP.Outside.L_clb_146 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 12 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (311 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((311 : ℕ).testBit (4 * u.val + v.val))) { C with output := j }) :=
  PEqualNP.Outside.L_clb_146.posted_of_residual PEqualNP.Outside.L_clb_146.Residual.excluded
