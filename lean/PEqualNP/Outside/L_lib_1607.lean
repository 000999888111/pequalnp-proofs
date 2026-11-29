import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1607

abbrev Word := Fin 5 → ZMod 2

def evenWord (x : Word) : Prop := ∑ i, x i = 0

def near (x y : Word) : Prop :=
  ((Finset.univ : Finset (Fin 5)).filter (fun i => x i ≠ y i)).card = 2

def bitAt (w : Nat) (i : Fin 5) : ZMod 2 :=
  if w.testBit i.val then 1 else 0

def decode (w : Fin 32) : Word := bitAt w.val

def encode (x : Word) : Fin 32 :=
  ⟨(if decide (x 0 ≠ 0) then 1 else 0) +
   2 * ((if decide (x 1 ≠ 0) then 1 else 0) +
   2 * ((if decide (x 2 ≠ 0) then 1 else 0) +
   2 * ((if decide (x 3 ≠ 0) then 1 else 0) +
   2 * (if decide (x 4 ≠ 0) then 1 else 0)))),
   by split_ifs <;> omega⟩

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma testBit_pack5_aux : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
    ((if b0 then 1 else 0) +
     2 * ((if b1 then 1 else 0) +
     2 * ((if b2 then 1 else 0) +
     2 * ((if b3 then 1 else 0) +
     2 * (if b4 then 1 else 0))))).testBit i.val =
    (match i with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4) := by
  decide

lemma testBit_encode (x : Word) (i : Fin 5) :
    (encode x).val.testBit i.val = decide (x i ≠ 0) := by
  have h := testBit_pack5_aux (decide (x 0 ≠ 0)) (decide (x 1 ≠ 0)) (decide (x 2 ≠ 0))
    (decide (x 3 ≠ 0)) (decide (x 4 ≠ 0)) i
  fin_cases i <;> exact h

def pop5 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) +
  (if m.testBit 1 then 1 else 0) +
  (if m.testBit 2 then 1 else 0) +
  (if m.testBit 3 then 1 else 0) +
  (if m.testBit 4 then 1 else 0)

def evenB (w : Fin 32) : Bool := decide (pop5 w.val % 2 = 0)

def nearB (u v : Fin 32) : Bool := decide (pop5 (u.val ^^^ v.val) = 2)

lemma evenWord_iff (x : Word) : evenWord x ↔ evenB (encode x) = true := by
  have h0 : (encode x).val.testBit 0 = decide (x 0 ≠ 0) := testBit_encode x 0
  have h1 : (encode x).val.testBit 1 = decide (x 1 ≠ 0) := testBit_encode x 1
  have h2 : (encode x).val.testBit 2 = decide (x 2 ≠ 0) := testBit_encode x 2
  have h3 : (encode x).val.testBit 3 = decide (x 3 ≠ 0) := testBit_encode x 3
  have h4 : (encode x).val.testBit 4 = decide (x 4 ≠ 0) := testBit_encode x 4
  unfold evenWord evenB pop5
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  rcases zmod2_cases (x 0) with c0 | c0 <;>
  rcases zmod2_cases (x 1) with c1 | c1 <;>
  rcases zmod2_cases (x 2) with c2 | c2 <;>
  rcases zmod2_cases (x 3) with c3 | c3 <;>
  rcases zmod2_cases (x 4) with c4 | c4 <;>
  rw [c0, c1, c2, c3, c4] <;> decide

lemma near_iff (x y : Word) : near x y ↔ nearB (encode x) (encode y) = true := by
  have hx : ∀ i : Fin 5, (encode x).val.testBit i.val = decide (x i ≠ 0) := testBit_encode x
  have hy : ∀ i : Fin 5, (encode y).val.testBit i.val = decide (y i ≠ 0) := testBit_encode y
  have hxor : ∀ i : Fin 5, ((encode x).val ^^^ (encode y).val).testBit i.val = decide (x i ≠ y i) := by
    intro i
    rw [Nat.testBit_xor, hx i, hy i]
    rcases zmod2_cases (x i) with hxi | hxi <;> rcases zmod2_cases (y i) with hyi | hyi <;> simp [hxi, hyi]
  have hbit : ∀ i : Fin 5,
      (if x i ≠ y i then (1 : Nat) else 0) =
      (if ((encode x).val ^^^ (encode y).val).testBit i.val = true then 1 else 0) := by
    intro i
    rw [hxor i]
    simp
  have hcard : ((Finset.univ : Finset (Fin 5)).filter (fun i => x i ≠ y i)).card =
      pop5 ((encode x).val ^^^ (encode y).val) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_five]
    unfold pop5
    rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4]
    rfl
  simp only [near, nearB, decide_eq_true_eq, hcard]

lemma encode_zero : encode (0 : Word) = 0 := by
  apply Fin.ext
  simp [encode]

lemma evenWord_add {x y : Word} (hx : evenWord x) (hy : evenWord y) : evenWord (x + y) := by
  unfold evenWord at hx hy ⊢
  simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]

lemma near_add_right (x y z : Word) : near (x + z) (y + z) ↔ near x y := by
  have h : (fun i : Fin 5 => (x + z) i ≠ (y + z) i) = (fun i : Fin 5 => x i ≠ y i) := by
    funext i
    simp [Pi.add_apply]
  simp only [near, h]

lemma add_self_word (x : Word) : x + x = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (x i) with h | h
  · simp [h]
  · rw [h]; decide

def firstOne (y : Nat) : Nat :=
  if y.testBit 0 then 0 else if y.testBit 1 then 1 else if y.testBit 2 then 2 else if y.testBit 3 then 3 else 4

def firstZero (m : Nat) : Nat :=
  if !m.testBit 0 then 0 else if !m.testBit 1 then 1 else if !m.testBit 2 then 2 else if !m.testBit 3 then 3 else 4

def col3 (y a : Fin 32) : Fin 3 :=
  let p := firstOne y.val
  let r := firstOne (a.val &&& (31 ^^^ y.val))
  let idx := (if decide (0 < r) && !y.val.testBit 0 then 1 else 0) +
             (if decide (1 < r) && !y.val.testBit 1 then 1 else 0) +
             (if decide (2 < r) && !y.val.testBit 2 then 1 else 0) +
             (if decide (3 < r) && !y.val.testBit 3 then 1 else 0)
  ⟨(idx + if a.val.testBit p then 1 else 0) % 3, Nat.mod_lt _ (by omega)⟩

def col2 (y z a : Fin 32) : Fin 2 :=
  let s := firstZero (y.val ||| z.val)
  ⟨if a.val.testBit s then 1 else 0, by split_ifs <;> omega⟩

def commonList (y : Fin 32) : List (Fin 32) :=
  (List.finRange 32).filter (fun a => evenB a && nearB 0 a && nearB y a)

def nthCommon (y : Fin 32) (k : Fin 6) : Fin 32 :=
  (commonList y).getD k.val 0

lemma mem_commonList {y a : Fin 32} (haE : evenB a = true) (ha0 : nearB 0 a = true) (hay : nearB y a = true) :
    a ∈ commonList y := by
  simp only [commonList, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
  exact ⟨⟨haE, ha0⟩, hay⟩

def edge3ColOk : Bool :=
  (List.finRange 32).all fun y =>
    !nearB 0 y ||
    (commonList y).all fun a =>
      (commonList y).all fun b =>
        !nearB a b || (col3 y a != col3 y b)

lemma edge3ColOk_true : edge3ColOk = true := by decide

lemma edge_3col {y a b : Fin 32}
    (hy : nearB 0 y = true) (haE : evenB a = true) (hbE : evenB b = true)
    (ha0 : nearB 0 a = true) (hay : nearB y a = true)
    (hb0 : nearB 0 b = true) (hby : nearB y b = true)
    (hab : nearB a b = true) : col3 y a ≠ col3 y b := by
  have h := edge3ColOk_true
  simp only [edge3ColOk, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne] at h
  have h1 := h y trivial
  rcases h1 with hny | h2
  · rw [hy] at hny; cases hny
  · have h3 := h2 a (mem_commonList haE ha0 hay) b (mem_commonList hbE hb0 hby)
    rcases h3 with hnab | hne
    · rw [hab] at hnab; cases hnab
    · exact hne

def tri2ColOk : Bool :=
  (List.finRange 32).all fun y =>
    !nearB 0 y ||
    (commonList y).all fun z =>
      (commonList y).all fun a =>
        !nearB z a ||
        (commonList y).all fun b =>
          !nearB z b || !nearB a b || (col2 y z a != col2 y z b)

lemma tri2ColOk_true : tri2ColOk = true := by decide

lemma tri_2col {y z a b : Fin 32}
    (hy : nearB 0 y = true) (hzE : evenB z = true) (hz0 : nearB 0 z = true) (hyz : nearB y z = true)
    (haE : evenB a = true) (hbE : evenB b = true)
    (ha0 : nearB 0 a = true) (hay : nearB y a = true) (haz : nearB z a = true)
    (hb0 : nearB 0 b = true) (hby : nearB y b = true) (hbz : nearB z b = true)
    (hab : nearB a b = true) : col2 y z a ≠ col2 y z b := by
  have h := tri2ColOk_true
  simp only [tri2ColOk, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    Bool.not_eq_true', bne_iff_ne] at h
  have h1 := h y trivial
  rcases h1 with hny | h2
  · rw [hy] at hny; cases hny
  · have h3 := h2 z (mem_commonList hzE hz0 hyz) a (mem_commonList haE ha0 hay)
    rcases h3 with hza | h4
    · rw [haz] at hza; cases hza
    · have h5 := h4 b (mem_commonList hbE hb0 hby)
      rcases h5 with (hzb | hnab) | hne
      · rw [hbz] at hzb; cases hzb
      · rw [hab] at hnab; cases hnab
      · exact hne

lemma mem_nthCommon : ∀ y a : Fin 32,
    nearB 0 y = true → evenB a = true → nearB 0 a = true → nearB y a = true →
    ∃ k : Fin 6, nthCommon y k = a := by
  decide

def hasTriMask (y : Fin 32) (mask : Fin 64) : Bool :=
  (List.finRange 6).any fun i =>
    (List.finRange 6).any fun j =>
      (List.finRange 6).any fun k =>
        mask.val.testBit i.val && mask.val.testBit j.val && mask.val.testBit k.val &&
        nearB (nthCommon y i) (nthCommon y j) &&
        nearB (nthCommon y j) (nthCommon y k) &&
        nearB (nthCommon y i) (nthCommon y k)

def has2ColMask (y : Fin 32) (mask : Fin 64) : Bool :=
  (List.finRange 64).any fun col =>
    (List.finRange 6).all fun i =>
      (List.finRange 6).all fun j =>
        !(mask.val.testBit i.val && mask.val.testBit j.val && nearB (nthCommon y i) (nthCommon y j)) ||
        (col.val.testBit i.val != col.val.testBit j.val)

lemma mask_tri_or_2col : ∀ y : Fin 32, ∀ mask : Fin 64,
    nearB 0 y = true → hasTriMask y mask = true ∨ has2ColMask y mask = true := by
  decide

def k5Code : Fin 5 → Fin 32
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨5, by omega⟩
  | ⟨3, _⟩ => ⟨9, by omega⟩
  | ⟨4, _⟩ => ⟨17, by omega⟩

lemma k5_even : ∀ a : Fin 5, evenB (k5Code a) = true := by decide

lemma k5_near : ∀ a b : Fin 5, a ≠ b → nearB (k5Code a) (k5Code b) = true := by decide

lemma encode_decode (w : Fin 32) : encode (decode w) = w := by
  fin_cases w <;> decide

lemma evenWord_decode (w : Fin 32) : evenWord (decode w) ↔ evenB w = true := by
  rw [evenWord_iff, encode_decode]

lemma near_decode (u v : Fin 32) : near (decode u) (decode v) ↔ nearB u v = true := by
  rw [near_iff, encode_decode, encode_decode]

def pack6 (b : Fin 6 → Bool) : Fin 64 :=
  ⟨(if b 0 then 1 else 0) +
   2 * ((if b 1 then 1 else 0) +
   2 * ((if b 2 then 1 else 0) +
   2 * ((if b 3 then 1 else 0) +
   2 * ((if b 4 then 1 else 0) +
   2 * (if b 5 then 1 else 0))))),
   by split_ifs <;> omega⟩

lemma testBit_pack6_aux : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6),
    ((if b0 then 1 else 0) +
     2 * ((if b1 then 1 else 0) +
     2 * ((if b2 then 1 else 0) +
     2 * ((if b3 then 1 else 0) +
     2 * ((if b4 then 1 else 0) +
     2 * (if b5 then 1 else 0)))))).testBit k.val =
    (match k with
      | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  decide

lemma testBit_pack6 (b : Fin 6 → Bool) (k : Fin 6) : (pack6 b).val.testBit k.val = b k := by
  have h := testBit_pack6_aux (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) k
  fin_cases k <;> exact h

end PEqualNP.Outside.L_lib_1607

theorem PEqualNP.Outside.L_lib_1607 : (let word := Fin 5 → ZMod 2
let evenWord := fun (x : word) => ∑ i, x i = 0
let near := fun (x y : word) =>
  ((Finset.univ : Finset (Fin 5)).filter (fun i => x i ≠ y i)).card = 2
let colors := fun {t : ℕ} (G : SimpleGraph (Fin t)) (c : ℕ) =>
  ∃ f : Fin t → Fin c, ∀ i j, G.Adj i j → f i ≠ f j
let fitsWords := fun {t : ℕ} (G : SimpleGraph (Fin t)) (f : Fin t → word) =>
  (∀ i, evenWord (f i)) ∧ ∀ i j, G.Adj i j → near (f i) (f j)
∀ (m n : ℕ) (A : SimpleGraph (Fin m)) (B : SimpleGraph (Fin n)),
  (∃ i j, A.Adj i j) → (∃ u v, B.Adj u v) →
  ((∃ (f : Fin m → word) (g : Fin n → word),
      fitsWords A f ∧ fitsWords B g ∧ ∀ i j, near (f i) (g j)) ↔
    ((colors A 2 ∧ colors B 3) ∨ (colors A 3 ∧ colors B 2)))) := by
  dsimp only
  intro m n A B ⟨i0, i1, hA0⟩ ⟨u0, u1, hB0⟩
  open PEqualNP.Outside.L_lib_1607 in
  constructor
  · rintro ⟨f, g, ⟨hfE, hfN⟩, ⟨hgE, hgN⟩, hfg⟩
    have hA3 : ∃ c : Fin m → Fin 3, ∀ i j, A.Adj i j → c i ≠ c j := by
      let y := encode (g u1 + g u0)
      have hy : nearB 0 y = true := by
        rw [← encode_zero, ← near_iff]
        have h1 : near (g u0 + g u0) (g u1 + g u0) := (near_add_right (g u0) (g u1) (g u0)).mpr (hgN u0 u1 hB0)
        simpa [add_self_word] using h1
      refine ⟨fun i => col3 y (encode (f i + g u0)), fun i j hij => ?_⟩
      apply edge_3col hy
      · exact (evenWord_iff _).mp (evenWord_add (hfE i) (hgE u0))
      · exact (evenWord_iff _).mp (evenWord_add (hfE j) (hgE u0))
      · rw [← encode_zero, ← near_iff]
        have h1 : near (g u0 + g u0) (f i + g u0) := (near_add_right (g u0) (f i) (g u0)).mpr (by
          have := hfg i u0
          simpa [near, ne_comm] using this)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right (g u1) (f i) (g u0)).mpr (by
          have := hfg i u1
          simpa [near, ne_comm] using this)
      · rw [← encode_zero, ← near_iff]
        have h1 : near (g u0 + g u0) (f j + g u0) := (near_add_right (g u0) (f j) (g u0)).mpr (by
          have := hfg j u0
          simpa [near, ne_comm] using this)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right (g u1) (f j) (g u0)).mpr (by
          have := hfg j u1
          simpa [near, ne_comm] using this)
      · rw [← near_iff]
        exact (near_add_right (f i) (f j) (g u0)).mpr (hfN i j hij)
    have hB3 : ∃ c : Fin n → Fin 3, ∀ u v, B.Adj u v → c u ≠ c v := by
      let y := encode (f i1 + f i0)
      have hy : nearB 0 y = true := by
        rw [← encode_zero, ← near_iff]
        have h1 : near (f i0 + f i0) (f i1 + f i0) := (near_add_right (f i0) (f i1) (f i0)).mpr (hfN i0 i1 hA0)
        simpa [add_self_word] using h1
      refine ⟨fun u => col3 y (encode (g u + f i0)), fun u v huv => ?_⟩
      apply edge_3col hy
      · exact (evenWord_iff _).mp (evenWord_add (hgE u) (hfE i0))
      · exact (evenWord_iff _).mp (evenWord_add (hgE v) (hfE i0))
      · rw [← encode_zero, ← near_iff]
        have h1 : near (f i0 + f i0) (g u + f i0) := (near_add_right (f i0) (g u) (f i0)).mpr (hfg i0 u)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right (f i1) (g u) (f i0)).mpr (hfg i1 u)
      · rw [← encode_zero, ← near_iff]
        have h1 : near (f i0 + f i0) (g v + f i0) := (near_add_right (f i0) (g v) (f i0)).mpr (hfg i0 v)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right (f i1) (g v) (f i0)).mpr (hfg i1 v)
      · rw [← near_iff]
        exact (near_add_right (g u) (g v) (f i0)).mpr (hgN u v huv)
    classical
    let y := encode (g u1 + g u0)
    have hy : nearB 0 y = true := by
      rw [← encode_zero, ← near_iff]
      have h1 : near (g u0 + g u0) (g u1 + g u0) := (near_add_right (g u0) (g u1) (g u0)).mpr (hgN u0 u1 hB0)
      simpa [add_self_word] using h1
    have hfIn : ∀ i : Fin m, ∃ k : Fin 6, nthCommon y k = encode (f i + g u0) := by
      intro i
      apply mem_nthCommon y (encode (f i + g u0)) hy
      · exact (evenWord_iff _).mp (evenWord_add (hfE i) (hgE u0))
      · rw [← encode_zero, ← near_iff]
        have h1 : near (g u0 + g u0) (f i + g u0) := (near_add_right (g u0) (f i) (g u0)).mpr (by
          have := hfg i u0
          simpa [near, ne_comm] using this)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right (g u1) (f i) (g u0)).mpr (by
          have := hfg i u1
          simpa [near, ne_comm] using this)
    let mask : Fin 64 := pack6 (fun k => decide (∃ i : Fin m, nthCommon y k = encode (f i + g u0)))
    have hmaskBit : ∀ k : Fin 6, mask.val.testBit k.val = true ↔ ∃ i : Fin m, nthCommon y k = encode (f i + g u0) := by
      intro k
      rw [testBit_pack6, decide_eq_true_eq]
    rcases mask_tri_or_2col y mask hy with hTri | h2Col
    · right
      refine ⟨hA3, ?_⟩
      simp only [hasTriMask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hTri
      rcases hTri with ⟨k1, k2, k3, ⟨⟨⟨⟨⟨hm1, hm2⟩, hm3⟩, h12⟩, h23⟩, h13⟩⟩
      rcases (hmaskBit k1).mp hm1 with ⟨a1, ha1⟩
      rcases (hmaskBit k2).mp hm2 with ⟨a2, ha2⟩
      rcases (hmaskBit k3).mp hm3 with ⟨a3, ha3⟩
      rw [ha1, ha2] at h12
      rw [ha2, ha3] at h23
      rw [ha1, ha3] at h13
      have hn12 : near (f a1) (f a2) := (near_add_right _ _ (g u0)).mp ((near_iff _ _).mpr h12)
      have hn23 : near (f a2) (f a3) := (near_add_right _ _ (g u0)).mp ((near_iff _ _).mpr h23)
      have hn13 : near (f a1) (f a3) := (near_add_right _ _ (g u0)).mp ((near_iff _ _).mpr h13)
      let y' := encode (f a2 + f a1)
      let z' := encode (f a3 + f a1)
      have hy' : nearB 0 y' = true := by
        rw [← encode_zero, ← near_iff]
        have h1 : near (f a1 + f a1) (f a2 + f a1) := (near_add_right _ _ _).mpr hn12
        simpa [add_self_word] using h1
      have hzE' : evenB z' = true := (evenWord_iff _).mp (evenWord_add (hfE a3) (hfE a1))
      have hz' : nearB 0 z' = true := by
        rw [← encode_zero, ← near_iff]
        have h1 : near (f a1 + f a1) (f a3 + f a1) := (near_add_right _ _ _).mpr hn13
        simpa [add_self_word] using h1
      have hyz' : nearB y' z' = true := by
        rw [← near_iff]
        exact (near_add_right _ _ _).mpr hn23
      refine ⟨fun u => col2 y' z' (encode (g u + f a1)), fun u v huv => ?_⟩
      apply tri_2col hy' hzE' hz' hyz'
      · exact (evenWord_iff _).mp (evenWord_add (hgE u) (hfE a1))
      · exact (evenWord_iff _).mp (evenWord_add (hgE v) (hfE a1))
      · rw [← encode_zero, ← near_iff]
        have h1 : near (f a1 + f a1) (g u + f a1) := (near_add_right _ _ _).mpr (hfg a1 u)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right _ _ _).mpr (hfg a2 u)
      · rw [← near_iff]
        exact (near_add_right _ _ _).mpr (hfg a3 u)
      · rw [← encode_zero, ← near_iff]
        have h1 : near (f a1 + f a1) (g v + f a1) := (near_add_right _ _ _).mpr (hfg a1 v)
        simpa [add_self_word] using h1
      · rw [← near_iff]
        exact (near_add_right _ _ _).mpr (hfg a2 v)
      · rw [← near_iff]
        exact (near_add_right _ _ _).mpr (hfg a3 v)
      · rw [← near_iff]
        exact (near_add_right _ _ _).mpr (hgN u v huv)
    · left
      refine ⟨?_, hB3⟩
      simp only [has2ColMask, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and,
        Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, bne_iff_ne] at h2Col
      rcases h2Col with ⟨col, hcol⟩
      let idx : Fin m → Fin 6 := fun i => Classical.choose (hfIn i)
      have hidx : ∀ i : Fin m, nthCommon y (idx i) = encode (f i + g u0) := fun i => Classical.choose_spec (hfIn i)
      refine ⟨fun i => ⟨if col.val.testBit (idx i).val then 1 else 0, by split_ifs <;> omega⟩, fun i j hij => ?_⟩
      have hmi : mask.val.testBit (idx i).val = true := (hmaskBit (idx i)).mpr ⟨i, hidx i⟩
      have hmj : mask.val.testBit (idx j).val = true := (hmaskBit (idx j)).mpr ⟨j, hidx j⟩
      have hnij : nearB (nthCommon y (idx i)) (nthCommon y (idx j)) = true := by
        rw [hidx i, hidx j, ← near_iff]
        exact (near_add_right _ _ _).mpr (hfN i j hij)
      have hne := hcol (idx i) trivial (idx j) trivial
      rcases hne with ((h1 | h2) | h3) | hdiff
      · rw [hmi] at h1; cases h1
      · rw [hmj] at h2; cases h2
      · rw [hnij] at h3; cases h3
      · intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        cases hb1 : col.val.testBit (idx i).val <;> cases hb2 : col.val.testBit (idx j).val <;>
          simp_all
  · rintro (⟨⟨fa, hfa⟩, ⟨fb, hfb⟩⟩ | ⟨⟨fa, hfa⟩, ⟨fb, hfb⟩⟩)
    · refine ⟨fun i => decode (k5Code ⟨(fa i).val, by omega⟩),
        fun j => decode (k5Code ⟨2 + (fb j).val, by omega⟩),
        ⟨fun i => (evenWord_decode _).mpr (k5_even _),
         fun i j hij => (near_decode _ _).mpr (k5_near _ _ (fun h => hfa i j hij (Fin.ext (by
           have := congrArg Fin.val h; simpa using this))))⟩,
        ⟨fun j => (evenWord_decode _).mpr (k5_even _),
         fun u v huv => (near_decode _ _).mpr (k5_near _ _ (fun h => hfb u v huv (Fin.ext (by
           have := congrArg Fin.val h; dsimp only at this; omega))))⟩,
        fun i j => (near_decode _ _).mpr (k5_near _ _ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))⟩
    · refine ⟨fun i => decode (k5Code ⟨(fa i).val, by omega⟩),
        fun j => decode (k5Code ⟨3 + (fb j).val, by omega⟩),
        ⟨fun i => (evenWord_decode _).mpr (k5_even _),
         fun i j hij => (near_decode _ _).mpr (k5_near _ _ (fun h => hfa i j hij (Fin.ext (by
           have := congrArg Fin.val h; simpa using this))))⟩,
        ⟨fun j => (evenWord_decode _).mpr (k5_even _),
         fun u v huv => (near_decode _ _).mpr (k5_near _ _ (fun h => hfb u v huv (Fin.ext (by
           have := congrArg Fin.val h; dsimp only at this; omega))))⟩,
        fun i j => (near_decode _ _).mpr (k5_near _ _ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega))⟩
