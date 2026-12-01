import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117781

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Wd (m : Nat) := BitVec m

private def HasW {m} (S : List (Wd m)) (x : Wd m) : Prop :=
  x = 0 ∨ x = ~~~0 ∨ ∃ a ∈ S, x = a ∨ x = ~~~a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem oldW {S : List (Wd m)} {x} (h : x ∈ S) : HasW S x :=
  .inr (.inr ⟨x, h, .inl rfl⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem negW {S : List (Wd m)} {x} (h : HasW S x) : HasW S (~~~x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · exact .inr (.inr ⟨_, ha, .inr rfl⟩)
  · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem moveW {S T : List (Wd m)} (h : ∀ a ∈ S, HasW T a)
    {x} (hx : HasW S x) : HasW T x := by
  rcases hx with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact h _ ha
  · exact negW (h a ha)

private inductive Walk {m} (t : Wd m) : Nat → List (Wd m) → Prop where
  | stop {k S} (h : HasW S t) : Walk t k S
  | step {k S a b} (ha : HasW S a) (hb : HasW S b)
      (rest : Walk t k ((a &&& b) :: S)) : Walk t (k+1) S

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem padW {t : Wd m} {k S} (h : Walk t k S) : Walk t (k+1) S := by
  induction h with
  | stop h => exact .stop h
  | step a b rest ih => exact .step a b ih

private def truncW {m} (n : Nat) (x : Wd m) : Wd n := x.extractLsb' 0 n

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutNeg {m n} (hn : n ≤ m) (x : Wd m) :
    truncW n (~~~x) = ~~~(truncW n x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : i < m := by omega
  simp [truncW, hi, hm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutZero (m n : Nat) : truncW n (0 : Wd m) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [truncW]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutHas {m n} (hn : n ≤ m) {S : List (Wd m)} {T : List (Wd n)}
    (sub : ∀ x ∈ S, HasW T (truncW n x)) {x} (h : HasW S x) : HasW T (truncW n x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inl (cutZero ..)
  · exact .inr (.inl (by rw [cutNeg hn, cutZero]))
  · exact sub _ ha
  · rw [cutNeg hn]; exact negW (sub a ha)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutWalk {m n} (hn : n ≤ m) {t : Wd m} {k S} (w : Walk t k S)
    (T : List (Wd n)) (sub : ∀ x ∈ S, HasW T (truncW n x)) : Walk (truncW n t) k T := by
  induction w generalizing T with
  | stop h => exact .stop (cutHas hn sub h)
  | @step k S a b ha hb rest ih =>
    apply Walk.step (cutHas hn sub ha) (cutHas hn sub hb)
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact oldW (by rw [show truncW n (a &&& b) = _ from BitVec.extractLsb'_and]; exact List.mem_cons_self)
    · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)

private def FlatW {m} (x : Wd m) := x = 0 ∨ x = ~~~0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutDrop {m n} (hn : n ≤ m) (i j : Fin m) {t : Wd m}
    (sep : t.getLsbD i ≠ t.getLsbD j) (nf : ¬ FlatW (truncW n t))
    {k S} (w : Walk t k S) (T : List (Wd n)) (sub : ∀ x ∈ S, HasW T (truncW n x))
    (flat : ∀ x ∈ S, x.getLsbD i ≠ x.getLsbD j → FlatW (truncW n x)) :
    ∃ d < k, Walk (truncW n t) d T := by
  induction w generalizing T with
  | stop h =>
    rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
    · exact False.elim (nf (.inl (cutZero ..)))
    · exact False.elim (nf (.inr (by rw [cutNeg hn, cutZero])))
    · exact False.elim (nf (flat _ ha sep))
    · have h : a.getLsbD i ≠ a.getLsbD j := by
        intro e; exact sep (by simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, e])
      rcases flat a ha h with fl | fl
      · exact False.elim (nf (.inr (by rw [cutNeg hn, fl])))
      · exact False.elim (nf (.inl (by rw [cutNeg hn, fl, BitVec.not_not])))
  | @step k S a b ha hb rest ih =>
    have lift {v} (h : HasW S v) (e : v.getLsbD i ≠ v.getLsbD j) : FlatW (truncW n v) := by
      rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
      · exact .inl (cutZero ..)
      · exact .inr (by rw [cutNeg hn, cutZero])
      · exact flat _ ha e
      · have d : a.getLsbD i ≠ a.getLsbD j := fun eq => e (by simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, eq])
        rcases flat a ha d with fl | fl
        · exact .inr (by rw [cutNeg hn, fl])
        · exact .inl (by rw [cutNeg hn, fl, BitVec.not_not])
    have eq : truncW n (a &&& b) = truncW n a &&& truncW n b := BitVec.extractLsb'_and
    by_cases hz : HasW T (truncW n (a &&& b))
    · exact ⟨k, by omega, cutWalk hn rest T (fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hz) (sub x))⟩
    · have same : (a &&& b).getLsbD i = (a &&& b).getLsbD j := by
        by_contra diff
        have e : a.getLsbD i ≠ a.getLsbD j ∨ b.getLsbD i ≠ b.getLsbD j := by
          by_contra! h
          exact diff (by simp only [BitVec.getLsbD_and, h.1, h.2])
        rcases e with d | d
        · rcases lift ha d with f | f
          · exact hz (.inl (by rw [eq, f]; simp))
          · apply hz; rw [eq, f]; simpa using cutHas hn sub hb
        · rcases lift hb d with f | f
          · exact hz (.inl (by rw [eq, f]; simp))
          · apply hz; rw [eq, f]; simpa using cutHas hn sub ha
      obtain ⟨d, hd, walk⟩ := ih ((truncW n a &&& truncW n b) :: T) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · rw [eq]; exact oldW List.mem_cons_self
        · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)) (by
        intro x hx e
        rcases List.mem_cons.mp hx with rfl | h
        · exact False.elim (e same)
        · exact flat _ h e)
      exact ⟨d+1, by omega, .step (cutHas hn sub ha) (cutHas hn sub hb) walk⟩

private def hasB {m} (s : List (Wd m)) (x : Wd m) :=
  x == 0 || x == ~~~0 || s.any (fun a => x == a || x == ~~~a)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem hasBok {s : List (Wd m)} {x} (h : hasB s x = true) : HasW s x := by
  simp only [hasB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  exact h.elim (fun h => h.elim Or.inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem checkedDrop {m n} (hn : n ≤ m) (i j : Fin m) {t : Wd m}
    (sep : t.getLsbD i ≠ t.getLsbD j) (nf : ¬ FlatW (truncW n t))
    {k S} (w : Walk t k S) (T : List (Wd n))
    (ok : S.all (fun x => hasB T (truncW n x) &&
      (x.getLsbD i == x.getLsbD j || truncW n x == 0 || truncW n x == ~~~0)) = true) :
    ∃ d < k, Walk (truncW n t) d T := by
  have f := List.all_eq_true.mp ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at f
  apply cutDrop hn i j sep nf w T (fun x hx => hasBok (f x hx).1)
  intro x hx ne
  rcases (f x hx).2 with (he | h) | h
  · exact False.elim (ne he)
  · exact .inl h
  · exact .inr h

private def normW {m} (a : Wd m) := BitVec.ofNat m (min a.toNat (~~~a).toNat)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem normNeg (a : Wd m) : normW (~~~a) = normW a := by
  simp only [normW, BitVec.not_not, min_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem normPhase (a : Wd m) : a = normW a ∨ a = ~~~(normW a) := by
  unfold normW; rw [Nat.min_def]
  split
  · exact .inl (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · exact .inr (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.not_not])

private def mixes {m} (a b : Wd m) : List (Wd m) :=
  [normW (a &&& b), normW ((~~~a) &&& b), normW (a &&& (~~~b)), normW ((~~~a) &&& (~~~b))]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem mixedOf (a b x y : Wd m) (ha : a = x ∨ a = ~~~x) (hb : b = y ∨ b = ~~~y) :
    normW (a &&& b) ∈ mixes x y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mixes]

private def pool {m} (S : List (Wd m)) : Finset (Wd m) := (S.map normW).toFinset.erase 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem poolWord {S : List (Wd m)} {x} (h : HasW S x) (nz : normW x ≠ 0) :
    normW x ∈ pool S := by
  rcases h with rfl | rfl | ⟨v, hv, rfl | rfl⟩
  · simp [normW] at nz
  · rw [normNeg] at nz; simp [normW] at nz
  · exact Finset.mem_erase.mpr ⟨nz, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hv, rfl⟩)⟩
  · rw [normNeg] at nz ⊢
    exact Finset.mem_erase.mpr ⟨nz, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hv, rfl⟩)⟩

private inductive LiveW {m} (t : Wd m) : Nat → Finset (Wd m) → Prop where
  | stop : LiveW t 0 {t}
  | step {k a b z R} (ne : a ≠ b) (fresh : z ∉ insert a (insert b R))
      (nonzero : z ≠ 0) (op : z ∈ mixes a b) (tail : LiveW t k (insert z R)) :
      LiveW t (k+1) (insert a (insert b R))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem liveSize {t : Wd m} {k S} (l : LiveW t k S) : S.card ≤ k+1 := by
  induction l with
  | stop => simp
  | @step k a b z R ne fresh nz op tail ih =>
    have h : z ∉ R := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem h] at ih
    have h1 := Finset.card_insert_le a (insert b R)
    have h2 := Finset.card_insert_le b R
    omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem liveW {t : Wd m} (nz : normW t ≠ 0) {k W} (w : Walk t k W) :
    ∃ d ≤ k, ∃ S ⊆ pool W, LiveW (normW t) d S := by
  induction w with
  | stop h =>
    exact ⟨0, Nat.zero_le _, _, Finset.singleton_subset_iff.mpr (poolWord h nz), .stop⟩
  | @step k W a b ha hb rest ih =>
    obtain ⟨d, hd, S, hs, hl⟩ := ih
    by_cases sub : S ⊆ pool W
    · exact ⟨d, by omega, S, sub, hl⟩
    · let z := normW (a &&& b)
      have casesW {v} (h : v ∈ S) : v ≠ 0 ∧ (v = z ∨ v ∈ pool W) := by
        have pv := hs h
        simp only [pool, List.map_cons, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert] at pv ⊢
        exact ⟨pv.1, pv.2.imp_right fun h => ⟨pv.1,h⟩⟩
      obtain ⟨v, hv, hw⟩ := Finset.not_subset.mp sub
      have vz : v = z := (casesW hv).2.resolve_right hw
      subst v
      have zn := (casesW hv).1
      have other {v} (h : v ∈ S.erase z) : v ∈ pool W :=
        (casesW (Finset.mem_of_mem_erase h)).2.resolve_left (Finset.ne_of_mem_erase h)
      have noArg {u} (hu : HasW W u) : z ≠ normW u := by
        intro he; exact hw (he ▸ poolWord hu (he ▸ zn))
      have an : normW a ≠ 0 := by
        intro eq
        rcases normPhase a with h | h <;> rw [eq] at h
        · exact zn (by simp [z, h, normW])
        · exact noArg hb (by simp [z, h])
      have bn : normW b ≠ 0 := by
        intro eq
        rcases normPhase b with h | h <;> rw [eq] at h
        · exact zn (by simp [z, h, normW])
        · exact noArg ha (by simp [z, h])
      have ab : normW a ≠ normW b := by
        intro eq
        rcases normPhase a with aa | aa <;> rcases normPhase b with bb | bb <;> rw [eq] at aa
        · exact noArg hb (by simp only [z, show a = b from aa.trans bb.symm, BitVec.and_self])
        · have e := congrArg₂ (fun x y : Wd m => x &&& y) aa bb
          exact zn (by simp [z, e, normW])
        · have e := congrArg₂ (fun x y : Wd m => x &&& y) aa bb
          exact zn (by simp [z, e, normW])
        · exact noArg hb (by simp only [z, show a = b from aa.trans bb.symm, BitVec.and_self])
      have op : z ∈ mixes (normW a) (normW b) := mixedOf a b _ _ (normPhase a) (normPhase b)
      have src : insert (normW a) (insert (normW b) (S.erase z)) ⊆ pool W := by
        exact Finset.insert_subset (poolWord ha an) (Finset.insert_subset (poolWord hb bn) (fun _ => other))
      have fresh : z ∉ insert (normW a) (insert (normW b) (S.erase z)) := fun h => hw (src h)
      exact ⟨d+1, by omega, _, src, .step ab fresh zn op (by rwa [Finset.insert_erase hv])⟩

private def partW {p} (v : Wd (p+p)) : Wd p :=
  v.extractLsb' 0 p ^^^ v.extractLsb' p p

private def coverW {p} (w : List (Wd (p+p))) : Wd p :=
  w.foldr (fun x c => partW x ||| c) 0

private def dropPair {m} (w : List (Wd m)) (a b : Wd m) :=
  w.filter (fun x => x != a && x != b)

private def choicesW {m} (a b z : Wd m) (r : List (Wd m)) :=
  [z :: r, z :: a :: r, z :: b :: r, z :: a :: b :: r]

private def testW {p} (target : Wd (p+p)) : Nat → List (Wd (p+p)) → Bool
  | 0, w => w.contains target
  | k+1, w => w.contains target || (w.length ≤ k+2 && coverW w == ~~~0 &&
      w.any (fun a => w.any (fun b => a.toNat < b.toNat &&
        let r := dropPair w a b
        (mixes a b).any (fun z => z != 0 && !w.contains z &&
          (choicesW a b z r).any (fun next => next.length ≤ k+1 && testW target k next)))))

private def SameW {m} (i j : Fin m) (x : Wd m) := x.getLsbD i = x.getLsbD j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem sameNeg {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (~~~x) := by
  unfold SameW at *
  simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, h]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem sameNorm {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (normW x) := by
  rcases normPhase x with e | e
  · rwa [← e]
  · have eq : normW x = ~~~x := (BitVec.not_not (b := normW x)).symm.trans (congrArg (fun v => ~~~v) e.symm)
    rw [eq]; exact sameNeg h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem sameMix {i j : Fin m} {a b z : Wd m} (op : z ∈ mixes a b)
    (ha : SameW i j a) (hb : SameW i j b) : SameW i j z := by
  have both {x y : Wd m} (hx : SameW i j x) (hy : SameW i j y) : SameW i j (x &&& y) := by
    unfold SameW at *
    simp only [BitVec.getLsbD_and, hx, hy]
  simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at op
  rcases op with rfl | rfl | rfl | rfl
  · exact sameNorm (both ha hb)
  · exact sameNorm (both (sameNeg ha) hb)
  · exact sameNorm (both ha (sameNeg hb))
  · exact sameNorm (both (sameNeg ha) (sameNeg hb))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem distinguishes {t : Wd m} {k S} (l : LiveW t k S) (i j : Fin m)
    (same : ∀ x ∈ S, SameW i j x) : SameW i j t := by
  induction l with
  | stop => exact same _ (by simp)
  | @step k a b z R ne fresh nz op tail ih =>
    apply ih
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact sameMix op (same _ (by simp)) (same _ (by simp))
    · exact same _ (by simp [h])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverBit {i : Fin p} (w : List (Wd (p+p))) :
    (coverW w).getLsbD i = true ↔ ∃ x ∈ w, (partW x).getLsbD i = true := by
  induction w with
  | nil => simp [coverW]
  | cons a w ih =>
    change (partW a ||| coverW w).getLsbD i = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem covered {p} {t : Wd (p+p)} (hp : partW t = ~~~0) {k} {w : List (Wd (p+p))}
    (l : LiveW t k w.toFinset) : coverW w = ~~~0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hj : p+i < p+p := by omega
  have one : (~~~(0 : Wd p)).getLsbD i = true := by simp [hi]
  rw [one]
  apply (coverBit (i := ⟨i,hi⟩) w).mpr
  by_contra! h
  have bits (x : Wd (p+p)) : (partW x).getLsbD i =
      (x.getLsbD i ^^ x.getLsbD (p+i)) := by
    simp only [partW, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', decide_eq_true hi,
      Bool.true_and, Nat.zero_add]
  have same := distinguishes l (⟨i, by omega⟩ : Fin (p+p)) ⟨p+i,hj⟩ (by
    intro x hx
    have v : (partW x).getLsbD i = false := Bool.eq_false_iff.mpr (h x (List.mem_toFinset.mp hx))
    rw [bits] at v
    change x.getLsbD i = x.getLsbD (p+i)
    have sameBit (a b : Bool) : (a ^^ b) = false → a = b := by cases a <;> cases b <;> decide
    exact sameBit _ _ v)
  change t.getLsbD i = t.getLsbD (p+i) at same
  have no := bits t
  rw [hp, one, same] at no
  simpa using no

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem swapMix (a b z : Wd m) (h : z ∈ mixes a b) : z ∈ mixes b a := by
  simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases h with rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl (congrArg normW (BitVec.and_comm ..))
    | exact .inr (.inl (congrArg normW (BitVec.and_comm ..)))
    | exact .inr (.inr (.inl (congrArg normW (BitVec.and_comm ..))))
    | exact .inr (.inr (.inr (congrArg normW (BitVec.and_comm ..))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem pickChild {m} (w : List (Wd m)) (nd : w.Nodup) {a b z R}
    (base : w.toFinset = insert a (insert b R)) (ne : a ≠ b) (fresh : z ∉ w.toFinset) :
    ∃ next ∈ choicesW a b z (dropPair w a b), next.Nodup ∧ next.toFinset = insert z R := by
  let r := dropPair w a b
  have hr : r.Nodup := List.Nodup.filter _ nd
  have mem (x : Wd m) : x ∈ r ↔ x ∈ R ∧ x ≠ a ∧ x ≠ b := by
    unfold r dropPair; rw [List.mem_filter]
    simp only [Bool.and_eq_true, bne_iff_ne]
    rw [← List.mem_toFinset, base, Finset.mem_insert, Finset.mem_insert]
    tauto
  have ar : a ∉ r := fun h => (mem a |>.mp h).2.1 rfl
  have br : b ∉ r := fun h => (mem b |>.mp h).2.2 rfl
  have zr : z ∉ r := fun h => fresh (base ▸ (by simp [(mem z |>.mp h).1]))
  have za : z ≠ a := fun e => fresh (by rw [base,e]; simp)
  have zb : z ≠ b := fun e => fresh (by rw [base,e]; simp)
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · refine ⟨z :: a :: b :: r, by simp [choicesW, r], by simp [hr, ar, br, zr, ne, za, zb], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: a :: r, by simp [choicesW, r], by simp [hr, ar, zr, za], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: b :: r, by simp [choicesW, r], by simp [hr, br, zr, zb], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind
  · refine ⟨z :: r, by simp [choicesW, r], by simp [hr, zr], ?_⟩
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, mem]
    grind

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem testComplete {p} {t : Wd (p+p)} (hp : partW t = ~~~0) (k : Nat)
    {d S} (l : LiveW t d S) (lim : d ≤ k) (w : List (Wd (p+p))) (nd : w.Nodup)
    (hw : w.toFinset = S) : testW t k w = true := by
  induction k generalizing d S w with
  | zero =>
    have e : d = 0 := by omega
    subst d
    cases l
    exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (hw ▸ (by simp)))
  | succ k ih =>
    have card := liveSize l
    rw [← hw, List.toFinset_card_of_nodup nd] at card
    have cov := covered hp (hw ▸ l)
    rw [testW, Bool.or_eq_true]
    cases l with
    | stop => exact .inl (List.contains_iff_mem.mpr (List.mem_toFinset.mp (hw ▸ (by simp))))
    | @step d a b z R ne fresh nz op tail =>
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true]
      refine ⟨⟨by omega, cov⟩, ?_⟩
      have step (a b : Wd (p+p)) (order : a.toNat < b.toNat) (base : w.toFinset = insert a (insert b R))
          (op : z ∈ mixes a b) : ∃ a ∈ w, ∃ b ∈ w, a.toNat < b.toNat ∧
          ∃ v ∈ mixes a b, (v != 0 && !w.contains v) = true ∧
          ∃ n ∈ choicesW a b v (dropPair w a b), n.length ≤ k+1 ∧ testW t k n = true := by
        have df : a ≠ b := by intro e; subst b; omega
        obtain ⟨n, hn, nn, en⟩ := pickChild w nd base df (hw ▸ fresh)
        have ch := liveSize tail
        rw [← en, List.toFinset_card_of_nodup nn] at ch
        refine ⟨a, List.mem_toFinset.mp (base ▸ (by simp)), b, List.mem_toFinset.mp (base ▸ (by simp)),
          order, z, op, ?_, n, hn, by omega, ih tail (by omega) n nn en⟩
        rw [Bool.and_eq_true, bne_iff_ne]
        exact ⟨nz, by simp [← List.mem_toFinset, hw, fresh]⟩
      by_cases order : a.toNat < b.toNat
      · simpa only [Bool.and_eq_true] using step a b order hw op
      · have rev : b.toNat < a.toNat := by
          have h : a.toNat ≠ b.toNat := fun eq => ne (BitVec.eq_of_toNat_eq eq)
          omega
        simpa only [Bool.and_eq_true] using step b a rev (hw.trans (Finset.insert_comm ..)) (swapMix a b z op)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem rejectedCore {p} (t : Wd (p+p)) (stock base : List (Wd (p+p))) (k : Nat)
    (nz : normW t ≠ 0) (hp : partW (normW t) = ~~~0) (nd : base.Nodup)
    (inc : pool stock ⊆ base.toFinset)
    (no : base.sublists.any (fun w => testW (normW t) k w) = false) :
    ∀ d, Walk t d stock → k < d := by
  intro d walk
  by_contra! h
  obtain ⟨c, hc, S, hs, path⟩ := liveW nz walk
  let w := base.filter (fun x => x ∈ S)
  have eq : w.toFinset = S := by
    ext x; simp only [w, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨List.mem_toFinset.mp (inc (hs hx)), hx⟩⟩
  have hpw := testComplete hp k path (by omega) w (List.Nodup.filter _ nd) eq
  have yes : base.sublists.any (fun w => testW (normW t) k w) = true :=
    List.any_eq_true.mpr ⟨w, List.mem_sublists.mpr (List.filter_sublist ..), hpw⟩
  rw [no] at yes
  contradiction

private def sameBank {m} (a b : List (Wd m)) :=
  a.all b.contains && b.all a.contains

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem bankEq {a b : List (Wd m)} (h : sameBank a b = true) : a.toFinset = b.toFinset := by
  simp only [sameBank, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  ext x
  simp only [List.mem_toFinset]
  exact ⟨h.1 x, h.2 x⟩

private def oneW {p} (t : Wd (p+p)) (k : Nat) (w : List (Wd (p+p)))
    (next : List (Wd (p+p)) → Bool) : Bool :=
  w.contains t || w.any (fun a => w.any (fun b => a.toNat < b.toNat &&
    let r := dropPair w a b
    (mixes a b).any (fun z => z != 0 && !w.contains z &&
      (choicesW a b z r).any (fun v => v.length ≤ k+1 && next v))))

private def Deny {p} (t : Wd (p+p)) (k : Nat) (w : List (Wd (p+p))) :=
  ∀ d ≤ k, ¬ LiveW t d w.toFinset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem barrierW {p} (t : Wd (p+p)) (hp : partW t = ~~~0) (k)
    (w : List (Wd (p+p))) (nd : w.Nodup) (kids : List (List (Wd (p+p))))
    (ok : oneW t k w (fun v => coverW v == ~~~0 && !(kids.any (sameBank v))) = false)
    (prev : ∀ b ∈ kids, Deny t k b) : Deny t (k+1) w := by
  intro d hd live
  have hit {q S} (l : LiveW t q S) (eq : w.toFinset = S) (lim : q ≤ k+1) :
      oneW t k w (fun v => coverW v == ~~~0 && !(kids.any (sameBank v))) = true := by
    rw [oneW, Bool.or_eq_true]
    cases l with
    | stop => exact .inl (List.contains_iff_mem.mpr (List.mem_toFinset.mp (eq ▸ (by simp))))
    | @step d a b z R ne fresh nz op tail =>
      right
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      have step (a b : Wd (p+p)) (ord : a.toNat < b.toNat) (he : w.toFinset = insert a (insert b R))
          (hop : z ∈ mixes a b) : ∃ a ∈ w, ∃ b ∈ w, a.toNat < b.toNat ∧
          ∃ v ∈ mixes a b, (v ≠ 0 ∧ v ∉ w) ∧ ∃ c ∈ choicesW a b v (dropPair w a b),
          c.length ≤ k+1 ∧ coverW c = ~~~0 ∧ kids.any (sameBank c) = false := by
        have df : a ≠ b := by intro e; subst b; omega
        obtain ⟨c, hc, nn, en⟩ := pickChild w nd he df (eq ▸ fresh)
        have ch := liveSize tail
        rw [← en, List.toFinset_card_of_nodup nn] at ch
        refine ⟨a, List.mem_toFinset.mp (he ▸ (by simp)), b, List.mem_toFinset.mp (he ▸ (by simp)),
          ord, z, hop, ⟨nz, fun h => fresh (eq ▸ List.mem_toFinset.mpr h)⟩,
          c, hc, by omega, covered hp (en ▸ tail), ?_⟩
        apply Bool.eq_false_iff.mpr
        intro yes
        obtain ⟨b, hb, same⟩ := List.any_eq_true.mp yes
        exact prev b hb d (by omega) ((bankEq same) ▸ (en ▸ tail))
      by_cases order : a.toNat < b.toNat
      · exact step a b order eq op
      · have rev : b.toNat < a.toNat := by
          have h : a.toNat ≠ b.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
          omega
        exact step b a rev (eq.trans (Finset.insert_comm ..)) (swapMix a b z op)
  have yes := hit live rfl hd
  rw [ok] at yes
  contradiction

private def Forced {m} (t : Wd m) (S : Finset (Wd m)) (p : Fin m) (a : Wd m) :=
  ∃ j : Fin m, ¬SameW p j t ∧ ∀ v ∈ S, v ≠ a → SameW p j v

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem sameIffNot {p j : Fin m} {a : Wd m} : SameW p j (~~~a) ↔ SameW p j a := by
  constructor
  · intro h; simpa only [BitVec.not_not] using sameNeg h
  · exact sameNeg

private def flipLit (s : Bool) (x : Wd m) := if s then ~~~x else x

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem flipSame {p j : Fin m} (s : Bool) (a : Wd m) :
    SameW p j (flipLit s a) ↔ SameW p j a := by
  cases s <;> simp [flipLit, sameIffNot]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem gateRoute (a b z : Wd m) (op : z ∈ mixes a b) (p n : Fin m) (diff : ¬SameW p n z) :
    (¬SameW p n a ∧ ∃ q ∈ [p,n], ∀ j, SameW q j a → SameW q j z) ∨
    (¬SameW p n b ∧ ∃ q ∈ [p,n], ∀ j, SameW q j b → SameW q j z) := by
  obtain ⟨i,j,eq⟩ : ∃ i j : Bool, z = normW (flipLit i a &&& flipLit j b) := by
    simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with h | h | h | h
    · exact ⟨false,false,h⟩
    · exact ⟨true,false,h⟩
    · exact ⟨false,true,h⟩
    · exact ⟨true,true,h⟩
  let u := flipLit i a
  let v := flipLit j b
  have ds : ¬SameW p n (u &&& v) := fun h => diff (eq ▸ sameNorm h)
  have left (q : Fin m) (h : u.getLsbD q = false) :
      ∀ r, SameW q r a → SameW q r z := by
    intro r hr
    have hv : u.getLsbD q = u.getLsbD r := (flipSame i a).mpr hr
    rw [eq]; apply sameNorm
    change SameW q r (u &&& v)
    simp only [SameW, BitVec.getLsbD_and, ← hv, h, Bool.false_and]
  have right (q : Fin m) (h : v.getLsbD q = false) :
      ∀ r, SameW q r b → SameW q r z := by
    intro r hr
    have hv : v.getLsbD q = v.getLsbD r := (flipSame j b).mpr hr
    rw [eq]; apply sameNorm
    change SameW q r (u &&& v)
    simp only [SameW, BitVec.getLsbD_and, ← hv, h, Bool.and_false]
  have zeroSide (x : Wd m) (e : ¬SameW p n x) : ∃ q ∈ [p,n], x.getLsbD q = false := by
    cases hp : x.getLsbD p with
    | false => exact ⟨p, by simp, hp⟩
    | true =>
      refine ⟨n, by simp, ?_⟩
      cases hn : x.getLsbD n with
      | false => rfl
      | true => exact False.elim (e (hp.trans hn.symm))
  by_cases ea : SameW p n u
  · have eb : ¬SameW p n v := fun h => ds (by
      unfold SameW at *; simp only [BitVec.getLsbD_and, ea,h])
    obtain ⟨q,hq,bq⟩ := zeroSide v eb
    exact .inr ⟨fun h => eb ((flipSame j b).mpr h), q, hq, right q bq⟩
  · obtain ⟨q,hq,aq⟩ := zeroSide u ea
    exact .inl ⟨fun h => ea ((flipSame i a).mpr h), q, hq, left q aq⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem treeRoute {t : Wd m} {d S} (l : LiveW t d S) (tight : S.card = d+1)
    (p n : Fin m) (diff : ¬SameW p n t) :
    ∃ x ∈ S, ¬SameW p n x ∧
      ∀ y ∈ S, Forced t S p y → Forced t S n y → y = x := by
  induction l with
  | stop => exact ⟨_, by simp, diff, fun y hy _ _ => by simpa using hy⟩
  | @step d a b z R ne fresh nz op tail ih =>
    let S := insert a (insert b R)
    let T := insert z R
    have zr : z ∉ R := fun h => fresh (by simp [h])
    have ct := liveSize tail
    rw [Finset.card_insert_of_notMem zr] at ct
    have ac := Finset.card_insert_le a (insert b R)
    have bc := Finset.card_insert_le b R
    have ar : a ∉ insert b R := by
      intro ha
      rw [Finset.insert_eq_of_mem ha] at tight
      omega
    have br : b ∉ R := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at tight
      rw [Finset.insert_eq_of_mem hb] at ac
      omega
    have tt : T.card = d+1 := by
      rw [Finset.card_insert_of_notMem ar, Finset.card_insert_of_notMem br] at tight
      dsimp [T]; rw [Finset.card_insert_of_notMem zr]; omega
    obtain ⟨v,hv,vd,key⟩ := ih tt
    have rem (x : Wd m) (hx : x ∈ R) (q : Fin m) (h : Forced t S q x) : Forced t T q x := by
      obtain ⟨j,hj,f⟩ := h
      refine ⟨j,hj,fun y hy yn => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · apply sameMix op
        · exact f a (by simp [S]) (fun e => ar (by simp [e,hx]))
        · exact f b (by simp [S]) (fun e => br (e ▸ hx))
      · exact f y (by simp [S,hy]) yn
    have arg (x : Wd m) (hx : x = a ∨ x = b) (q : Fin m) (h : Forced t S q x) : Forced t T q z := by
      obtain ⟨j,hj,f⟩ := h
      refine ⟨j,hj,fun y hy yn => ?_⟩
      have yr := (Finset.mem_insert.mp hy).resolve_left yn
      apply f y (by simp [S,yr])
      rcases hx with rfl | rfl
      · exact fun eq => ar (by simp [← eq,yr])
      · exact fun eq => br (eq ▸ yr)
    have lone (x y : Wd m) (e : x ≠ y) (hx : x ∈ S) (hy : y ∉ R)
        (f : ∃ q ∈ [p,n], ∀ j, SameW q j x → SameW q j z)
        (yp : Forced t S p y) (yn : Forced t S n y) : False := by
      obtain ⟨q,hq,ch⟩ := f
      have yy : Forced t S q y := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact yp
        · exact yn
      obtain ⟨j,hj,fs⟩ := yy
      apply hj (distinguishes tail q j ?_)
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact ch j (fs x hx e)
      · exact fs u (by simp [S,hu]) (fun h => hy (h ▸ hu))
    rcases Finset.mem_insert.mp hv with ve | vr
    · subst v
      rcases gateRoute a b z op p n vd with ⟨ad,f⟩ | ⟨bd,f⟩
      · refine ⟨a, by simp [S], ad, fun y hy hp hn => ?_⟩
        rcases Finset.mem_insert.mp hy with e | hy
        · exact e
        rcases Finset.mem_insert.mp hy with e | yr
        · subst y; exact False.elim (lone a b ne (by simp [S]) br f hp hn)
        · exact False.elim (zr ((key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)) ▸ yr))
      · refine ⟨b, by simp [S], bd, fun y hy hp hn => ?_⟩
        rcases Finset.mem_insert.mp hy with e | hy
        · subst y
          have an : a ∉ R := fun h => ar (by simp [h])
          exact False.elim (lone b a ne.symm (by simp [S]) an f hp hn)
        rcases Finset.mem_insert.mp hy with e | yr
        · exact e
        · exact False.elim (zr ((key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)) ▸ yr))
    · refine ⟨v, by simp [S,vr], vd, fun y hy hp hn => ?_⟩
      by_cases yr : y ∈ R
      · exact key y (by simp [yr]) (rem y yr p hp) (rem y yr n hn)
      · have casesY : y = a ∨ y = b :=
          (Finset.mem_insert.mp hy).imp_right fun h => (Finset.mem_insert.mp h).resolve_right yr
        have eq := key z (by simp) (arg y casesY p hp) (arg y casesY n hn)
        exact False.elim (zr (eq ▸ vr))

private def forceB {m} (t : Wd m) (w : List (Wd m)) (p j : Fin m) (v : Wd m) :=
  t.getLsbD p != t.getLsbD j && w.all (fun a =>
    a == v || a.getLsbD p == a.getLsbD j)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem forceB_ok {t : Wd m} {w : List (Wd m)} {p j : Fin m} {v}
    (h : forceB t w p j v = true) : Forced t w.toFinset p v := by
  simp only [forceB, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨j,h.1,fun v hv vn => (h.2 v (List.mem_toFinset.mp hv)).resolve_left vn⟩

private def treeTest {m} (hm : 0 < m) (t : Wd m) (w : List (Wd m)) (d c : Nat) :=
  let a := w.getD (c % 8) 0
  let b := w.getD (c / 8 % 8) 0
  let r (i : Nat) : Fin m := ⟨(c / 64 / m^i) % m, Nat.mod_lt _ hm⟩
  let p := r 0
  let n := r 1
  decide w.Nodup && (w.length == d+1) && (t.getLsbD p != t.getLsbD n) &&
    w.contains a && w.contains b && forceB t w p (r 2) a && forceB t w n (r 3) a &&
    ((a == b && a.getLsbD p == a.getLsbD n) ||
      (a != b && forceB t w p (r 4) b && forceB t w n (r 5) b))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem treeTest_ok {p} (hm : 0 < p+p) {t : Wd (p+p)} {w : List (Wd (p+p))} {d c}
    (h : treeTest hm t w d c = true) : Deny t d w := by
  simp only [treeTest, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨nd,len⟩,sep⟩,ha⟩,hb⟩,ap⟩,an⟩,h⟩ := h
  intro j hj l
  have size := liveSize l
  rw [List.toFinset_card_of_nodup nd, len] at size
  let r (i : Nat) : Fin (p+p) := ⟨(c / 64 / (p+p)^i) % (p+p), Nat.mod_lt _ hm⟩
  obtain ⟨x, _, diff, key⟩ := treeRoute l (by rw [List.toFinset_card_of_nodup nd,len]; omega) (r 0) (r 1) sep
  have ax := key _ (List.mem_toFinset.mpr ha) (forceB_ok ap) (forceB_ok an)
  rcases h with ⟨_, same⟩ | ⟨⟨ne,bp⟩,bn⟩
  · exact diff (ax ▸ same)
  · exact ne (ax.trans (key _ (List.mem_toFinset.mpr hb) (forceB_ok bp) (forceB_ok bn)).symm)

private def takeNext {p} (k : Nat) (z : Wd (p+p)) (r : List (Wd (p+p))) (cov : Wd p) :=
  if r.length ≤ k && (partW z ||| cov) == ~~~0 then [z :: r] else []

private def fastChoices {p} (k : Nat) (z a b : Wd (p+p)) (r : List (Wd (p+p))) (cov : Wd p) :=
  takeNext k z r cov ++ takeNext k z (a::r) (partW a ||| cov) ++
  takeNext k z (b::r) (partW b ||| cov) ++ takeNext k z (a::b::r) (partW a ||| (partW b ||| cov))

private def fastAvail {p} (k : Nat) (w : List (Wd (p+p))) :=
  w.flatMap fun a => w.flatMap fun b =>
    if a.toNat < b.toNat then
      let r := dropPair w a b
      let cov := coverW r
      (mixes a b).flatMap fun z =>
        if z != 0 && !w.contains z then fastChoices k z a b r cov else []
    else []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem take_mem {p} {k} (z : Wd (p+p)) (r : List (Wd (p+p)))
    (len : (z::r).length ≤ k+1) (cov : coverW (z::r) = ~~~0) :
    z::r ∈ takeNext k z r (coverW r) := by
  have hr : r.length ≤ k := by simpa using len
  change partW z ||| coverW r = ~~~0 at cov
  simp [takeNext,hr,cov]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fastAvail_mem {p} {k} {w : List (Wd (p+p))} {a b z v}
    (ha : a ∈ w) (hb : b ∈ w) (ord : a.toNat < b.toNat) (hz : z ∈ mixes a b)
    (fresh : (z != 0 && !w.contains z) = true) (next : v ∈ choicesW a b z (dropPair w a b))
    (len : v.length ≤ k+1) (cov : coverW v = ~~~0) : v ∈ fastAvail k w := by
  unfold fastAvail
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [ord,↓reduceIte]
  refine List.mem_flatMap.mpr ⟨z,hz,?_⟩
  simp only [fresh,↓reduceIte,fastChoices,List.mem_append]
  simp only [choicesW,List.mem_cons,List.not_mem_nil,or_false] at next
  rcases next with rfl | rfl | rfl | rfl
  · exact .inl (.inl (.inl (take_mem _ _ len cov)))
  · exact .inl (.inl (.inr (take_mem _ _ len cov)))
  · exact .inl (.inr (take_mem _ _ len cov))
  · exact .inr (take_mem _ _ len cov)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem clashDeny {p} (t : Wd (p+p)) (d : Nat) (w : List (Wd (p+p)))
    (a b : Fin (p+p)) (op : t.getLsbD a ≠ t.getLsbD b)
    (agree : w.all (fun v => v.getLsbD a == v.getLsbD b) = true) : Deny t d w := by
  intro j _ walk
  apply op
  exact distinguishes walk a b (fun v hv => beq_iff_eq.mp (List.all_eq_true.mp agree v (List.mem_toFinset.mp hv)))

private def clashB {m} (hm : 0 < m) (t : Wd m) (w : List (Wd m)) (c : Nat) :=
  let a := c % m
  let b := c / m % m
  (t.getLsbD a != t.getLsbD b) && w.all (fun v => v.getLsbD a == v.getLsbD b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem clashB_ok {p} (hm : 0 < p+p) {t : Wd (p+p)} {w : List (Wd (p+p))} {d c}
    (h : clashB hm t w c = true) : Deny t d w := by
  simp only [clashB, Bool.and_eq_true, bne_iff_ne] at h
  exact clashDeny _ _ _ ⟨_,Nat.mod_lt _ hm⟩ ⟨_,Nat.mod_lt _ hm⟩ h.1 h.2
private def immedEdges {p} (hm : 0 < p+p) (t : Wd (p+p)) (d : Nat)
    (old : Nat → List (Wd (p+p))) (n : Nat) : List Nat → List (List (Wd (p+p))) → Bool
  | [], [] => true
  | tag::ts, w::ws =>
    (if Nat.mod tag 2 = 1 then (if tag % 4 = 3 then clashB hm t w (tag/4) else treeTest hm t w d (tag/4))
     else tag/2 < n && sameBank w (old (tag/2))) && immedEdges hm t d old n ts ws
  | _,_ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem immedEdges_ok {p} {hm : 0 < p+p} {t : Wd (p+p)} {k old n}
    (prev : ∀ i < n, Deny t k (old i)) (es : List Nat) (cs : List (List (Wd (p+p))))
    (ok : immedEdges hm t k old n es cs = true) : ∀ c ∈ cs, Deny t k c := by
  induction es generalizing cs with
  | nil => cases cs <;> simp [immedEdges] at ok ⊢
  | cons i is ih =>
    cases cs with
    | nil => simp
    | cons w ws =>
      simp only [immedEdges,Bool.and_eq_true] at ok
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rcases ok with ⟨h,_⟩
        split at h
        · split at h
          · exact clashB_ok hm h
          · exact treeTest_ok hm h
        · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
          intro d hd l; exact prev (i/2) h.1 d hd ((bankEq h.2) ▸ l)
      · exact ih ws ok.2 c hc

private def fastOkay {p} (hm : 0 < p+p) (t : Wd (p+p)) (d : Nat)
    (old : Nat → List (Wd (p+p))) (n : Nat) (w : List (Wd (p+p))) (ts : List Nat) :=
  decide w.Nodup && !w.contains t && immedEdges hm t d old n ts (fastAvail d w)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem fastOkay_ok {p} (hm : 0 < p+p) (t : Wd (p+p)) (cut : partW t = ~~~0) (d)
    (old : Nat → List (Wd (p+p))) (size : Nat) (prev : ∀ i < size, Deny t d (old i))
    (w : List (Wd (p+p))) (links : List Nat) (ok : fastOkay hm t d old size w links = true) :
    Deny t (d+1) w := by
  simp only [fastOkay,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  apply barrierW t cut d w ok.1.1 (fastAvail d w) _ (immedEdges_ok prev links _ ok.2)
  apply Bool.eq_false_iff.mpr; intro hit
  simp only [oneW,ok.1.2,Bool.false_or,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Bool.not_eq_true'] at hit
  obtain ⟨a,ha,b,hb,ab,g,hg,⟨nz,fresh⟩,v,hv,len,cov,missing⟩ := hit
  have cond : (g != 0 && !w.contains g) = true := by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using And.intro nz fresh
  have mem := fastAvail_mem ha hb ab hg cond hv len cov
  have yes := List.any_eq_true.mpr ⟨v,mem,show sameBank v v = true by simp [sameBank,List.all_eq_true]⟩
  simp_all

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem packedRoot {p} (t : Wd (p+p)) (hp : partW (normW t) = ~~~0) (k)
    (stock base : List (Wd (p+p))) (inc : pool stock ⊆ base.toFinset)
    (nz : normW t ≠ 0) (no : Deny (normW t) k base)
    (check : base.sublists.all (fun w => coverW w != ~~~0 || sameBank w base) = true) :
    ∀ d, Walk t d stock → k < d := by
  intro d walk
  by_contra! h
  obtain ⟨j,hj,S,hs,path⟩ := liveW nz walk
  let w := base.filter (fun x => x ∈ S)
  have eq : w.toFinset = S := by
    ext x; simp only [w,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (inc (hs hx)),hx⟩⟩
  have ck := List.all_eq_true.mp check w (List.mem_sublists.mpr (List.filter_sublist ..))
  rw [Bool.or_eq_true,bne_iff_ne] at ck
  have se := bankEq (ck.resolve_left (not_not_intro (covered hp (eq ▸ path))))
  exact no j (by omega) (se ▸ (eq ▸ path))

private def goodBanks {m} (t : Wd m) (d : Nat) (ws : List (List (Wd m))) :=
  ∀ w ∈ ws, ∀ j ≤ d, ¬ LiveW t j w.toFinset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem goodNil {p} {t : Wd (p+p)} {d} : goodBanks t d [] := by
  intro w h
  simp at h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem goodCons {p} {t : Wd (p+p)} {d w ws}
    (h : Deny t d w) (hs : goodBanks t d ws) : goodBanks t d (w::ws) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact h
  · exact hs _ hu

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem compactStep {p} (hm : 0 < p+p) (t : Wd (p+p)) (cut : partW t = ~~~0)
    (d : Nat) (w : List (Wd (p+p))) (ws : List (List (Wd (p+p)))) (es : List Nat)
    (prev : goodBanks t d ws)
    (ok : fastOkay hm t d (fun i => ws.getD i []) ws.length w es = true) : Deny t (d+1) w := by
  apply fastOkay_ok hm t cut d _ ws.length _ w es ok
  intro i hi
  simpa only [Deny, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] using
    prev _ (List.getElem_mem hi)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem emptyDepth {p} (t : Wd (p+p)) (w : List (Wd (p+p))) (h : t ∉ w) : Deny t 0 w := by
  intro j lim l
  obtain rfl : j = 0 := by omega
  have hit {S : Finset (Wd (p+p))} (walk : LiveW t 0 S) : t ∈ S := by
    cases walk
    simp
  exact h (List.mem_toFinset.mp (hit l))

private def rawArg {m} (w : List (Wd m)) (g : Gate) (i : Nat) (fallback : Wd m) :=
  (g.inputs[i]?.map (fun j => w.getD j 0)).getD fallback

private def wideGate {m} (w : List (Wd m)) (g : Gate) : Wd m :=
  match g.op with
  | .and => rawArg w g 0 (~~~0) &&& rawArg w g 1 (~~~0)
  | .or => ~~~((~~~(rawArg w g 0 0)) &&& ~~~(rawArg w g 1 0))
  | .not => ~~~(rawArg w g 0 0)
  | _ => 0

private def wideAdd {m} (w : List (Wd m)) (g : Gate) := w ++ [wideGate w g]
private def laneW {m} (i : Fin m) (x : Wd m) := x.getLsbD i
private def boolAdd (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
private def costW (gs : List Gate) := (gs.filter fun g => !(g.op matches .not)).length

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem simW {m} (i : Fin m) (gs : List Gate) (w : List (Wd m))
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gs.foldl wideAdd w).map (laneW i) = gs.foldl boolAdd (w.map (laneW i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rcases fan g List.mem_cons_self with ⟨hop, len⟩
    change (g.op = GateOp.and ∨ g.op = .or ∨ g.op = .not) at hop
    simp only [List.foldl_cons]
    rw [ih _ (fun g hg => fan g (List.mem_cons_of_mem _ hg))]
    congr 1
    have rd (j : Nat) : (w.map (laneW i)).getD j false = laneW i (w.getD j 0) := by
      simpa [laneW] using List.getD_map w (0 : Wd m) (n := j) (laneW i)
    rcases g with ⟨o,ins⟩
    change ins.length ≤ 2 at len
    change o = .and ∨ o = .or ∨ o = .not at hop
    rcases ins with _ | ⟨a, _ | ⟨b, tail⟩⟩
    all_goals try (have et : tail = [] := List.length_eq_zero_iff.mp (by simpa [List.length_cons] using len); subst tail)
    all_goals rcases hop with rfl | rfl | rfl
    all_goals simp only [wideAdd, boolAdd, List.map_append, List.map_cons, List.map_nil,
      wideGate, rawArg, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, rd, laneW,
      BitVec.getLsbD_not, BitVec.getLsbD_and, decide_eq_true i.isLt, Bool.true_and,
      GateOp.eval, List.all_nil, List.all_cons, List.any_nil, List.any_cons, List.headD_cons,
      List.headD_nil, id_eq, Bool.and_true, Bool.or_false, Bool.not_and, Bool.not_not] <;> simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem bankArg {m} (w : List (Wd m)) (g : Gate) (i) (v : Wd m) (hv : HasW w v) :
    HasW w (rawArg w g i v) := by
  unfold rawArg
  cases g.inputs[i]? with
  | none => exact hv
  | some j =>
    by_cases h : j < w.length
    · exact oldW (by simp [List.getD_eq_getElem?_getD, h])
    · exact .inl (by simp [List.getD_eq_getElem?_getD, h])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem walkMap {m} {t : Wd m} {k S} (walk : Walk t k S) (T)
    (sub : ∀ x ∈ S, HasW T x) : Walk t k T := by
  induction walk generalizing T with
  | stop h => exact .stop (moveW sub h)
  | @step d S a b ha hb rest ih =>
    apply Walk.step (moveW sub ha) (moveW sub hb)
    apply ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact oldW List.mem_cons_self
    · exact moveW (fun _ hw => oldW (List.mem_cons_of_mem _ hw)) (sub x h)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem costWalk {m} (gs : List Gate) (o : Nat) (w : List (Wd m)) :
    Walk ((gs.foldl wideAdd w).getD o 0) (costW gs) w := by
  induction gs generalizing w with
  | nil =>
    apply Walk.stop
    by_cases h : o < w.length
    · exact oldW (by simpa [List.getD_eq_getElem?_getD, h] using List.getElem_mem (l := w) h)
    · exact .inl (by simp [List.getD_eq_getElem?_getD, h])
  | cons g gs ih =>
    have sub (T) (h : ∀ x ∈ w, HasW T x) (new : HasW T (wideGate w g)) :
        Walk (((g :: gs).foldl wideAdd w).getD o 0) (costW gs) T := by
      apply walkMap (ih (wideAdd w g))
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h x hx
      · simpa only [List.mem_singleton.mp hx] using new
    have inc (z) : ∀ x ∈ w, HasW (z::w) x := fun x hx => oldW (List.mem_cons_of_mem _ hx)
    have zero : HasW w 0 := .inl rfl
    have one : HasW w (~~~0) := .inr (.inl rfl)
    cases op : g.op with
    | and =>
      simp only [costW, List.filter_cons, op]
      exact .step (bankArg w g 0 _ one) (bankArg w g 1 _ one)
        (sub _ (inc _) (by unfold wideGate; rw [op]; exact oldW List.mem_cons_self))
    | or =>
      simp only [costW, List.filter_cons, op]
      exact .step (negW (bankArg w g 0 0 zero)) (negW (bankArg w g 1 0 zero))
        (sub _ (inc _) (by unfold wideGate; rw [op]; exact negW (oldW List.mem_cons_self)))
    | not =>
      simpa [costW, List.filter_cons, op] using
        sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact negW (bankArg w g 0 0 zero))
    | mod q =>
      simpa [costW, List.filter_cons, op] using
        padW (sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact zero))
    | maj =>
      simpa [costW, List.filter_cons, op] using
        padW (sub w (fun _ => oldW) (by unfold wideGate; rw [op]; exact zero))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem countNot (C : Circuit) (notGate : ∃ g ∈ C.gates, g.op = .not) :
    costW C.gates < C.size := by
  obtain ⟨g, hg, op⟩ := notGate
  exact List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [op]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem modelW {m} (t : Wd m) (cols : List (Wd m)) (rows : Fin m → Fin 8 → Bool)
    (f : (Fin 8 → Bool) → Bool) (hc : ∀ r, cols.map (laneW r) = List.ofFn (rows r))
    (ht : ∀ r, laneW r t = f (rows r)) (C : Circuit) (fan : FanInTwo C)
    (correct : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = f x) : Walk t (costW C.gates) cols := by
  have eq : (C.gates.foldl wideAdd cols).getD C.output 0 = t := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin m := ⟨i,hi⟩
    have h := congrArg (fun w : List Bool => w.getD C.output false) (simW r C.gates cols fan)
    have get := List.getD_map (C.gates.foldl wideAdd cols) (0 : Wd m) (n := C.output) (laneW r)
    change laneW r ((C.gates.foldl wideAdd cols).getD C.output 0) = laneW r t
    rw [hc r] at h
    have hz : laneW r 0 = false := Nat.zero_testBit _
    rw [hz] at get
    exact get.symm.trans (h.trans ((correct (rows r)).trans (ht r).symm))
  rw [← eq]
  exact costWalk C.gates C.output cols

private def gs : List Gate := [⟨.or, [0,7]⟩, ⟨.or, [5,6]⟩, ⟨.or, [1,2]⟩, ⟨.or, [6,7]⟩, ⟨.or, [9,7]⟩, ⟨.and, [4,8]⟩, ⟨.and, [0,9]⟩, ⟨.and, [10,12]⟩, ⟨.and, [3,11]⟩, ⟨.or, [13,14]⟩, ⟨.or, [15,16]⟩, ⟨.or, [17,18]⟩]
private def edges : List Nat := [0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7]
private def hcsTarget (x : Fin 8 → Bool) : Bool := decide (∃ i < edges.length / 2,
  (List.ofFn x).getD (edges.getD (2*i) 0) false = true ∧
  (List.ofFn x).getD (edges.getD (2*i+1) 0) false = true)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem upperBasis : ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  intro g h
  simp only [gs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem upperEval : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs,19⟩ (List.ofFn x) = hcsTarget x := by
  decide +kernel

private abbrev CoreWord := Wd (131+131)

private def tCore : CoreWord := BitVec.ofNat 262 0x7ffffffffffffffffffffffffffffffff

private def rawCore : List CoreWord := [BitVec.ofNat 262 0x101096600014901295555bab76dfbbf8430312cc1106932673ff,BitVec.ofNat 262 0x518500498c498c6666dcdbb6dddb88404a30f229b1cdb9ccc,BitVec.ofNat 262 0x4861d04461e071f07878ef1dc76eed10898c3f0cce3e0e3e0f0,BitVec.ofNat 262 0x210607400787e007e002aff0fe1f87f0fe30e0fc00f0fc00fc00ff,BitVec.ofNat 262 0x3e07e80007f80003652807ff001ff8ff1fc0ff0000ff0000ffff00,BitVec.ofNat 262 0x3fe8000003b96128000007ffffe000ffe7ff000000ffffff000000,BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffff0007ffffffff000000000000]

private def cGoal := normW tCore

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem cutRows : partW cGoal = ~~~0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem widthPos : 0 < 131+131 := by decide

private def u0 : CoreWord := BitVec.ofNat 262 0x550aa1687b0f8000010001004002400ff

private def u1 : CoreWord := BitVec.ofNat 262 0x55b0016d8bb1840030000110000267300

private def u2 : CoreWord := BitVec.ofNat 262 0x55bab6000bbe043000000110693000000

private def u3 : CoreWord := BitVec.ofNat 262 0x66d001b68dd1880040000220000db9c00

private def u4 : CoreWord := BitVec.ofNat 262 0x66dcda000dda084000000229b1c000000

private def u5 : CoreWord := BitVec.ofNat 262 0x66dcdbb6d00008404a30f000000000000

private def u6 : CoreWord := BitVec.ofNat 262 0x77f001ff8ff18c0070000330000ffff00

private def u7 : CoreWord := BitVec.ofNat 262 0x78ef1c000eec108000000cce3e0000000

private def u8 : CoreWord := BitVec.ofNat 262 0x78ef1dc7600010898c3f0000000000000

private def u9 : CoreWord := BitVec.ofNat 262 0x78ef1dc76eec10898c3f0cce3e0000000

private def u10 : CoreWord := BitVec.ofNat 262 0x7f0fe1f87000630e0fc00000000000000

private def u11 : CoreWord := BitVec.ofNat 262 0x7f0fe1f87b0fe30e0fc001004002400ff

private def u12 : CoreWord := BitVec.ofNat 262 0x10400010801084444989324d99b80000020c0002100210cc

private def u13 : CoreWord := BitVec.ofNat 262 0x14000014001205050aa15456aad0000002c00002802260f0

private def u14 : CoreWord := BitVec.ofNat 262 0x144000149012955000000000bbf8000000001106932673ff

private def u15 : CoreWord := BitVec.ofNat 262 0x18500018c018c4400d01a0680d008404030f02031c039c00

private def u16 : CoreWord := BitVec.ofNat 262 0x100500080c080c060610c230911288404200f22181c181c0c

private def u17 : CoreWord := BitVec.ofNat 262 0x100500080c080c0666d0c3b69dd388404200f22181cdb9c0c

private def u18 : CoreWord := BitVec.ofNat 262 0x418000418041806060cc19864cc9000008300008300c380c0

private def u19 : CoreWord := BitVec.ofNat 262 0x5000004800480022660cc1b05d0b80000a000209800d800cc

private def u20 : CoreWord := BitVec.ofNat 262 0x508100488448842222444892044008404a10322990cd98c00

private def u21 : CoreWord := BitVec.ofNat 262 0x508100488448842266dcdbb6d44008404a30f22990cd98c00

private def u22 : CoreWord := BitVec.ofNat 262 0x508500488c488c262654cab2955288404a10f22991cd99c0c

private def u23 : CoreWord := BitVec.ofNat 262 0x518500498c498c66000000000ddb800000000229b1cdb9ccc

private def u24 : CoreWord := BitVec.ofNat 262 0x518500498c498c66000001b6d00180004a30f000000db9ccc

private def u25 : CoreWord := BitVec.ofNat 262 0x518500498c498c66000cda00500a00400a30f009b1c0000cc

private def u26 : CoreWord := BitVec.ofNat 262 0x518500498c498c6600d01a068ddb88404030f229b1cdb9ccc

private def u27 : CoreWord := BitVec.ofNat 262 0x518500498c498c660610c2309ddb88404200f229b1cdb9ccc

private def u28 : CoreWord := BitVec.ofNat 262 0x518500498c498c660610c3b6d11388404a30f22181cdb9ccc

private def u29 : CoreWord := BitVec.ofNat 262 0x518500498c498c66224449b6d44188404a30f22990cdb9ccc

private def u30 : CoreWord := BitVec.ofNat 262 0x518500498c498c66224cda92544a08404a30f229b1cd98ccc

private def u31 : CoreWord := BitVec.ofNat 262 0x518500498c498c6622d45a9684d008404a30f229b1cdb9c00

private def u32 : CoreWord := BitVec.ofNat 262 0x518500498c498c6666dcdbb6dddb88404a30f229b1cdb9ccc

private def u33 : CoreWord := BitVec.ofNat 262 0x518500498c498c6677defbfeffdf88404b30f329f1cff9cff

private def u34 : CoreWord := BitVec.ofNat 262 0x518500498c498c6677fcdbffdffb8c407a30f339b1cffffcc

private def u35 : CoreWord := BitVec.ofNat 262 0x518500498c498c6677feffb6dfff8c704a30f339f9fdb9ccc

private def u36 : CoreWord := BitVec.ofNat 262 0x518500498c498c667effdfb6dfff98c04a30feefbfcdb9ccc

private def u37 : CoreWord := BitVec.ofNat 262 0x518500498c498c667effdff7fddb98c9ce3ff229b1cdb9ccc

private def u38 : CoreWord := BitVec.ofNat 262 0x518500498c498c667effdff7ffff98c9ce3ffeefbfcdb9ccc

private def u39 : CoreWord := BitVec.ofNat 262 0x518500498c498c667fdffbfefddbeb4e4ff0f229b1cdb9ccc

private def u40 : CoreWord := BitVec.ofNat 262 0x51c50049cc49ac7676fedff7ffff88404a3cf229b9cfbfcfc

private def u41 : CoreWord := BitVec.ofNat 262 0x51c50049cd49ad7766dcdbb6dfff88404a30f339f9fffffff

private def u42 : CoreWord := BitVec.ofNat 262 0x61d00061e041a078000f1c00600c00800c3f000e3e00000f0

private def u43 : CoreWord := BitVec.ofNat 262 0x71d50069ec49ac7e66dfdfb6fddf88c04e3ff22fbfcdb9cfc

private def u44 : CoreWord := BitVec.ofNat 262 0x801d00401e001f05000e01c0700e01081803f00c03e003e000

private def u45 : CoreWord := BitVec.ofNat 262 0x801d00401e001f05078ef1c070eec1081803f0cce3e003e000

private def u46 : CoreWord := BitVec.ofNat 262 0x406000406000700028780f01c06e0d00080c000c0e000e000f0

private def u47 : CoreWord := BitVec.ofNat 262 0x48000044000030500078e001c70ee1100980000cc0000e3e000

private def u48 : CoreWord := BitVec.ofNat 262 0x4820504420603070181823044122241089840f0cc60e0206030

private def u49 : CoreWord := BitVec.ofNat 262 0x48205044206030701878e305c72ee51089840f0cc60e0e3e030

private def u50 : CoreWord := BitVec.ofNat 262 0x48205044206030701878ef1c412eec1089840f0cce3e0206030

private def u51 : CoreWord := BitVec.ofNat 262 0x48205044206030701878ef1dc7622410898c3f0cc60e0206030

private def u52 : CoreWord := BitVec.ofNat 262 0x48215044216031705858ab15456aad1089842f0cc62e02260f0

private def u53 : CoreWord := BitVec.ofNat 262 0x4821d04421e031f05818e31c4722e41089843f0cc63e023e030

private def u54 : CoreWord := BitVec.ofNat 262 0x486050446060707038782f05c16e2d10898c0f0cce0e0e060f0

private def u55 : CoreWord := BitVec.ofNat 262 0x4860904460a070d02828450882044010898c130cce160c18000

private def u56 : CoreWord := BitVec.ofNat 262 0x4860904460a070d02878ef1dc7644010898c3f0cce160c18000

private def u57 : CoreWord := BitVec.ofNat 262 0x4860d04460e070f03838670cc3266410898c1f0cce1e0e1e030

private def u58 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078000000000eed000000000cce3e0e3e0f0

private def u59 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078000001c7600100098c3f0000000e3e0f0

private def u60 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f07800e01c070eed1081803f0cce3e0e3e0f0

private def u61 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078182304412eed1089840f0cce3e0e3e0f0

private def u62 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078182305c7622510898c3f0cc60e0e3e0f0

private def u63 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078182f1c41622c10898c3f0cce3e02060f0

private def u64 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078284509c7644110898c3f0cce160e3e0f0

private def u65 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f078284f1c82644c10898c3f0cce3e0c180f0

private def u66 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f07828e51c8704e010898c3f0cce3e0c3e000

private def u67 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f07878ef1dc76eed10898c3f0cce3e0e3e0f0

private def u68 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787defbdef7fef90898d3f0dce7e0e7e0ff

private def u69 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787dff1defeffd9489bc3f0dde3e0e7f3f0

private def u70 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787dffbfc76fff14b98c3f0dde7f3e3e0f0

private def u71 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787eff1df7effd9889cc3f0eee3e0fbfcf0

private def u72 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787effdfc76fff18c98c3f0eefbfce3e0f0

private def u73 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787effdff7feed18c9ce3ffcce3e0e3e0f0

private def u74 : CoreWord := BitVec.ofNat 262 0x4861d04461e071f0787feffdff7eed738f8fff0cce3e0e3e0f0

private def u75 : CoreWord := BitVec.ofNat 262 0x4861d44461e871f87c7cff9fe7ffff90898c3fccce3f0e3f0fc

private def u76 : CoreWord := BitVec.ofNat 262 0x4861d44461e971f97d78ef1dc76fff90898c3f0dde7f3e7f3ff

private def u77 : CoreWord := BitVec.ofNat 262 0x4861d54461ec71fc7c78ff1fc7eefd18c9cc3ffcee3fce3fcf0

private def u78 : CoreWord := BitVec.ofNat 262 0x4871d04469e079f07a7eefddf77fef90898e3f0ecfbe0fbe0fc

private def u79 : CoreWord := BitVec.ofNat 262 0x4871d14469e479f47a7aef5dd76eed18c9ce3f3eefbecfbecf0

private def u80 : CoreWord := BitVec.ofNat 262 0x4871d54469ec79fc7e78ef1dc76fff90898c3f0eefbfcfbfcfc

private def u81 : CoreWord := BitVec.ofNat 262 0x4871d54469ec79fc7e78ef1df7feed9089ce3ffcce3e0fbfcfc

private def u82 : CoreWord := BitVec.ofNat 262 0x4871d54469ec79fc7e78efdfc77eef10c98e3ffccfbfce3e0fc

private def u83 : CoreWord := BitVec.ofNat 262 0x4871d54469ec79fc7e7effdff7ffff98c9ce3ffeefbfcfbfcfc

private def u84 : CoreWord := BitVec.ofNat 262 0x6074004068007e002a800001f87001800e0fc00000000fc00ff

private def u85 : CoreWord := BitVec.ofNat 262 0x6074004068007e002aff0fe1f87001e30e0fc00000000fc00ff

private def u86 : CoreWord := BitVec.ofNat 262 0x6875d04469e07ff07af8ef1dff7eed908f8fff0cce3e0ffe0ff

private def u87 : CoreWord := BitVec.ofNat 262 0x7e8000440000365280000001ff8001800ff0000000000ffff00

private def u88 : CoreWord := BitVec.ofNat 262 0x7e800044000036528055b001ff8bb1840ff0000110000ffff00

private def u89 : CoreWord := BitVec.ofNat 262 0x7e800044000036528066d001ff8dd1880ff0000220000ffff00

private def u90 : CoreWord := BitVec.ofNat 262 0x7e800044000036528078e001ff8ee1900ff0000cc0000ffff00

private def u91 : CoreWord := BitVec.ofNat 262 0x101082200000000000055bab76df0000430312cc000000000000

private def u92 : CoreWord := BitVec.ofNat 262 0x10108260000090009050510a228911284303100c11041304130f

private def u93 : CoreWord := BitVec.ofNat 262 0x10108620000410021111122244922240430310c0110483246333

private def u94 : CoreWord := BitVec.ofNat 262 0x1010862000041002111552aa5697b2f8430310c01104832463ff

private def u95 : CoreWord := BitVec.ofNat 262 0x10109660001490129550000016df0018000312cc0000002673ff

private def u96 : CoreWord := BitVec.ofNat 262 0x1010966000149012955000ab600700e0030012cc0006930000ff

private def u97 : CoreWord := BitVec.ofNat 262 0x101096600014901295500b0160580b00430302cc010293027300

private def u98 : CoreWord := BitVec.ofNat 262 0x101096600014901295500b016058bbf8430302cc1106932673ff

private def u99 : CoreWord := BitVec.ofNat 262 0x10109660001490129550510a2289bbf84303100c1106932673ff

private def u100 : CoreWord := BitVec.ofNat 262 0x10109660001490129550510a36df1138430312cc1104132673ff

private def u101 : CoreWord := BitVec.ofNat 262 0x1010966000149012955112224492bbf8430310c01106932673ff

private def u102 : CoreWord := BitVec.ofNat 262 0x10109660001490129551122256df2258430312cc1104832673ff

private def u103 : CoreWord := BitVec.ofNat 262 0x1010966000149012955112ab649722e0430312cc1106932463ff

private def u104 : CoreWord := BitVec.ofNat 262 0x101096600014901295555bab76dfbbf8430312cc1106932673ff

private def u105 : CoreWord := BitVec.ofNat 262 0x101096600014901295577fab7ffffff8c30712cc330693ffffff

private def u106 : CoreWord := BitVec.ofNat 262 0x101096600014901295577feff6dffff8c70312cc339f9f2673ff

private def u107 : CoreWord := BitVec.ofNat 262 0x101096600014901295577fefffffbbf8c707b3cf1106932673ff

private def u108 : CoreWord := BitVec.ofNat 262 0x10109660001490129557dffbf6dffff94b0312ccdde7f32673ff

private def u109 : CoreWord := BitVec.ofNat 262 0x10109660001490129557dffbfeffbbf94b9bd3fc1106932673ff

private def u110 : CoreWord := BitVec.ofNat 262 0x10109660001490129557fbff7fdfbbfe73e3fecc1106932673ff

private def u111 : CoreWord := BitVec.ofNat 262 0x10109e70001cd01ad5555fabf6ffbff8c70713cf13079f27ffff

private def u112 : CoreWord := BitVec.ofNat 262 0x10159e70049cd49ad77000efe00700e00700b3cf009f9f0000ff

private def u113 : CoreWord := BitVec.ofNat 262 0x10159e70049cd49ad7777feffffffff8c707b3cf339f9fffffff

private def u114 : CoreWord := BitVec.ofNat 262 0x1178a2a800000000000000001fff000000ffffff000000000000

private def u115 : CoreWord := BitVec.ofNat 262 0x1178a2a8000000000007f0fe1fff000630ffffff000000000000

private def u116 : CoreWord := BitVec.ofNat 262 0x14969f64461e971f97d7dffbfefffff94b9bd3fcdde7f3e7f3ff

private def u117 : CoreWord := BitVec.ofNat 262 0xf810a2a800000000000000ffe00700003f00ffff000000000000

private def u118 : CoreWord := BitVec.ofNat 262 0x10007400007e0048002a800fe000700e03000fc0000fc000000ff

private def u119 : CoreWord := BitVec.ofNat 262 0x10007400007e0048002aff0fe1f8700e630e0fc0000fc000000ff

private def u120 : CoreWord := BitVec.ofNat 262 0x1e800000001612800000000ffe00000e03f00000000ffff000000

private def u121 : CoreWord := BitVec.ofNat 262 0x1e80000000161280000078effe000eee13f000000ccffff000000

private def u122 : CoreWord := BitVec.ofNat 262 0x1e01680000000000000007ff001ff80007c0ff0000000000000000

private def u123 : CoreWord := BitVec.ofNat 262 0x1e01e800007800000528000f0000780f01c01f00000f000003ff00

private def u124 : CoreWord := BitVec.ofNat 262 0x1e01e800007800000528066f001b78df19c01f00002f0000dbff00

private def u125 : CoreWord := BitVec.ofNat 262 0x1e07e80004400003652807ff001ff8001fc0ff0000000000ffff00

private def u126 : CoreWord := BitVec.ofNat 262 0x1e07e800047800036528000f001ff80f19c0ff00000f0000ffff00

private def u127 : CoreWord := BitVec.ofNat 262 0x1ee8000000000000000007ffffe0000007ff000000000000000000

private def u128 : CoreWord := BitVec.ofNat 262 0x1ee80000003801280000000f01e0000f01cf0000000f03ff000000

private def u129 : CoreWord := BitVec.ofNat 262 0x1ee9682088000000000002a45489200007bcfced33000000000000

private def u130 : CoreWord := BitVec.ofNat 262 0x1ef978a2a80000000000000f01e0780001cf1f03ff000000000000

private def u131 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000000710e23890006f7673c0f000000000000

private def u132 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000000710e3fff0006f7ffffff000000000000

private def u133 : CoreWord := BitVec.ofNat 262 0x1ef978a2a80000000000019232449200077bfb5cf0000000000000

private def u134 : CoreWord := BitVec.ofNat 262 0x1ef978a2a800000000000192325fff00077bffffff000000000000

private def u135 : CoreWord := BitVec.ofNat 262 0x1ef978a2a800000000000192ffe49700077ffbffff000000000000

private def u136 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000002a4549fff0007bcffffff000000000000

private def u137 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000002a4ffe9270007bffcffff000000000000

private def u138 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000002af55e9780007ffffefff000000000000

private def u139 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffff0007ffffffff000000000000

private def u140 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffb0ffffffffff1004002400ff

private def u141 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffbb1fffffffff110000267300

private def u142 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffbbe7ffffffff110693000000

private def u143 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffdd1fffffffff220000db9c00

private def u144 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffdda7ffffffff229b1c000000

private def u145 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8000000000007ffffffffeec7ffffffffcce3e0000000

private def u146 : CoreWord := BitVec.ofNat 262 0x1ef978a2a8380128000007ffffffff0f07ffffffff0f03ff000000

private def u147 : CoreWord := BitVec.ofNat 262 0x1ef978b6e80014901295500f01e0780b01cf1f03ff010293027300

private def u148 : CoreWord := BitVec.ofNat 262 0x1ef978b6e8001490129557ffffffffbbffffffffff1106932673ff

private def u149 : CoreWord := BitVec.ofNat 262 0x1ef97dbaf80498c498c667ffffffffddbfffffffff229b1cdb9ccc

private def u150 : CoreWord := BitVec.ofNat 262 0x1efdfebfac461e071f0787ffffffffeed7ffffffffcce3e0e3e0f0

private def u151 : CoreWord := BitVec.ofNat 262 0x2006000007800003600007f0001f80f01e00e00000f00000fc0000

private def u152 : CoreWord := BitVec.ofNat 262 0x2006800007f8000365280000000000ff1800000000ff0000ffff00

private def u153 : CoreWord := BitVec.ofNat 262 0x2006800007f800036528055b0016d8ff1840030000ff0000ffff00

private def u154 : CoreWord := BitVec.ofNat 262 0x2007e80007c00003652807f0001ff8f01e00ff0000f00000ffff00

private def u155 : CoreWord := BitVec.ofNat 262 0x2007e80007f8000365280000001ff8ff1800ff0000ff0000ffff00

private def u156 : CoreWord := BitVec.ofNat 262 0x2100000003816000000007f0fe0000f0e630000000f0fc00000000

private def u157 : CoreWord := BitVec.ofNat 262 0x2100000003b9612800000000000000ffe000000000ffffff000000

private def u158 : CoreWord := BitVec.ofNat 262 0x2100000003b961280000055bab6000ffe043000000ffffff000000

private def u159 : CoreWord := BitVec.ofNat 262 0x210201400381e000e00028700e0381102e30603c00301c001c000f

private def u160 : CoreWord := BitVec.ofNat 262 0x210201400381e000e0002d70ae1787b0fe30603c00301c003c00ff

private def u161 : CoreWord := BitVec.ofNat 262 0x210207400387e004e002a870fe038710ee3060fc0030fc001c00ff

private def u162 : CoreWord := BitVec.ofNat 262 0x210602400783600360008990320482204630e05c00d06400240033

private def u163 : CoreWord := BitVec.ofNat 262 0x210602400783600360008dd0ba1687b0fe30e05c00d064002400ff

private def u164 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a800000000f0f800000000f0fc00fc00ff

private def u165 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a8700e0381f0fe30603c00f0fc00fc00ff

private def u166 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a8700e1f87103e30e0fc00301c00fc00ff

private def u167 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a990320482f0fe30e05c00f0fc00fc00ff

private def u168 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a990321f87205e30e0fc00d06400fc00ff

private def u169 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002a990fe048720e630e0fc00d0fc002400ff

private def u170 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002aaa0540900400630e0ec00e0f800d80000

private def u171 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002aaa0541f87401e30e0fc00e0f800fc00ff

private def u172 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002aaa0fe090740e630e0fc00e0fc00d800ff

private def u173 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002aff0fe1f87f0fe30e0fc00f0fc00fc00ff

private def u174 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affbfe1fdffbfe70e3fc00f1fc00fe73ff

private def u175 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affbff7f87fbfe73e0fc00f1fe93fc00ff

private def u176 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affdfe1feffdfeb0e4fc00f2fc00ff9cff

private def u177 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affdffbf87fdfeb4e0fc00f2ff1cfc00ff

private def u178 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affdffbfeff0feb4e4ff0ff0fc00fc00ff

private def u179 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affeffdf87feff38e0fc00fcffe0fc00ff

private def u180 : CoreWord := BitVec.ofNat 262 0x210607400787e007e002affeffdff7f0ff38f8fff0f0fc00fc00ff

private def u181 : CoreWord := BitVec.ofNat 262 0x2106074007bfe12fe002aff0fe1f87fffe30e0fc00fffffffc00ff

private def u182 : CoreWord := BitVec.ofNat 262 0x210607481787e847e842aff4fe9fa7f4feb4e4fd03f2fd0cfd8cff

private def u183 : CoreWord := BitVec.ofNat 262 0x210607585787f8c7f8c6effdffbfeffdfeb4e4ff0ff2ff1cff9cff

private def u184 : CoreWord := BitVec.ofNat 262 0x2106874007c7e007e502affefe1ff7feff30f8fc00fcfc00ffe0ff

private def u185 : CoreWord := BitVec.ofNat 262 0x2106874007ffe007e52aaff0fe1f87fffe30e0fc00fffc00ffffff

private def u186 : CoreWord := BitVec.ofNat 262 0x2106874907c7ea07ed02aff4fe9fa7f4ff38f8fd30fcfd60fd80ff

private def u187 : CoreWord := BitVec.ofNat 262 0x2106875d07c7fe07ff07affeffdff7feff38f8fff0fcffe0ffe0ff

private def u188 : CoreWord := BitVec.ofNat 262 0x211617d66787f497f297fffbff7fdffbfe73e3feccf1fe93fe73ff

private def u189 : CoreWord := BitVec.ofNat 262 0x21e8000003b9612800000000ffe000ffe03f000000ffffff000000

private def u190 : CoreWord := BitVec.ofNat 262 0x3e00000003b80000000007ff000000ff07c0000000ff0000000000

private def u191 : CoreWord := BitVec.ofNat 262 0x3e03680003b8000060280071000388110ec06700003300001c1f00

private def u192 : CoreWord := BitVec.ofNat 262 0x3e07e80007f800036528000f000078ff19c01f0000ff0000ffff00

private def u193 : CoreWord := BitVec.ofNat 262 0x3e07e80007f8000365280071000388ff1ec0670000ff0000ffff00

private def u194 : CoreWord := BitVec.ofNat 262 0x3e07e80007f8000365280071001ff8111ec0ff0000330000ffff00

private def u195 : CoreWord := BitVec.ofNat 262 0x3e07e80007f8000365280192000490220740fb0000dd0000246300

private def u196 : CoreWord := BitVec.ofNat 262 0x3e07e80007f8000365280192000490ff1f40fb0000ff0000ffff00

private def u197 : CoreWord := BitVec.ofNat 262 0x3e07e80007f8000365280192001ff8221f40ff0000dd0000ffff00

private def u198 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652802a4000920440780fc0000ee0000d98c00

private def u199 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652802a4001ff8441f80ff0000ee0000ffff00

private def u200 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652802af0009784f07c0ff0000ef0000dbff00

private def u201 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807ff001ff8ff1fc0ff0000ff0000ffff00

private def u202 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807ffaa1fffffffc0ff1000ff0400ffffff

private def u203 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807ffab7ff8ffffc3ff0000ff0693ffff00

private def u204 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807ffcdbff8ffbfc4ff0000ff9b1cffff00

private def u205 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807ffcdbffdff1fc4ffa30fff0000ffff00

private def u206 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807fff1dff8ffdfc8ff0000ffe3e0ffff00

private def u207 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807fff1dffeff1fc8ffc3f0ff0000ffff00

private def u208 : CoreWord := BitVec.ofNat 262 0x3e07e80007f80003652807fffe1fffff1ff0fffc00ff0000ffff00

private def u209 : CoreWord := BitVec.ofNat 262 0x3e07ed1857fc98c7fdee67ffcdbffdffbfc4ffa30fff9b1cffffcc

private def u210 : CoreWord := BitVec.ofNat 262 0x3e07ee1d07fe1e077f2f87fff1dffeffdfc8ffc3f0ffe3e0fffff0

private def u211 : CoreWord := BitVec.ofNat 262 0x3e17f89667f8149377bd57ffab7fffffffc3ff12ccff0693ffffff

private def u212 : CoreWord := BitVec.ofNat 262 0x3eefe80007f80003652807fffffff8ff1fffff0000ff0000ffff00

private def u213 : CoreWord := BitVec.ofNat 262 0x3eefe80007f8012b652807ff01fff8ff1fcfff0000ff03ffffff00

private def u214 : CoreWord := BitVec.ofNat 262 0x3eefe8208ff80003652807ff549ff8ff1ffcffed33ff0000ffff00

private def u215 : CoreWord := BitVec.ofNat 262 0x3efff8a2aff80003652807ffffffffff1fffffffffff0000ffff00

private def u216 : CoreWord := BitVec.ofNat 262 0x3f07e80007f96003652807fffe1ff8fffff0ff0000fffc00ffff00

private def u217 : CoreWord := BitVec.ofNat 262 0x3f07e80007f9612b652807ff001ff8ffffc0ff0000ffffffffff00

private def u218 : CoreWord := BitVec.ofNat 262 0x3f07ea4007fb600365288fff321ffaff5ff0ff5c00ff6400ffff33

private def u219 : CoreWord := BitVec.ofNat 262 0x3f07ef4007ffe007e52aaffffe1ffffffff0fffc00fffc00ffffff

private def u220 : CoreWord := BitVec.ofNat 262 0x3fe8000003b961280000000f01e000ffe1cf000000ffffff000000

private def u221 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000000710e20001126f7000000331c1f000000

private def u222 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000000710e2000ffe6f7000000ffffff000000

private def u223 : CoreWord := BitVec.ofNat 262 0x3fe8000003b961280000019232400022477b000000dd64e3000000

private def u224 : CoreWord := BitVec.ofNat 262 0x3fe8000003b9612800000192324000ffe77b000000ffffff000000

private def u225 : CoreWord := BitVec.ofNat 262 0x3fe8000003b9612800000192ffe00022e77f000000ddffff000000

private def u226 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000002a45480004407bc000000eef96c000000

private def u227 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000002a4ffe00044e7bf000000eeffff000000

private def u228 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000002af55e0004f07ff000000effbff000000

private def u229 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007ffffe000ffe7ff000000ffffff000000

private def u230 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffff687ffffff001000ffffff2400ff

private def u231 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffff6d8ffffff030000ffffff267300

private def u232 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffffb68ffffff040000ffffffdb9c00

private def u233 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffffb6dffe7ff04a30fffffff000000

private def u234 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffffc76ffe7ff98c3f0ffffff000000

private def u235 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007ffffff87ffe7ffe0fc00ffffff000000

private def u236 : CoreWord := BitVec.ofNat 262 0x3fe8000003b96128000007fffffff8ffffff070000ffffffffff00

private def u237 : CoreWord := BitVec.ofNat 262 0x3fe8051853bdf9ec98c667fffffb6dffffff04a30fffffffdb9ccc

private def u238 : CoreWord := BitVec.ofNat 262 0x3fe9680003b96128000007fffffff8ffe7ffff0000ffffff000000

private def u239 : CoreWord := BitVec.ofNat 262 0x3fe968208bb96128000007ffffe920ffe7fffced33ffffff000000

private def u240 : CoreWord := BitVec.ofNat 262 0x3feb680003b96128602807ffffe388ffefff670000ffffff1c1f00

private def u241 : CoreWord := BitVec.ofNat 262 0x3fec861d07ff7f2f1f0787fffffc76fff7ff98c3f0ffffffe3e0f0

private def u242 : CoreWord := BitVec.ofNat 262 0x3fee074007bfe12fe002afffffff87ffffffe0fc00fffffffc00ff

private def u243 : CoreWord := BitVec.ofNat 262 0x3fefe80007f9612b652807ff0e3ff8ff3ff7ff0000ff1c1fffff00

private def u244 : CoreWord := BitVec.ofNat 262 0x3fefe80007f9612b652807ff325ff8ff5ffbff0000ff64e3ffff00

private def u245 : CoreWord := BitVec.ofNat 262 0x3fefe80007f9612b652807ff549ff8ff1ffcff0000fff96cffff00

private def u246 : CoreWord := BitVec.ofNat 262 0x3fefe80007f9612b652807fffffff8ffffffff0000ffffffffff00

private def u247 : CoreWord := BitVec.ofNat 262 0x3ff8109663b975b8129557fffff6dfffffff0312ccffffff2673ff

private def u248 : CoreWord := BitVec.ofNat 262 0x3ff978a2abb96128000000710e23891126f7673c0f331c1f000000

private def u249 : CoreWord := BitVec.ofNat 262 0x3ff978a2abb96128000007ffffffffffe7ffffffffffffff000000

private def u250 : CoreWord := BitVec.ofNat 262 0x3fff7fe2af87e007e002affffffffff0fffffffffff0fc00fc00ff

private def bank0 : List CoreWord := [u32,u48,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny0 : Deny cGoal 7 bank0 := compactStep widthPos cGoal cutRows 6 bank0 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank1 : List CoreWord := [u18,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny1 : Deny cGoal 8 bank1 := compactStep widthPos cGoal cutRows 7 bank1 [bank0] [21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,150955,21966504204443309,21966504204443309,21966504204443381,21966504204443381] (goodCons deny0 goodNil) (by decide +kernel)

private def bank2 : List CoreWord := [u32,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny2 : Deny cGoal 7 bank2 := compactStep widthPos cGoal cutRows 6 bank2 [] [21966504204443273,21966504204443273,21966504204443269,22949583812906953,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank3 : List CoreWord := [u48,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny3 : Deny cGoal 7 bank3 := compactStep widthPos cGoal cutRows 6 bank3 [] [21966504204443273,21966504204443273,21966504204443269,20404350294499753,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank4 : List CoreWord := [u32,u48,u87,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny4 : Deny cGoal 7 bank4 := compactStep widthPos cGoal cutRows 6 bank4 [] [21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank5 : List CoreWord := [u32,u48,u104,u139,u173,u229,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny5 : Deny cGoal 7 bank5 := compactStep widthPos cGoal cutRows 6 bank5 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966568661708453,24828954803593673,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank6 : List CoreWord := [u32,u48,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny6 : Deny cGoal 8 bank6 := compactStep widthPos cGoal cutRows 7 bank6 [bank2,bank3,bank4,bank5] [0,2,21966504204443309,21966504204443305,22949570000635885,21966504204443305,22949570000635885,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686601,7112207880510161,20385105074686601,7112207880510161,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443305,20404350294499789,21966504204443305,20404350294499789,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686601,7112207880510161,20385105074686601,7112207880510161,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,7112207880510149,7112207880510149,20404350294499789,20404350294499789,20404350294499789,20404350294499789,20404350294499789,20404350294499789,24178843292249797,24178843292249797,22932696009437933,22932696009437933,21966504204443333,21966504204443333,20404350294499821,20404350294499821,7112207880510165,7112207880510165,7112207880510165,7112207880510165,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,22913482737623717,22913482737623717,18182430235756905,12484942208436981,20385105074686629,20385105074686629,7112207880510197,7112207880510197,21966504204443381,21966504204443381,4,21966504204443381,6,21966504204443381] (goodCons deny2 (goodCons deny3 (goodCons deny4 (goodCons deny5 goodNil)))) (by decide +kernel)

private def bank7 : List CoreWord := [u32,u48,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny7 : Deny cGoal 8 bank7 := compactStep widthPos cGoal cutRows 7 bank7 [bank3] [21966504204443309,21966504204443309,21966504204443309,187819,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443301,20404318065867209,21966504204443301,20398318936116425,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,7112207880510161,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny3 goodNil) (by decide +kernel)

private def bank8 : List CoreWord := [u16,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny8 : Deny cGoal 8 bank8 := compactStep widthPos cGoal cutRows 7 bank8 [bank2] [21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443301,13445175900147433,21966504204443301,20404318153731529,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,187819,21966504204443309,21966504204443309,21966504204443309,21966504204443301,22949583812906989,21966504204443313,21966504204443313,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny2 goodNil) (by decide +kernel)

private def bank9 : List CoreWord := [u20,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny9 : Deny cGoal 7 bank9 := compactStep widthPos cGoal cutRows 6 bank9 [] [21966504204443273,21966504204443273,21966504204443265,22949583812906953,21966504204443277,21966504204443277,20385105074686561,20385105074686561,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank10 : List CoreWord := [u83,u104,u139,u173,u236]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny10 : Deny cGoal 5 bank10 := compactStep widthPos cGoal cutRows 4 bank10 [] [] goodNil (by decide +kernel)

private def bank11 : List CoreWord := [u6,u83,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny11 : Deny cGoal 6 bank11 := compactStep widthPos cGoal cutRows 5 bank11 [bank10] [25759059505068681,25759059505068681,25759059505068673,25759059505068673,25759059505068685,25759059505068685,22935218648653409,22935218648653409,25759059505068717,25759087129610925,0,25759059505068717,25759087129610925] (goodCons deny10 goodNil) (by decide +kernel)

private def bank12 : List CoreWord := [u83,u104,u113,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny12 : Deny cGoal 7 bank12 := compactStep widthPos cGoal cutRows 6 bank12 [bank11] [9330647353576997,21966504204443273,21966504204443273,21966504204443273,21966504204443269,21966504204443269,22949583812906953,22949583812906953,13433122391563469,13433122391563469,22949583812906953,22949583812906953,24185920655254409,24185920655254409,21973741939940493,21973741939940493,0,22929077475577033,24178843292249773,24178843292249773,22929077475577033,24186081027746989,24186081027746989,18221095632694341,25766177988843433] (goodCons deny11 goodNil) (by decide +kernel)

private def bank13 : List CoreWord := [u23,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny13 : Deny cGoal 7 bank13 := compactStep widthPos cGoal cutRows 6 bank13 [] [21966504204443273,21966504204443273,21966504204443269,22949583812906953,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank14 : List CoreWord := [u83,u104,u139,u149,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny14 : Deny cGoal 7 bank14 := compactStep widthPos cGoal cutRows 6 bank14 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,11852855849860805,21973741939940485,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341] goodNil (by decide +kernel)

private def bank15 : List CoreWord := [u83,u105,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny15 : Deny cGoal 6 bank15 := compactStep widthPos cGoal cutRows 5 bank15 [] [25759059505068677,22929077475577001,22935218648255589,14697603583038637,21966504204443309,21966504204443309] goodNil (by decide +kernel)

private def bank16 : List CoreWord := [u83,u104,u143,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny16 : Deny cGoal 6 bank16 := compactStep widthPos cGoal cutRows 5 bank16 [] [25759059505068677,25773415864933225,22935218648255589,25773415864933257,21966504204443309,21966504204443309] goodNil (by decide +kernel)

private def bank17 : List CoreWord := [u83,u104,u139,u173,u201,u232]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny17 : Deny cGoal 6 bank17 := compactStep widthPos cGoal cutRows 5 bank17 [] [25759059505068677,22929077475589289,22935218648255589,22929077475589289,21966504204443309,21966504204443309] goodNil (by decide +kernel)

private def bank18 : List CoreWord := [u3,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny18 : Deny cGoal 7 bank18 := compactStep widthPos cGoal cutRows 6 bank18 [bank15,bank16,bank17] [21966504204443273,21966504204443273,21966504204443265,21966504204443269,0,21966504204443265,22932696009437897,21966504204443277,21966504204443277,2,21966504204443277,21966504204443277,20385105074686561,20385105074686561,21966504204443309,21966504204443309,21966504204443309,21966504204443309,4,21966504204443309,21966504204443309,25759059505068709,22929077475577037,22935218648255621,14697313525345489,21966504204443345,21966504204443345] (goodCons deny15 (goodCons deny16 (goodCons deny17 goodNil))) (by decide +kernel)

private def bank19 : List CoreWord := [u83,u104,u139,u173,u195,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny19 : Deny cGoal 7 bank19 := compactStep widthPos cGoal cutRows 6 bank19 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,24178843292249733,22932696009437897,21966504204443277,21966504204443277,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309] goodNil (by decide +kernel)

private def bank20 : List CoreWord := [u24,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny20 : Deny cGoal 7 bank20 := compactStep widthPos cGoal cutRows 6 bank20 [] [21966504204443273,21966504204443273,21966504204443269,22949583812907721,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank21 : List CoreWord := [u83,u104,u139,u173,u237,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny21 : Deny cGoal 6 bank21 := compactStep widthPos cGoal cutRows 5 bank21 [] [25759086813299337,25759086813299337,21966568661708421,25766324548796549,25759086813299341,25759086813299341,21966504204443309,21966504204443309] goodNil (by decide +kernel)

private def bank22 : List CoreWord := [u83,u104,u139,u173,u201,u229,u237]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny22 : Deny cGoal 7 bank22 := compactStep widthPos cGoal cutRows 6 bank22 [bank21] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,21966504204443269,24186081027746949,21966504204443277,21966504204443277,21966504204443277,21966504204443277,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309] (goodCons deny21 goodNil) (by decide +kernel)

private def bank23 : List CoreWord := [u32,u83,u87,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny23 : Deny cGoal 7 bank23 := compactStep widthPos cGoal cutRows 6 bank23 [] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,24845843169402057,21966504204443313,21966504204443313,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank24 : List CoreWord := [u32,u83,u104,u139,u173,u229,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny24 : Deny cGoal 7 bank24 := compactStep widthPos cGoal cutRows 6 bank24 [bank21] [21966504204443273,21966504204443273,21966504204443269,25766177988843369,21966504204443277,21966504204443277,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966568661708453,25793922202253965,25759086813299377,25759086813299377,21966504204443345,21966504204443345] (goodCons deny21 goodNil) (by decide +kernel)

private def bank25 : List CoreWord := [u32,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny25 : Deny cGoal 8 bank25 := compactStep widthPos cGoal cutRows 7 bank25 [bank0,bank3,bank9,bank12,bank13,bank14,bank18,bank19,bank20,bank22,bank23,bank24] [0,2,21966504204443309,21966504204443305,22949570000635885,4,21966504204443305,6,22949570000635885,21966504204443313,21966504204443313,8,21966504204443313,10,21966504204443313,20385105074686601,7112207880510161,20385105074686601,7112207880510161,12,21966504204443345,14,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,16,21966504204443345,18,21966504204443345,21966504204443305,7117033055081417,21966504204443305,7117033055081417,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686601,7112207880510161,20385105074686601,7112207880510161,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,7112207880510149,7112207880510149,22949570000635889,22949570000635889,13433103975202021,13433103975202021,22949570000635889,22949570000635889,24178843292249797,24178843292249797,22949570000635889,22949570000635889,21966504204443333,21966504204443333,24213664868665009,24213664868665009,7112207880510165,7112207880510165,7112207880510165,7112207880510165,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,22913482737623717,22913482737623717,12484942208436981,12484942208436981,20385105074686629,20385105074686629,7112207880510197,7112207880510197,21966504204443381,21966504204443381,20,21966504204443381,22,21966504204443381] (goodCons deny0 (goodCons deny3 (goodCons deny9 (goodCons deny12 (goodCons deny13 (goodCons deny14 (goodCons deny18 (goodCons deny19 (goodCons deny20 (goodCons deny22 (goodCons deny23 (goodCons deny24 goodNil)))))))))))) (by decide +kernel)

private def bank26 : List CoreWord := [u32,u67,u83,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny26 : Deny cGoal 8 bank26 := compactStep widthPos cGoal cutRows 7 bank26 [bank3] [150955,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,848241504086705,21966504204443313,21966504204443313,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443301,7117033055081413,21966504204443301,7117033055081413,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,7112207880510161,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443301,6168885100788677,21966504204443301,6168885100788677,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny3 goodNil) (by decide +kernel)

private def bank27 : List CoreWord := [u32,u57,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny27 : Deny cGoal 7 bank27 := compactStep widthPos cGoal cutRows 6 bank27 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank28 : List CoreWord := [u32,u75,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny28 : Deny cGoal 7 bank28 := compactStep widthPos cGoal cutRows 6 bank28 [] [21966504204443273,21966504204443273,21966504204443269,15330730081239589,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank29 : List CoreWord := [u12,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny29 : Deny cGoal 8 bank29 := compactStep widthPos cGoal cutRows 7 bank29 [bank27,bank28] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443297,13445175900147433,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20398286707483849,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443297,21966504204443301,189883,15330730081239589,15330730081239589,21966504204443381,21966504204443381] (goodCons deny27 (goodCons deny28 goodNil)) (by decide +kernel)

private def bank30 : List CoreWord := [u32,u67,u93,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny30 : Deny cGoal 8 bank30 := compactStep widthPos cGoal cutRows 7 bank30 [] [22949570000635873,22949570000635873,22949570000635881,13445175900147425,21966504204443309,187795,21966504204443309,18492377318027429,13445175900147425,21966504204443309,6168885100788685,21966504204443309,6168885100788685,21966504204443301,21966504204443301,6164059926217425,6164059926217425,21968916782942385,21968916782942385,20387517653185669,6164059926217425,13445175900147433,13445175900147433,24178843292249809,24178843292249809,21968916782942417,21968916782942417,21966504204443345,21966504204443345,24181255870748881,24181255870748881,13445175900147433,13445175900147433,13433103975202033,13433103975202033,13445185108328169,13445185108328169,4927815674967109,21346255802426537,17272966095031397,21346255802426569] goodNil (by decide +kernel)

private def bank31 : List CoreWord := [u32,u52,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny31 : Deny cGoal 7 bank31 := compactStep widthPos cGoal cutRows 6 bank31 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank32 : List CoreWord := [u32,u79,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny32 : Deny cGoal 7 bank32 := compactStep widthPos cGoal cutRows 6 bank32 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank33 : List CoreWord := [u32,u67,u104,u139,u163,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny33 : Deny cGoal 7 bank33 := compactStep widthPos cGoal cutRows 6 bank33 [] [21966504204443273,21966504204443273,21966504204443265,21966504204443265,20385105074687077,6166550652313637,22935218648255621,15970127735190849,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank34 : List CoreWord := [u32,u67,u104,u139,u182,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny34 : Deny cGoal 7 bank34 := compactStep widthPos cGoal cutRows 6 bank34 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank35 : List CoreWord := [u20,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny35 : Deny cGoal 8 bank35 := compactStep widthPos cGoal cutRows 7 bank35 [bank31,bank32,bank33,bank34,bank9] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443297,22949570000635885,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,4,20385105074686593,20398286707483849,20385105074686597,6,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,8,21966504204443309,21966504204443309,21966504204443301,187795,21966504204443297,18492377318027429,21966504204443297,21968916747796657,21968916747796657,20385105074687109,11852855849860849,21966665347606225,21966665347606225,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny31 (goodCons deny32 (goodCons deny33 (goodCons deny34 (goodCons deny9 goodNil))))) (by decide +kernel)

private def bank36 : List CoreWord := [u32,u67,u104,u139,u173,u236]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny36 : Deny cGoal 6 bank36 := compactStep widthPos cGoal cutRows 5 bank36 [bank10] [25759087129610889,25759087129610889,0,25759087129610889,25759087129610889] (goodCons deny10 goodNil) (by decide +kernel)

private def bank37 : List CoreWord := [u6,u32,u67,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny37 : Deny cGoal 7 bank37 := compactStep widthPos cGoal cutRows 6 bank37 [bank36,bank11] [25759059505068717,25759059505068717,25759059505068717,25759059505068717,25759059505068705,25759059505068705,25759059505068721,25759059505068721,22935218648653441,22935218648653441,25759059505068753,25759087129610961,0,25759059505068753,25759087129610961,25759059505068717,25759059505068717,2,25759059505068717,25759059505068717] (goodCons deny36 (goodCons deny11 goodNil)) (by decide +kernel)

private def bank38 : List CoreWord := [u32,u67,u104,u112,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny38 : Deny cGoal 7 bank38 := compactStep widthPos cGoal cutRows 6 bank38 [] [21973741939940521,21973741939940521,21968916782942417,21968916782942417] goodNil (by decide +kernel)

private def bank39 : List CoreWord := [u32,u67,u104,u113,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny39 : Deny cGoal 8 bank39 := compactStep widthPos cGoal cutRows 7 bank39 [bank12,bank37,bank38] [22949570000635873,22949583812906981,0,22949570000635873,848241504086705,189883,15330730081239589,15330730081239589,13445175900147437,21966504204443309,13445175900147429,13445175900147429,13445175900147441,13445175900147441,22949570000635881,22949570000635881,22949570000635881,22949570000635881,17253808475006789,24213664868665001,21966504204443309,6168885100788685,21966504204443309,6168885100788685,21966504204443301,21966504204443301,22949570000635885,22949570000635885,13433103975202033,13433103975202033,22949570000635885,22949570000635885,24213664868665005,24213664868665005,6164059926217425,6164059926217425,21968916782942385,21968916782942385,6164059926217425,6164059926217425,20387430438127049,20387430438127049,2,22929063663305965,24178843292249809,24178843292249809,4,22929063663305965,21968916782942417,21968916782942417,21966504204443345,21966504204443345,24181255870748881,24181255870748881,17272966095031397,25793922202254029] (goodCons deny12 (goodCons deny37 (goodCons deny38 goodNil))) (by decide +kernel)

private def bank40 : List CoreWord := [u32,u61,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny40 : Deny cGoal 7 bank40 := compactStep widthPos cGoal cutRows 6 bank40 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank41 : List CoreWord := [u32,u73,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny41 : Deny cGoal 7 bank41 := compactStep widthPos cGoal cutRows 6 bank41 [] [21966504204443273,21966504204443273,21968916747796613,13445175900147393,21966504204443277,21966504204443277,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank42 : List CoreWord := [u32,u67,u101,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny42 : Deny cGoal 7 bank42 := compactStep widthPos cGoal cutRows 6 bank42 [] [21966504204443273,21966504204443273,21968916747796613,15962825647862821,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank43 : List CoreWord := [u32,u67,u107,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny43 : Deny cGoal 7 bank43 := compactStep widthPos cGoal cutRows 6 bank43 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank44 : List CoreWord := [u32,u67,u104,u139,u167,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny44 : Deny cGoal 7 bank44 := compactStep widthPos cGoal cutRows 6 bank44 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank45 : List CoreWord := [u32,u67,u104,u139,u178,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny45 : Deny cGoal 7 bank45 := compactStep widthPos cGoal cutRows 6 bank45 [] [21966504204443273,21966504204443273,21968916747796613,13445175900147393,33028015477177997,33028015477177997,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank46 : List CoreWord := [u32,u67,u104,u139,u173,u196,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny46 : Deny cGoal 7 bank46 := compactStep widthPos cGoal cutRows 6 bank46 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank47 : List CoreWord := [u32,u67,u104,u139,u173,u205,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny47 : Deny cGoal 7 bank47 := compactStep widthPos cGoal cutRows 6 bank47 [] [21966504204443273,21966504204443273,21969077890959493,13445175900147393,21966504204443277,21966504204443277,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank48 : List CoreWord := [u32,u67,u104,u139,u173,u201,u224]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny48 : Deny cGoal 7 bank48 := compactStep widthPos cGoal cutRows 6 bank48 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank49 : List CoreWord := [u32,u67,u104,u139,u173,u201,u233]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny49 : Deny cGoal 7 bank49 := compactStep widthPos cGoal cutRows 6 bank49 [] [21966504204443273,21966504204443273,21968916747796613,13445175900147393,21966504204443277,21966504204443277,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank50 : List CoreWord := [u5,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny50 : Deny cGoal 8 bank50 := compactStep widthPos cGoal cutRows 7 bank50 [bank40,bank41,bank42,bank43,bank44,bank45,bank46,bank47,bank48,bank49] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,13445175900147433,21966504204443301,6,21966504204443297,20398286707483849,21966504204443313,21966504204443313,20385105074686597,8,20385105074686593,6164059926217425,20385105074686597,10,20385105074686593,6164059926217425,21966504204443345,12,21966504204443345,21966504204443345,21966504204443345,14,21966504204443345,21966504204443345,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21968916747796645,13445175900147425,21966504204443313,21966504204443313,154267,21966504204443313,21966504204443313,21966504204443381,21966504204443381] (goodCons deny40 (goodCons deny41 (goodCons deny42 (goodCons deny43 (goodCons deny44 (goodCons deny45 (goodCons deny46 (goodCons deny47 (goodCons deny48 (goodCons deny49 goodNil)))))))))) (by decide +kernel)

private def bank51 : List CoreWord := [u32,u67,u104,u133,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny51 : Deny cGoal 8 bank51 := compactStep widthPos cGoal cutRows 7 bank51 [] [21966504204443305,21966504204443305,21968916747796645,13445175900147425,21966504204443309,21966504204443309,21966504204443309,224467,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,6164059926217413,6164059926217413,13445175900147433,20398286707483849,21966504204443313,21966504204443313,6164059926217425,6164059926217425,6164059926217425,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] goodNil (by decide +kernel)

private def bank52 : List CoreWord := [u32,u51,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny52 : Deny cGoal 7 bank52 := compactStep widthPos cGoal cutRows 6 bank52 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank53 : List CoreWord := [u32,u80,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny53 : Deny cGoal 7 bank53 := compactStep widthPos cGoal cutRows 6 bank53 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank54 : List CoreWord := [u23,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny54 : Deny cGoal 8 bank54 := compactStep widthPos cGoal cutRows 7 bank54 [bank52,bank53,bank13] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,22949570000635885,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,4,21966504204443309,21966504204443309,21966504204443313,224467,21966504204443313,21966504204443313,21966504204443313,20385266217849477,6164059926217425,21966504204443381,21966504204443381] (goodCons deny52 (goodCons deny53 (goodCons deny13 goodNil))) (by decide +kernel)

private def bank55 : List CoreWord := [u32,u67,u104,u139,u149,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny55 : Deny cGoal 8 bank55 := compactStep widthPos cGoal cutRows 7 bank55 [bank14] [21966504204443305,21966504204443305,0,21966504204443305,21966504204443305,154267,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,20385266217849445,6164059926217421,21966504204443309,21966504204443309,21966504204443309,21966504204443309,20398286707483849,11852846641680101,21968916782942373,21968916782942373,21966504204443313,21966504204443313,21966504204443345,21966504204443345,21966504204443345,21966504204443345,6164059926217425,20387517653185669,6164059926217425,20387517653185669,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] (goodCons deny14 goodNil) (by decide +kernel)

private def bank56 : List CoreWord := [u32,u53,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny56 : Deny cGoal 7 bank56 := compactStep widthPos cGoal cutRows 6 bank56 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank57 : List CoreWord := [u32,u78,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny57 : Deny cGoal 7 bank57 := compactStep widthPos cGoal cutRows 6 bank57 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank58 : List CoreWord := [u19,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny58 : Deny cGoal 8 bank58 := compactStep widthPos cGoal cutRows 7 bank58 [bank56,bank57] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,20385105074686593,20385105074686597,140435,3322120602510885,3322120602510885,21966504204443381,21966504204443381] (goodCons deny56 (goodCons deny57 goodNil)) (by decide +kernel)

private def bank59 : List CoreWord := [u32,u67,u104,u124,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny59 : Deny cGoal 7 bank59 := compactStep widthPos cGoal cutRows 6 bank59 [] [25759059504670889,25759059504670889,22935218648255617,22935218648255617,25759087129615569,25759087129615569] goodNil (by decide +kernel)

private def bank60 : List CoreWord := [u32,u67,u104,u139,u173,u218,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny60 : Deny cGoal 7 bank60 := compactStep widthPos cGoal cutRows 6 bank60 [] [21973741939940489,21973741939940489,21968916782942417,21968916782942417] goodNil (by decide +kernel)

private def bank61 : List CoreWord := [u32,u67,u104,u139,u162,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny61 : Deny cGoal 8 bank61 := compactStep widthPos cGoal cutRows 7 bank61 [bank59,bank60] [7112207880510153,7112207880510153,6164059926217421,6164059926217421,21966504204443309,138347,21966504204443309,2688869373389925,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21968916782942373,6164059926217413,20398286707483849,20398286707483849,20387430262398409,20387430262398409,6164059926217425,21968916782942385,6164059926217425,21968916782942385,6164059926217425,6164059926217425,20385105074686597,20385105074686597,24178843292249809,0,799847927721601,24178843292249809,21968916782942417,2,799847927721601,21968916782942417,21966504204443345,21966504204443345,24181255870748881,24181255870748881,15970127893346629,11220751074923249,6164059926217457,6164059926217457,799847927721601,799847927721601] (goodCons deny59 (goodCons deny60 goodNil)) (by decide +kernel)

private def bank62 : List CoreWord := [u32,u54,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny62 : Deny cGoal 7 bank62 := compactStep widthPos cGoal cutRows 6 bank62 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank63 : List CoreWord := [u32,u77,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny63 : Deny cGoal 7 bank63 := compactStep widthPos cGoal cutRows 6 bank63 [] [21966504204443273,21966504204443273,21966504204443781,22949583812906953,33028015477177997,33028015477177997,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank64 : List CoreWord := [u32,u67,u94,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny64 : Deny cGoal 7 bank64 := compactStep widthPos cGoal cutRows 6 bank64 [] [21966504204443273,21966504204443273,21966504204443781,15962825647862821,20385105074686561,20385105074686561,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank65 : List CoreWord := [u32,u67,u111,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny65 : Deny cGoal 7 bank65 := compactStep widthPos cGoal cutRows 6 bank65 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank66 : List CoreWord := [u15,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny66 : Deny cGoal 8 bank66 := compactStep widthPos cGoal cutRows 7 bank66 [bank62,bank63,bank64,bank65] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,13445175900147433,21966504204443301,6,21966504204443297,20387430438127049,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443813,22949570000635885,33028015477178033,33028015477178033,20385105074686597,138347,20385105074686593,2688869373389957,20385105074686593,21966504204443381,21966504204443381] (goodCons deny62 (goodCons deny63 (goodCons deny64 (goodCons deny65 goodNil)))) (by decide +kernel)

private def bank67 : List CoreWord := [u32,u67,u104,u139,u173,u183,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny67 : Deny cGoal 8 bank67 := compactStep widthPos cGoal cutRows 7 bank67 [] [7112207880510153,7112207880510153,11852855849860837,22949570000635881,6164059926217421,6164059926217421,140435,3322120602510885,3322120602510885,6164059926217421,21966504204443309,6164059926217421,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,13433103975202021,14698524576843753,13433103975202021,20387430438127049,13445175900147433,20387430438127049,6164059926217425,6164059926217425,6164059926217425,21968916782942385,6164059926217425,21968916782942385,20385105074686597,20385105074686597,11220751074923249,11220751074923249,6164059926217457,6164059926217457,24178843292249809,24178843292249809,21968916782942417,21968916782942417,21966504204443345,21966504204443345,24181255870748881,24181255870748881,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank68 : List CoreWord := [u32,u63,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny68 : Deny cGoal 7 bank68 := compactStep widthPos cGoal cutRows 6 bank68 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank69 : List CoreWord := [u32,u71,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny69 : Deny cGoal 7 bank69 := compactStep widthPos cGoal cutRows 6 bank69 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank70 : List CoreWord := [u32,u67,u103,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny70 : Deny cGoal 7 bank70 := compactStep widthPos cGoal cutRows 6 bank70 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank71 : List CoreWord := [u32,u67,u105,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny71 : Deny cGoal 7 bank71 := compactStep widthPos cGoal cutRows 6 bank71 [bank15] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966665347606189,21966665347606189,25759059505068709,22926632703587529,22935218648255621,11221124006243025,21966504204443345,21966504204443345] (goodCons deny15 goodNil) (by decide +kernel)

private def bank72 : List CoreWord := [u32,u67,u104,u135,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny72 : Deny cGoal 7 bank72 := compactStep widthPos cGoal cutRows 6 bank72 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank73 : List CoreWord := [u32,u67,u104,u143,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny73 : Deny cGoal 7 bank73 := compactStep widthPos cGoal cutRows 6 bank73 [bank16] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966504204443309,21966504204443309,25759059505068709,25770952676577417,22935218648255621,11220751074923217,21966504204443345,21966504204443345] (goodCons deny16 goodNil) (by decide +kernel)

private def bank74 : List CoreWord := [u32,u67,u104,u139,u169,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny74 : Deny cGoal 7 bank74 := compactStep widthPos cGoal cutRows 6 bank74 [] [21966504204443273,21966504204443273,22935218648255621,15970127893346625,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank75 : List CoreWord := [u32,u67,u104,u139,u176,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny75 : Deny cGoal 7 bank75 := compactStep widthPos cGoal cutRows 6 bank75 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank76 : List CoreWord := [u32,u67,u104,u139,u173,u201,u225]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny76 : Deny cGoal 7 bank76 := compactStep widthPos cGoal cutRows 6 bank76 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank77 : List CoreWord := [u32,u67,u104,u139,u173,u201,u232]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny77 : Deny cGoal 7 bank77 := compactStep widthPos cGoal cutRows 6 bank77 [bank17] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966504204443309,21966504204443309,25759059505068709,22926632703591369,22935218648255621,22915776328796105,21966504204443345,21966504204443345] (goodCons deny17 goodNil) (by decide +kernel)

private def bank78 : List CoreWord := [u3,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny78 : Deny cGoal 8 bank78 := compactStep widthPos cGoal cutRows 7 bank78 [bank68,bank69,bank70,bank71,bank72,bank73,bank74,bank75,bank76,bank77,bank18] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,20398286707483849,21966504204443301,6,21966504204443297,22926632422421737,21966504204443313,8,21966504204443313,21966504204443313,21966504204443313,10,21966504204443313,21966504204443313,20385105074686597,12,20385105074686593,20398286707483849,20385105074686597,14,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443309,21966504204443309,20,21966504204443309,21966504204443309,21966504204443345,21966504204443345,140467,21966504204443345,21966504204443345,25759059505068741,22926632703587565,22935218648255653,11220751074923253,21966504204443381,21966504204443381] (goodCons deny68 (goodCons deny69 (goodCons deny70 (goodCons deny71 (goodCons deny72 (goodCons deny73 (goodCons deny74 (goodCons deny75 (goodCons deny76 (goodCons deny77 (goodCons deny18 goodNil))))))))))) (by decide +kernel)

private def bank79 : List CoreWord := [u32,u67,u104,u139,u173,u195,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny79 : Deny cGoal 8 bank79 := compactStep widthPos cGoal cutRows 7 bank79 [bank19] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,224315,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,13445175900147433,22926632422421737,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913482737623685,22913482737623685,6164059926217425,11220751074923249,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny19 goodNil) (by decide +kernel)

private def bank80 : List CoreWord := [u32,u49,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny80 : Deny cGoal 7 bank80 := compactStep widthPos cGoal cutRows 6 bank80 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank81 : List CoreWord := [u32,u82,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny81 : Deny cGoal 7 bank81 := compactStep widthPos cGoal cutRows 6 bank81 [] [21966504204443273,21966504204443273,21966665347606149,22949583812906953,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank82 : List CoreWord := [u25,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny82 : Deny cGoal 8 bank82 := compactStep widthPos cGoal cutRows 7 bank82 [bank80,bank81] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,13445175900147433,21966504204443301,22949570000635885,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20398286707483849,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966665347606181,22949570000635885,21966504204443345,224315,21966504204443345,21966504204443345,21966504204443345,25759059505068741,22929063663305969,22935218648255653,11220751074923253,21966504204443381,21966504204443381] (goodCons deny80 (goodCons deny81 goodNil)) (by decide +kernel)

private def bank83 : List CoreWord := [u32,u67,u104,u139,u173,u201,u209,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny83 : Deny cGoal 8 bank83 := compactStep widthPos cGoal cutRows 7 bank83 [] [21966504204443273,21966504204443273,21966665347606149,22949570000635881,140467,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,21968916782942373,21968916782942373,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913482737623685,22913482737623685,20387517653185669,20387517653185669,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank84 : List CoreWord := [u32,u62,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny84 : Deny cGoal 7 bank84 := compactStep widthPos cGoal cutRows 6 bank84 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank85 : List CoreWord := [u32,u72,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny85 : Deny cGoal 7 bank85 := compactStep widthPos cGoal cutRows 6 bank85 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank86 : List CoreWord := [u32,u67,u102,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny86 : Deny cGoal 7 bank86 := compactStep widthPos cGoal cutRows 6 bank86 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank87 : List CoreWord := [u32,u67,u106,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny87 : Deny cGoal 7 bank87 := compactStep widthPos cGoal cutRows 6 bank87 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank88 : List CoreWord := [u32,u67,u104,u134,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny88 : Deny cGoal 7 bank88 := compactStep widthPos cGoal cutRows 6 bank88 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank89 : List CoreWord := [u32,u67,u104,u144,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny89 : Deny cGoal 7 bank89 := compactStep widthPos cGoal cutRows 6 bank89 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank90 : List CoreWord := [u32,u67,u104,u139,u168,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny90 : Deny cGoal 7 bank90 := compactStep widthPos cGoal cutRows 6 bank90 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank91 : List CoreWord := [u32,u67,u104,u139,u177,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny91 : Deny cGoal 7 bank91 := compactStep widthPos cGoal cutRows 6 bank91 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank92 : List CoreWord := [u32,u67,u104,u139,u173,u197,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny92 : Deny cGoal 7 bank92 := compactStep widthPos cGoal cutRows 6 bank92 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank93 : List CoreWord := [u32,u67,u104,u139,u173,u204,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny93 : Deny cGoal 7 bank93 := compactStep widthPos cGoal cutRows 6 bank93 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank94 : List CoreWord := [u4,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny94 : Deny cGoal 8 bank94 := compactStep widthPos cGoal cutRows 7 bank94 [bank84,bank85,bank86,bank87,bank88,bank89,bank90,bank91,bank92,bank93] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,20398286707483849,21966504204443301,6,21966504204443297,20398286707483849,21966504204443313,8,21966504204443313,21966504204443313,21966504204443313,10,21966504204443313,21966504204443313,20385105074686597,12,20385105074686593,6164059926217425,20385105074686597,14,20385105074686593,6164059926217425,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443345,21966504204443345,154175,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny84 (goodCons deny85 (goodCons deny86 (goodCons deny87 (goodCons deny88 (goodCons deny89 (goodCons deny90 (goodCons deny91 (goodCons deny92 (goodCons deny93 goodNil)))))))))) (by decide +kernel)

private def bank95 : List CoreWord := [u32,u67,u89,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny95 : Deny cGoal 7 bank95 := compactStep widthPos cGoal cutRows 6 bank95 [] [21966504204443309,21966504204443309,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank96 : List CoreWord := [u32,u67,u104,u139,u173,u229,u244]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny96 : Deny cGoal 7 bank96 := compactStep widthPos cGoal cutRows 6 bank96 [] [21966504204443273,21966504204443273,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank97 : List CoreWord := [u32,u67,u104,u139,u173,u223,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny97 : Deny cGoal 7 bank97 := compactStep widthPos cGoal cutRows 6 bank97 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966568661708453,24822891216585673,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank98 : List CoreWord := [u32,u67,u104,u139,u173,u201,u223,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny98 : Deny cGoal 8 bank98 := compactStep widthPos cGoal cutRows 7 bank98 [bank95,bank96,bank97] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,224379,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,6164059926217425,6164059926217425,21966504204443345,21966504204443345,0,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,4,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny95 (goodCons deny96 (goodCons deny97 goodNil))) (by decide +kernel)

private def bank99 : List CoreWord := [u32,u50,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny99 : Deny cGoal 7 bank99 := compactStep widthPos cGoal cutRows 6 bank99 [] [21966504204443273,21966504204443273,21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank100 : List CoreWord := [u32,u81,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny100 : Deny cGoal 7 bank100 := compactStep widthPos cGoal cutRows 6 bank100 [] [21966504204443273,21966504204443273,21966504204443269,34643181444083657,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank101 : List CoreWord := [u24,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny101 : Deny cGoal 8 bank101 := compactStep widthPos cGoal cutRows 7 bank101 [bank99,bank100,bank20] [21966504204443309,21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443301,13445175900147433,21966504204443301,22949570000635885,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,4,21966504204443309,21966504204443309,21966504204443301,34643167631812589,21966504204443345,224379,21966504204443345,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny99 (goodCons deny100 (goodCons deny20 goodNil))) (by decide +kernel)

private def bank102 : List CoreWord := [u32,u67,u104,u139,u173,u237,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny102 : Deny cGoal 7 bank102 := compactStep widthPos cGoal cutRows 6 bank102 [bank21] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966504204443269,15976113720444073,21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966568661708453,25761499391798437,25759086813299377,25759086813299377,21966504204443345,21966504204443345] (goodCons deny21 goodNil) (by decide +kernel)

private def bank103 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u237]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny103 : Deny cGoal 8 bank103 := compactStep widthPos cGoal cutRows 7 bank103 [bank22,bank102] [21966504204443273,21966504204443273,0,21966504204443273,21966504204443273,21966504204443269,24213664868664937,154175,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,24181255870748837,24181255870748837,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,22915895316122757,22915895316122757,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny22 (goodCons deny102 goodNil)) (by decide +kernel)

private def bank104 : List CoreWord := [u22,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny104 : Deny cGoal 7 bank104 := compactStep widthPos cGoal cutRows 6 bank104 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank105 : List CoreWord := [u40,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny105 : Deny cGoal 7 bank105 := compactStep widthPos cGoal cutRows 6 bank105 [] [21966504204443273,21966504204443273,21966504204443269,16597333792983589,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank106 : List CoreWord := [u13,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny106 : Deny cGoal 8 bank106 := compactStep widthPos cGoal cutRows 7 bank106 [bank104,bank105] [21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443297,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443297,21966504204443301,189899,16597333792983589,16597333792983589,21966504204443381,21966504204443381] (goodCons deny104 (goodCons deny105 goodNil)) (by decide +kernel)

private def bank107 : List CoreWord := [u32,u67,u92,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny107 : Deny cGoal 8 bank107 := compactStep widthPos cGoal cutRows 7 bank107 [] [20404318065867205,7117033055081421,21966504204443309,6168885100788685,21966504204443309,6168885100788685,20398286707483849,20398286707483849,21966504204443309,187811,21966504204443309,18494808277742245,20398286707483849,21966504204443301,21966504204443301,6164059926217425,6164059926217425,21971329361441457,21971329361441457,20389930231684741,7112207880510161,20398286707483849,20398286707483849,24178843292249809,24178843292249809,21971329361441489,21971329361441489,21966504204443345,21966504204443345,24183668449247953,24183668449247953,20398286707483849,20398286707483849,20398286707483881,20398286707483881,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank108 : List CoreWord := [u32,u67,u104,u139,u160,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny108 : Deny cGoal 7 bank108 := compactStep widthPos cGoal cutRows 6 bank108 [] [21966504204443273,21966504204443273,20385105074687589,11857823331490341,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank109 : List CoreWord := [u32,u67,u104,u139,u186,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny109 : Deny cGoal 7 bank109 := compactStep widthPos cGoal cutRows 6 bank109 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank110 : List CoreWord := [u32,u55,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny110 : Deny cGoal 8 bank110 := compactStep widthPos cGoal cutRows 7 bank110 [bank108,bank109] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443297,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,0,20385105074686593,6164059926217425,20385105074686597,2,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443301,187811,21966504204443297,18494808277742245,21966504204443297,21971329291150001,21971329291150001,20385105074687621,6164078342578897,21966669951696593,21966669951696593,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny108 (goodCons deny109 goodNil)) (by decide +kernel)

private def bank111 : List CoreWord := [u32,u67,u104,u116,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny111 : Deny cGoal 8 bank111 := compactStep widthPos cGoal cutRows 7 bank111 [] [20398318936116421,7117033055081417,21966504204443309,6168885100788685,21966504204443309,6168885100788685,189899,16597333792983589,16597333792983589,20398286707483849,21966504204443309,20398286707483849,20398286707483849,7117033055081421,7117033055081421,20398286707483849,20398286707483849,15970293640597573,2070065885819749,20398286707483881,20398286707483881,21966504204443301,21966504204443301,20398286707483849,20398286707483849,20398286707483881,20398286707483881,6164059926217425,6164059926217425,21971329361441457,21971329361441457,7112207880510161,7112207880510161,20398286707483849,20398286707483849,24178843292249809,24178843292249809,21971329361441489,21971329361441489,21966504204443345,21966504204443345,24183668449247953,24183668449247953,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank112 : List CoreWord := [u27,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny112 : Deny cGoal 7 bank112 := compactStep widthPos cGoal cutRows 6 bank112 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank113 : List CoreWord := [u37,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny113 : Deny cGoal 7 bank113 := compactStep widthPos cGoal cutRows 6 bank113 [] [21966504204443273,21966504204443273,21971329291149957,7117033055081381,21966504204443277,21966504204443277,21971329361441453,21971329361441453,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank114 : List CoreWord := [u32,u67,u99,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny114 : Deny cGoal 7 bank114 := compactStep widthPos cGoal cutRows 6 bank114 [] [21966504204443273,21966504204443273,21971329291149957,17229429359607333,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank115 : List CoreWord := [u32,u67,u109,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny115 : Deny cGoal 7 bank115 := compactStep widthPos cGoal cutRows 6 bank115 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank116 : List CoreWord := [u32,u67,u104,u139,u165,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny116 : Deny cGoal 7 bank116 := compactStep widthPos cGoal cutRows 6 bank116 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank117 : List CoreWord := [u32,u67,u104,u139,u180,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny117 : Deny cGoal 7 bank117 := compactStep widthPos cGoal cutRows 6 bank117 [] [21966504204443273,21966504204443273,21971329291149957,7117033055081381,22598590562885261,22598590562885261,22603415719883437,22603415719883437,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank118 : List CoreWord := [u32,u67,u104,u139,u173,u193,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny118 : Deny cGoal 7 bank118 := compactStep widthPos cGoal cutRows 6 bank118 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank119 : List CoreWord := [u32,u67,u104,u139,u173,u207,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny119 : Deny cGoal 7 bank119 := compactStep widthPos cGoal cutRows 6 bank119 [] [21966504204443273,21966504204443273,21971495038403205,7117033055081381,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank120 : List CoreWord := [u32,u67,u104,u139,u173,u201,u222]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny120 : Deny cGoal 7 bank120 := compactStep widthPos cGoal cutRows 6 bank120 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank121 : List CoreWord := [u32,u67,u104,u139,u173,u201,u234]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny121 : Deny cGoal 7 bank121 := compactStep widthPos cGoal cutRows 6 bank121 [] [21966504204443273,21966504204443273,21971329291149957,7117033055081381,21966504204443277,21966504204443277,21971329361441453,21971329361441453,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank122 : List CoreWord := [u8,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny122 : Deny cGoal 8 bank122 := compactStep widthPos cGoal cutRows 7 bank122 [bank112,bank113,bank114,bank115,bank116,bank117,bank118,bank119,bank120,bank121] [21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,20398286707483849,21966504204443301,6,21966504204443297,20398286707483849,21966504204443313,21966504204443313,20385105074686597,8,20385105074686593,6164059926217425,20385105074686597,10,20385105074686593,6164059926217425,21966504204443345,12,21966504204443345,21966504204443345,21966504204443345,14,21966504204443345,21966504204443345,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21971329291149989,7117033055081413,21966504204443313,21966504204443313,154251,21966504204443313,21966504204443313,21971329361441489,21971329361441489,21966504204443381,21966504204443381] (goodCons deny112 (goodCons deny113 (goodCons deny114 (goodCons deny115 (goodCons deny116 (goodCons deny117 (goodCons deny118 (goodCons deny119 (goodCons deny120 (goodCons deny121 goodNil)))))))))) (by decide +kernel)

private def bank123 : List CoreWord := [u32,u67,u104,u131,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny123 : Deny cGoal 8 bank123 := compactStep widthPos cGoal cutRows 7 bank123 [] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21971329291149989,7117033055081413,21966504204443309,21966504204443309,21966504204443309,224483,21966504204443309,21966504204443309,21966504204443309,21971329361441485,21971329361441485,6164059926217413,6164059926217413,20398286707483849,20398286707483849,21966504204443313,21966504204443313,6164059926217425,6164059926217425,6164059926217425,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] goodNil (by decide +kernel)

private def bank124 : List CoreWord := [u32,u58,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny124 : Deny cGoal 8 bank124 := compactStep widthPos cGoal cutRows 7 bank124 [] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443313,224483,21966504204443313,21966504204443313,21966504204443313,20385114282867333,6164059926217425,21966504204443381,21966504204443381] goodNil (by decide +kernel)

private def bank125 : List CoreWord := [u32,u67,u104,u139,u150,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny125 : Deny cGoal 8 bank125 := compactStep widthPos cGoal cutRows 7 bank125 [] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,154251,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,20385114282867301,6164059926217421,6164059926217413,6164059926217413,21971329361441445,21971329361441445,21966504204443313,21966504204443313,21966504204443345,21966504204443345,6164059926217425,20389930231684741,6164059926217425,20389930231684741,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] goodNil (by decide +kernel)

private def bank126 : List CoreWord := [u32,u46,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny126 : Deny cGoal 8 bank126 := compactStep widthPos cGoal cutRows 7 bank126 [] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,20385105074686593,20385105074686597,142531,9329441064998437,9329441064998437,21966504204443381,21966504204443381] goodNil (by decide +kernel)

private def bank127 : List CoreWord := [u32,u67,u104,u139,u159,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny127 : Deny cGoal 8 bank127 := compactStep widthPos cGoal cutRows 7 bank127 [] [6164059926217417,6164059926217417,21966504204443309,6164059926217421,21966504204443309,6164059926217421,6164059926217421,6164059926217421,21966504204443309,138355,21966504204443309,7748055658978917,6164059926217421,21971329361441445,7112207880510149,20398286707483849,20398286707483849,20398286707483849,20398286707483849,6164059926217425,21971329361441457,6164059926217425,21971329361441457,6164059926217425,6164059926217425,20385105074686597,20385105074686597,24178843292249809,24178843292249809,21971329361441489,21971329361441489,21966504204443345,21966504204443345,24183668449247953,24183668449247953,15970127893344325,11220751074923249,6164059926217457,6164059926217457,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank128 : List CoreWord := [u32,u44,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny128 : Deny cGoal 8 bank128 := compactStep widthPos cGoal cutRows 7 bank128 [] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204444325,20398286707483849,22598590562885297,22598590562885297,20385105074686597,138355,20385105074686593,7748055658978949,20385105074686593,22598590633177809,22598590633177809,21966504204443381,21966504204443381] goodNil (by decide +kernel)

private def bank129 : List CoreWord := [u32,u67,u104,u139,u173,u187,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny129 : Deny cGoal 8 bank129 := compactStep widthPos cGoal cutRows 7 bank129 [] [7112207880510153,7112207880510153,21966504204443309,6164059926217421,21966504204443309,6164059926217421,6164078342578885,20398286707483849,6164059926217421,6164059926217421,142531,9329441064998437,9329441064998437,6164059926217421,21966504204443309,6164059926217421,6164059926217421,7112207880510189,7112207880510189,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,6164059926217425,6164059926217425,6164059926217425,21971329361441457,6164059926217425,21971329361441457,20385105074686597,20385105074686597,15970127893344325,11220751074923249,6164059926217457,6164059926217457,24178843292249809,24178843292249809,21971329361441489,21971329361441489,21966504204443345,21966504204443345,24183668449247953,24183668449247953,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank130 : List CoreWord := [u32,u67,u104,u139,u161,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny130 : Deny cGoal 7 bank130 := compactStep widthPos cGoal cutRows 6 bank130 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank131 : List CoreWord := [u32,u67,u104,u139,u184,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny131 : Deny cGoal 7 bank131 := compactStep widthPos cGoal cutRows 6 bank131 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank132 : List CoreWord := [u32,u47,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny132 : Deny cGoal 8 bank132 := compactStep widthPos cGoal cutRows 7 bank132 [bank130,bank131] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,0,20385105074686593,6164059926217425,20385105074686597,2,20385105074686593,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,154099,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny130 (goodCons deny131 goodNil)) (by decide +kernel)

private def bank133 : List CoreWord := [u32,u67,u104,u121,u139,u173,u201]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny133 : Deny cGoal 7 bank133 := compactStep widthPos cGoal cutRows 6 bank133 [] [25759086813299369,25759086813299369,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank134 : List CoreWord := [u32,u67,u104,u139,u173,u201,u240]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny134 : Deny cGoal 7 bank134 := compactStep widthPos cGoal cutRows 6 bank134 [] [25759086813299337,25759086813299337,25759086813299373,25759086813299373,25759086813299377,25759086813299377,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank135 : List CoreWord := [u32,u67,u104,u139,u173,u191,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny135 : Deny cGoal 8 bank135 := compactStep widthPos cGoal cutRows 7 bank135 [bank133,bank134] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,148879,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,13445175900147433,20404318153731529,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913482737623685,22913482737623685,7112207880510161,6168885100788689,21966504204443345,21966504204443345,21966504204443345,0,25759086813299409,21966504204443345,21966504204443345,2,25759086813299409,21966504204443345,21966504204443345,21966504204443345] (goodCons deny133 (goodCons deny134 goodNil)) (by decide +kernel)

private def bank136 : List CoreWord := [u17,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny136 : Deny cGoal 7 bank136 := compactStep widthPos cGoal cutRows 6 bank136 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank137 : List CoreWord := [u43,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny137 : Deny cGoal 7 bank137 := compactStep widthPos cGoal cutRows 6 bank137 [] [21966504204443273,21966504204443273,21966669951696517,7112207968375717,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank138 : List CoreWord := [u32,u42,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny138 : Deny cGoal 8 bank138 := compactStep widthPos cGoal cutRows 7 bank138 [bank136,bank137] [21966504204443309,21966504204443309,0,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966669951696549,31775841159439561,21966504204443345,148879,21966504204443345,21966504204443345,21966504204443345,21966504204443381,21966504204443381] (goodCons deny136 (goodCons deny137 goodNil)) (by decide +kernel)

private def bank139 : List CoreWord := [u32,u67,u104,u139,u173,u201,u210,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny139 : Deny cGoal 8 bank139 := compactStep widthPos cGoal cutRows 7 bank139 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966669951696517,7117033055081381,154099,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,21971329361441445,21971329361441445,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913482737623685,22913482737623685,20389930231684741,20389930231684741,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank140 : List CoreWord := [u28,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny140 : Deny cGoal 7 bank140 := compactStep widthPos cGoal cutRows 6 bank140 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank141 : List CoreWord := [u36,u67,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny141 : Deny cGoal 6 bank141 := compactStep widthPos cGoal cutRows 5 bank141 [] [25759086813299337,25759086813299337,25763911970297485,25763911970297485,24814589920510565,29867317346761389] goodNil (by decide +kernel)

private def bank142 : List CoreWord := [u36,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny142 : Deny cGoal 7 bank142 := compactStep widthPos cGoal cutRows 6 bank142 [bank141] [21966504204443273,21966504204443273,21971329361441421,21971329361441421,20389939369573989,7112207880510125,21966504204443309,21966504204443309,25759086813299409,21966504204443345,0,25759086813299409,21966504204443345] (goodCons deny141 goodNil) (by decide +kernel)

private def bank143 : List CoreWord := [u32,u67,u100,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny143 : Deny cGoal 7 bank143 := compactStep widthPos cGoal cutRows 6 bank143 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank144 : List CoreWord := [u32,u67,u108,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny144 : Deny cGoal 6 bank144 := compactStep widthPos cGoal cutRows 5 bank144 [] [25759086813299337,25759086813299337,25763911970297485,25763911970297485,24814589920510565,14381201564932781] goodNil (by decide +kernel)

private def bank145 : List CoreWord := [u32,u67,u108,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny145 : Deny cGoal 7 bank145 := compactStep widthPos cGoal cutRows 6 bank145 [bank144] [21966504204443273,21966504204443273,21971329361441421,21971329361441421,20389939369573989,7112207880510125,21966504204443309,21966504204443309,25759086813299409,21966504204443345,0,25759086813299409,21966504204443345] (goodCons deny144 goodNil) (by decide +kernel)

private def bank146 : List CoreWord := [u32,u67,u104,u132,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny146 : Deny cGoal 7 bank146 := compactStep widthPos cGoal cutRows 6 bank146 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank147 : List CoreWord := [u32,u67,u104,u145,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny147 : Deny cGoal 6 bank147 := compactStep widthPos cGoal cutRows 5 bank147 [] [25759086813299337,25759086813299337,25763911970297485,25763911970297485,24814801708667493,14381201564932781] goodNil (by decide +kernel)

private def bank148 : List CoreWord := [u32,u67,u104,u145,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny148 : Deny cGoal 7 bank148 := compactStep widthPos cGoal cutRows 6 bank148 [bank147] [21966504204443273,21966504204443273,21971329361441421,21971329361441421,20389939369573989,7112207880510125,21966504204443309,21966504204443309,25759086813299409,21966504204443345,0,25759086813299409,21966504204443345] (goodCons deny147 goodNil) (by decide +kernel)

private def bank149 : List CoreWord := [u32,u67,u104,u139,u166,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny149 : Deny cGoal 7 bank149 := compactStep widthPos cGoal cutRows 6 bank149 [] [21966504204443273,21966504204443273,20389939369573989,11857823331490341,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank150 : List CoreWord := [u32,u67,u104,u139,u179,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny150 : Deny cGoal 7 bank150 := compactStep widthPos cGoal cutRows 6 bank150 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank151 : List CoreWord := [u32,u67,u104,u139,u173,u194,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny151 : Deny cGoal 7 bank151 := compactStep widthPos cGoal cutRows 6 bank151 [] [21966504204443273,21966504204443273,25759086813299409,21966504204443345,25759086813299409,21966504204443345] goodNil (by decide +kernel)

private def bank152 : List CoreWord := [u32,u67,u104,u139,u173,u206,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny152 : Deny cGoal 7 bank152 := compactStep widthPos cGoal cutRows 6 bank152 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank153 : List CoreWord := [u7,u32,u67,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny153 : Deny cGoal 7 bank153 := compactStep widthPos cGoal cutRows 6 bank153 [bank141,bank144,bank147] [25759086813299373,25759086813299373,0,25759086813299373,25759086813299373,25759086813299373,25759086813299373,25759086813299361,25759086813299365,2,25759086813299361,24822891778917321,25759086813299377,25759086813299377,4,25759086813299377,25759086813299377,24809764833803905,24809764833803905,25759086813299409,25759086813299409,25759086813299373,25759086813299373,25763911970297521,25763911970297521,24814589920510597,14381201564932817] (goodCons deny141 (goodCons deny144 (goodCons deny147 goodNil))) (by decide +kernel)

private def bank154 : List CoreWord := [u7,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny154 : Deny cGoal 8 bank154 := compactStep widthPos cGoal cutRows 7 bank154 [bank140,bank142,bank143,bank145,bank146,bank148,bank149,bank150,bank151,bank152,bank153] [21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,4,21966504204443297,20398286707483849,21966504204443301,6,21966504204443297,20398286707483849,21966504204443313,8,21966504204443313,21966504204443313,21966504204443313,10,21966504204443313,21966504204443313,20385105074686597,12,20385105074686593,6164059926217425,20385105074686597,14,20385105074686593,6164059926217425,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21971329361441457,21971329361441457,20389939369574021,7112207880510161,21966504204443345,21966504204443345,154163,21966504204443345,21966504204443345,25759086813299445,21966504204443381,20,25759086813299445,21966504204443381] (goodCons deny140 (goodCons deny142 (goodCons deny143 (goodCons deny145 (goodCons deny146 (goodCons deny148 (goodCons deny149 (goodCons deny150 (goodCons deny151 (goodCons deny152 (goodCons deny153 goodNil))))))))))) (by decide +kernel)

private def bank155 : List CoreWord := [u32,u67,u90,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny155 : Deny cGoal 7 bank155 := compactStep widthPos cGoal cutRows 6 bank155 [] [21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank156 : List CoreWord := [u32,u67,u104,u139,u173,u229,u243]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny156 : Deny cGoal 7 bank156 := compactStep widthPos cGoal cutRows 6 bank156 [] [21966504204443273,21966504204443273,25759086813299373,25759086813299373,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank157 : List CoreWord := [u32,u67,u104,u139,u173,u201,u221,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny157 : Deny cGoal 8 bank157 := compactStep widthPos cGoal cutRows 7 bank157 [bank155,bank156] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21971329361441421,21971329361441421,20389939369573989,7112207880510125,21966504204443309,21966504204443309,21966504204443309,224391,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,6164059926217425,6164059926217425,21966504204443345,21966504204443345,0,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny155 (goodCons deny156 goodNil)) (by decide +kernel)

private def bank158 : List CoreWord := [u32,u59,u67,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny158 : Deny cGoal 7 bank158 := compactStep widthPos cGoal cutRows 6 bank158 [] [25759086813299373,25759086813299373,25759086813299373,25759086813299373,25759086813299373,25759086813299373,25759086813299365,24822891778917321,25759086813299377,25759086813299377,25759086813299409,25759086813299409,25759284789185189,38412748485419977,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank159 : List CoreWord := [u32,u59,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny159 : Deny cGoal 8 bank159 := compactStep widthPos cGoal cutRows 7 bank159 [bank158] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,20398286707483849,21966504204443301,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443301,20398286707483849,21966504204443345,224391,21966504204443345,21966504204443345,21966504204443345,25759086813299445,21966504204443381,0,25759086813299445,21966504204443381] (goodCons deny158 goodNil) (by decide +kernel)

private def bank160 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u241]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny160 : Deny cGoal 8 bank160 := compactStep widthPos cGoal cutRows 7 bank160 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443269,20398286707483817,154163,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,24183668449247909,24183668449247909,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,22918307894621829,22918307894621829,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank161 : List CoreWord := [u32,u67,u91,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny161 : Deny cGoal 8 bank161 := compactStep widthPos cGoal cutRows 7 bank161 [] [7112207880510157,7112207880510157,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,6164059926217409,20398286707483849,6164059926217425,6164059926217425,20385105074686597,6164059926217425,6164059926217425,6164059926217425,24178843292249809,24178843292249809,21966504204443345,21966504204443345,21966504204443345,21966504204443345,24178843292249809,24178843292249809,6164059926217413,6164059926217409,140627,15405520011544613,15405520011544613,799847927721633,799847927721633] goodNil (by decide +kernel)

private def bank162 : List CoreWord := [u32,u67,u104,u139,u153,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny162 : Deny cGoal 7 bank162 := compactStep widthPos cGoal cutRows 6 bank162 [] [25759059188757161,25759059188757161,25759059188757169,25759059188757169,22913505758477953,22913505758477953,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank163 : List CoreWord := [u32,u67,u104,u139,u173,u214,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny163 : Deny cGoal 7 bank163 := compactStep widthPos cGoal cutRows 6 bank163 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank164 : List CoreWord := [u32,u67,u104,u139,u158,u173,u201]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny164 : Deny cGoal 7 bank164 := compactStep widthPos cGoal cutRows 6 bank164 [] [25759022356034217,25759022356034217,25759022356034225,25759022356034225,20385160324710017,20385160324710017,25759022356034257,25759022356034257] goodNil (by decide +kernel)

private def bank165 : List CoreWord := [u32,u67,u104,u139,u173,u201,u239]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny165 : Deny cGoal 7 bank165 := compactStep widthPos cGoal cutRows 6 bank165 [] [24178843292249737,24178843292249737,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank166 : List CoreWord := [u32,u67,u104,u129,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny166 : Deny cGoal 8 bank166 := compactStep widthPos cGoal cutRows 7 bank166 [bank162,bank163,bank164,bank165] [7112207880510153,7112207880510153,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,20398286707483849,6164059926217409,6164059926217413,149019,20398286707483849,6164059926217409,6164059926217409,6164059926217425,6164059926217425,6164059926217425,6164059926217425,6164059926217425,6164059926217425,24178843292249809,0,799847927721601,24178843292249809,21966504204443345,2,799847927721601,21966504204443345,21966504204443345,4,6164059926217457,21966504204443345,24178843292249809,6,6164059926217457,24178843292249809,6164492710712017,6164492710712017,799847927735941,11220751074923249,6164059926217457,6164059926217457,799847927721601,799847927721601] (goodCons deny162 (goodCons deny163 (goodCons deny164 (goodCons deny165 goodNil)))) (by decide +kernel)

private def bank167 : List CoreWord := [u21,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny167 : Deny cGoal 7 bank167 := compactStep widthPos cGoal cutRows 6 bank167 [] [21968916747796617,21968916747796617,21968916747796609,15962825647862821,20385105109832801,20385105109832801,21968916747796689,21968916747796689] goodNil (by decide +kernel)

private def bank168 : List CoreWord := [u41,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny168 : Deny cGoal 7 bank168 := compactStep widthPos cGoal cutRows 6 bank168 [] [21973741939940489,21973741939940489,21968916782942417,21968916782942417] goodNil (by decide +kernel)

private def bank169 : List CoreWord := [u32,u56,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny169 : Deny cGoal 7 bank169 := compactStep widthPos cGoal cutRows 6 bank169 [] [21971329291149961,21971329291149961,21971329291149953,17229429359607333,20385105144979041,20385105144979041,21971329291150033,21971329291150033] goodNil (by decide +kernel)

private def bank170 : List CoreWord := [u32,u76,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny170 : Deny cGoal 7 bank170 := compactStep widthPos cGoal cutRows 6 bank170 [] [21971329361441417,21971329361441417,21971329361441489,21971329361441489] goodNil (by decide +kernel)

private def bank171 : List CoreWord := [u14,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny171 : Deny cGoal 8 bank171 := compactStep widthPos cGoal cutRows 7 bank171 [bank167,bank168,bank169,bank170] [21966504204443309,0,20398286707483841,21966504204443309,21968916782942381,2,20398286707483841,21968916782942381,21966504204443309,4,20398286707483849,21966504204443309,21971329361441453,6,20398286707483849,21971329361441453,6164059926217413,6164059926217413,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,21966504204443345,21966504204443345,15970127893344325,13445175900147433,21966504204443345,21966504204443345,20398286707483881,20398286707483881,20404350294499781,22949570000635873,13445175900147429,22949570000635885,20398286707483853,20398286707483853,6164059926217417,149019,20398286707483853,6164059926217417,20398286707483853,20398286707483853,20398286707483853,15970127893344353,15970127893344353] (goodCons deny167 (goodCons deny168 (goodCons deny169 (goodCons deny170 goodNil)))) (by decide +kernel)

private def bank172 : List CoreWord := [u11,u32,u67,u104,u139,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny172 : Deny cGoal 7 bank172 := compactStep widthPos cGoal cutRows 6 bank172 [] [20387430438127009,20387430438127009,20387430438127017,20387430438127017,20387430438127017,20387430438127017,20387430438127017,20387430438127017,15982190451955009,15982190451955009,20387430438127049,20387430438127049,20392287753466021,14697276868351181,14697276868351169,14697276868351169,20387430438127053,20387430438127053,15982190451955041,15982190451955041] goodNil (by decide +kernel)

private def bank173 : List CoreWord := [u32,u67,u104,u139,u147,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny173 : Deny cGoal 7 bank173 := compactStep widthPos cGoal cutRows 6 bank173 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank174 : List CoreWord := [u32,u67,u104,u139,u148,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny174 : Deny cGoal 8 bank174 := compactStep widthPos cGoal cutRows 7 bank174 [bank172,bank173] [20404350294499781,22949570000635873,13445175900147429,22949570000635881,21966504204443309,21968916782942381,21966504204443309,21968916782942381,20398286707483849,20398286707483849,21966504204443309,21971329361441453,21966504204443309,21971329361441453,140627,15405520011544613,15405520011544613,6164059926217425,20398286707483849,6164059926217413,6164059926217413,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,13445175900147433,13445175900147433,20398286707483881,20398286707483881,0,20387430438127049,20398286707483849,20398286707483849,2,20387430438127049,20398286707483849,20385105074686597,21966504204443345,21966504204443345,13445175900147433,13445175900147433,21966504204443345,21966504204443345,20398286707483881,20398286707483881,15970127893344321,15970127893344321] (goodCons deny172 (goodCons deny173 goodNil)) (by decide +kernel)

private def bank175 : List CoreWord := [u31,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny175 : Deny cGoal 7 bank175 := compactStep widthPos cGoal cutRows 6 bank175 [] [21966504204443785,21966504204443785,21966504204443777,15962825647862821,20385105074687073,6166550652313637,21966504204443857,21966504204443857] goodNil (by decide +kernel)

private def bank176 : List CoreWord := [u33,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny176 : Deny cGoal 7 bank176 := compactStep widthPos cGoal cutRows 6 bank176 [] [21973741939940489,21973741939940489,21968916782942417,21968916782942417] goodNil (by decide +kernel)

private def bank177 : List CoreWord := [u32,u66,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny177 : Deny cGoal 7 bank177 := compactStep widthPos cGoal cutRows 6 bank177 [] [21966504204444297,21966504204444297,20385105074687585,11857823331490341,21966504204444369,21966504204444369] goodNil (by decide +kernel)

private def bank178 : List CoreWord := [u32,u68,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny178 : Deny cGoal 7 bank178 := compactStep widthPos cGoal cutRows 6 bank178 [] [21971329361441417,21971329361441417,21971329361441489,21971329361441489] goodNil (by decide +kernel)

private def bank179 : List CoreWord := [u32,u67,u104,u138,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny179 : Deny cGoal 7 bank179 := compactStep widthPos cGoal cutRows 6 bank179 [] [21966504204458633,21966504204458633,21966504204458705,21966504204458705] goodNil (by decide +kernel)

private def bank180 : List CoreWord := [u32,u67,u104,u140,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny180 : Deny cGoal 7 bank180 := compactStep widthPos cGoal cutRows 6 bank180 [] [20404350294499749,13433103975201993,13433103975201985,13433103975201985,21336637892805765,13433103975201997,20398286707483817,20398286707483817,20398286707483817,2746720630619685,20387430438127017,20387430438127017,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank181 : List CoreWord := [u32,u67,u104,u139,u173,u200,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny181 : Deny cGoal 7 bank181 := compactStep widthPos cGoal cutRows 6 bank181 [] [21966504204447881,21966504204447881,21966504204447953,21966504204447953] goodNil (by decide +kernel)

private def bank182 : List CoreWord := [u32,u67,u104,u139,u173,u202,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny182 : Deny cGoal 7 bank182 := compactStep widthPos cGoal cutRows 6 bank182 [] [20404350294499749,13433103975201993,13433103975201985,13433103975201985,20387430262398373,13433103975201997,20398286707483817,20398286707483817,32723970697102505,18510508542346277,20387430438127017,20387430438127017,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank183 : List CoreWord := [u32,u67,u104,u139,u173,u201,u228]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny183 : Deny cGoal 7 bank183 := compactStep widthPos cGoal cutRows 6 bank183 [] [21966504204451977,21966504204451977,21966504204452049,21966504204452049] goodNil (by decide +kernel)

private def bank184 : List CoreWord := [u32,u67,u104,u139,u173,u201,u230]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny184 : Deny cGoal 7 bank184 := compactStep widthPos cGoal cutRows 6 bank184 [] [20404350294499749,13433103975201993,13434328838984133,13433103975201985,20387430262398373,13433103975201997,20398286707483817,20398286707483817,13433103975204549,14697276868353733,14697276868353745,14697276868353745,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank185 : List CoreWord := [u0,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny185 : Deny cGoal 8 bank185 := compactStep widthPos cGoal cutRows 7 bank185 [bank175,bank176,bank177,bank178,bank179,bank180,bank181,bank182,bank183,bank184] [21966504204443309,0,20398286707483841,21966504204443309,21968916782942381,2,20398286707483841,21968916782942381,21966504204443309,4,20398286707483849,21966504204443309,21971329361441453,6,20398286707483849,21971329361441453,20398286707483849,20398286707483849,21966504204443313,8,20398286707483849,21966504204443313,20398286707483849,10,20398286707483849,20398286707483849,20398286707483849,20398286707483849,21966504204443345,12,15970127893344321,21966504204443345,15970127893344325,14,15970127893344321,13433103975202033,21966504204443345,16,20398286707483881,21966504204443345,20398286707483881,18,20398286707483881,20398286707483881,20404350294499781,13433103975202029,13433103975202017,13433103975202017,20387430262398405,13433103975202033,20398286707483853,20398286707483853,20398286707483853,20398286707483853,189923,18510508542343717,18510508542343717,20387430438127053,20387430438127053,15970127893344353,15970127893344353] (goodCons deny175 (goodCons deny176 (goodCons deny177 (goodCons deny178 (goodCons deny179 (goodCons deny180 (goodCons deny181 (goodCons deny182 (goodCons deny183 (goodCons deny184 goodNil)))))))))) (by decide +kernel)

private def bank186 : List CoreWord := [u32,u67,u104,u139,u170,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny186 : Deny cGoal 8 bank186 := compactStep widthPos cGoal cutRows 7 bank186 [] [20404350294499781,13433103975202025,13433103975202017,13433103975202017,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,7112207880510157,21966504204443309,7112207880510157,20398286707483849,20398286707483849,20398286707483849,224275,20398286707483849,20398286707483849,20398286707483849,6164059926217425,20398286707483849,6164059926217425,20398286707483849,20398286707483849,20398286707483849,24178843292249809,24178843292249809,15970127893344325,13433103975202033,21966504204443345,21966504204443345,20398286707483881,20398286707483881,15970307452868677,13433140807924977,20398286707483881,20398286707483881,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank187 : List CoreWord := [u32,u67,u97,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny187 : Deny cGoal 8 bank187 := compactStep widthPos cGoal cutRows 7 bank187 [] [20404350294499781,22949570000635873,21966504204443309,13445175900147429,21966504204443309,22949570000635881,20387430262398405,14698524576843749,21966504204443309,20398286707483849,21966504204443309,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,6164059926217425,6164059926217425,20398286707483849,20398286707483849,20398286707483849,20398286707483849,24178843292249809,24178843292249809,13445175900147433,13445175900147433,21966504204443345,21966504204443345,20398286707483881,20398286707483881,20398286707483849,20398286707483849,20398286707483849,224275,20398286707483849,20398286707483849,20398286707483849,20387430438127049,20387430438127049,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank188 : List CoreWord := [u32,u67,u104,u139,u173,u188,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny188 : Deny cGoal 8 bank188 := compactStep widthPos cGoal cutRows 7 bank188 [] [20404350294499781,22949570000635873,21966504204443309,13445175900147429,21966504204443309,20387430438127045,21966504204443309,20398286707483849,21966504204443309,20398286707483849,20398286707483849,20398286707483849,189923,18510508542343717,18510508542343717,20398286707483849,20398286707483849,20398286707483849,20398286707483849,6164059926217425,21966504204443313,6164059926217425,21966504204443313,20398286707483849,20398286707483849,15970307452868677,13445175900147433,20398286707483881,20398286707483881,24178843292249809,24178843292249809,21966504204443345,21966504204443345,21966504204443345,21966504204443345,24178843292249809,24178843292249809,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank189 : List CoreWord := [u30,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny189 : Deny cGoal 7 bank189 := compactStep widthPos cGoal cutRows 6 bank189 [] [21966665347606153,21966665347606153,21966665347606225,21966665347606225] goodNil (by decide +kernel)

private def bank190 : List CoreWord := [u34,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny190 : Deny cGoal 7 bank190 := compactStep widthPos cGoal cutRows 6 bank190 [] [24178843292249737,24178843292249737,25759059505068717,25759059505068717,24178843292249761,3972310506866725,25759059188757169,25759059188757169,25759059188757201,25759059188757201] goodNil (by decide +kernel)

private def bank191 : List CoreWord := [u32,u65,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny191 : Deny cGoal 7 bank191 := compactStep widthPos cGoal cutRows 6 bank191 [] [21966669951696521,21966669951696521,21966669951696593,21966669951696593] goodNil (by decide +kernel)

private def bank192 : List CoreWord := [u32,u69,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny192 : Deny cGoal 7 bank192 := compactStep widthPos cGoal cutRows 6 bank192 [] [24178843292249737,24178843292249737,25759059188757169,25759059188757169,25759059188757201,25759059188757201] goodNil (by decide +kernel)

private def bank193 : List CoreWord := [u32,u67,u104,u137,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny193 : Deny cGoal 7 bank193 := compactStep widthPos cGoal cutRows 6 bank193 [] [24178843292249737,24178843292249737,25759059188757169,25759059188757169,25759059188757201,25759059188757201] goodNil (by decide +kernel)

private def bank194 : List CoreWord := [u32,u67,u104,u141,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny194 : Deny cGoal 7 bank194 := compactStep widthPos cGoal cutRows 6 bank194 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank195 : List CoreWord := [u32,u67,u104,u139,u172,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny195 : Deny cGoal 7 bank195 := compactStep widthPos cGoal cutRows 6 bank195 [] [21966683763967625,21966683763967625,21966683763967697,21966683763967697] goodNil (by decide +kernel)

private def bank196 : List CoreWord := [u32,u67,u104,u139,u174,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny196 : Deny cGoal 7 bank196 := compactStep widthPos cGoal cutRows 6 bank196 [] [24178843292249737,24178843292249737,25759059505073325,25759059505073325,24178843292254373,3340214940248613,25759059188757169,25759059188757169,25759059188757201,25759059188757201] goodNil (by decide +kernel)

private def bank197 : List CoreWord := [u32,u67,u104,u139,u173,u201,u227]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny197 : Deny cGoal 7 bank197 := compactStep widthPos cGoal cutRows 6 bank197 [] [21966568661708425,21966568661708425,21966568661708497,21966568661708497] goodNil (by decide +kernel)

private def bank198 : List CoreWord := [u32,u67,u104,u139,u173,u201,u231]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny198 : Deny cGoal 7 bank198 := compactStep widthPos cGoal cutRows 6 bank198 [] [24178843292249737,24178843292249737,25759087129610925,25759087129610925,24178870916791973,3340214940244005,25759086813299377,25759086813299377,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank199 : List CoreWord := [u1,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny199 : Deny cGoal 8 bank199 := compactStep widthPos cGoal cutRows 7 bank199 [bank189,bank190,bank191,bank192,bank193,bank194,bank195,bank196,bank197,bank198] [21966504204443309,0,24178843292249773,21966504204443309,24178843292249773,2,24178843292249773,24178843292249773,21966504204443309,4,24178843292249773,21966504204443309,24178843292249773,6,24178843292249773,24178843292249773,24178843292249761,13445175900147433,24178843292249777,8,24178843292249777,24178843292249777,21966504204443313,10,24178843292249777,21966504204443313,20385105074686597,12,22913482737623681,6164059926217425,22913482737623685,14,22913482737623681,11220751074923249,24178843292249809,24178843292249809,21966504204443345,16,24178843292249809,21966504204443345,24178843292249809,18,24178843292249809,24178843292249809,24178843292249773,24178843292249773,25759059505068753,25759059505068753,24178843292249797,24178843292249793,140475,3340214940244005,3340214940244005,25759059188757205,25759059188757205,25759059188757237,25759059188757237] (goodCons deny189 (goodCons deny190 (goodCons deny191 (goodCons deny192 (goodCons deny193 (goodCons deny194 (goodCons deny195 (goodCons deny196 (goodCons deny197 (goodCons deny198 goodNil)))))))))) (by decide +kernel)

private def bank200 : List CoreWord := [u32,u67,u104,u139,u173,u198,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny200 : Deny cGoal 8 bank200 := compactStep widthPos cGoal cutRows 7 bank200 [] [24178843292249737,24178843292249737,21966504204443309,24178843292249773,21966504204443309,24178843292249773,21966504204443309,24178843292249773,21966504204443309,24178843292249773,13445175900147433,24178843292249761,24178843292249765,224307,13445175900147433,24178843292249761,24178843292249761,24178843292249777,21966504204443313,24178843292249777,21966504204443313,22913482737623685,22913482737623685,20398286707483849,20387430438127049,22913482737628293,11221124006243057,24178843292249809,24178843292249809,21966504204443345,21966504204443345,24178843292249809,24178843292249809,24178870916792017,24178870916792017] goodNil (by decide +kernel)

private def bank201 : List CoreWord := [u32,u67,u96,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny201 : Deny cGoal 8 bank201 := compactStep widthPos cGoal cutRows 7 bank201 [] [22932696009437925,22949570000635873,21966504204443309,21968916782942381,21966504204443309,21968916782942381,13445185108328165,22949570000635881,22926632703587557,22929063663305961,21966504204443309,21971329361441453,21966504204443309,21971329361441453,24178843292249765,24178843292249765,21966504204443313,21966504204443313,20398286707483849,20398286707483849,20398286707483849,20398286707483849,13445175900147433,13445175900147433,13445175900147433,13445175900147433,21966504204443345,21966504204443345,4927815674966597,21346255802426537,24178843292249809,224307,13445175900147433,24178843292249809,13445175900147433,13445175900147433,13445175900147433,16008765419720517,21346255802426569] goodNil (by decide +kernel)

private def bank202 : List CoreWord := [u32,u67,u104,u139,u173,u201,u211,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny202 : Deny cGoal 8 bank202 := compactStep widthPos cGoal cutRows 7 bank202 [] [22932696009437925,22949570000635873,13445185108328165,22949570000635881,21966504204443309,21968916782942381,21966504204443309,21968916782942381,21966504204443309,21971329361441453,21966504204443309,21971329361441453,140475,3340214940244005,3340214940244005,22913482737623765,13445175900147433,24178843292249765,24178843292249765,21966504204443313,13445175900147433,21966504204443313,13445175900147433,13445175900147433,13445175900147433,20398286707483849,6164059926217425,20398286707483849,20385105074686597,13445175900147433,13445175900147433,15989492697436229,21346255802426537,21966504204443345,21966504204443345,21346255802426537,4295729140795525] goodNil (by decide +kernel)

private def bank203 : List CoreWord := [u29,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny203 : Deny cGoal 7 bank203 := compactStep widthPos cGoal cutRows 6 bank203 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank204 : List CoreWord := [u35,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny204 : Deny cGoal 7 bank204 := compactStep widthPos cGoal cutRows 6 bank204 [] [21966504204443273,21966504204443273,21966504204443297,9048375667836965,25759022356034225,25759022356034225,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank205 : List CoreWord := [u32,u64,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny205 : Deny cGoal 7 bank205 := compactStep widthPos cGoal cutRows 6 bank205 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank206 : List CoreWord := [u32,u70,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny206 : Deny cGoal 7 bank206 := compactStep widthPos cGoal cutRows 6 bank206 [] [21966504204443273,21966504204443273,21966504204443297,8416280101214245,25759022356034225,25759022356034225,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank207 : List CoreWord := [u32,u67,u104,u136,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny207 : Deny cGoal 7 bank207 := compactStep widthPos cGoal cutRows 6 bank207 [] [21966504204443273,21966504204443273,25759022356034225,25759022356034225,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank208 : List CoreWord := [u32,u67,u104,u142,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny208 : Deny cGoal 7 bank208 := compactStep widthPos cGoal cutRows 6 bank208 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank209 : List CoreWord := [u32,u67,u104,u139,u171,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny209 : Deny cGoal 7 bank209 := compactStep widthPos cGoal cutRows 6 bank209 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank210 : List CoreWord := [u32,u67,u104,u139,u175,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny210 : Deny cGoal 7 bank210 := compactStep widthPos cGoal cutRows 6 bank210 [] [21966504204443273,21966504204443273,21966504204452005,8416280101222949,25759022356034225,25759022356034225,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank211 : List CoreWord := [u32,u67,u104,u139,u173,u199,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny211 : Deny cGoal 7 bank211 := compactStep widthPos cGoal cutRows 6 bank211 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank212 : List CoreWord := [u32,u67,u104,u139,u173,u203,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny212 : Deny cGoal 7 bank212 := compactStep widthPos cGoal cutRows 6 bank212 [] [21966504204443273,21966504204443273,21966568661708453,8416280101214245,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank213 : List CoreWord := [u2,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny213 : Deny cGoal 8 bank213 := compactStep widthPos cGoal cutRows 7 bank213 [bank203,bank204,bank205,bank206,bank207,bank208,bank209,bank210,bank211,bank212] [21966504204443309,0,21966504204443309,21966504204443309,21966504204443309,2,21966504204443309,21966504204443309,21966504204443309,4,21966504204443309,21966504204443309,21966504204443309,6,21966504204443309,21966504204443309,21966504204443297,20398286707483849,21966504204443313,8,21966504204443313,21966504204443313,21966504204443313,10,21966504204443313,21966504204443313,20385105074686597,12,20385105074686593,6164059926217425,20385105074686597,14,20385105074686593,6164059926217425,21966504204443345,16,21966504204443345,21966504204443345,21966504204443345,18,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443333,21966504204443329,140539,8416280101214245,8416280101214245,25759022356034261,25759022356034261,21966504204443381,21966504204443381] (goodCons deny203 (goodCons deny204 (goodCons deny205 (goodCons deny206 (goodCons deny207 (goodCons deny208 (goodCons deny209 (goodCons deny210 (goodCons deny211 (goodCons deny212 goodNil)))))))))) (by decide +kernel)

private def bank214 : List CoreWord := [u32,u67,u88,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny214 : Deny cGoal 7 bank214 := compactStep widthPos cGoal cutRows 6 bank214 [] [21966504204443309,21966504204443309,21966568661708497,21966504204443345,21966568661708497,21966504204443345] goodNil (by decide +kernel)

private def bank215 : List CoreWord := [u32,u67,u104,u139,u173,u229,u245]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny215 : Deny cGoal 7 bank215 := compactStep widthPos cGoal cutRows 6 bank215 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank216 : List CoreWord := [u32,u67,u104,u139,u173,u226,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny216 : Deny cGoal 7 bank216 := compactStep widthPos cGoal cutRows 6 bank216 [] [21966568661708425,21966568661708425,21966568661708461,21966568661708461,25759086813299373,25759086813299373,24822891216577737,21966568661708449,25759086813299377,25759086813299377,21966568661708497,21966568661708497] goodNil (by decide +kernel)

private def bank217 : List CoreWord := [u32,u67,u104,u139,u173,u201,u226,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny217 : Deny cGoal 8 bank217 := compactStep widthPos cGoal cutRows 7 bank217 [bank214,bank215,bank216] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,20398286707483849,21966504204443297,21966504204443301,224371,20398286707483849,21966504204443297,21966504204443297,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,6164059926217425,6164059926217425,20385105074695301,6164442065717969,21966504204443345,21966504204443345,0,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966568661708497,21966504204443345,4,21966568661708497,21966504204443345,21966504204443345,21966504204443345] (goodCons deny214 (goodCons deny215 (goodCons deny216 goodNil))) (by decide +kernel)

private def bank218 : List CoreWord := [u32,u67,u95,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny218 : Deny cGoal 8 bank218 := compactStep widthPos cGoal cutRows 7 bank218 [] [20404350294499781,24213664868664961,21966504204443309,24181255870748845,21966504204443309,24181255870748845,13445175900147941,24213664868664969,21966504204443309,24183668449247917,21966504204443309,24183668449247917,20398286707483849,20398286707483849,21966504204443301,21966504204443301,24178843292249777,24178843292249777,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,24178843292249809,24178843292249809,13445175900147433,13445175900147433,20398286707483881,20398286707483881,21966504204443345,224371,20398286707483881,21966504204443345,20398286707483881,20398286707483881,20398286707483881,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank219 : List CoreWord := [u32,u67,u104,u139,u173,u246,u247]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny219 : Deny cGoal 7 bank219 := compactStep widthPos cGoal cutRows 6 bank219 [] [24828954803593637,25793922202253921,21346255802426469,25793922202253929,25761499391798445,25761499391798445,24822891216577705,24822891216577705,25759086813299373,25759086813299373,3371578461261861,21346255802426505,21966568661708453,21966568661708453,24822891216577737,24822891216577737,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank220 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u247]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny220 : Deny cGoal 8 bank220 := compactStep widthPos cGoal cutRows 7 bank220 [bank219] [20404350294499749,24213664868664929,21346255802426469,24213664868664937,21966504204443309,24181255870748845,21966504204443309,24181255870748845,20398286707483817,20398286707483817,21966504204443309,24183668449247917,21966504204443309,24183668449247917,140539,8416280101214245,8416280101214245,20385105074686709,20398286707483849,21966504204443301,21966504204443301,24178843292249777,20398286707483849,24178843292249777,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,22913482737623685,15970192350609477,15970127893344321,0,21346255802426537,15970127893344321,24178843292249809,13433103975202033,24178843292249809,13433103975202033,20398286707483881,20398286707483881] (goodCons deny219 goodNil) (by decide +kernel)

private def bank221 : List CoreWord := [u26,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny221 : Deny cGoal 7 bank221 := compactStep widthPos cGoal cutRows 6 bank221 [] [33028015477177993,33028015477177993,33028015477178065,33028015477178065] goodNil (by decide +kernel)

private def bank222 : List CoreWord := [u39,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny222 : Deny cGoal 7 bank222 := compactStep widthPos cGoal cutRows 6 bank222 [] [7112207880510121,7112207880510121,20387430438127017,20387430438127017,6164059926217393,19497253145033253,6164059926217425,6164059926217425,15982190610110789,11220751074923217,6164059926217425,6164059926217425,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank223 : List CoreWord := [u32,u60,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny223 : Deny cGoal 7 bank223 := compactStep widthPos cGoal cutRows 6 bank223 [] [22598590562885257,22598590562885257,22598590562885329,22598590562885329] goodNil (by decide +kernel)

private def bank224 : List CoreWord := [u32,u74,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny224 : Deny cGoal 7 bank224 := compactStep widthPos cGoal cutRows 6 bank224 [] [7112207880510121,7112207880510121,20387430438127017,20387430438127017,6164059926217393,15388631961985573,6164059926217425,6164059926217425,15982190610110789,11220751074923217,6164059926217425,6164059926217425,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank225 : List CoreWord := [u32,u67,u98,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny225 : Deny cGoal 7 bank225 := compactStep widthPos cGoal cutRows 6 bank225 [] [32711972297957001,32711972297957001,32711972297957073,32711972297957073] goodNil (by decide +kernel)

private def bank226 : List CoreWord := [u32,u67,u110,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny226 : Deny cGoal 7 bank226 := compactStep widthPos cGoal cutRows 6 bank226 [] [7112207880510121,7112207880510121,20387430438127017,20387430438127017,6164492710711985,15388631962000933,6164059926217425,6164059926217425,15982370169635141,11220751074923217,6164059926217425,6164059926217425,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank227 : List CoreWord := [u32,u67,u104,u139,u173,u192,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny227 : Deny cGoal 7 bank227 := compactStep widthPos cGoal cutRows 6 bank227 [] [25759059188354697,25759059188354697,22913505758075521,22913505758075521,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank228 : List CoreWord := [u32,u67,u104,u139,u173,u208,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny228 : Deny cGoal 7 bank228 := compactStep widthPos cGoal cutRows 6 bank228 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank229 : List CoreWord := [u32,u67,u104,u139,u173,u201,u220]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny229 : Deny cGoal 7 bank229 := compactStep widthPos cGoal cutRows 6 bank229 [] [25759022355095177,25759022355095177,25759022355095217,25759022355095217,20385160323771009,20385160323771009,25759022355095249,25759022355095249] goodNil (by decide +kernel)

private def bank230 : List CoreWord := [u32,u67,u104,u139,u173,u201,u235]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny230 : Deny cGoal 7 bank230 := compactStep widthPos cGoal cutRows 6 bank230 [] [24178843292249737,24178843292249737,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank231 : List CoreWord := [u10,u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny231 : Deny cGoal 8 bank231 := compactStep widthPos cGoal cutRows 7 bank231 [bank221,bank222,bank223,bank224,bank225,bank226,bank227,bank228,bank229,bank230] [21966504204443309,0,6164059926217421,21966504204443309,6164059926217421,2,6164059926217421,6164059926217421,21966504204443309,4,6164059926217421,21966504204443309,6164059926217421,6,6164059926217421,6164059926217421,21966504204443301,8,6164059926217409,20398286707483849,6164059926217413,10,6164059926217409,20398286707483849,6164059926217425,6164059926217425,6164059926217425,6164059926217425,24178843292249809,12,799847927721601,24178843292249809,21966504204443345,14,799847927721601,21966504204443345,21966504204443345,16,6164059926217457,21966504204443345,24178843292249809,18,6164059926217457,24178843292249809,7112207880510157,7112207880510157,20387430438127053,20387430438127053,6164059926217429,6164059926217429,139579,15388631961985573,15388631961985573,6164059926217461,6164059926217461,15982190610110821,11220751074923253,6164059926217461,6164059926217461,799847927721633,799847927721633] (goodCons deny221 (goodCons deny222 (goodCons deny223 (goodCons deny224 (goodCons deny225 (goodCons deny226 (goodCons deny227 (goodCons deny228 (goodCons deny229 (goodCons deny230 goodNil)))))))))) (by decide +kernel)

private def bank232 : List CoreWord := [u32,u67,u104,u139,u164,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny232 : Deny cGoal 8 bank232 := compactStep widthPos cGoal cutRows 7 bank232 [] [7112207880510153,7112207880510153,21966504204443309,21968916782942381,21966504204443309,21968916782942381,6164059926217421,6164059926217421,21966504204443309,21971329361441453,21966504204443309,21971329361441453,6164059926217421,6164059926217421,20398286707483849,20398286707483849,20398286707483849,20398286707483849,6164059926217425,6164059926217425,6164059926217425,224507,6164059926217425,6164059926217425,6164059926217425,6164059926217457,6164059926217457,6164059926217425,6164059926217425,21966504204443345,21966504204443345,15970127893344325,11220751074923249,21966504204443345,21966504204443345,6164059926217457,6164059926217457,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank233 : List CoreWord := [u32,u67,u104,u130,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny233 : Deny cGoal 8 bank233 := compactStep widthPos cGoal cutRows 7 bank233 [] [7112207880510153,7112207880510153,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,21966504204443309,6164059926217421,6164059926217413,6164059926217413,20398286707483849,20398286707483849,6164492710712005,20398286707483849,20387430438127049,20387430438127049,6164059926217425,6164059926217425,6164059926217425,6164059926217425,24178843292249809,24178843292249809,21966504204443345,21966504204443345,21966504204443345,21966504204443345,24178843292249809,24178843292249809,6164059926217425,224507,6164059926217425,6164059926217425,6164059926217425,15982190610110789,11220751074923249,6164059926217457,6164059926217457,799847927721601,799847927721601] goodNil (by decide +kernel)

private def bank234 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u250]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny234 : Deny cGoal 8 bank234 := compactStep widthPos cGoal cutRows 7 bank234 [] [7112207880510121,7112207880510121,6164059926217389,6164059926217389,21966504204443309,21968916782942381,21966504204443309,21968916782942381,6164059926217389,6164059926217389,21966504204443309,21971329361441453,21966504204443309,21971329361441453,6164492710711973,20398286707483817,20398286707483849,20398286707483849,20398286707483849,21966504204443301,139579,15388631961985573,15388631961985573,6164059926217393,6164059926217393,6164059926217425,6164059926217425,6164059926217425,6164059926217425,799847927721601,799847927721601,21966504204443345,11220751074923249,21966504204443345,15982190451955013,21966504204443345,6164059926217457,21966504204443345,6164059926217457] goodNil (by decide +kernel)

private def bank235 : List CoreWord := [u32,u67,u104,u139,u173,u189,u201]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny235 : Deny cGoal 7 bank235 := compactStep widthPos cGoal cutRows 6 bank235 [] [25759086813299337,25759086813299337,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank236 : List CoreWord := [u32,u67,u104,u139,u173,u201,u238]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny236 : Deny cGoal 7 bank236 := compactStep widthPos cGoal cutRows 6 bank236 [] [25759086813299337,25759086813299337,25759086813299377,25759086813299377,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank237 : List CoreWord := [u32,u67,u104,u122,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny237 : Deny cGoal 8 bank237 := compactStep widthPos cGoal cutRows 7 bank237 [bank235,bank236] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,13445175900147433,20398286707483849,21966504204443313,21966504204443313,22913482737623685,6164059926217425,22913482737623685,6164059926217425,21966504204443345,21966504204443345,21966504204443345,0,25759086813299409,21966504204443345,21966504204443345,2,25759086813299409,21966504204443345,21966504204443345,21966504204443345,151123,21966504204443345,21966504204443345,21966504204443377,21966504204443377] (goodCons deny235 (goodCons deny236 goodNil)) (by decide +kernel)

private def bank238 : List CoreWord := [u32,u67,u104,u119,u139,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny238 : Deny cGoal 7 bank238 := compactStep widthPos cGoal cutRows 6 bank238 [] [21966504204443241,21966504204443241,22913505758075525,15982190610110785,21966504204443313,21966504204443313] goodNil (by decide +kernel)

private def bank239 : List CoreWord := [u32,u67,u104,u139,u185,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny239 : Deny cGoal 7 bank239 := compactStep widthPos cGoal cutRows 6 bank239 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank240 : List CoreWord := [u32,u67,u104,u139,u152,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny240 : Deny cGoal 8 bank240 := compactStep widthPos cGoal cutRows 7 bank240 [bank238,bank239] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341,21966504204443301,21966504204443301,20398286707483849,13445175900147433,25759059188757189,13445175900147433,21966504204443313,21966504204443313,21966504204443345,149083,21966504204443345,21966504204443345,21966504204443345,20385105074686597,0,20385105074686593,20398286707483849,20385105074686597,2,20385105074686593,20387430438127049,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,22913505758075525,11220751074923249,21966504204443377,21966504204443377] (goodCons deny238 (goodCons deny239 goodNil)) (by decide +kernel)

private def bank241 : List CoreWord := [u32,u67,u104,u117,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny241 : Deny cGoal 8 bank241 := compactStep widthPos cGoal cutRows 7 bank241 [] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,13445175900147433,20398286707483849,6164059926231749,13445175900147433,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,149083,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] goodNil (by decide +kernel)

private def bank242 : List CoreWord := [u32,u67,u104,u139,u173,u201,u215,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny242 : Deny cGoal 8 bank242 := compactStep widthPos cGoal cutRows 7 bank242 [] [21966504204443273,21966504204443273,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,11220751074923237,13445175900147433,25759059188757157,13445175900147433,20398286707483849,11220751074923237,20398286707483849,13445175900147433,151123,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913505758075525,11220751074923249,20398286707483849,20387430438127049,20398286707483849,20387430438127049,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank243 : List CoreWord := [u32,u67,u104,u139,u155,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny243 : Deny cGoal 7 bank243 := compactStep widthPos cGoal cutRows 6 bank243 [] [21966504204443305,21966504204443305,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank244 : List CoreWord := [u32,u67,u104,u139,u173,u212,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny244 : Deny cGoal 7 bank244 := compactStep widthPos cGoal cutRows 6 bank244 [] [21966504204443273,21966504204443273,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank245 : List CoreWord := [u32,u67,u104,u127,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny245 : Deny cGoal 8 bank245 := compactStep widthPos cGoal cutRows 7 bank245 [bank243,bank244] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,21966504204443345,0,21966504204443345,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,189787,21966504204443345,21966504204443345,21966504204443377,21966504204443377] (goodCons deny243 (goodCons deny244 goodNil)) (by decide +kernel)

private def bank246 : List CoreWord := [u32,u67,u85,u104,u139,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny246 : Deny cGoal 7 bank246 := compactStep widthPos cGoal cutRows 6 bank246 [] [20385105074686569,20385105074686569,20389939369573989,7112207880510125,20385160323771013,6164059926217425,22913482737623729,22913482737623729,20385105074686641,20385105074686641] goodNil (by decide +kernel)

private def bank247 : List CoreWord := [u32,u67,u104,u139,u181,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny247 : Deny cGoal 7 bank247 := compactStep widthPos cGoal cutRows 6 bank247 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank248 : List CoreWord := [u32,u67,u104,u125,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny248 : Deny cGoal 7 bank248 := compactStep widthPos cGoal cutRows 6 bank248 [] [21966504204443305,21966504204443305,25759086813299409,21966504204443345,25759086813299409,21966504204443345] goodNil (by decide +kernel)

private def bank249 : List CoreWord := [u32,u67,u104,u139,u173,u217,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny249 : Deny cGoal 7 bank249 := compactStep widthPos cGoal cutRows 6 bank249 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank250 : List CoreWord := [u32,u67,u104,u139,u157,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny250 : Deny cGoal 7 bank250 := compactStep widthPos cGoal cutRows 6 bank250 [] [25759086813299369,25759086813299369,25759086813299373,25759086813299373,25759086813299373,25759086813299373,25759086813299365,24822891216577737,25759086813299377,25759086813299377,24809764833803905,24809764833803905,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank251 : List CoreWord := [u32,u67,u104,u139,u157,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny251 : Deny cGoal 8 bank251 := compactStep widthPos cGoal cutRows 7 bank251 [bank246,bank247,bank248,bank249,bank250] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341,21966504204443301,21966504204443301,20398286707483849,20398286707483849,25759022356034245,20398286707483881,21966504204443313,21966504204443313,21966504204443345,149115,21966504204443345,21966504204443345,21966504204443345,20385105074686597,0,20385105074686593,6164059926217425,20385105074686597,2,20385105074686593,6164059926217425,21966504204443345,4,21966504204443345,21966504204443345,21966504204443345,6,21966504204443345,21966504204443345,21966504204443345,21966504204443345,20385160323771013,6164059926217457,25759086813299441,21966504204443377,8,25759086813299441,21966504204443377] (goodCons deny246 (goodCons deny247 (goodCons deny248 (goodCons deny249 (goodCons deny250 goodNil))))) (by decide +kernel)

private def bank252 : List CoreWord := [u32,u67,u104,u114,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny252 : Deny cGoal 8 bank252 := compactStep widthPos cGoal cutRows 7 bank252 [] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,24178843292249765,24178843292249765,20398286707483849,20398286707483849,6164059926217413,20398286707483849,21966504204443313,21966504204443313,22913482737623685,6164059926217425,22913482737623685,6164059926217425,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,6164059926217425,6164059926217425,21966504204443345,149115,21966504204443345,21966504204443345,21966504204443345,21966504204443377,21966504204443377] goodNil (by decide +kernel)

private def bank253 : List CoreWord := [u38,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny253 : Deny cGoal 5 bank253 := compactStep widthPos cGoal cutRows 4 bank253 [] [] goodNil (by decide +kernel)

private def bank254 : List CoreWord := [u38,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny254 : Deny cGoal 6 bank254 := compactStep widthPos cGoal cutRows 5 bank254 [bank253] [25763911970297517,21971329361441453,0,25763911970297517,21971329361441453] (goodCons deny253 goodNil) (by decide +kernel)

private def bank255 : List CoreWord := [u9,u32,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny255 : Deny cGoal 6 bank255 := compactStep widthPos cGoal cutRows 5 bank255 [bank253] [25763911970297481,25763911970297481,0,25763911970297481,25763911970297481,25763911970297473,25763911970297473,25763911970297485,25763911970297485,24814589990802017,24814589990802017,25763911970297517,25763911970297517] (goodCons deny253 goodNil) (by decide +kernel)

private def bank256 : List CoreWord := [u9,u32,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny256 : Deny cGoal 7 bank256 := compactStep widthPos cGoal cutRows 6 bank256 [bank254,bank255] [21971329361441417,21971329361441417,0,21971329361441417,21971329361441417,21971329361441409,21971329361441409,21971329361441421,21971329361441421,20389930231684705,20389930231684705,21971329361441453,21971329361441453,21971329361441453,21971329361441453,25763911970297553,21971329361441489,2,25763911970297553,21971329361441489] (goodCons deny254 (goodCons deny255 goodNil)) (by decide +kernel)

private def bank257 : List CoreWord := [u32,u104,u139,u173,u201,u229,u248]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny257 : Deny cGoal 7 bank257 := compactStep widthPos cGoal cutRows 6 bank257 [] [21971329361441417,21971329361441417,21971329361441453,21971329361441453] goodNil (by decide +kernel)

private def bank258 : List CoreWord := [u32,u67,u104,u139,u173,u246,u249]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny258 : Deny cGoal 7 bank258 := compactStep widthPos cGoal cutRows 6 bank258 [bank255] [25759086813299337,25759086813299337,25759086813299341,25759086813299341,25759086813299373,25759086813299373,25759086813299341,25759086813299341,0,25759086813299373,25763911970297517,25763911970297517,25759086813299373,6164059926217381,24822891216577705,6164059926225605,24822891216577737,6164059926217393,6164059926217393,25759086813299377,25759086813299377,25759086813299377,25759086813299377,25759086813299409,25759086813299409] (goodCons deny255 goodNil) (by decide +kernel)

private def bank259 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u249]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny259 : Deny cGoal 8 bank259 := compactStep widthPos cGoal cutRows 7 bank259 [bank256,bank257,bank258] [21966504204443273,21966504204443273,21966504204443277,21966504204443277,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443277,21966504204443277,21966504204443309,21966504204443309,0,21966504204443309,21971329361441453,2,21966504204443309,21971329361441453,21966504204443309,21966504204443309,6164059926217381,20398286707483817,25759022356034213,20398286707483849,6164059926217413,6164059926217413,20398286707483849,20398286707483849,6164059926217393,6164059926217393,189787,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385160323771013,6164059926217425,6164059926217425,6164059926217425,6164059926217425,6164059926217425,25759086813299409,21966504204443345,4,25759086813299409,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny256 (goodCons deny257 (goodCons deny258 goodNil))) (by decide +kernel)

private def bank260 : List CoreWord := [u32,u67,u104,u139,u151,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny260 : Deny cGoal 8 bank260 := compactStep widthPos cGoal cutRows 7 bank260 [] [24178843292249769,24178843292249769,21966504204443309,24178843292249773,21966504204443309,24178843292249773,21966504204443309,24178843292249773,21966504204443309,24178843292249773,21966504204443301,24178843292249765,20398286707483849,20398286707483849,24178843292249777,21966504204443313,24178843292249777,21966504204443313,22913482737623681,20398286707483849,24178843292249809,24178843292249809,21966504204443345,21966504204443345,24178843292249809,24178843292249809,22913482737623685,22913482737623681,139427,15970127893344321,22913482737623681,24178870917194481,24178870917194481] goodNil (by decide +kernel)

private def bank261 : List CoreWord := [u32,u67,u104,u123,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny261 : Deny cGoal 8 bank261 := compactStep widthPos cGoal cutRows 7 bank261 [] [24178843292249769,24178843292249769,21966504204443309,24178843292249773,21966504204443309,24178843292249773,25759059504670925,25759059504670925,21966504204443309,24178843292249773,21966504204443309,24178843292249773,24178843292249765,24178843292249765,13445175900147433,20387430438127049,24178843292254405,13445175900147433,24178843292249777,24178843292249777,21966504204443313,21966504204443313,22913482737623681,11220751074923249,24178843292249809,24178843292249809,21966504204443345,21966504204443345,24178843292249809,24178843292249809,25759059188354769,25759059188354769,22913482737623685,148895,20398286707483817,22913482737623681,22913482737623681,25759059188354801,25759059188354801] goodNil (by decide +kernel)

private def bank262 : List CoreWord := [u32,u67,u104,u118,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny262 : Deny cGoal 8 bank262 := compactStep widthPos cGoal cutRows 7 bank262 [] [20404350294499781,12484942208436969,21966504204443309,21968916782942381,21966504204443309,21968916782942381,20398286707486149,11220751074923245,21966504204443309,21971329361441453,21966504204443309,21971329361441453,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,20398286707483849,32723970697102537,32723970697102537,21966504204443313,21966504204443313,20398286707483849,20398286707483849,22913482737623685,22913482737623685,15970127893344321,11220751074923249,21966504204443345,21966504204443345,20398286707483881,20398286707483881,20398286883214793,20398286883214793,24178843292249777,148895,15970127893344321,24178843292249777,15970127893344321,15970127893344321,15970127893344321] goodNil (by decide +kernel)

private def bank263 : List CoreWord := [u32,u67,u104,u139,u173,u201,u219,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny263 : Deny cGoal 8 bank263 := compactStep widthPos cGoal cutRows 7 bank263 [] [12484942208436969,12484942208436969,11220751074923245,11220751074923245,11220751074923245,11220751074923245,21966504204443309,21968916782942381,21966504204443309,21968916782942381,11220751074923245,11220751074923245,21966504204443309,21971329361441453,21966504204443309,21971329361441453,13433140807924965,13445175900147433,11221124006243045,13445175900147433,13445175900147433,20387430438127049,13445175900147433,21966504204443301,11220751074923249,11220751074923249,11220751074923249,11220751074923249,21966504204443313,20387430438127049,21966504204443313,20387430438127049,139427,20398286707483849,24178843292249809,24178843292249809,20398286707483849,22913482737623685,22913482737623685,15970127893344325,15970127893344325,819267980897925,21346255802426537,21966504204443345,21966504204443345,15989465072894021,4939878233577285] goodNil (by decide +kernel)

private def bank264 : List CoreWord := [u32,u67,u104,u126,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny264 : Deny cGoal 7 bank264 := compactStep widthPos cGoal cutRows 6 bank264 [] [21966504204443305,21966504204443305,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank265 : List CoreWord := [u32,u67,u104,u139,u173,u216,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny265 : Deny cGoal 7 bank265 := compactStep widthPos cGoal cutRows 6 bank265 [] [21966504204443273,21966504204443273,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank266 : List CoreWord := [u32,u67,u104,u139,u156,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny266 : Deny cGoal 8 bank266 := compactStep widthPos cGoal cutRows 7 bank266 [bank264,bank265] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,0,21966504204443345,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,20385105074686597,20385105074686593,139491,6164059926217457,20385105074686593,21966504204443377,21966504204443377] (goodCons deny264 (goodCons deny265 goodNil)) (by decide +kernel)

private def bank267 : List CoreWord := [u32,u67,u104,u115,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny267 : Deny cGoal 7 bank267 := compactStep widthPos cGoal cutRows 6 bank267 [] [21966504204443273,21966504204443273,25759022355095217,25759022355095217,20385105074686593,20385105074686593,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank268 : List CoreWord := [u32,u67,u104,u146,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny268 : Deny cGoal 7 bank268 := compactStep widthPos cGoal cutRows 6 bank268 [] [24178843292249737,24178843292249737,25759086813299409,25759086813299409] goodNil (by decide +kernel)

private def bank269 : List CoreWord := [u32,u67,u104,u139,u154,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny269 : Deny cGoal 7 bank269 := compactStep widthPos cGoal cutRows 6 bank269 [] [21966504204443305,21966504204443305,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank270 : List CoreWord := [u32,u67,u104,u139,u173,u213,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny270 : Deny cGoal 7 bank270 := compactStep widthPos cGoal cutRows 6 bank270 [] [21966504204443273,21966504204443273,21966568661717157,25759087410785445,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank271 : List CoreWord := [u32,u67,u104,u128,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny271 : Deny cGoal 8 bank271 := compactStep widthPos cGoal cutRows 7 bank271 [bank267,bank268,bank269,bank270] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204452037,20398286707483881,21966504204443313,0,21966504204443313,21966504204443313,21966504204443313,2,21966504204443313,21966504204443313,20385105074686593,6164059926217425,21966504204443345,4,21966504204443345,21966504204443345,21966504204443345,6,21966504204443345,21966504204443345,21966504204443345,21966504204443345,25759022355095249,25759022355095249,20385105074686597,148959,6164059926217457,20385105074686593,20385105074686593,21966504204443377,21966504204443377] (goodCons deny267 (goodCons deny268 (goodCons deny269 (goodCons deny270 goodNil)))) (by decide +kernel)

private def bank272 : List CoreWord := [u32,u45,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny272 : Deny cGoal 7 bank272 := compactStep widthPos cGoal cutRows 6 bank272 [] [22598590633177737,22598590633177737,20389939369573985,11857823331490341,22598590633177809,22598590633177809] goodNil (by decide +kernel)

private def bank273 : List CoreWord := [u32,u86,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny273 : Deny cGoal 7 bank273 := compactStep widthPos cGoal cutRows 6 bank273 [] [24183668449247881,24183668449247881,25763911970297553,25763911970297553] goodNil (by decide +kernel)

private def bank274 : List CoreWord := [u32,u67,u84,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny274 : Deny cGoal 8 bank274 := compactStep widthPos cGoal cutRows 7 bank274 [bank272,bank273] [7112207880510157,7112207880510157,21966504204443309,24181255870748845,21966504204443309,24181255870748845,6164059926217425,6164059926217425,21966504204443309,24183668449247917,0,21966504204443309,7112207880510157,2,24183668449247917,7112207880510157,6164059926217425,6164059926217425,20398286707483849,20398286707483849,20398286707483849,20398286707483849,24178843292249777,24178843292249777,6164059926217425,6164059926217425,20385105074686597,20385105074686597,24178843292249809,24178843292249809,15970127893344325,13433103975202033,6164059926217457,6164059926217457,20398286707483849,20398286707483849,6164059926217429,6164059926217429,20385105074686641,148959,6164059926217461,20385105074686641,6164059926217461,799847927721633,799847927721633] (goodCons deny272 (goodCons deny273 goodNil)) (by decide +kernel)

private def bank275 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u242]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny275 : Deny cGoal 8 bank275 := compactStep widthPos cGoal cutRows 7 bank275 [] [7112207880510121,7112207880510121,6164059926217389,6164059926217389,21966504204443309,24181255870748845,21966504204443309,24181255870748845,6164059926217389,6164059926217389,21966504204443309,24183668449247917,21966504204443309,24183668449247917,20398286707483817,20398286707483817,6164442065717957,20398286707483849,20398286707483849,20398286707483849,20398286707483849,24178843292249765,6164059926217393,6164059926217393,6164059926217425,6164059926217425,24178843292249777,6164059926217425,24178843292249777,6164059926217425,139491,6164059926217425,21966504204443377,21966504204443377,6164059926217425,20385105074686597,20385105074686597,799847927721601,799847927721601,24178843292249809,15970127893344325,24178843292249809,13434319630790633,6164059926217457,6164059926217457] goodNil (by decide +kernel)

private def bank276 : List CoreWord := [u32,u67,u87,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny276 : Deny cGoal 7 bank276 := compactStep widthPos cGoal cutRows 6 bank276 [] [21966504204443309,21966504204443309,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank277 : List CoreWord := [u32,u67,u104,u139,u173,u190,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny277 : Deny cGoal 8 bank277 := compactStep widthPos cGoal cutRows 7 bank277 [bank276] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,20385105074686597,6164059926217425,6164059926217425,0,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,151031,21966504204443345,21966504204443345] (goodCons deny276 goodNil) (by decide +kernel)

private def bank278 : List CoreWord := [u32,u67,u104,u139,u173,u229,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny278 : Deny cGoal 7 bank278 := compactStep widthPos cGoal cutRows 6 bank278 [] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966568661708453,24822891216577737,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank279 : List CoreWord := [u32,u67,u104,u120,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny279 : Deny cGoal 8 bank279 := compactStep widthPos cGoal cutRows 7 bank279 [bank278] [21966504204443305,21966504204443305,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443341,21966504204443341,21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759086813299405,25759086813299405,21966504204443301,21966504204443301,20398286707483849,20398286707483849,21966568661708485,24822891216577769,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686597,6164059926217425,20385105074686597,6164059926217425,0,21966504204443345,21966504204443345,21966504204443345,21966504204443345,25759086813299409,25759086813299409,21966504204443377,148983,21966504204443377,21966504204443377,21966504204443377] (goodCons deny278 goodNil) (by decide +kernel)

private def bank280 : List CoreWord := [u32,u67,u87,u104,u139,u173,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny280 : Deny cGoal 7 bank280 := compactStep widthPos cGoal cutRows 6 bank280 [] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759086813299373,25759086813299373,25759086813299365,24822891778917321,25759086813299377,25759086813299377,21966504204443345,21966504204443345] goodNil (by decide +kernel)

private def bank281 : List CoreWord := [u32,u67,u87,u104,u139,u173,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny281 : Deny cGoal 8 bank281 := compactStep widthPos cGoal cutRows 7 bank281 [bank4,bank23,bank280,bank278] [21966504204443345,0,21966504204443345,21966504204443345,2,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443337,24845829357130989,21966504204443337,24845829357130989,21966504204443349,21966504204443349,21966504204443349,21966504204443349,20385105074686633,799847927721649,20385105074686633,799847927721649,21966504204443381,21966504204443381,21966504204443381,21966504204443381,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443337,20398286707483789,21966504204443337,20398286707483789,21966504204443349,21966504204443349,21966504204443349,21966504204443349,20385105074686633,799847927721649,20385105074686633,799847927721649,21966504204443381,21966504204443381,21966504204443381,21966504204443381,25759086813299401,24822891778917357,25759086813299401,24822891778917357,21966504204443349,21966504204443349,21966504204443349,21966504204443349,24809764833803945,15970127893344357,24809764833803945,14381183148303093,4,6,21966504204443381,6164059926217381,6164059926217381,20398286707483821,20398286707483821,20398286707483821,20398286707483821,20398286707483821,20398286707483821,21966504204443365,21966504204443365,20398286707483821,20398286707483821,799847927721685,799847927721685,799847927721685,799847927721685,21966504204443385,21966504204443385,21966504204443385,21966504204443385,20385105074686661,20385105074686661,799847927721685,799847927721685] (goodCons deny4 (goodCons deny23 (goodCons deny280 (goodCons deny278 goodNil)))) (by decide +kernel)

private def bank282 : List CoreWord := [u32,u67,u87,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny282 : Deny cGoal 8 bank282 := compactStep widthPos cGoal cutRows 7 bank282 [bank280] [21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443345,21966504204443345,21966504204443345,21966504204443345,24178843292249765,13445175900147433,24178843292249765,22926632422421737,21966504204443313,21966504204443313,21966504204443313,21966504204443313,22913482737623685,20398286707483849,22913482737623685,11220751074923249,21966504204443345,21966504204443345,21966504204443345,21966504204443345,25759059188757189,24178870916792005,22926632703591401,24822891497747689,21966504204443349,21966504204443349,21966504204443349,21966504204443349,24809741813352101,22913505758075557,20398286707483785,14381182867133173,21966504204443381,148983,21966504204443381,21966504204443381,0,21966504204443381,21966504204443381] (goodCons deny280 goodNil) (by decide +kernel)

private def bank283 : List CoreWord := [u32,u67,u104,u139,u173,u229,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny283 : Deny cGoal 8 bank283 := compactStep widthPos cGoal cutRows 7 bank283 [bank5,bank24,bank97,bank102,bank153,bank158,bank216,bank219,bank250,bank258,bank276,bank280] [21966504204443309,0,21966504204443309,21966504204443309,2,21966504204443309,21966504204443305,21346255802426501,21966504204443305,25793922202253965,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686601,6164059926217457,20385105074686601,6164059926217457,21966504204443345,4,21966504204443345,21966504204443345,6,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443305,20398286707483885,21966504204443305,20398286707483885,21966504204443313,21966504204443313,21966504204443313,21966504204443313,20385105074686601,6164059926217457,20385105074686601,6164059926217457,8,21966504204443345,21966504204443345,10,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,6164059926217445,6164059926217445,20398286707483885,20398286707483885,20398286707483885,20398286707483885,20398286707483885,20398286707483885,21966504204443333,12,21966504204443333,20398286707483885,14,20398286707483885,21346255802426541,21346255802426541,21346255802426541,21346255802426541,6164059926217461,6164059926217461,6164059926217461,6164059926217461,21966504204443349,16,21966504204443349,21966504204443349,18,21966504204443349,21966504204443349,21966504204443349,21966504204443349,21966504204443349,20385105074686629,20385105074686629,6164059926217461,6164059926217461,15970127893344361,21346255802426573,15970127893344361,21346255802426573,20,22,21966504204443381] (goodCons deny5 (goodCons deny24 (goodCons deny97 (goodCons deny102 (goodCons deny153 (goodCons deny158 (goodCons deny216 (goodCons deny219 (goodCons deny250 (goodCons deny258 (goodCons deny276 (goodCons deny280 goodNil)))))))))))) (by decide +kernel)

private def bank284 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229,u246]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny284 : Deny cGoal 8 bank284 := compactStep widthPos cGoal cutRows 7 bank284 [bank280] [21966504204443273,21966504204443273,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759086813299373,25759086813299373,21966504204443309,21966504204443309,21966504204443309,21966504204443309,25759059188757157,24178870916791973,21346255802426505,21346255802426505,21966568661708453,21346255802426505,13445175900147433,22929063663305965,13445175900147433,13433103975202021,21966504204443313,21966504204443313,21966504204443313,21966504204443313,25759086813299377,25759086813299377,21966504204443313,21966504204443313,21966504204443313,21966504204443313,24809741813352069,22913505758075525,20398286707483881,21346255802426537,20398286707483849,13434319630790633,20398286707483849,13434319630790633,151031,21966504204443345,21966504204443345,21966504204443345,0,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345,21966504204443345] (goodCons deny280 goodNil) (by decide +kernel)

private def bank285 : List CoreWord := [u32,u67,u104,u139,u173,u201,u229]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem deny285 : Deny cGoal 9 bank285 := compactStep widthPos cGoal cutRows 8 bank285 [bank1,bank6,bank7,bank8,bank25,bank26,bank29,bank30,bank35,bank39,bank50,bank51,bank54,bank55,bank58,bank61,bank66,bank67,bank78,bank79,bank82,bank83,bank94,bank98,bank101,bank103,bank106,bank107,bank110,bank111,bank122,bank123,bank124,bank125,bank126,bank127,bank128,bank129,bank132,bank135,bank138,bank139,bank154,bank157,bank159,bank160,bank161,bank166,bank171,bank174,bank185,bank186,bank187,bank188,bank199,bank200,bank201,bank202,bank213,bank217,bank218,bank220,bank231,bank232,bank233,bank234,bank237,bank240,bank241,bank242,bank245,bank251,bank252,bank259,bank260,bank261,bank262,bank263,bank266,bank271,bank274,bank275,bank277,bank279,bank281,bank282,bank283,bank284] [0,2,4,6,8,10,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,124,126,128,130,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,172,174] (goodCons deny1 (goodCons deny6 (goodCons deny7 (goodCons deny8 (goodCons deny25 (goodCons deny26 (goodCons deny29 (goodCons deny30 (goodCons deny35 (goodCons deny39 (goodCons deny50 (goodCons deny51 (goodCons deny54 (goodCons deny55 (goodCons deny58 (goodCons deny61 (goodCons deny66 (goodCons deny67 (goodCons deny78 (goodCons deny79 (goodCons deny82 (goodCons deny83 (goodCons deny94 (goodCons deny98 (goodCons deny101 (goodCons deny103 (goodCons deny106 (goodCons deny107 (goodCons deny110 (goodCons deny111 (goodCons deny122 (goodCons deny123 (goodCons deny124 (goodCons deny125 (goodCons deny126 (goodCons deny127 (goodCons deny128 (goodCons deny129 (goodCons deny132 (goodCons deny135 (goodCons deny138 (goodCons deny139 (goodCons deny154 (goodCons deny157 (goodCons deny159 (goodCons deny160 (goodCons deny161 (goodCons deny166 (goodCons deny171 (goodCons deny174 (goodCons deny185 (goodCons deny186 (goodCons deny187 (goodCons deny188 (goodCons deny199 (goodCons deny200 (goodCons deny201 (goodCons deny202 (goodCons deny213 (goodCons deny217 (goodCons deny218 (goodCons deny220 (goodCons deny231 (goodCons deny232 (goodCons deny233 (goodCons deny234 (goodCons deny237 (goodCons deny240 (goodCons deny241 (goodCons deny242 (goodCons deny245 (goodCons deny251 (goodCons deny252 (goodCons deny259 (goodCons deny260 (goodCons deny261 (goodCons deny262 (goodCons deny263 (goodCons deny266 (goodCons deny271 (goodCons deny274 (goodCons deny275 (goodCons deny277 (goodCons deny279 (goodCons deny281 (goodCons deny282 (goodCons deny283 (goodCons deny284 goodNil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coreBound : ∀ d, Walk tCore d rawCore → 9 < d :=
  packedRoot _ cutRows 9 _ bank285 (by decide +kernel) (by decide +kernel) deny285 (by decide +kernel)

private def stock0 : List (Wd 264) := [BitVec.ofNat 264 0x101096600014901295555bab76dfbbf8430312cc1106932673ff, BitVec.ofNat 264 0x518500498c498c6666dcdbb6dddb88404a30f229b1cdb9ccc, BitVec.ofNat 264 0x800000000000000000000000000000000000000000000000000000000000000000, BitVec.ofNat 264 0x4861d04461e071f07878ef1dc76eed10898c3f0cce3e0e3e0f0, BitVec.ofNat 264 0x210607400787e007e002aff0fe1f87f0fe30e0fc00f0fc00fc00ff, BitVec.ofNat 264 0xc000000000003e07e80007f80003652807ff001ff8ff1fc0ff0000ff0000ffff00, BitVec.ofNat 264 0x3fe8000003b96128000007ffffe000ffe7ff000000ffffff000000, BitVec.ofNat 264 0x1ef978a2a8000000000007ffffffff0007ffffffff000000000000]
private def goal0 : Wd 264 := BitVec.ofNat 264 0x8000000000000000000000000000000007ffffffffffffffffffffffffffffffff

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem floorAll (j : Nat) (w : Walk goal0 j stock0) : 10 < j := by
  obtain ⟨a, ha, hw⟩ := checkedDrop (n := 262) (by decide : 262 ≤ 264)
    (⟨262,by decide⟩ : Fin 264) ⟨263,by decide⟩ (t := goal0) (by decide +kernel)
    (by unfold FlatW; decide +kernel) w rawCore (by decide +kernel)
  have eq : truncW 262 goal0 = tCore := by decide +kernel
  rw [eq] at hw
  have := coreBound a hw
  omega

private def selected (r : Fin 264) (i : Fin 8) : Bool := (stock0.getD i.val 0).getLsbD r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem selectStart (r : Fin 264) : stock0.map (laneW r) = List.ofFn (selected r) := by
  apply List.ext_getElem
  · simp [List.length_map]; rfl
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, selected, laneW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem chosenTruth : ∀ r, laneW r goal0 = hcsTarget (selected r) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem result (gates : List Gate) (o : Nat) (fan : FanInTwo ⟨gates,o⟩)
    (ev : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates,o⟩ (List.ofFn x) = hcsTarget x) :
    ∃ (gs' : List Gate) (o' : Nat), (∀ g ∈ gs', (g.op = GateOp.and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
    gs'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, Circuit.eval ⟨gs',o'⟩ (List.ofFn x) = hcsTarget x := by
  by_cases hn : ∃ g ∈ gates, g.op = .not
  · have c := floorAll _ (modelW _ _ selected hcsTarget selectStart chosenTruth ⟨gates,o⟩ fan ev)
    have h := countNot ⟨gates,o⟩ hn
    change costW gates < gates.length at h
    change 10 < costW gates at c
    exact ⟨gs,19,upperBasis,by change 12 ≤ gates.length; omega,upperEval⟩
  · refine ⟨gates,o,?_,le_rfl,ev⟩
    intro g hg
    obtain ⟨op,len⟩ := fan g hg
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.imp_right (fun k => k.resolve_right (fun h => hn ⟨g,hg,h⟩)),len⟩
end PEqualNP.Outside.L_meta_117781

theorem PEqualNP.Outside.L_meta_117781 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 3, 6, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o h _ ev
  exact PEqualNP.Outside.L_meta_117781.result gates o h ev
