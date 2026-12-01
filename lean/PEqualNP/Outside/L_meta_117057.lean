import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_117057

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private abbrev Wd (m : Nat) := BitVec m

private def HasW {m} (S : List (Wd m)) (x : Wd m) : Prop :=
  x = 0 ∨ x = ~~~0 ∨ ∃ a ∈ S, x = a ∨ x = ~~~a

private theorem oldW {S : List (Wd m)} {x} (h : x ∈ S) : HasW S x :=
  .inr (.inr ⟨x, h, .inl rfl⟩)

private theorem negW {S : List (Wd m)} {x} (h : HasW S x) : HasW S (~~~x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · exact .inr (.inr ⟨_, ha, .inr rfl⟩)
  · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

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

private theorem padW {t : Wd m} {k S} (h : Walk t k S) : Walk t (k+1) S := by
  induction h with
  | stop h => exact .stop h
  | step a b rest ih => exact .step a b ih

private def truncW {m} (n : Nat) (x : Wd m) : Wd n := x.extractLsb' 0 n

private theorem cutNeg {m n} (hn : n ≤ m) (x : Wd m) :
    truncW n (~~~x) = ~~~(truncW n x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : i < m := by omega
  simp [truncW, hi, hm]

private theorem cutZero (m n : Nat) : truncW n (0 : Wd m) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [truncW]

private theorem cutHas {m n} (hn : n ≤ m) {S : List (Wd m)} {T : List (Wd n)}
    (sub : ∀ x ∈ S, HasW T (truncW n x)) {x} (h : HasW S x) : HasW T (truncW n x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · exact .inl (cutZero ..)
  · exact .inr (.inl (by rw [cutNeg hn, cutZero]))
  · exact sub _ ha
  · rw [cutNeg hn]; exact negW (sub a ha)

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

private theorem hasBok {s : List (Wd m)} {x} (h : hasB s x = true) : HasW s x := by
  simp only [hasB, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  exact h.elim (fun h => h.elim Or.inl (fun h => .inr (.inl h))) (fun h => .inr (.inr h))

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

private theorem normNeg (a : Wd m) : normW (~~~a) = normW a := by
  simp only [normW, BitVec.not_not, min_comm]

private theorem normPhase (a : Wd m) : a = normW a ∨ a = ~~~(normW a) := by
  unfold normW; rw [Nat.min_def]
  split
  · exact .inl (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  · exact .inr (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.not_not])

private def mixes {m} (a b : Wd m) : List (Wd m) :=
  [normW (a &&& b), normW ((~~~a) &&& b), normW (a &&& (~~~b)), normW ((~~~a) &&& (~~~b))]

private theorem mixedOf (a b x y : Wd m) (ha : a = x ∨ a = ~~~x) (hb : b = y ∨ b = ~~~y) :
    normW (a &&& b) ∈ mixes x y := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [mixes]

private def pool {m} (S : List (Wd m)) : Finset (Wd m) := (S.map normW).toFinset.erase 0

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

private theorem liveSize {t : Wd m} {k S} (l : LiveW t k S) : S.card ≤ k+1 := by
  induction l with
  | stop => simp
  | @step k a b z R ne fresh nz op tail ih =>
    have h : z ∉ R := fun h => fresh (by simp [h])
    rw [Finset.card_insert_of_notMem h] at ih
    have h1 := Finset.card_insert_le a (insert b R)
    have h2 := Finset.card_insert_le b R
    omega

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

private theorem sameNeg {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (~~~x) := by
  unfold SameW at *
  simp only [BitVec.getLsbD_not, decide_eq_true i.isLt, decide_eq_true j.isLt, h]

private theorem sameNorm {i j : Fin m} {x : Wd m} (h : SameW i j x) : SameW i j (normW x) := by
  rcases normPhase x with e | e
  · rwa [← e]
  · have eq : normW x = ~~~x := (BitVec.not_not (b := normW x)).symm.trans (congrArg (fun v => ~~~v) e.symm)
    rw [eq]; exact sameNeg h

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

private theorem coverBit {i : Fin p} (w : List (Wd (p+p))) :
    (coverW w).getLsbD i = true ↔ ∃ x ∈ w, (partW x).getLsbD i = true := by
  induction w with
  | nil => simp [coverW]
  | cons a w ih =>
    change (partW a ||| coverW w).getLsbD i = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    simp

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

private theorem swapMix (a b z : Wd m) (h : z ∈ mixes a b) : z ∈ mixes b a := by
  simp only [mixes, List.mem_cons, List.not_mem_nil, or_false] at *
  rcases h with rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl (congrArg normW (BitVec.and_comm ..))
    | exact .inr (.inl (congrArg normW (BitVec.and_comm ..)))
    | exact .inr (.inr (.inl (congrArg normW (BitVec.and_comm ..))))
    | exact .inr (.inr (.inr (congrArg normW (BitVec.and_comm ..))))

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

private theorem bankArg {m} (w : List (Wd m)) (g : Gate) (i) (v : Wd m) (hv : HasW w v) :
    HasW w (rawArg w g i v) := by
  unfold rawArg
  cases g.inputs[i]? with
  | none => exact hv
  | some j =>
    by_cases h : j < w.length
    · exact oldW (by simp [List.getD_eq_getElem?_getD, h])
    · exact .inl (by simp [List.getD_eq_getElem?_getD, h])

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

private theorem countNot (C : Circuit) (notGate : ∃ g ∈ C.gates, g.op = .not) :
    costW C.gates < C.size := by
  obtain ⟨g, hg, op⟩ := notGate
  exact List.length_filter_lt_length_iff_exists.mpr ⟨g, hg, by simp [op]⟩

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


private def tCore : Wd (16+16) := BitVec.ofNat 32 65535

private def rawCore : List (Wd (16+16)) := [BitVec.ofNat 32 572715263, BitVec.ofNat 32 1145372431, BitVec.ofNat 32 2290679792]

private def normCore : List (Wd (16+16)) := [BitVec.ofNat 32 572715263, BitVec.ofNat 32 1145372431, BitVec.ofNat 32 2004287503]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem coreBound : ∀ d, Walk tCore d rawCore → 3 < d :=
  rejectedCore _ _ normCore 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)


private def stock4 : List (Wd 34) := [BitVec.ofNat 34 13457617151, BitVec.ofNat 34 1145372431, BitVec.ofNat 34 8589934592, BitVec.ofNat 34 2290679792]
private def goal4 : Wd 34 := BitVec.ofNat 34 8590000127

private theorem lift4 : ∀ d, Walk goal4 d stock4 → 4 < d := by
  intro d h
  have tc : truncW 32 goal4 = tCore := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 32) (by decide : 32 ≤ 34)
    (⟨32, by decide⟩ : Fin 34) ⟨33, by decide⟩
    (t := goal4) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h rawCore (by decide +kernel)
  rw [tc] at hjw
  have := coreBound j hjw
  omega

private def stock3 : List (Wd 36) := [BitVec.ofNat 36 13457617151, BitVec.ofNat 36 34359738368, BitVec.ofNat 36 52684979983, BitVec.ofNat 36 8589934592, BitVec.ofNat 36 2290679792]
private def goal3 : Wd 36 := BitVec.ofNat 36 42949738495

private theorem lift3 : ∀ d, Walk goal3 d stock3 → 5 < d := by
  intro d h
  have tc : truncW 34 goal3 = goal4 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 34) (by decide : 34 ≤ 36)
    (⟨34, by decide⟩ : Fin 36) ⟨35, by decide⟩
    (t := goal3) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock4 (by decide +kernel)
  rw [tc] at hjw
  have := lift4 j hjw
  omega

private def stock2 : List (Wd 38) := [BitVec.ofNat 38 13457617151, BitVec.ofNat 38 137438953472, BitVec.ofNat 38 34359738368, BitVec.ofNat 38 258843410191, BitVec.ofNat 38 8589934592, BitVec.ofNat 38 2290679792]
private def goal2 : Wd 38 := BitVec.ofNat 38 180388691967

private theorem lift2 : ∀ d, Walk goal2 d stock2 → 6 < d := by
  intro d h
  have tc : truncW 36 goal2 = goal3 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 36) (by decide : 36 ≤ 38)
    (⟨36, by decide⟩ : Fin 38) ⟨37, by decide⟩
    (t := goal2) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock3 (by decide +kernel)
  rw [tc] at hjw
  have := lift3 j hjw
  omega

private def stock1 : List (Wd 40) := [BitVec.ofNat 40 838091337983, BitVec.ofNat 40 137438953472, BitVec.ofNat 40 34359738368, BitVec.ofNat 40 258843410191, BitVec.ofNat 40 8589934592, BitVec.ofNat 40 549755813888, BitVec.ofNat 40 2290679792]
private def goal1 : Wd 40 := BitVec.ofNat 40 730144505855

private theorem lift1 : ∀ d, Walk goal1 d stock1 → 7 < d := by
  intro d h
  have tc : truncW 38 goal1 = goal2 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 38) (by decide : 38 ≤ 40)
    (⟨38, by decide⟩ : Fin 40) ⟨39, by decide⟩
    (t := goal1) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock2 (by decide +kernel)
  rw [tc] at hjw
  have := lift2 j hjw
  omega

private def stock0 : List (Wd 42) := [BitVec.ofNat 42 838091337983, BitVec.ofNat 42 137438953472, BitVec.ofNat 42 34359738368, BitVec.ofNat 42 2199023255552, BitVec.ofNat 42 258843410191, BitVec.ofNat 42 8589934592, BitVec.ofNat 42 3848290697216, BitVec.ofNat 42 2290679792]
private def goal0 : Wd 42 := BitVec.ofNat 42 2929167761407

private theorem lift0 : ∀ d, Walk goal0 d stock0 → 8 < d := by
  intro d h
  have tc : truncW 40 goal0 = goal1 := by decide +kernel
  obtain ⟨j, hj, hjw⟩ := checkedDrop (n := 40) (by decide : 40 ≤ 42)
    (⟨40, by decide⟩ : Fin 42) ⟨41, by decide⟩
    (t := goal0) (by decide +kernel) (by unfold FlatW; decide +kernel)
    h stock1 (by decide +kernel)
  rw [tc] at hjw
  have := lift1 j hjw
  omega

private def target (x : Fin 8 → Bool) : Bool := decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)

private def witness : List Gate := [
  ⟨.or, [0,1]⟩, ⟨.or, [4,7]⟩, ⟨.or, [9,5]⟩, ⟨.or, [8,2]⟩,
  ⟨.and, [11,10]⟩, ⟨.or, [8,3]⟩, ⟨.and, [13,6]⟩, ⟨.and, [4,7]⟩,
  ⟨.or, [12,14]⟩, ⟨.or, [16,15]⟩]

private theorem basis : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem witnessCorrect : ∀ x : Fin 8 → Bool, Circuit.eval ⟨witness,17⟩ (List.ofFn x) = target x := by
  decide +kernel

private def selected (r : Fin 42) (i : Fin 8) : Bool := (stock0.getD i.val 0).getLsbD r

private theorem selectStart (r : Fin 42) : stock0.map (laneW r) = List.ofFn (selected r) := by
  apply List.ext_getElem
  · simp [List.length_map]; rfl
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, selected, laneW, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem chosenTruth : ∀ r, laneW r goal0 = target (selected r) := by decide +kernel



end PEqualNP.Outside.L_meta_117057

open PEqualNP.Outside.L_meta_117057 PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_117057 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 3, 6, 0, 7, 1, 7, 2, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o legal _ computes
  by_cases hn : ∃ g ∈ gates, g.op = GateOp.not
  · have c := lift0 _ (modelW _ _ selected target selectStart chosenTruth ⟨gates,o⟩ legal computes)
    change 8 < costW gates at c
    have e := countNot ⟨gates,o⟩ hn
    change costW gates < gates.length at e
    exact ⟨witness, 17, basis, by change 10 ≤ gates.length; omega, witnessCorrect⟩
  · refine ⟨gates, o, fun g hg => ⟨?_, (legal g hg).2⟩, le_rfl, computes⟩
    rcases (legal g hg).1 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact (hn ⟨g, hg, e⟩).elim
