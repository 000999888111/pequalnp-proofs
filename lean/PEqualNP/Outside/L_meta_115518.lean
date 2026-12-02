import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115518_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def nP : ℕ := 100
def fullM : ℕ := 2 ^ nP - 1
def allM : ℕ := 2 ^ (nP + nP) - 1

def opsN (a b : ℕ) : List ℕ := [Nat.land a b, Nat.lor a b]
def sp (x : ℕ) : ℕ := Nat.land (Nat.land x fullM) (Nat.xor (Nat.shiftRight x nP) fullM)
def cutN (l : List ℕ) : ℕ := List.rec 0 (fun w _ ih => Nat.lor (sp w) ih) l
def memN (z : ℕ) (l : List ℕ) : Bool := List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l
def isGoal (ws : List ℕ) : Bool :=
  List.rec false (fun w t _ => List.rec (Nat.beq w fullM) (fun _ _ _ => false) t) ws
def anyK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) : Bool :=
  List.rec false (fun c _ ih => Bool.rec ih true (f c.1 c.2)) l
def dz (base z : ℕ) : ℕ := Nat.sub fullM (Nat.lor (sp z) base)
def forceN (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
def revK (pre acc : List ℕ) (k : List ℕ → List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  List.rec (fun acc => k acc) (fun p _ ih acc => ih (p :: acc)) pre acc

def keep2 (e1 a b : ℕ) (r : List ℕ) (z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e2 _ => (e2, z :: a :: b :: r) :: tail) e1
def keepB (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keep2 e1 a b r z tail) ((e1, z :: b :: r) :: keep2 e1 a b r z tail)
    (Nat.beq (dz (Nat.lor base (sp b)) z) 0)
def keepA (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keepB e1 a b r base z tail) ((e1, z :: a :: r) :: keepB e1 a b r base z tail)
    (Nat.beq (dz (Nat.lor base (sp a)) z) 0)
def keeps (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Nat.rec tail (fun e1 _ => keepA e1 a b r base z tail) e
def cand0 (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec (keeps e a b r base z tail) ((e, z :: r) :: keeps e a b r base z tail) (Nat.beq (dz base z) 0)
def cand (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  Bool.rec tail (Bool.rec (forceN z (fun z' => cand0 e a b r base z' tail)) tail (memN z ws)) (Nat.ble thr z)
def pairK (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) (tail : List (ℕ × List ℕ)) : List (ℕ × List ℕ) :=
  cand e thr a b ws r base (Nat.land a b) (cand e thr a b ws r base (Nat.lor a b) tail)

def innerK (e thr : ℕ) (ws : List ℕ) (a : ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun b rest ih acc sk tail =>
      revK sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
        (ih (Nat.lor acc (sp b)) (b :: sk) tail)))
    post
def outerK (e thr : ℕ) (ws : List ℕ) (post : List ℕ) :
    ℕ → List ℕ → List (ℕ × List ℕ) → List (ℕ × List ℕ) :=
  List.rec (fun _ _ tail => tail)
    (fun a post ih acc pre tail =>
      innerK e thr ws a post acc pre (ih (Nat.lor acc (sp a)) (a :: pre) tail))
    post
def kids (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  List.rec [] (fun h t _ => innerK e 0 ws h t 0 [] (outerK e h ws t (sp h) [h] [])) ws
def kidsRoot (e : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  outerK e 0 ws ws 0 [] []
def node (k : ℕ) : ℕ → List ℕ → Bool :=
  Nat.rec (fun _ ws => isGoal ws)
    (fun _ ih e ws => Bool.rec (anyK ih (kids e ws)) true (isGoal ws)) k
def root (k e : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (anyK (node k) (kidsRoot e ws)) true (isGoal ws)
def cutFull (ws : List ℕ) : Bool := Nat.beq (Nat.sub fullM (cutN ws)) 0
def searchN (k : ℕ) (inputs : List ℕ) : Bool :=
  inputs.sublists.any fun ws => decide (ws.length ≤ k + 2) && cutFull ws && root k (k + 2 - ws.length) ws

theorem brec_eq {α : Type} (x y : α) (c : Bool) : (Bool.rec x y c : α) = if c = true then y else x := by
  cases c <;> rfl

theorem sp_bit (x i : ℕ) : (sp x).testBit i = (decide (i < nP) && x.testBit i && !x.testBit (nP + i)) := by
  change ((x &&& (2 ^ nP - 1)) &&& ((x >>> nP) ^^^ (2 ^ nP - 1))).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  cases decide (i < nP) <;> cases x.testBit i <;> cases x.testBit (nP + i) <;> rfl

theorem ops_sep (i : ℕ) (hi : i < nP) (a b z : ℕ) (hz : z ∈ opsN a b) (h : (sp z).testBit i = true) :
    (sp a).testBit i = true ∨ (sp b).testBit i = true := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · simp only [sp_bit, hi, decide_true, Bool.true_and] at h ⊢
    cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
    cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all
  · simp only [sp_bit, hi, decide_true, Bool.true_and] at h ⊢
    cases h1 : a.testBit i <;> cases h2 : a.testBit (nP + i) <;>
    cases h3 : b.testBit i <;> cases h4 : b.testBit (nP + i) <;> simp_all

theorem cutN_bit (l : List ℕ) (i : ℕ) : (cutN l).testBit i = true ↔ ∃ w ∈ l, (sp w).testBit i = true := by
  induction l with
  | nil => simp [show cutN [] = 0 from rfl]
  | cons w l ih =>
    rw [show cutN (w :: l) = sp w ||| cutN l from rfl, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem ge_of_bits (m x : ℕ) (h : ∀ i < m, x.testBit i = true) : 2 ^ m - 1 ≤ x := by
  have e : x % 2 ^ m = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < m
    · simp [hi, h i hi]
    · simp [hi]
  rw [← e]
  exact Nat.mod_le _ _

theorem pass_of (base z : ℕ) (hlo : ∀ i < nP, (sp z).testBit i = true ∨ base.testBit i = true) :
    Nat.beq (dz base z) 0 = true := by
  have le : fullM ≤ sp z ||| base := by
    apply ge_of_bits
    intro i hi
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact hlo i hi
  have z0 : dz base z = 0 := Nat.sub_eq_zero_of_le le
  rw [z0]; rfl

def accOK (acc : ℕ) (sk : List ℕ) : Prop :=
  ∀ w ∈ sk, ∀ i, (sp w).testBit i = true → acc.testBit i = true

theorem accOK_nil : accOK 0 [] := by simp [accOK]

theorem accOK_cons {acc : ℕ} {sk : List ℕ} (h : accOK acc sk) (b : ℕ) :
    accOK (Nat.lor acc (sp b)) (b :: sk) := by
  intro w hw i hi
  change (acc ||| sp b).testBit i = true
  rw [Nat.testBit_or, Bool.or_eq_true]
  rcases List.mem_cons.mp hw with rfl | hw
  · exact Or.inr hi
  · exact Or.inl (h w hw i hi)

theorem forceN_eq (z : ℕ) (k : ℕ → List (ℕ × List ℕ)) : forceN z k = k z := by
  cases z <;> rfl

theorem revK_eq (k : List ℕ → List (ℕ × List ℕ)) : ∀ (pre acc : List ℕ), revK pre acc k = k (pre.reverse ++ acc) := by
  intro pre
  induction pre with
  | nil => intro acc; rfl
  | cons p pre ih =>
    intro acc
    change revK pre (p :: acc) k = k ((p :: pre).reverse ++ acc)
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

theorem memN_false (z : ℕ) (l : List ℕ) (h : z ∉ l) : memN z l = false := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (Bool.rec (memN z l) true (Nat.beq z w) : Bool) = false
    cases hb : Nat.beq z w
    · exact ih (fun hm => h (List.mem_cons_of_mem _ hm))
    · exact absurd (Nat.eq_of_beq_eq_true hb) (fun e => h (e ▸ List.mem_cons_self))

theorem keep2_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keep2 e1 a b r z tail := by
  cases e1 with
  | zero => exact h
  | succ _ => exact List.mem_cons_of_mem _ h

theorem keepB_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ (keep2_mono e1 a b r z h)
  · exact keep2_mono e1 a b r z h

theorem keepA_mono {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ (keepB_mono e1 a b r base z h)
  · exact keepB_mono e1 a b r base z h

theorem keeps_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ keeps e a b r base z tail := by
  cases e with
  | zero => exact h
  | succ e1 => exact keepA_mono e1 a b r base z h

theorem cand0_mono {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ (keeps_mono e a b r base z h)
  · exact keeps_mono e a b r base z h

theorem cand_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ cand e thr a b ws r base z tail := by
  unfold cand; rw [brec_eq, brec_eq]; split
  · split
    · exact h
    · rw [forceN_eq]; exact cand0_mono e a b r base z h
  · exact h

theorem cand_eq (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hthr : thr ≤ z) (hfresh : z ∉ ws) :
    cand e thr a b ws r base z tail = cand0 e a b r base z tail := by
  unfold cand
  rw [Nat.ble_eq_true_of_le hthr, memN_false z ws hfresh]
  exact forceN_eq z _

theorem cand0_none (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz base z) 0 = true) : (e, z :: r) ∈ cand0 e a b r base z tail := by
  unfold cand0; rw [hp]; exact List.mem_cons_self

theorem cand0_of_keeps {c : ℕ × List ℕ} (e a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keeps e a b r base z tail) : c ∈ cand0 e a b r base z tail := by
  unfold cand0; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem keepA_of_keepB {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keepB e1 a b r base z tail) : c ∈ keepA e1 a b r base z tail := by
  unfold keepA; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem keepB_of_keep2 {c : ℕ × List ℕ} (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (h : c ∈ keep2 e1 a b r z tail) : c ∈ keepB e1 a b r base z tail := by
  unfold keepB; rw [brec_eq]; split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem cand0_a (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp a)) z) 0 = true) :
    (e1, z :: a :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps; change (e1, z :: a :: r) ∈ keepA e1 a b r base z tail
  unfold keepA; rw [hp]; exact List.mem_cons_self

theorem cand0_b (e1 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hp : Nat.beq (dz (Nat.lor base (sp b)) z) 0 = true) :
    (e1, z :: b :: r) ∈ cand0 (e1 + 1) a b r base z tail := by
  apply cand0_of_keeps; change (e1, z :: b :: r) ∈ keepA e1 a b r base z tail
  apply keepA_of_keepB; unfold keepB; rw [hp]; exact List.mem_cons_self

theorem cand0_ab (e2 a b : ℕ) (r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ)) :
    (e2, z :: a :: b :: r) ∈ cand0 (e2 + 2) a b r base z tail := by
  apply cand0_of_keeps; change (e2, z :: a :: b :: r) ∈ keepA (e2 + 1) a b r base z tail
  apply keepA_of_keepB; apply keepB_of_keep2; exact List.mem_cons_self

theorem pairK_hit {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base z : ℕ) (tail : List (ℕ × List ℕ))
    (hz : z ∈ opsN a b) (h : ∀ tail', c ∈ cand e thr a b ws r base z tail') :
    c ∈ pairK e thr a b ws r base tail := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold pairK
  rcases hz with rfl | rfl
  · exact h _
  · exact cand_mono _ _ _ _ _ _ _ _ (h _)

theorem pairK_mono {c : ℕ × List ℕ} (e thr a b : ℕ) (ws r : List ℕ) (base : ℕ) {tail : List (ℕ × List ℕ)}
    (h : c ∈ tail) : c ∈ pairK e thr a b ws r base tail :=
  cand_mono _ _ _ _ _ _ _ _ (cand_mono _ _ _ _ _ _ _ _ h)

theorem innerK_mono {c : ℕ × List ℕ} (e thr : ℕ) (ws : List ℕ) (a : ℕ) (post : List ℕ) :
    ∀ (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)), c ∈ tail → c ∈ innerK e thr ws a post acc sk tail := by
  induction post with
  | nil => intro _ _ _ h; exact h
  | cons b rest ih =>
    intro acc sk tail h
    change c ∈ revK sk rest (fun r => pairK e thr a b ws r (Nat.lor acc (cutN rest))
      (innerK e thr ws a rest (Nat.lor acc (sp b)) (b :: sk) tail))
    rw [revK_eq]
    exact pairK_mono _ _ _ _ _ _ _ (ih _ _ _ h)

theorem outerK_mono {c : ℕ × List ℕ} (e thr : ℕ) (ws : List ℕ) (post : List ℕ) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)), c ∈ tail → c ∈ outerK e thr ws post acc pre tail := by
  induction post with
  | nil => intro _ _ _ h; exact h
  | cons a rest ih =>
    intro acc pre tail h
    change c ∈ innerK e thr ws a rest acc pre (outerK e thr ws rest (Nat.lor acc (sp a)) (a :: pre) tail)
    exact innerK_mono _ _ _ _ _ _ _ _ (ih _ _ _ h)

theorem anyK_of_mem (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (c : ℕ × List ℕ) (hc : c ∈ l)
    (hf : f c.1 c.2 = true) : anyK f l = true := by
  induction l with
  | nil => simp at hc
  | cons d l ih =>
    change (Bool.rec (anyK f l) true (f d.1 d.2) : Bool) = true
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [hf]
    · rw [brec_eq]; split
      · rfl
      · exact ih hc

def goodKid (e z x y : ℕ) (ws : List ℕ) (kx ky : Bool) (c : ℕ × List ℕ) : Prop :=
  ∃ kept : List ℕ, c = (e - kx.toNat - ky.toNat, z :: kept) ∧ kept.Nodup ∧
    (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) ∧
    kept.length + 2 = ws.length + kx.toNat + ky.toNat

theorem goodKid_swap {e z x y : ℕ} {ws : List ℕ} {kx ky : Bool} {c : ℕ × List ℕ}
    (h : goodKid e z y x ws ky kx c) : goodKid e z x y ws kx ky c := by
  obtain ⟨kept, rfl, h1, h2, h3⟩ := h
  refine ⟨kept, by rw [Nat.sub_right_comm], h1, fun v => (h2 v).trans (by tauto), by omega⟩

theorem cut_swap {z x y : ℕ} {ws : List ℕ} {kx ky : Bool}
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ y ∧ v ≠ x) ∨ (v = y ∧ ky = true) ∨ (v = x ∧ kx = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true :=
  fun kept hk => cut kept (fun v => (hk v).trans (by tauto))

theorem pair_hit (e thr x y z : ℕ) (ws sk rest : List ℕ) (acc : ℕ) (kx ky : Bool)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hperm : (x :: y :: (sk ++ rest)).Perm ws) (hacc : accOK acc sk) (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true)
    (r : List ℕ) (hr : r.Perm (sk ++ rest)) :
    ∃ c, goodKid e z x y ws kx ky c ∧ ∀ tail', c ∈ pairK e thr x y ws r (Nat.lor acc (cutN rest)) tail' := by
  have hxyr : (x :: y :: r).Perm ws := (hr.cons y |>.cons x).trans hperm
  have hnd3 : (x :: y :: r).Nodup := hxyr.nodup_iff.mpr hnd
  have hxny : x ≠ y := fun h => (List.nodup_cons.mp hnd3).1 (h ▸ List.mem_cons_self)
  have hxr : x ∉ r := fun h => (List.nodup_cons.mp hnd3).1 (List.mem_cons_of_mem _ h)
  have hyr : y ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1
  have hndr : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).2
  have hr_mem : ∀ v, v ∈ r ↔ v ∈ ws ∧ v ≠ x ∧ v ≠ y := by
    intro v
    have hm := hxyr.mem_iff (a := v)
    simp only [List.mem_cons] at hm
    constructor
    · intro hv
      exact ⟨hm.mp (Or.inr (Or.inr hv)), fun e => hxr (e ▸ hv), fun e => hyr (e ▸ hv)⟩
    · rintro ⟨hv, h1, h2⟩
      rcases hm.mpr hv with rfl | rfl | hv
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact hv
  have hr_len : r.length + 2 = ws.length := by
    have := hxyr.length_eq; simp only [List.length_cons] at this; omega
  have r_bit : ∀ w ∈ r, ∀ i, (sp w).testBit i = true → (Nat.lor acc (cutN rest)).testBit i = true := by
    intro w hw i hi
    change (acc ||| cutN rest).testBit i = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_append.mp (hr.mem_iff.mp hw) with hs | ht
    · exact Or.inl (hacc w hs i hi)
    · exact Or.inr ((cutN_bit rest i).mpr ⟨w, ht, hi⟩)
  cases kx <;> cases ky
  · refine ⟨(e, z :: r), ⟨r, by simp, hndr, by intro v; simp [hr_mem], by simp; omega⟩, fun tail' => ?_⟩
    apply pairK_hit e thr x y ws r _ z tail' hz
    intro t'; rw [cand_eq e thr x y ws r _ z t' hthr hfresh]
    apply cand0_none
    apply pass_of
    intro i hi
    obtain ⟨w, hw, hbi⟩ := cut r (by intro v; simp [hr_mem]) i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hbi
    · exact Or.inr (r_bit w hw i hbi)
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    refine ⟨(e1, z :: y :: r), ⟨y :: r, by simp, List.nodup_cons.mpr ⟨hyr, hndr⟩,
      by intro v; simp [hr_mem]; tauto, by simp; omega⟩, fun tail' => ?_⟩
    apply pairK_hit e1.succ thr x y ws r _ z tail' hz
    intro t'; rw [cand_eq e1.succ thr x y ws r _ z t' hthr hfresh]
    apply cand0_b
    apply pass_of
    intro i hi
    obtain ⟨w, hw, hbi⟩ := cut (y :: r) (by intro v; simp [hr_mem]; tauto) i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hbi
    · right
      change ((Nat.lor acc (cutN rest)) ||| sp y).testBit i = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr hbi
      · exact Or.inl (r_bit w hw i hbi)
  · obtain ⟨e1, rfl⟩ : ∃ e1, e = e1 + 1 := ⟨e - 1, by simp at slack; omega⟩
    refine ⟨(e1, z :: x :: r), ⟨x :: r, by simp, List.nodup_cons.mpr ⟨hxr, hndr⟩,
      by intro v; simp [hr_mem]; tauto, by simp; omega⟩, fun tail' => ?_⟩
    apply pairK_hit e1.succ thr x y ws r _ z tail' hz
    intro t'; rw [cand_eq e1.succ thr x y ws r _ z t' hthr hfresh]
    apply cand0_a
    apply pass_of
    intro i hi
    obtain ⟨w, hw, hbi⟩ := cut (x :: r) (by intro v; simp [hr_mem]; tauto) i hi
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hbi
    · right
      change ((Nat.lor acc (cutN rest)) ||| sp x).testBit i = true
      rw [Nat.testBit_or, Bool.or_eq_true]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr hbi
      · exact Or.inl (r_bit w hw i hbi)
  · obtain ⟨e2, rfl⟩ : ∃ e2, e = e2 + 2 := ⟨e - 2, by simp at slack; omega⟩
    refine ⟨(e2, z :: x :: y :: r), ⟨x :: y :: r, by simp,
      List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with rfl | h; exact hxny rfl; exact hxr h,
        List.nodup_cons.mpr ⟨hyr, hndr⟩⟩,
      by intro v; simp [hr_mem]; tauto, by simp; omega⟩, fun tail' => ?_⟩
    apply pairK_hit (e2 + 2) thr x y ws r _ z tail' hz
    intro t'; rw [cand_eq (e2 + 2) thr x y ws r _ z t' hthr hfresh]
    exact cand0_ab e2 x y r _ z t'

theorem innerK_hit (e thr x y z : ℕ) (ws post : List ℕ) (kx ky : Bool)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup) (hy : y ∈ post) :
    ∀ (acc : ℕ) (sk : List ℕ) (tail : List (ℕ × List ℕ)),
      (x :: (sk ++ post)).Perm ws → accOK acc sk → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      ∃ c, goodKid e z x y ws kx ky c ∧ c ∈ innerK e thr ws x post acc sk tail := by
  induction post with
  | nil => simp at hy
  | cons b rest ih =>
    intro acc sk tail hperm hacc slack cut
    change ∃ c, goodKid e z x y ws kx ky c ∧ c ∈ revK sk rest (fun r => pairK e thr x b ws r
      (Nat.lor acc (cutN rest)) (innerK e thr ws x rest (Nat.lor acc (sp b)) (b :: sk) tail))
    rw [revK_eq]
    rcases List.mem_cons.mp hy with rfl | hy
    · have hp : (x :: y :: (sk ++ rest)).Perm ws :=
        ((List.perm_middle.symm.cons x).trans hperm)
      obtain ⟨c, hgood, hmem⟩ := pair_hit e thr x y z ws sk rest acc kx ky hz hthr hfresh hnd hp hacc slack cut
        (sk.reverse ++ rest) ((List.reverse_perm sk).append_right rest)
      exact ⟨c, hgood, hmem _⟩
    · have hp : (x :: ((b :: sk) ++ rest)).Perm ws :=
        (List.perm_middle.symm.cons x).trans hperm
      obtain ⟨c, hgood, hmem⟩ := ih hy (Nat.lor acc (sp b)) (b :: sk) tail hp (accOK_cons hacc b) slack cut
      exact ⟨c, hgood, pairK_mono _ _ _ _ _ _ _ hmem⟩

theorem opsN_comm (a b z : ℕ) (hz : z ∈ opsN a b) : z ∈ opsN b a := by
  simp only [opsN, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl
  · exact Or.inl (Nat.and_comm a b)
  · exact Or.inr (Nat.or_comm a b)

theorem outerK_hit (e thr x y z : ℕ) (ws post : List ℕ) (kx ky : Bool)
    (hz : z ∈ opsN x y) (hthr : thr ≤ z) (hfresh : z ∉ ws) (hnd : ws.Nodup)
    (hx : x ∈ post) (hy : y ∈ post) (hne : x ≠ y) :
    ∀ (acc : ℕ) (pre : List ℕ) (tail : List (ℕ × List ℕ)),
      (pre ++ post).Perm ws → accOK acc pre → kx.toNat + ky.toNat ≤ e →
      (∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
        ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) →
      ∃ c, goodKid e z x y ws kx ky c ∧ c ∈ outerK e thr ws post acc pre tail := by
  induction post with
  | nil => simp at hx
  | cons a rest ih =>
    intro acc pre tail hperm hacc slack cut
    change ∃ c, goodKid e z x y ws kx ky c ∧ c ∈ innerK e thr ws a rest acc pre
      (outerK e thr ws rest (Nat.lor acc (sp a)) (a :: pre) tail)
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ rest := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      have hp : (x :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
      exact innerK_hit e thr x y z ws rest kx ky hz hthr hfresh hnd hy' acc pre _ hp hacc slack cut
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hp : (y :: (pre ++ rest)).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := innerK_hit e thr y x z ws rest ky kx (opsN_comm x y z hz) hthr hfresh hnd hx'
          acc pre _ hp hacc (by omega) (cut_swap cut)
        exact ⟨c, goodKid_swap hgood, hmem⟩
      · have hp : ((a :: pre) ++ rest).Perm ws := List.perm_middle.symm.trans hperm
        obtain ⟨c, hgood, hmem⟩ := ih hx' hy' (Nat.lor acc (sp a)) (a :: pre) tail hp (accOK_cons hacc a) slack cut
        exact ⟨c, hgood, innerK_mono _ _ _ _ _ _ _ _ hmem⟩

theorem kids_hit (e h : ℕ) (tl : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hnd : (h :: tl).Nodup) (hx : x ∈ h :: tl) (hy : y ∈ h :: tl) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hord : x = h ∨ y = h ∨ h ≤ z) (hfresh : z ∉ h :: tl)
    (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ h :: tl ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z x y (h :: tl) kx ky c ∧ c ∈ kids e (h :: tl) := by
  change ∃ c, goodKid e z x y (h :: tl) kx ky c ∧
    c ∈ innerK e 0 (h :: tl) h tl 0 [] (outerK e h (h :: tl) tl (sp h) [h] [])
  rcases hord with rfl | rfl | hle
  · have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
    exact innerK_hit e 0 x y z (x :: tl) tl kx ky hz (Nat.zero_le _) hfresh hnd hy' 0 [] _ (List.Perm.refl _)
      accOK_nil slack cut
  · have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
    obtain ⟨c, hgood, hmem⟩ := innerK_hit e 0 y x z (y :: tl) tl ky kx (opsN_comm x y z hz) (Nat.zero_le _)
      hfresh hnd hx' 0 [] _ (List.Perm.refl _) accOK_nil (by omega) (cut_swap cut)
    exact ⟨c, goodKid_swap hgood, hmem⟩
  · by_cases hx0 : x = h
    · subst hx0
      have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left (Ne.symm hne)
      exact innerK_hit e 0 x y z (x :: tl) tl kx ky hz (Nat.zero_le _) hfresh hnd hy' 0 [] _ (List.Perm.refl _)
        accOK_nil slack cut
    · by_cases hy0 : y = h
      · subst hy0
        have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hne
        obtain ⟨c, hgood, hmem⟩ := innerK_hit e 0 y x z (y :: tl) tl ky kx (opsN_comm x y z hz) (Nat.zero_le _)
          hfresh hnd hx' 0 [] _ (List.Perm.refl _) accOK_nil (by omega) (cut_swap cut)
        exact ⟨c, goodKid_swap hgood, hmem⟩
      · have hx' : x ∈ tl := (List.mem_cons.mp hx).resolve_left hx0
        have hy' : y ∈ tl := (List.mem_cons.mp hy).resolve_left hy0
        have hacc1 : accOK (sp h) [h] := by
          intro w hw i hi
          rw [List.mem_singleton.mp hw] at hi; exact hi
        obtain ⟨c, hgood, hmem⟩ := outerK_hit e h x y z (h :: tl) tl kx ky hz hle hfresh hnd hx' hy' hne
          (sp h) [h] [] (List.Perm.refl _) hacc1 slack cut
        exact ⟨c, hgood, innerK_mono _ _ _ _ _ _ _ _ hmem⟩

theorem kidsRoot_hit (e : ℕ) (ws : List ℕ) (x y z : ℕ) (kx ky : Bool)
    (hnd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hne : x ≠ y)
    (hz : z ∈ opsN x y) (hfresh : z ∉ ws) (slack : kx.toNat + ky.toNat ≤ e)
    (cut : ∀ kept : List ℕ,
      (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ x ∧ v ≠ y) ∨ (v = x ∧ kx = true) ∨ (v = y ∧ ky = true)) →
      ∀ i < nP, ∃ w ∈ z :: kept, (sp w).testBit i = true) :
    ∃ c, goodKid e z x y ws kx ky c ∧ c ∈ kidsRoot e ws :=
  outerK_hit e 0 x y z ws ws kx ky hz (Nat.zero_le _) hfresh hnd hx hy hne 0 [] [] (List.Perm.refl _)
    accOK_nil slack cut

def run (t : ℕ) : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | av, [] => t ∈ av
  | av, (a, b, z) :: L => a ∈ av ∧ b ∈ av ∧ a ≠ b ∧ z ∈ opsN a b ∧ run t (insert z av) L

def used (t : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], v => v = t
  | (a, b, _) :: L, v => v = a ∨ v = b ∨ used t L v

def tight (t : ℕ) (av : Finset ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  run t av L ∧ ∀ L', run t av L' → L.length ≤ L'.length

theorem run_mono (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av av' : Finset ℕ), av ⊆ av' → run t av L → run t av' L := by
  intro L
  induction L with
  | nil => intro _ _ h hr; exact h hr
  | cons g L ih =>
    intro av av' h hr
    exact ⟨h hr.1, h hr.2.1, hr.2.2.1, hr.2.2.2.1, ih _ _ (Finset.insert_subset_insert _ h) hr.2.2.2.2⟩

theorem run_drop (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (z : ℕ),
    ¬ used t L z → run t (insert z av) L → run t av L := by
  intro L
  induction L with
  | nil =>
    intro av z hu hr
    exact (Finset.mem_insert.mp hr).resolve_left (fun e => hu e.symm)
  | cons g L ih =>
    intro av z hu hr
    have h1 : z ≠ g.1 := fun e => hu (Or.inl e)
    have h2 : z ≠ g.2.1 := fun e => hu (Or.inr (Or.inl e))
    have h3 : ¬ used t L z := fun h => hu (Or.inr (Or.inr h))
    refine ⟨(Finset.mem_insert.mp hr.1).resolve_left (Ne.symm h1),
      (Finset.mem_insert.mp hr.2.1).resolve_left (Ne.symm h2), hr.2.2.1, hr.2.2.2.1, ?_⟩
    exact ih (insert g.2.2 av) z h3 (by simpa [Finset.insert_comm] using hr.2.2.2.2)

theorem tight_tail {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : tight t av (g :: L)) : tight t (insert g.2.2 av) L :=
  ⟨h.1.2.2.2.2, fun L' h' => by
    have := h.2 (g :: L') ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h'⟩
    simp only [List.length_cons] at this; omega⟩

theorem tight_fresh {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : tight t av (g :: L)) : g.2.2 ∉ av := by
  intro hm
  have hr : run t av L := by simpa [Finset.insert_eq_of_mem hm] using h.1.2.2.2.2
  have := h.2 L hr; simp only [List.length_cons] at this; omega

theorem tight_used {t : ℕ} {av : Finset ℕ} {g : ℕ × ℕ × ℕ} {L : List (ℕ × ℕ × ℕ)}
    (h : tight t av (g :: L)) : used t L g.2.2 := by
  by_contra hu
  have hr := run_drop t L av g.2.2 hu h.1.2.2.2.2
  have := h.2 L hr; simp only [List.length_cons] at this; omega

theorem exists_tight {t : ℕ} {av : Finset ℕ} {L : List (ℕ × ℕ × ℕ)} (hr : run t av L) :
    ∃ L', tight t av L' ∧ L'.length ≤ L.length := by
  classical
  have hex : ∃ n, ∃ L', L'.length = n ∧ run t av L' := ⟨L.length, L, rfl, hr⟩
  obtain ⟨L', hl', hr'⟩ := Nat.find_spec hex
  exact ⟨L', ⟨hr', fun L'' h'' => hl' ▸ Nat.find_min' hex ⟨L'', rfl, h''⟩⟩,
    hl' ▸ Nat.find_min' hex ⟨L, rfl, hr⟩⟩

def normal : Finset ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | av, g :: L =>
    (∀ g2 ∈ L.head?, ¬ (g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g.2.2)) ∧ normal (insert g.2.2 av) L

def invs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | g :: L => (L.filter (fun g2 => decide (g2.2.2 < g.2.2))).length + invs L

theorem swap_invs (g1 g2 : ℕ × ℕ × ℕ) (L : List (ℕ × ℕ × ℕ)) (h : g2.2.2 < g1.2.2) :
    invs (g2 :: g1 :: L) < invs (g1 :: g2 :: L) := by
  have h1 : decide (g2.2.2 < g1.2.2) = true := decide_eq_true h
  have h2 : decide (g1.2.2 < g2.2.2) = false := decide_eq_false (Nat.not_lt_of_gt h)
  simp only [invs, List.filter_cons, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.length_cons]
  omega

theorem sort_normal (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ),
    run t av L → ∃ L', L'.length = L.length ∧ run t av L' ∧ normal av L' := by
  have aux : ∀ (m : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ),
      invs L ≤ m → run t av L → ∃ L', L'.Perm L ∧ run t av L' ∧ normal av L' := by
    intro m
    induction m with
    | zero =>
      intro L av hm hr
      refine ⟨L, List.Perm.refl _, hr, ?_⟩
      clear hr
      induction L generalizing av with
      | nil => trivial
      | cons g1 L ih =>
        simp only [invs, Nat.le_zero, Nat.add_eq_zero_iff] at hm
        refine ⟨?_, ih (insert g1.2.2 av) (by omega)⟩
        cases L with
        | nil => simp
        | cons g2 L' =>
          intro g hg hbad
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg
          subst hg
          have hc := hm.1
          simp only [List.filter_cons, decide_eq_true hbad.2.2, ite_true, List.length_cons] at hc
          omega
    | succ m ih =>
      have step : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L →
          (∃ L', L'.Perm L ∧ run t av L' ∧ invs L' < invs L) ∨ normal av L := by
        intro L
        induction L with
        | nil => intro _ _; exact Or.inr trivial
        | cons g1 L ihL =>
          intro av hr
          cases L with
          | nil => exact Or.inr ⟨by simp, trivial⟩
          | cons g2 L' =>
            by_cases hbad : g2.1 ∈ av ∧ g2.2.1 ∈ av ∧ g2.2.2 < g1.2.2
            · left
              refine ⟨g2 :: g1 :: L', List.Perm.swap g1 g2 L', ?_, swap_invs g1 g2 L' hbad.2.2⟩
              refine ⟨hbad.1, hbad.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1,
                Finset.mem_insert_of_mem hr.1, Finset.mem_insert_of_mem hr.2.1, hr.2.2.1, hr.2.2.2.1, ?_⟩
              simpa [Finset.insert_comm] using hr.2.2.2.2.2.2.2.2
            · rcases ihL (insert g1.2.2 av) hr.2.2.2.2 with ⟨L2, hp2, hr2, hi2⟩ | hno
              · left
                have hfl : (L2.filter (fun g => decide (g.2.2 < g1.2.2))).length =
                    ((g2 :: L').filter (fun g => decide (g.2.2 < g1.2.2))).length :=
                  (hp2.filter _).length_eq
                refine ⟨g1 :: L2, hp2.cons g1, ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr2⟩, ?_⟩
                show (L2.filter (fun g => decide (g.2.2 < g1.2.2))).length + invs L2 <
                  ((g2 :: L').filter (fun g => decide (g.2.2 < g1.2.2))).length + invs (g2 :: L')
                rw [hfl]; omega
              · exact Or.inr ⟨by intro g hg; simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg; subst hg; exact hbad, hno⟩
      intro L av hm hr
      rcases step L av hr with ⟨L1, hp1, hr1, hi1⟩ | hno
      · obtain ⟨L2, hp2, hr2, hn2⟩ := ih L1 av (by omega) hr1
        exact ⟨L2, hp2.trans hp1, hr2, hn2⟩
      · exact ⟨L, List.Perm.refl _, hr, hno⟩
  intro L av hr
  obtain ⟨L', hp, hr', hn⟩ := aux (invs L) L av (Nat.le_refl _) hr
  exact ⟨L', hp.length_eq, hr', hn⟩

theorem run_sep (t : ℕ) (P : ℕ → Prop) (ht : P t)
    (hstep : ∀ a b z, z ∈ opsN a b → P z → P a ∨ P b) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ), run t av L → ∃ w ∈ av, used t L w ∧ P w := by
  intro L
  induction L with
  | nil => intro av hr; exact ⟨t, hr, rfl, ht⟩
  | cons g L ih =>
    intro av hr
    obtain ⟨w, hw, hu, hp⟩ := ih (insert g.2.2 av) hr.2.2.2.2
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hstep g.1 g.2.1 g.2.2 hr.2.2.2.1 hp with h | h
      · exact ⟨g.1, hr.1, Or.inl rfl, h⟩
      · exact ⟨g.2.1, hr.2.1, Or.inr (Or.inl rfl), h⟩
    · exact ⟨w, hw, Or.inr (Or.inr hu), hp⟩

theorem single_of {t : ℕ} {ws : List ℕ} (hn : ws.Nodup) (ht : t ∈ ws) (h : ∀ v ∈ ws, v = t) : ws = [t] := by
  have sub : ws.toFinset ⊆ {t} := fun v hv => Finset.mem_singleton.mpr (h v (List.mem_toFinset.mp hv))
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at c
  match ws, ht, h, c with
  | [w], _, h, _ => rw [h w (by simp)]
  | _ :: _ :: _, _, _, c => simp at c

theorem short_of {a b : ℕ} {ws : List ℕ} (ka kb : Bool) (hn : ws.Nodup)
    (h : ∀ v ∈ ws, (v = a ∧ ka = false) ∨ (v = b ∧ kb = false)) : ws.length + ka.toNat + kb.toNat ≤ 2 := by
  have sub : ws.toFinset ⊆ (if ka = false then {a} else ∅) ∪ (if kb = false then {b} else ∅) := by
    intro v hv
    rcases h v (List.mem_toFinset.mp hv) with ⟨rfl, k⟩ | ⟨rfl, k⟩ <;> simp [k]
  have c := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup hn] at c
  have u := Finset.card_union_le (if ka = false then ({a} : Finset ℕ) else ∅) (if kb = false then {b} else ∅)
  cases ka <;> cases kb <;> simp at c u ⊢ <;> omega

theorem frontier_card (t : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ), tight t av L → ws.Nodup →
    (∀ v ∈ ws, v ∈ av ∧ used t L v) → ws.length ≤ L.length + 1 := by
  intro L
  induction L with
  | nil =>
    intro av ws _ hn hm
    cases ws with
    | nil => simp
    | cons w l =>
      have e := single_of hn ((hm w (by simp)).2 ▸ List.mem_cons_self) (fun v hv => (hm v hv).2)
      rw [e]; simp
  | cons g L ih =>
    intro av ws ht hn hm
    classical
    have hz : g.2.2 ∉ ws := fun h => tight_fresh ht (hm _ h).1
    have c1 := ih (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L v))) (tight_tail ht)
      (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem (hm v this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) false false
      (hn.filter (fun v => !decide (used t L v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L v := by simpa using hv'.2
        rcases (hm v hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, rfl⟩
        · exact Or.inr ⟨e, rfl⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L v))
    simp only [List.length_cons, Bool.toNat_false] at c1 c2 ⊢
    omega

theorem step_child (t : ℕ) (hD : ∀ i < nP, (sp t).testBit i = true) (av : Finset ℕ) (g : ℕ × ℕ × ℕ)
    (L' : List (ℕ × ℕ × ℕ)) (ws : List ℕ) (e k : ℕ) (ht : tight t av (g :: L')) (hl : L'.length ≤ k)
    (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used t (g :: L') v) (he : e + ws.length = k + 2) :
    ∃ ka kb : Bool, ka.toNat + kb.toNat ≤ e ∧ g.1 ∈ ws ∧ g.2.1 ∈ ws ∧ g.2.2 ∉ ws ∧
      ∀ kept : List ℕ,
        (∀ v, v ∈ kept ↔ (v ∈ ws ∧ v ≠ g.1 ∧ v ≠ g.2.1) ∨ (v = g.1 ∧ ka = true) ∨ (v = g.2.1 ∧ kb = true)) →
        (∀ i < nP, ∃ w ∈ g.2.2 :: kept, (sp w).testBit i = true) ∧
        (kept.Nodup → (g.2.2 :: kept).Nodup) ∧
        (∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v) := by
  classical
  have ha : g.1 ∈ ws := (hm _).mpr ⟨ht.1.1, Or.inl rfl⟩
  have hb : g.2.1 ∈ ws := (hm _).mpr ⟨ht.1.2.1, Or.inr (Or.inl rfl)⟩
  have hz : g.2.2 ∉ ws := fun h => tight_fresh ht ((hm _).mp h).1
  refine ⟨decide (used t L' g.1), decide (used t L' g.2.1), ?_, ha, hb, hz, ?_⟩
  · have c1 := frontier_card t L' (insert g.2.2 av) (g.2.2 :: ws.filter (fun v => decide (used t L' v)))
      (tight_tail ht) (List.nodup_cons.mpr ⟨fun h => hz (List.mem_filter.mp h).1, hn.filter _⟩)
      (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact ⟨Finset.mem_insert_self _ _, tight_used ht⟩
        · have := List.mem_filter.mp hv
          exact ⟨Finset.mem_insert_of_mem ((hm v).mp this.1).1, of_decide_eq_true this.2⟩)
    have c2 := short_of (a := g.1) (b := g.2.1) (decide (used t L' g.1)) (decide (used t L' g.2.1))
      (hn.filter (fun v => !decide (used t L' v)))
      (by
        intro v hv
        have hv' := List.mem_filter.mp hv
        have nu : ¬ used t L' v := by simpa using hv'.2
        rcases ((hm v).mp hv'.1).2 with e | e | e
        · exact Or.inl ⟨e, by rw [← e]; simpa using nu⟩
        · exact Or.inr ⟨e, by rw [← e]; simpa using nu⟩
        · exact absurd e nu)
    have c3 := List.length_eq_length_filter_add (l := ws) (fun v => decide (used t L' v))
    simp only [List.length_cons] at c1; omega
  · intro kept hk
    have key : ∀ v, v ∈ kept ↔ v ∈ av ∧ used t L' v := by
      intro v; rw [hk v]; constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
        · have := (hm v).mp h1
          rcases this.2 with e | e | e
          · exact absurd e h2
          · exact absurd e h3
          · exact ⟨this.1, e⟩
        · exact ⟨ht.1.1, of_decide_eq_true h⟩
        · exact ⟨ht.1.2.1, of_decide_eq_true h⟩
      · rintro ⟨h1, h2⟩
        by_cases e1 : v = g.1
        · exact Or.inr (Or.inl ⟨e1, by rw [← e1]; exact decide_eq_true h2⟩)
        · by_cases e2 : v = g.2.1
          · exact Or.inr (Or.inr ⟨e2, by rw [← e2]; exact decide_eq_true h2⟩)
          · exact Or.inl ⟨(hm v).mpr ⟨h1, Or.inr (Or.inr h2)⟩, e1, e2⟩
    have mem : ∀ v, v ∈ g.2.2 :: kept ↔ v ∈ insert g.2.2 av ∧ used t L' v := by
      intro v; rw [List.mem_cons, key v, Finset.mem_insert]; constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, tight_used ht⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun hkn => List.nodup_cons.mpr ⟨fun h => tight_fresh ht ((key _).mp h).1, hkn⟩, mem⟩
    obtain ⟨w, hw, hu, hb⟩ := run_sep t (fun w => (sp w).testBit i = true) (hD i hi)
      (fun a b z hz h => ops_sep i hi a b z hz h) L' _ ht.1.2.2.2.2
    exact ⟨w, (mem w).mpr ⟨hw, hu⟩, hb⟩

theorem isGoal_single : isGoal [fullM] = true := by
  change Nat.beq fullM fullM = true; exact Nat.beq_refl _

theorem node_complete (hD : ∀ i < nP, (sp fullM).testBit i = true) (k : ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (h : ℕ) (tl : List ℕ) (e : ℕ),
      tight fullM av L → normal av L → L.length ≤ k → (h :: tl).Nodup →
      (∀ v, v ∈ h :: tl ↔ v ∈ av ∧ used fullM L v) → e + (h :: tl).length = k + 1 →
      (∀ g ∈ L.head?, g.1 = h ∨ g.2.1 = h ∨ h ≤ g.2.2) → node k e (h :: tl) = true := by
  induction k with
  | zero =>
    intro L av h tl e hti _ hl hn hm _ _
    have hL : L = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst hL
    have e1 := single_of hn ((hm fullM).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
    rw [e1]; exact isGoal_single
  | succ k ih =>
    intro L av h tl e hti hno hl hn hm he ho
    change (Bool.rec (anyK (node k) (kids e (h :: tl))) true (isGoal (h :: tl)) : Bool) = true
    cases hg : isGoal (h :: tl)
    · change anyK (node k) (kids e (h :: tl)) = true
      cases L with
      | nil =>
        have e1 := single_of hn ((hm fullM).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
        rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
      | cons g L' =>
        obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child fullM hD av g L' (h :: tl) e k hti
          (by simpa using hl) hn hm (by simp only [List.length_cons]; omega)
        obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kids_hit e h tl g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
          hti.1.2.2.2.1 (ho g (by simp)) hz slack (fun kept hk => (hkept kept hk).1)
        apply anyK_of_mem _ _ _ hc
        obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
        apply ih L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl) (hnd hkn) hmem
        · simp only [List.length_cons] at hkl he ⊢; omega
        · intro g2 hg2
          have nn := hno.1 g2 hg2
          cases L' with
          | nil => simp at hg2
          | cons g2' L'' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
            subst hg2
            have r := hti.1.2.2.2.2
            by_cases c1 : g2'.1 = g.2.2
            · exact Or.inl c1
            · by_cases c2 : g2'.2.1 = g.2.2
              · exact Or.inr (Or.inl c2)
              · right; right
                apply Nat.le_of_not_lt; intro lt
                exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
    · rfl

theorem root_complete (hD : ∀ i < nP, (sp fullM).testBit i = true)
    (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (av : Finset ℕ) (ws : List ℕ) (e : ℕ) (hti : tight fullM av L) (hno : normal av L)
    (hl : L.length ≤ k + 1) (hn : ws.Nodup) (hm : ∀ v, v ∈ ws ↔ v ∈ av ∧ used fullM L v)
    (he : e + ws.length = k + 2) : root k e ws = true := by
  change (Bool.rec (anyK (node k) (kidsRoot e ws)) true (isGoal ws) : Bool) = true
  cases hg : isGoal ws
  · change anyK (node k) (kidsRoot e ws) = true
    cases L with
    | nil =>
      have e1 := single_of hn ((hm fullM).mpr ⟨hti.1, rfl⟩) (fun v hv => ((hm v).mp hv).2)
      rw [e1, isGoal_single] at hg; exact absurd hg (by simp)
    | cons g L' =>
      obtain ⟨ka, kb, slack, ha, hb, hz, hkept⟩ := step_child fullM hD av g L' ws e k hti
        (by simpa using hl) hn hm he
      obtain ⟨c, ⟨kept, rfl, hkn, hkm, hkl⟩, hc⟩ := kidsRoot_hit e ws g.1 g.2.1 g.2.2 ka kb hn ha hb hti.1.2.2.1
        hti.1.2.2.2.1 hz slack (fun kept hk => (hkept kept hk).1)
      apply anyK_of_mem _ _ _ hc
      obtain ⟨_, hnd, hmem⟩ := hkept kept hkm
      apply node_complete hD k L' (insert g.2.2 av) g.2.2 kept _ (tight_tail hti) hno.2 (by simpa using hl)
        (hnd hkn) hmem
      · simp only [List.length_cons] at hkl he ⊢; omega
      · intro g2 hg2
        have nn := hno.1 g2 hg2
        cases L' with
        | nil => simp at hg2
        | cons g2' L'' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg2
          subst hg2
          have r := hti.1.2.2.2.2
          by_cases c1 : g2'.1 = g.2.2
          · exact Or.inl c1
          · by_cases c2 : g2'.2.1 = g.2.2
            · exact Or.inr (Or.inl c2)
            · right; right
              apply Nat.le_of_not_lt; intro lt
              exact nn ⟨(Finset.mem_insert.mp r.1).resolve_left c1, (Finset.mem_insert.mp r.2.1).resolve_left c2, lt⟩
  · rfl

theorem anyK_append_false (f : ℕ → List ℕ → Bool) : ∀ l1 l2 : List (ℕ × List ℕ), anyK f l1 = false →
    anyK f l2 = false → anyK f (l1 ++ l2) = false := by
  intro l1
  induction l1 with
  | nil => intro _ _ h2; exact h2
  | cons d l1 ih =>
    intro l2 h1 h2
    change (Bool.rec (anyK f l1) true (f d.1 d.2) : Bool) = false at h1
    change (Bool.rec (anyK f (l1 ++ l2)) true (f d.1 d.2) : Bool) = false
    cases hd : f d.1 d.2
    · rw [hd] at h1; exact ih l2 h1 h2
    · rw [hd] at h1; exact absurd h1 (by simp)

theorem chainK (f : ℕ → List ℕ → Bool) (l : List (ℕ × List ℕ)) (i d j : ℕ) (hj : i + d = j)
    (h1 : anyK f ((l.drop i).take d) = false) (h2 : anyK f (l.drop j) = false) : anyK f (l.drop i) = false := by
  subst hj
  have h := anyK_append_false f ((l.drop i).take d) ((l.drop i).drop d) h1 (by rw [List.drop_drop]; exact h2)
  rwa [List.take_append_drop] at h

theorem root_split (k e : ℕ) (ws : List ℕ) (hg : isGoal ws = false) (h : anyK (node k) (kidsRoot e ws) = false) :
    root k e ws = false := by
  change (Bool.rec (anyK (node k) (kidsRoot e ws)) true (isGoal ws) : Bool) = false
  rw [hg]; exact h

theorem sp_fullM (i : ℕ) (hi : i < nP) : (sp fullM).testBit i = true := by
  rw [sp_bit]
  have h1 : fullM.testBit i = true := by
    change (2 ^ nP - 1).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h2 : fullM.testBit (nP + i) = false := by
    change (2 ^ nP - 1).testBit (nP + i) = false
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by omega)
  simp [hi, h1, h2]

theorem searchN_complete (k : ℕ) (inputs : List ℕ) (hn : inputs.Nodup) (L : List (ℕ × ℕ × ℕ))
    (hr : run fullM inputs.toFinset L) (hl : L.length ≤ k + 1) : searchN k inputs = true := by
  classical
  obtain ⟨L0, ht0, hl0⟩ := exists_tight hr
  obtain ⟨L1, l1, r1, n1⟩ := sort_normal fullM L0 _ ht0.1
  have ht1 : tight fullM inputs.toFinset L1 := ⟨r1, fun L' h' => l1 ▸ ht0.2 L' h'⟩
  let ws := inputs.filter (fun v => decide (used fullM L1 v))
  have hm : ∀ v, v ∈ ws ↔ v ∈ inputs.toFinset ∧ used fullM L1 v := by intro v; simp [ws]
  have hnd : ws.Nodup := hn.filter _
  have hc := frontier_card fullM L1 _ ws ht1 hnd (fun v hv => (hm v).mp hv)
  have hcut : cutFull ws = true := by
    have le : fullM ≤ cutN ws := by
      apply ge_of_bits
      intro i hi
      obtain ⟨w, hw, hu, hb⟩ := run_sep fullM (fun w => (sp w).testBit i = true) (sp_fullM i hi)
        (fun a b z hz h => ops_sep i hi a b z hz h) L1 _ r1
      exact (cutN_bit ws i).mpr ⟨w, (hm w).mpr ⟨hw, hu⟩, hb⟩
    have z0 : Nat.sub fullM (cutN ws) = 0 := Nat.sub_eq_zero_of_le le
    unfold cutFull; rw [z0]; rfl
  have hroot := root_complete sp_fullM k L1 _ ws (k + 2 - ws.length) ht1 n1 (by omega) hnd hm (by omega)
  unfold searchN
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr List.filter_sublist, by simp [hcut, hroot]; omega⟩

def evalGate (w : List ℕ) (g : Gate) : ℕ :=
  match g.op, g.inputs with
  | .and, [] => allM
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => Nat.land (w.getD i 0) (w.getD j 0)
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => Nat.lor (w.getD i 0) (w.getD j 0)
  | _, _ => 0

def evalGates (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun acc g => acc ++ [evalGate acc g]) w

def holds (av : Finset ℕ) (z : ℕ) : Prop := z = 0 ∨ z = allM ∨ z ∈ av

def Bounded (x : ℕ) : Prop := x &&& allM = x

theorem bounded_zero : Bounded 0 := by simp [Bounded]
theorem bounded_allM : Bounded allM := by simp [Bounded]
theorem bounded_and {x y : ℕ} (hx : Bounded x) : Bounded (x &&& y) := by
  unfold Bounded at *; rw [Nat.and_right_comm, hx]
theorem bounded_or {x y : ℕ} (hx : Bounded x) (hy : Bounded y) : Bounded (x ||| y) := by
  unfold Bounded at *; rw [Nat.and_or_distrib_right, hx, hy]

theorem and_allM_of {x : ℕ} (hx : Bounded x) : x &&& allM = x := hx
theorem allM_and_of {x : ℕ} (hx : Bounded x) : allM &&& x = x := by rw [Nat.and_comm]; exact hx
theorem or_allM_of {x : ℕ} (hx : Bounded x) : x ||| allM = allM := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun n => n.testBit i) hx
  simp only [Nat.testBit_and] at this
  rw [Nat.testBit_or]; cases h : allM.testBit i
  · simp [h] at this; simp [this]
  · simp
theorem allM_or_of {x : ℕ} (hx : Bounded x) : allM ||| x = allM := by rw [Nat.or_comm]; exact or_allM_of hx

theorem getD_mem_prop {P : ℕ → Prop} {w : List ℕ} (hw : ∀ u ∈ w, P u) (h0 : P 0) (i : ℕ) : P (w.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => simpa using h0
  | some u => simpa using hw u (List.mem_of_getElem? h)

theorem getD_map_bit (w : List ℕ) (k i : ℕ) :
    (w.map (fun x => x.testBit k)).getD i false = (w.getD i 0).testBit k := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem evalGate_bounded {w : List ℕ} (hb : ∀ u ∈ w, Bounded u) (g : Gate) : Bounded (evalGate w g) := by
  have rd := getD_mem_prop hb bounded_zero
  unfold evalGate; split
  · exact bounded_allM
  · exact rd _
  · exact bounded_and (rd _)
  · exact bounded_zero
  · exact rd _
  · exact bounded_or (rd _) (rd _)
  · exact bounded_zero

theorem evalGate_bit {b : ℕ} (hb : b < nP + nP) (w : List ℕ) (g : Gate)
    (hg : (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) :
    (evalGate w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have hall : allM.testBit b = true := by
    change (2 ^ (nP + nP) - 1).testBit b = true
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map_bit]
  rcases hop with rfl | rfl
  · match ins, hlen with
    | [], _ => simp [evalGate, GateOp.eval, hall]
    | [i], _ => simp [evalGate, GateOp.eval]
    | [i, j], _ => simp [evalGate, GateOp.eval]
  · match ins, hlen with
    | [], _ => simp [evalGate, GateOp.eval]
    | [i], _ => simp [evalGate, GateOp.eval]
    | [i, j], _ => simp [evalGate, GateOp.eval]

theorem evalGates_bit {b : ℕ} (hb : b < nP + nP) (gs : List Gate) :
    ∀ (w : List ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) →
      (evalGates gs w).map (fun x => x.testBit b) =
        gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)])
          (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro _ _; rfl
  | cons g gs ih =>
    intro w hg
    rw [evalGates, List.foldl_cons, List.foldl_cons, ← evalGate_bit hb w g (hg g List.mem_cons_self)]
    have h := ih (w ++ [evalGate w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at h
    exact h

theorem evalGates_bounded (gs : List Gate) :
    ∀ (w : List ℕ), (∀ u ∈ w, Bounded u) → ∀ u ∈ evalGates gs w, Bounded u := by
  induction gs with
  | nil => intro _ hw; exact hw
  | cons g gs ih =>
    intro w hw
    apply ih (w ++ [evalGate w g])
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hw g

theorem compile_mono (hnP : 0 < nP) (gs : List Gate) (out : ℕ) :
    ∀ (w : List ℕ) (av : Finset ℕ),
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) →
      (∀ u ∈ w, Bounded u) → (∀ u ∈ w, holds av u) →
      (evalGates gs w).getD out 0 = fullM →
      ∃ L : List (ℕ × ℕ × ℕ), L.length ≤ gs.length ∧ run fullM av L := by
  induction gs with
  | nil =>
    intro w av _ _ hw hout
    have hf : holds av fullM := hout ▸ getD_mem_prop hw (.inl rfl) out
    have hne0 : fullM ≠ 0 := by
      intro h; have := congrArg (fun n => n.testBit 0) h
      change (2 ^ nP - 1).testBit 0 = false at this
      rw [Nat.testBit_two_pow_sub_one] at this; simp [hnP] at this
    have hneA : fullM ≠ allM := by
      intro h; have := congrArg (fun n => n.testBit nP) h
      change (2 ^ nP - 1).testBit nP = (2 ^ (nP + nP) - 1).testBit nP at this
      rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one] at this
      have h2 : nP < nP + nP := by omega
      simp [h2] at this
    rcases hf with h | h | h
    · exact absurd h hne0
    · exact absurd h hneA
    · exact ⟨[], Nat.le_refl _, h⟩
  | cons g gs ih =>
    intro w av hg hb hw hout
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have hbw : ∀ u ∈ w ++ [evalGate w g], Bounded u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · rw [List.mem_singleton.mp hu]; exact evalGate_bounded hb g
    have stay : holds av (evalGate w g) → ∃ L, L.length ≤ (g :: gs).length ∧ run fullM av L := by
      intro hz
      obtain ⟨L, hl, hr⟩ := ih (w ++ [evalGate w g]) av hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hz) hout
      exact ⟨L, by simp; omega, hr⟩
    have stepAdd (a b z : ℕ) (ha : a ∈ av) (hb' : b ∈ av) (hab : a ≠ b) (hz : z ∈ opsN a b)
        (heq : evalGate w g = z) : ∃ L, L.length ≤ (g :: gs).length ∧ run fullM av L := by
      obtain ⟨L, hl, hr⟩ := ih (w ++ [evalGate w g]) (insert z av) hgs hbw (fun u hu => by
        rcases List.mem_append.mp hu with hu | hu
        · rcases hw u hu with h | h | h
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (Finset.mem_insert_of_mem h))
        · rw [List.mem_singleton.mp hu, heq]; exact .inr (.inr (Finset.mem_insert_self _ _))) hout
      exact ⟨(a, b, z) :: L, by simp; omega, ha, hb', hab, hz, hr⟩
    obtain ⟨op, ins⟩ := g
    obtain ⟨hop, hlen⟩ := hg ⟨op, ins⟩ List.mem_cons_self
    have rdh := getD_mem_prop hw (.inl rfl)
    have rdb := getD_mem_prop hb bounded_zero
    rcases hop with rfl | rfl
    · match ins, hlen with
      | [], _ => exact stay (.inr (.inl rfl))
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay; left; dsimp only [evalGate]; rw [ha0]; exact Nat.zero_and _
        · apply stay
          rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha1]; exact allM_and_of (rdb j)]
          exact rdh j
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay; left; dsimp only [evalGate]; rw [hb0]; exact Nat.and_zero _
          · apply stay
            rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb1]; exact and_allM_of (rdb i)]
            exact .inr (.inr haM)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.and, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.and_self _]
              exact .inr (.inr hbM)
            · exact stepAdd (w.getD i 0) (w.getD j 0) (Nat.land (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl
    · match ins, hlen with
      | [], _ => exact stay (.inl rfl)
      | [i], _ => exact stay (rdh i)
      | [i, j], _ =>
        rcases rdh i with ha0 | ha1 | haM
        · apply stay
          rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [ha0]; exact Nat.zero_or _]
          exact rdh j
        · apply stay; right; left; dsimp only [evalGate]; rw [ha1]; exact allM_or_of (rdb j)
        · rcases rdh j with hb0 | hb1 | hbM
          · apply stay
            rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD i 0 by dsimp only [evalGate]; rw [hb0]; exact Nat.or_zero _]
            exact .inr (.inr haM)
          · apply stay; right; left; dsimp only [evalGate]; rw [hb1]; exact or_allM_of (rdb i)
          · by_cases hab : w.getD i 0 = w.getD j 0
            · apply stay
              rw [show evalGate w ⟨.or, [i, j]⟩ = w.getD j 0 by dsimp only [evalGate]; rw [hab]; exact Nat.or_self _]
              exact .inr (.inr hbM)
            · exact stepAdd (w.getD i 0) (w.getD j 0) (Nat.lor (w.getD i 0) (w.getD j 0)) haM hbM hab (by simp [opsN]) rfl

def rw0 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8010410000000040 64) 0x100024900000000f) 64) 0xffffff0000000fff)
def rw1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11 64) 0x40000060c181082) 64) 0x23330020003ffff0) 64) 0xfff000)
def rw2 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe0 64) 0x6186183060e01d) 64) 0xc4444900ffc00000) 64) 0x3ff000000)
def rw3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe 64) 0x7b8e38e1c3870f20) 64) 0x888924f00000000) 64) 0xfc00000000)
def rw4 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 64) 0x80104102040810c0) 64) 0x3111249f07c00000) 64) 0xfc1f000000)
def rw5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 64) 0xc82082448900122) 64) 0x2220060f8000000) 64) 0x7f03e0000007)
def rw6 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22 64) 0x1124804890012204) 64) 0x400c0300000003f0) 64) 0x3f80000000f038)
def rw7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44 64) 0x2240129001224408) 64) 0x80c018000000fc00) 64) 0x1fc00000000f01c0)
def rw8 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88 64) 0x4009240122448811) 64) 0xc00c000003f000f) 64) 0xe000000000f00e00)
def rawInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def availInputs : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def cellU : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 3, 0, 2, 3, 0, 2, 3, 0, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 2, 2, 3, 0, 1, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 3, 3, 3, 0, 2, 2, 3, 3, 3, 0, 2, 2, 3, 3, 3, 1, 3, 3, 3, 3, 0, 1, 3, 3, 3, 1, 2, 2, 2]
def cellV : List ℕ := [1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 2, 2, 0, 3, 3, 0, 4, 4, 0, 1, 2, 2, 0, 1, 3, 3, 0, 1, 4, 4, 0, 0, 2, 3, 4, 1, 2, 3, 4, 1, 0, 0, 1, 2, 3, 4, 0, 2, 3, 4, 2, 3, 4, 0, 1, 3, 4, 1, 3, 4, 0, 1, 2, 4, 1, 2, 4, 0, 1, 2, 3, 1, 2, 3, 0, 3, 4, 1, 3, 4, 0, 2, 4, 1, 2, 4, 0, 2, 3, 1, 2, 3, 1, 1, 2, 3, 4, 0, 0, 2, 3, 4, 1, 2, 3, 4]
def uOf (idx : Fin 200) : Fin 4 := Fin.ofNat 4 (cellU.getD idx.val 0)
def vOf (idx : Fin 200) : Fin 5 := Fin.ofNat 5 (cellV.getD idx.val 0)
def graph (u : Fin 4) (v : Fin 5) : Bool := (36766 : ℕ).testBit (5 * u.val + v.val)

def rt_0 : List ℕ := [rw0, rw1, rw2, rw3, rw4, rw5, rw6, rw7, rw8]
def kR_0 : List (ℕ × List ℕ) := kidsRoot 1 rt_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qr_0_42 : anyK (node 8) (kR_0.drop 42) = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cr_0_15 : anyK (node 8) ((kR_0.drop 15).take 27) = false := by decide +kernel
theorem qr_0_15 : anyK (node 8) (kR_0.drop 15) = false :=
  chainK (node 8) kR_0 15 27 42 rfl cr_0_15 qr_0_42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cr_0_4 : anyK (node 8) ((kR_0.drop 4).take 11) = false := by decide +kernel
theorem qr_0_4 : anyK (node 8) (kR_0.drop 4) = false :=
  chainK (node 8) kR_0 4 11 15 rfl cr_0_4 qr_0_15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cr_0_0 : anyK (node 8) ((kR_0.drop 0).take 4) = false := by decide +kernel
theorem qr_0_0 : anyK (node 8) (kR_0.drop 0) = false :=
  chainK (node 8) kR_0 0 4 4 rfl cr_0_0 qr_0_4
theorem rt_0_goal : isGoal rt_0 = false := by decide +kernel
theorem rt_0_false : root 8 1 rt_0 = false :=
  root_split 8 1 rt_0 rt_0_goal (by simpa [kR_0] using qr_0_0)
def goodRoots : List (List ℕ) := [rt_0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem only_good : ∀ ws ∈ availInputs.sublists, (decide (ws.length ≤ 8 + 2) && cutFull ws) = true → ws ∈ goodRoots := by
  decide +kernel

theorem reject : searchN 8 availInputs = false := by
  unfold searchN
  rw [List.any_eq_false]
  intro ws hws
  cases h : (decide (ws.length ≤ 8 + 2) && cutFull ws)
  · simp
  · have hmem := only_good ws hws h
    simp only [goodRoots, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl
    · have he : 8 + 2 - rt_0.length = 1 := by decide
      rw [he, rt_0_false]; simp

set_option maxRecDepth 100000 in
theorem avail_nd : availInputs.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
theorem raw_bounded : ∀ u ∈ rawInputs, Bounded u := by
  intro u hu; unfold Bounded
  have h : rawInputs.all (fun x => Nat.beq (Nat.land x allM) x) = true := by decide +kernel
  exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp h u hu)

set_option maxRecDepth 100000 in
theorem raw_holds : ∀ u ∈ rawInputs, holds availInputs.toFinset u := by
  intro u hu
  have h : rawInputs.all (fun x => Nat.beq x 0 || Nat.beq x allM || memN x availInputs) = true := by decide +kernel
  have hx := List.all_eq_true.mp h u hu
  simp only [Bool.or_eq_true, Nat.beq_eq] at hx
  rcases hx with (h0 | h1) | hm
  · exact .inl h0
  · exact .inr (.inl h1)
  · right; right; rw [List.mem_toFinset]
    by_contra hnot; rw [memN_false u availInputs hnot] at hm; simp at hm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_inputs : ∀ idx : Fin 200,
    rawInputs.map (fun x => x.testBit idx.val) = PEqualNP.Represents.oneEach (uOf idx) (vOf idx) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sample_target : ∀ idx : Fin 200, graph (uOf idx) (vOf idx) = fullM.testBit idx.val := by
  decide +kernel

theorem main : ¬ PEqualNP.Represents.RepSizeAtMost graph 9 := by
  rintro ⟨⟨gs, out⟩, hmono, hsz, hrep⟩
  have hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
    intro g hgm; obtain ⟨hop, hlen⟩ := hmono g hgm
    exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hop, hlen⟩
  have hbou : Bounded ((evalGates gs rawInputs).getD out 0) :=
    getD_mem_prop (evalGates_bounded gs rawInputs raw_bounded) bounded_zero out
  have hout : (evalGates gs rawInputs).getD out 0 = fullM := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hb : b < 200
    · rw [← getD_map_bit, evalGates_bit hb gs rawInputs hg]
      have h := hrep (uOf ⟨b, hb⟩) (vOf ⟨b, hb⟩)
      rw [← sample_inputs ⟨b, hb⟩, sample_target ⟨b, hb⟩] at h
      exact h
    · have h1 : allM.testBit b = false := by
        change (2 ^ (nP + nP) - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h2 : fullM.testBit b = false := by
        change (2 ^ nP - 1).testBit b = false
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false (by unfold nP; omega)
      have h3 := congrArg (fun n => n.testBit b) hbou
      simp only [Nat.testBit_and, h1, Bool.and_false] at h3
      rw [← h3, h2]
  obtain ⟨L, hl, hr⟩ := compile_mono (by decide) gs out rawInputs availInputs.toFinset hg raw_bounded raw_holds hout
  have hlen : L.length ≤ 8 + 1 := by change gs.length ≤ 9 at hsz; omega
  have hhit := searchN_complete 8 availInputs avail_nd L hr hlen
  exact Bool.noConfusion (reject.symm.trans hhit)

end PEqualNP.Outside.L_meta_115518_aux

theorem PEqualNP.Outside.L_meta_115518 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36766 : ℕ).testBit (5 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_115518_aux.main
