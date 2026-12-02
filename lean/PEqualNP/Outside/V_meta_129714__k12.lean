import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129714__k12
open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl

private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))

theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]

def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false

private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by
  funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = Nat.testBit r 0 := by
  rw [Nat.testBit_zero]
  show (r % 2 == 1) = decide (r % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] T V) (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hbt0 : T.testBit 0 = false := by
    have := (baseOK_ok hB).2.1
    unfold plainWord at this; rw [bit_W] at this; simpa using this
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => mono) (Or.inl hbt0) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    have run' : Live false (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hm k (by omega) run'
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hf k (by omega) run'

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 0 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem table2_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    (wit : Circuit) (hmono : PEqualNP.MetaComplexity.Monotone2 wit) (hsz : wit.size ≤ V)
    (hwit : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T x)
    (s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) s) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧
      ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ s at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · refine ⟨C, ?_, hs, correct⟩
    intro g hg
    refine ⟨?_, (legal g hg).2⟩
    rcases (legal g hg).1 with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · simp only [Set.mem_singleton_iff] at h1
      have hnt := mono g hg
      simp [isNot, h1] at hnt
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have hbt0 : T.testBit 0 = false := by
      have := (baseOK_ok hB).2.1
      unfold plainWord at this; rw [bit_W] at this; simpa using this
    have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes hB hf k (by omega) run'
    exact ⟨wit, hmono, by omega, hwit⟩

def fOf5 (T : Nat) (x : Fin 5 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs5 : List Sig := rootsW [0, 1, 2, 3, 4]
def sample5 (r : Row) (i : Fin 5) : Bool := bit r (theInputs5.getD i.val zero)
theorem theList5 : List.ofFn (fun i : Fin 5 => theInputs5.getD i.val zero) = theInputs5 := rfl
theorem sampled5 (r : Row) : List.ofFn (sample5 r) = theInputs5.map (bit r) := by rw [← theList5, List.map_ofFn]; rfl
set_option maxHeartbeats 0 in
theorem sample5_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample5 r) = r.val % 32 := by decide +kernel
theorem theTable5 {T64 T32 : Nat} (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32)) :
    ∀ r : Row, bit r (W T64) = fOf5 T32 (sample5 r) := by
  intro r; rw [bit_W, hExt]; simp only [fOf5, sample5_ti]
theorem theEval5 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs5).getD i zero) = (C.wires (List.ofFn (sample5 r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled5]; rfl

theorem physical5 {T32 T64 : Nat} {E}
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 5 → Bool, C.eval (List.ofFn x) = fOf5 T32 x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true (W T64) k theInputs5.toFinset := by
  have b := baseOK_ok hB
  have hbw : bit 0 (W T64) = false := by simpa [plainWord] using b.2.1
  have goalEq : (execute C.gates theInputs5).getD C.output zero = W T64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval5 C legal C.output r).trans ((computes (sample5 r)).trans (theTable5 hExt r).symm)
  have out := get_rep (u := true) (execute C.gates theInputs5) C.output
  unfold Repr at out
  rw [goalEq, nrm_id hbw] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := true) C.gates theInputs5 legal (by simp) b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs5 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs5.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs5 a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes5 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4] E = true) (low : LowN u [0, 1, 2, 3, 4] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs5.toFinset := by
  intro k small run
  have nd : theInputs5.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs5 nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs5.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem twonot5_mono {T32 T64 V : Nat} {E}
    (hB : baseOK T64 [0, 1, 2, 3, 4] E = true)
    (hExt : ∀ r : Row, T64.testBit r.val = T32.testBit (r.val % 32))
    (hf : LowN true [0, 1, 2, 3, 4] T64 (V - 1))
    (wit : Circuit)
    (hmono : ∀ g ∈ wit.gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2)
    (hsz : wit.gates.length ≤ V)
    (hwit : ∀ x : Fin 5 → Bool, wit.eval (List.ofFn x) = fOf5 T32 x) :
    ∀ (gates : List Gate) (o : Nat),
      (∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
      (∀ i j k : Fin gates.length, (gates.get i).op = GateOp.not → (gates.get j).op = GateOp.not → (gates.get k).op = GateOp.not → i = j ∨ i = k ∨ j = k) →
      (∀ x : Fin 5 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = fOf5 T32 x) →
      ∃ (gates' : List Gate) (o' : Nat),
        (∀ g ∈ gates', (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
        gates'.length ≤ gates.length ∧
        ∀ x : Fin 5 → Bool, Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = fOf5 T32 x := by
  classical
  intro gates o legal _ correct
  by_cases mono : ∀ g ∈ gates, isNot g = false
  · exact ⟨gates, o, fun g hg => ⟨mono_ops gates legal mono g hg, (legal g hg).2⟩, Nat.le_refl _, correct⟩
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : gates.countP (fun q => !isNot q) < gates.length := by
      rcases Nat.lt_or_ge (gates.countP (fun q => !isNot q)) gates.length with hlt | hge
      · exact hlt
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hge) g hg
        simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical5 hExt hB ⟨gates, o⟩ legal correct
    dsimp only at hk
    have hge : V - 1 ≤ k := by
      by_contra hlt
      exact excludes5 hB hf k (by omega) run
    exact ⟨wit.gates, wit.output, hmono, by omega, hwit⟩

def w0 : Nat := 723401728380766730
def w1 : Nat := 5787213827046133840
def w2 : Nat := 14757395258967641292
def w3 : Nat := 3038287259199220266
def w4 : Nat := 17361641481138401520
def w5 : Nat := 3617008641903833650
def w6 : Nat := 12297829382473034410
def w7 : Nat := 9838263505978427528
def w8 : Nat := 17216961135462248174
def w9 : Nat := 12153149036796881064
def w10 : Nat := 12731870419501494448
def w11 : Nat := 17506321826814554866
def w12 : Nat := 17072280789786094828
def w13 : Nat := 2459565876494606882
def w14 : Nat := 3472328296227680304
def w15 : Nat := 11574427654092267680
def w16 : Nat := 18085043209519168250
def w17 : Nat := 18374966859414961920
def w18 : Nat := 48038393173158570
def w19 : Nat := 1012762419733073422
def w20 : Nat := 14757170082422194176
def w21 : Nat := 57420895262343168
def w22 : Nat := 723578337436019370
def w23 : Nat := 868082074056920076
def w24 : Nat := 17361376567555522560
def w25 : Nat := 17510262536618963712
def w26 : Nat := 345655686707545092
def w27 : Nat := 18432107379212156928
def w28 : Nat := 18432387754677305088
def w29 : Nat := 732585536692857514
def w30 : Nat := 1081144286285725440
def w31 : Nat := 6845575888801652480
def w32 : Nat := 17351243468391579648
def w33 : Nat := 17365598692207165440
def w34 : Nat := 922126094231669964
def w35 : Nat := 17364191317323284480
def w36 : Nat := 17940089119807373312
def w37 : Nat := 18374779942438196480
def w38 : Nat := 6124988953138320640
def w39 : Nat := 17294086455919964160
def w40 : Nat := 17364279278253527040
def w41 : Nat := 18086732085149629184
def w42 : Nat := 14757183293741599748
def w43 : Nat := 14757183328101338124
def w44 : Nat := 17207132695508550660
def w45 : Nat := 17207143673444961792
def w46 : Nat := 17207203047072875520
def w47 : Nat := 17567416250555695104
def w48 : Nat := 18360054200383833092
def w49 : Nat := 12586064156738367146
def w50 : Nat := 17197820544983690922
def w51 : Nat := 17361464872083148880
def w52 : Nat := 17654204001891144960
def w53 : Nat := 17724572746085192960
def w54 : Nat := 18230664754328786176
def w55 : Nat := 18300470548569281792
def w56 : Nat := 17364456273855836410
def w57 : Nat := 17725980120969073920
def w58 : Nat := 187647121205930
def w59 : Nat := 262559940800204
def w60 : Nat := 4957412933946328268
def w61 : Nat := 262705969688302
def w62 : Nat := 264913582878960
def w63 : Nat := 4957412349830775876
def w64 : Nat := 12252792656044403200
def w65 : Nat := 12288258503118203392
def w66 : Nat := 264956532551930
def w67 : Nat := 12249977906276641280
def w68 : Nat := 17316604797659443280
def w69 : Nat := 14757448250274151678
def w70 : Nat := 269363168998652
def w71 : Nat := 275943058897656
def w72 : Nat := 12288259087233755784
def w73 : Nat := 275951648832250
def w74 : Nat := 345656545701004492
def w75 : Nat := 17207390840222969548
def w76 : Nat := 18360329937284300492
def w77 : Nat := 278159262022908
def w78 : Nat := 280375465148160
def w79 : Nat := 13474975696904305408
def w80 : Nat := 281251638476748
def w81 : Nat := 14349700487641850
def w82 : Nat := 18446462603027742720
def w83 : Nat := 12321567108377804800
def w84 : Nat := 17216698429492559872
def w85 : Nat := 18084767257870336000
def w86 : Nat := 57421771435671756
def w87 : Nat := 17364754267276836864
def w88 : Nat := 17654379923751630080
def w89 : Nat := 17366145149486297344
def w90 : Nat := 18378907569219370766
def w91 : Nat := 1085086035472220160
def w92 : Nat := 17567684308054635468
def w93 : Nat := 57646071807790284
def w94 : Nat := 18229445395933298688
def w95 : Nat := 17197745778192984746
def w96 : Nat := 67253750442421998
def w97 : Nat := 70368744194048000
def w98 : Nat := 70644695842880250
def w99 : Nat := 71209853409623292
def w100 : Nat := 71776119077928960
def w101 : Nat := 13527405908887011328
def w102 : Nat := 17723071912712929280
def w103 : Nat := 18422630688490149120
def w104 : Nat := 144865785184168618
def w105 : Nat := 192153581282568874
def w106 : Nat := 289360691352306692
def w107 : Nat := 18432388630850633676
def w108 : Nat := 345665341794028748
def w109 : Nat := 345876448026610892
def w110 : Nat := 361695121819107276
def w111 : Nat := 720763587668257450
def w112 : Nat := 723015387482466986
def w113 : Nat := 1084258154755919628
def w114 : Nat := 3746713415867891712
def w115 : Nat := 14699974363705298124
def w116 : Nat := 14771525306237779968
def w117 : Nat := 864704322795998208
def w118 : Nat := 1080880403494997760
def w119 : Nat := 1084241610541891584
def w120 : Nat := 3473119738441433088
def w121 : Nat := 3689292520605548544
def w122 : Nat := 13892478953765732352
def w123 : Nat := 17347865768670265344
def w124 : Nat := 17348147020308742092
def w125 : Nat := 17709549861013353924
def w126 : Nat := 868294004923223244
def w127 : Nat := 6144129543616877892
def w128 : Nat := 18394107449893519172
def w129 : Nat := 1009069022735560430
def w130 : Nat := 1009947627015638532
def w131 : Nat := 1012199461189586444
def w132 : Nat := 17207128280282169344
def w133 : Nat := 1012760212119882764
def w134 : Nat := 12297641735351828480
def w135 : Nat := 12297828652328593920
def w136 : Nat := 17433715636587003904
def w137 : Nat := 18374686483949813760
def w138 : Nat := 18446478056320077326
def w139 : Nat := 14757170958595522764
def w140 : Nat := 14757245141270676548
def w141 : Nat := 14757394382794312704
def w142 : Nat := 18374967589559402410
def w143 : Nat := 18389041707765399552
def w144 : Nat := 1013041687096658956
def w145 : Nat := 1066243481364336332
def w146 : Nat := 1084254856221035532
def w147 : Nat := 18446556061516125440
def w148 : Nat := 18085236379968318122
def w149 : Nat := 1084434772401106862
def w150 : Nat := 1084821053169864448
def w151 : Nat := 1085090485058339852
def w152 : Nat := 1085091550210229508
def w153 : Nat := 1085099281151364108
def w154 : Nat := 1085102528146640640
def w155 : Nat := 2459715994191571626
def w156 : Nat := 18394107157835742976
def w157 : Nat := 2497847057451721386
def w158 : Nat := 18446537369818448896
def w159 : Nat := 2497996591033133738
def w160 : Nat := 3675217672255110912
def w161 : Nat := 18446686903399861248
def w162 : Nat := 3617229403222899450
def w163 : Nat := 3674993371882992384
def w164 : Nat := 3689067120721801984
def w165 : Nat := 3732583368597753036
def w166 : Nat := 3732638567517454080
def w167 : Nat := 4251678424692752128
def w168 : Nat := 4899991162510656512
def w169 : Nat := 4919131752989213764
def w170 : Nat := 6182410724573992396
def w171 : Nat := 12307399677712313036
def w172 : Nat := 17207315197258934784
def w173 : Nat := 4919281870686178508
def w174 : Nat := 4957341740568413196
def w175 : Nat := 4957412057772999680
def w176 : Nat := 6148914326164296960
def w177 : Nat := 6172840429334713770
def w178 : Nat := 13475050463695011584
def w179 : Nat := 13546546207307792384
def w180 : Nat := 16195191379033383104
def w181 : Nat := 16204198715729174752
def w182 : Nat := 17348130476094714048
def w183 : Nat := 17361447760933437632
def w184 : Nat := 17361588498421825728
def w185 : Nat := 17361640450346250240
def w186 : Nat := 17652984643495657472
def w187 : Nat := 18446479095702163200
def w188 : Nat := 18378344610675883788
def w189 : Nat := 12297904441321516782
def w190 : Nat := 12320347724212513530
def w191 : Nat := 16927600444109941482
def w192 : Nat := 17169109659265855044
def w193 : Nat := 18084954904991541930
def w194 : Nat := 4957562467527740620
def w195 : Nat := 4957606654151292156
def w196 : Nat := 5497853135693827148
def w197 : Nat := 5835065303242526970
def w198 : Nat := 6053116059857255676
def w199 : Nat := 6076759957906455804
def w200 : Nat := 6196765072216249600
def w201 : Nat := 18014398513676288000
def w202 : Nat := 18376093858833694720
def w203 : Nat := 18393826782370594816
def w204 : Nat := 18393901841219077188
def w205 : Nat := 17364467268972116730
def w206 : Nat := 6126114870225294596
def w207 : Nat := 6126396328022201600
def w208 : Nat := 6144129251559101696
def w209 : Nat := 17361464803363672128
def w210 : Nat := 18374950366740541440
def w211 : Nat := 17361652519204354810
def w212 : Nat := 6148632851187520768
def w213 : Nat := 6148909172203540560
def w214 : Nat := 6172933887823096490
def w215 : Nat := 6703710335842934024
def w216 : Nat := 7378772688332303018
def w217 : Nat := 7397838219962377898
def w218 : Nat := 8574984534393648896
def w219 : Nat := 9838301035402668714
def w220 : Nat := 9982416223512079018
def w221 : Nat := 10127624197330734220
def w222 : Nat := 10145497308600208396
def w223 : Nat := 11577242446809702570
def w224 : Nat := 12587190073825341102
def w225 : Nat := 11745106355940163584
def w226 : Nat := 12176607495338065920
def w227 : Nat := 12177451920268394496
def w228 : Nat := 18157106326901817344
def w229 : Nat := 12249978636421081770
def w230 : Nat := 12250071364765024000
def w231 : Nat := 12252792698994076170
def w232 : Nat := 12259548201515919906
def w233 : Nat := 18084204307916783616
def w234 : Nat := 12297265702375041536
def w235 : Nat := 15982242639840564480
def w236 : Nat := 12307211884562219008
def w237 : Nat := 16208666993546543296
def w238 : Nat := 15910369746559499516
def w239 : Nat := 17207353456827616460
def w240 : Nat := 18216212550151634124
def w241 : Nat := 12587011257156897804
def w242 : Nat := 12657946198299774720
def w243 : Nat := 13489330920719891200
def w244 : Nat := 13532397468339977164
def w245 : Nat := 13889313184910721216
def w246 : Nat := 17725886662480691200
def w247 : Nat := 13891565019084669128
def w248 : Nat := 14178673876263027908
def w249 : Nat := 14180784388833035332
def w250 : Nat := 14468034567615334600
def w251 : Nat := 14756268482887207936
def w252 : Nat := 14973359357260730112
def w253 : Nat := 16207892112726687744
def w254 : Nat := 17357136850717831168
def w255 : Nat := 17288772516221685504
def w256 : Nat := 17352457672826310736
def w257 : Nat := 18014674465325120250
def w258 : Nat := 18413248040372076424
def w259 : Nat := 18070693509031526400
def w260 : Nat := 18375530539512954794
def w261 : Nat := 18301596448476386560
def w262 : Nat := 17362215469157907194
def w263 : Nat := 17364403282549326024
def w264 : Nat := 17433980618889359616
def w265 : Nat := 14901547976501292782
def w266 : Nat := 17207143724984569356
def w267 : Nat := 17207389964049640960
def w268 : Nat := 18389322083230547712
def w269 : Nat := 17524617760434549504
def w270 : Nat := 17639743001620968652
def w271 : Nat := 17651002172490708212
def w272 : Nat := 18360274961702898892
def w273 : Nat := 18143027939498326984
def w274 : Nat := 18216211673978305536
def w275 : Nat := 18226345803934399728
def w276 : Nat := 12539338597628947972
def w277 : Nat := 12658122850304700330
def w278 : Nat := 13455535961953512106
def w279 : Nat := 15963102341419783424
def w280 : Nat := 15963252459116748168
def w281 : Nat := 17169034600417372672
def w282 : Nat := 17216886076613765802
def w283 : Nat := 17722884188282312004
def w284 : Nat := 18080451305363122858
def w285 : Nat := 18084391809009101448
def w286 : Nat := 18445148686632244480
def w287 : Nat := 18350667283068267178
def w288 : Nat := 18086362279875422890
def w289 : Nat := 18432332555757604044
def w290 : Nat := 18422724877122972330
def w291 : Nat := 18398798773952555520
def w292 : Nat := 75642964034764
def w293 : Nat := 225176545447116
def w294 : Nat := 47851476196393130
def w295 : Nat := 70369817935872250
def w296 : Nat := 18014673391583296000
def w297 : Nat := 3602876266761420
def w298 : Nat := 9757796331596458
def w299 : Nat := 13775712468136176
def w300 : Nat := 19365474966228172
def w301 : Nat := 38505773387009228
def w302 : Nat := 47850746051952640
def w303 : Nat := 6124895494649937920
def w304 : Nat := 48131851661541290
def w305 : Nat := 18422818335611355050
def w306 : Nat := 18229723555195321596
def w307 : Nat := 17365019232399323388
def w308 : Nat := 12316969972951591662
def w309 : Nat := 6076574518398440532
def w310 : Nat := 12316782033772609536
def w311 : Nat := 13522827173100698538
def w312 : Nat := 17149969068787297792
def w313 : Nat := 17159539364026576418
def w314 : Nat := 17577817561837401072
def w315 : Nat := 18158790778715962368
def w316 : Nat := 18172301783759649840
def w317 : Nat := 3674937296789962752
def w318 : Nat := 14699749187159851008
def w319 : Nat := 14699973487531969536
def w320 : Nat := 66991044472733696
def w321 : Nat := 67555025218437360
def w322 : Nat := 15924971278159633664
def w323 : Nat := 70931694147600384
def w324 : Nat := 70932776479359228
def w325 : Nat := 6125175870115086080
def w326 : Nat := 12249790989299875840
def w327 : Nat := 18422817605466914560
def w328 : Nat := 12321754755499010730
def w329 : Nat := 17578393774649966592
def w330 : Nat := 17207390986251857646
def w331 : Nat := 216453157629263616
def w332 : Nat := 287948901242044416
def w333 : Nat := 289581452671372492
def w334 : Nat := 291612525526254604
def w335 : Nat := 360568345738673920
def w336 : Nat := 361695345157406720
def w337 : Nat := 432064089351454720
def w338 : Nat := 578721382704613384
def w339 : Nat := 578937728797297868
def w340 : Nat := 633891319966337228
def w341 : Nat := 720856316012199680
def w342 : Nat := 723390690314813440
def w343 : Nat := 13527593556008217258
def w344 : Nat := 724798065198694400
def w345 : Nat := 778571665642490574
def w346 : Nat := 792352059624980480
def w347 : Nat := 792363097690933770
def w348 : Nat := 864916305201908940
def w349 : Nat := 864971504121609984
def w350 : Nat := 9857404096456984780
def w351 : Nat := 11574438692158220970
def w352 : Nat := 12252229740450589192
def w353 : Nat := 18229710309516177648
def w354 : Nat := 17294102948594384640
def w355 : Nat := 913681716079365294
def w356 : Nat := 922112900092133580
def w357 : Nat := 936467247734390784
def w358 : Nat := 936480493413534732
def w359 : Nat := 1012746966440738816
def w360 : Nat := 18446742978492890880
def w361 : Nat := 6147507294877799760
def w362 : Nat := 12659524727630441130
def w363 : Nat := 13889326430589865164
def w364 : Nat := 14754017507706719424
def w365 : Nat := 18442240478376099840
def w366 : Nat := 1082006320581971716
def w367 : Nat := 1082287778378878720
def w368 : Nat := 6148820867675914240
def w369 : Nat := 1083695196212432650
def w370 : Nat := 1084258103216312064
def w371 : Nat := 11574990612635754658
def w372 : Nat := 12659248767391674286
def w373 : Nat := 17362220992485851136
def w374 : Nat := 18446479147241770764
def w375 : Nat := 18446650250148948650
def w376 : Nat := 13892690936171643084
def w377 : Nat := 1130122761900851370
def w378 : Nat := 1139130107186577612
def w379 : Nat := 1157690018086580464
def w380 : Nat := 1225259474395135744
def w381 : Nat := 1296755218007916544
def w382 : Nat := 2450238573325123328
def w383 : Nat := 4919056694140731392
def w384 : Nat := 2464313421675560960
def w385 : Nat := 2521734316937904128
def w386 : Nat := 2521771846362145314
def w387 : Nat := 3396328892856938274
def w388 : Nat := 3399973773903864354
def w389 : Nat := 14738254668489084040
def w390 : Nat := 3472891254771167282
def w391 : Nat := 3616953451574067200
def w392 : Nat := 3673304496252531450
def w393 : Nat := 18398892232440938240
def w394 : Nat := 18442521884633399280
def w395 : Nat := 3684788551609941930
def w396 : Nat := 3688729501932519408
def w397 : Nat := 14719114078010526788
def w398 : Nat := 3692670220326862848
def w399 : Nat := 3708432819026329600
def w400 : Nat := 3722844848079385514
def w401 : Nat := 3727573117447110656
def w402 : Nat := 3727573847591551146
def w403 : Nat := 3732415143318664140
def w404 : Nat := 3963228146148325120
def w405 : Nat := 3978648796731473920
def w406 : Nat := 4251462920413657856
def w407 : Nat := 4254277713131092746
def w408 : Nat := 4268005072857399296
def w409 : Nat := 4268016110923352586
def w410 : Nat := 4539684500539454208
def w411 : Nat := 4543906625191097088
def w412 : Nat := 4553983649262010368
def w413 : Nat := 4554000141936430848
def w414 : Nat := 4665800408420073664
def w415 : Nat := 4900140696092068864
def w416 : Nat := 4900141572265397452
def w417 : Nat := 4900196771185098496
def w418 : Nat := 8608349214746279936
def w419 : Nat := 8608424273594762308
def w420 : Nat := 11719107999768421026
def w421 : Nat := 12295014589755599520
def w422 : Nat := 13513256877861419912
def w423 : Nat := 15986934255957377024
def w424 : Nat := 18384537154654240546
def w425 : Nat := 4921383587163161676
def w426 : Nat := 4957337290982293504
def w427 : Nat := 4957338167155622092
def w428 : Nat := 5832250510525092080
def w429 : Nat := 6196671613727866880
def w430 : Nat := 12695841072718327856
def w431 : Nat := 13489125312045449216
def w432 : Nat := 17653254006664656124
def w433 : Nat := 18082228416801733360
def w434 : Nat := 18446538245991777484
def w435 : Nat := 18446649520004508160
def w436 : Nat := 18446687779573189836
def w437 : Nat := 18446727516610621680
def w438 : Nat := 4966983229185606894
def w439 : Nat := 4971692514797879296
def w440 : Nat := 4971767573646361668
def w441 : Nat := 5495601301519879236
def w442 : Nat := 5497844305241064516
def w443 : Nat := 5711777382218878788
def w444 : Nat := 5714861512335508548
def w445 : Nat := 5764872437959291120
def w446 : Nat := 5788532897402388480
def w447 : Nat := 5796221163741925488
def w448 : Nat := 6076481798644432896
def w449 : Nat := 6123863036051346684
def w450 : Nat := 6848390681519087370
def w451 : Nat := 9838113388281462784
def w452 : Nat := 9838338564826909900
def w453 : Nat := 9847833801217706154
def w454 : Nat := 18398611856975790080
def w455 : Nat := 17723336826295808240
def w456 : Nat := 17940362863843014904
def w457 : Nat := 18085032171453214960
def w458 : Nat := 18422537230001766400
def w459 : Nat := 6144035793070718976
def w460 : Nat := 11578931322440163504
def w461 : Nat := 12302426809957023744
def w462 : Nat := 17723060866057041396
def w463 : Nat := 18446556353573901636
def w464 : Nat := 6144317044709195724
def w465 : Nat := 6147694899049332720
def w466 : Nat := 6151635617443676160
def w467 : Nat := 6158391016886304768
def w468 : Nat := 6187101464517476352
def w469 : Nat := 6187102340690804940
def w470 : Nat := 6269106340270987008
def w471 : Nat := 6293499005738876928
def w472 : Nat := 6701458501668986112
def w473 : Nat := 6704836252929907980
def w474 : Nat := 6727533419927764992
def w475 : Nat := 6727546665606908940
def w476 : Nat := 6845564893685372160
def w477 : Nat := 6849787018337015040
def w478 : Nat := 6869396808222965760
def w479 : Nat := 6869413300897386240
def w480 : Nat := 7378697629483820646
def w481 : Nat := 8574853692509913088
def w482 : Nat := 8574909767602942720
def w483 : Nat := 8574947150998295808
def w484 : Nat := 8575134067975061248
def w485 : Nat := 8584554829632927522
def w486 : Nat := 8589208916325498880
def w487 : Nat := 8589302374813881600
def w488 : Nat := 8598779065535889408
def w489 : Nat := 8598835140628919040
def w490 : Nat := 8606510212828919664
def w491 : Nat := 8646629811587842048
def w492 : Nat := 9799982325021313024
def w493 : Nat := 9800057091812019200
def w494 : Nat := 9800057967985347788
def w495 : Nat := 9800113166905048832
def w496 : Nat := 9839389423065401484
def w497 : Nat := 9857253686702243840
def w498 : Nat := 9857254562875572428
def w499 : Nat := 9857403804399208584
def w500 : Nat := 9857478863247690956
def w501 : Nat := 9871608910517829632
def w502 : Nat := 9871759028214794376
def w503 : Nat := 10126498280243760264
def w504 : Nat := 10127619782104352904
def w505 : Nat := 10342674360942759816
def w506 : Nat := 10344636989198796936
def w507 : Nat := 11577065794804776960
def w508 : Nat := 11596769043179110400
def w509 : Nat := 11596945995831746800
def w510 : Nat := 11721359833942368938
def w511 : Nat := 12152963597288865792
def w512 : Nat := 12153241756550888700
def w513 : Nat := 12176793295623334140
def w514 : Nat := 12288071586141437952
def w515 : Nat := 18084480250975681272
def w516 : Nat := 18446650104120060552
def w517 : Nat := 12288352837779914700
def w518 : Nat := 12295108391841366000
def w519 : Nat := 17216923606038006988
def w520 : Nat := 12299049110235709440
def w521 : Nat := 12316782909945938124
def w522 : Nat := 15982393049595305420
def w523 : Nat := 17221708680643202252
def w524 : Nat := 17721934948970067440
def w525 : Nat := 18086439546337095920
def w526 : Nat := 12322036599842974464
def w527 : Nat := 12369980804383309824
def w528 : Nat := 12538212680541974016
def w529 : Nat := 12541590431802895884
def w530 : Nat := 12586998011477753856
def w531 : Nat := 12610265876550167040
def w532 : Nat := 12614488001201809920
def w533 : Nat := 12657929705625354240
def w534 : Nat := 13474770088229863424
def w535 : Nat := 13474826163322893056
def w536 : Nat := 13474957005206628864
def w537 : Nat := 13489312229022214656
def w538 : Nat := 13522620834281816064
def w539 : Nat := 13522676909374845696
def w540 : Nat := 13524516048731159472
def w541 : Nat := 13835282358875507712
def w542 : Nat := 13890439101997695172
def w543 : Nat := 13892690884632035520
def w544 : Nat := 13892704130311179468
def w545 : Nat := 14123503939001304064
def w546 : Nat := 14177547959176053952
def w547 : Nat := 14178457530170343424
def w548 : Nat := 14178669461036646592
def w549 : Nat := 14178682706715790540
def w550 : Nat := 14180925710436975820
def w551 : Nat := 14411738713266636800
def w552 : Nat := 14465782733441386688
def w553 : Nat := 14467813806296268800
def w554 : Nat := 14468025737162571968
def w555 : Nat := 14468038982841715916
def w556 : Nat := 14468089757945101050
def w557 : Nat := 14469160484702308556
def w558 : Nat := 14482108531202509050
def w559 : Nat := 17581771474371280896
def w560 : Nat := 18377781652132396810
def w561 : Nat := 18389266008137518080
def w562 : Nat := 14701099404618943492
def w563 : Nat := 14702225321705917448
def w564 : Nat := 14703351187253283840
def w565 : Nat := 14718889485580632064
def w566 : Nat := 14718964544429114436
def w567 : Nat := 14719113785952750592
def w568 : Nat := 14719114662126079180
def w569 : Nat := 14738029784001413120
def w570 : Nat := 14738179901698377864
def w571 : Nat := 14738254084373531648
def w572 : Nat := 14738254960546860236
def w573 : Nat := 14738310889611001770
def w574 : Nat := 14747824963728362666
def w575 : Nat := 14753792382700879872
def w576 : Nat := 14754004313567183040
def w577 : Nat := 14754017559246326988
def w578 : Nat := 14754073788958179312
def w579 : Nat := 14755143424793693380
def w580 : Nat := 14756269341880667336
def w581 : Nat := 14766740961777025194
def w582 : Nat := 14766965554206919918
def w583 : Nat := 14846905667382070794
def w584 : Nat := 14901859258551110154
def w585 : Nat := 14920368394347727872
def w586 : Nat := 14973571339666640844
def w587 : Nat := 15924728286089838592
def w588 : Nat := 15924821744578221312
def w589 : Nat := 15948653659115814912
def w590 : Nat := 15948877959487933440
def w591 : Nat := 15983518966682279376
def w592 : Nat := 16203951463051821056
def w593 : Nat := 16204214169021509358
def w594 : Nat := 16208139425533583598
def w595 : Nat := 17149707385019826176
def w596 : Nat := 17149894301996591616
def w597 : Nat := 17149970090989514478
def w598 : Nat := 17197558131071778816
def w599 : Nat := 17197782431443897344
def w600 : Nat := 17213020425657839328
def w601 : Nat := 18374388447579140336
def w602 : Nat := 18441957903887695616
def w603 : Nat := 18446463333172183210
def w604 : Nat := 17339139675023015850
def w605 : Nat := 17362783942439403520
def w606 : Nat := 18230514997409074380
def w607 : Nat := 17438203843052630528
def w608 : Nat := 17506054705618485248
def w609 : Nat := 17509995355293351936
def w610 : Nat := 17510259238084079616
def w611 : Nat := 17510275730758500096
def w612 : Nat := 17555862178641408930
def w613 : Nat := 17577549349719638016
def w614 : Nat := 17582321230185296896
def w615 : Nat := 17650732843681447936
def w616 : Nat := 17654110543402762240
def w617 : Nat := 17654374426193489920
def w618 : Nat := 17654390918867910400
def w619 : Nat := 17721664537829048320
def w620 : Nat := 17798497310884296448
def w621 : Nat := 17867750050775891968
def w622 : Nat := 17870556004450629632
def w623 : Nat := 18014662396467015680
def w624 : Nat := 18014678889141436160
def w625 : Nat := 18028747355170470450
def w626 : Nat := 18070969245931993800
def w627 : Nat := 18081952508102574080
def w628 : Nat := 18374348710541708492
def w629 : Nat := 18445335603609009920
def w630 : Nat := 18086174632754216960
def w631 : Nat := 18158513701785698304
def w632 : Nat := 18158777584576425984
def w633 : Nat := 18158791861047721212
def w634 : Nat := 18182435037542415444
def w635 : Nat := 18206079296368868520
def w636 : Nat := 18226067696211984384
def w637 : Nat := 18374311181117467306
def w638 : Nat := 18445898553562562304
def w639 : Nat := 18375530908880142336
def w640 : Nat := 18377501233717575680
def w641 : Nat := 18377512271783528970
def w642 : Nat := 18378064183671128064
def w643 : Nat := 18378077429350272012
def w644 : Nat := 18379471558555009024
def w645 : Nat := 18384256633160204288
def w646 : Nat := 18384294162584445474
def w647 : Nat := 18408182006186180608
def w648 : Nat := 18412967080791375872
def w649 : Nat := 18413117198488340616
def w650 : Nat := 18427322304606961664
def w651 : Nat := 18441865175543753386
def w652 : Nat := 18445883091680293104
def w653 : Nat := 18443084903306428416
def w654 : Nat := 18443647853259980800
def w655 : Nat := 18445055228143861760
def w656 : Nat := 18376092776501935876
def w657 : Nat := 17363893315312349432
def w658 : Nat := 17364456230906163440
def w659 : Nat := 2814792717434890
def w660 : Nat := 3377751260921868
def w661 : Nat := 4222124651642880
def w662 : Nat := 19140590478557252
def w663 : Nat := 23925373025976320
def w664 : Nat := 38281180957114504
def w665 : Nat := 66992066674950382
def w666 : Nat := 14771750482783227084
def w667 : Nat := 17365863605790044400
def w668 : Nat := 360293467831665920
def w669 : Nat := 720586935663331840
def w670 : Nat := 14902075604643794638
def w671 : Nat := 868068828377776128
def w672 : Nat := 1080863910820577280
def w673 : Nat := 14974412466062085324
def w674 : Nat := 18379188984066604800
def w675 : Nat := 3684563667122271010
def w676 : Nat := 3688504376926679856
def w677 : Nat := 15987159432502824140
def w678 : Nat := 14700029562624999168
def w679 : Nat := 17578658688232845552
def w680 : Nat := 18442505391958978800
def w681 : Nat := 18445336677350834170
def w682 : Nat := 18446744069414584320

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 65 4095 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[3,0,2,6,7,8,9,13,1,4,5,11,12]]
def s0_d_0 : List (List Nat) := []
theorem s0_l_0 : LevelN true s0_T 0 s0_d_0 := LevelN_nil true s0_T 0
def s0_d_1 : List (List Nat) := []
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := LevelN_nil true s0_T 1
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 0 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w2,w4],[w5,w6,w4],[w7,w8,w4],[w9,w2,w4],[w6,w10,w2],[w6,w2,w11],[w6,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := s0_x_1) (decHints s0_P 0 []) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w6,w2,w4],[w13,w6,w2,w4],[w14,w6,w2,w4],[w7,w6,w2,w4],[w15,w6,w2,w4],[w6,w2,w8,w4],[w6,w2,w4,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [2315092252465]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w6,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [641064154781856]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1733912313939892240
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[4,11,12],[0,1,2,3,5,6,7,8,9,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 8191 3 13 67117057 549755813887 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_0 : List (List Nat) := []
theorem s1_l_0 : LevelN true s1_T 0 s1_d_0 := LevelN_nil true s1_T 0
def s1_d_1 : List (List Nat) := []
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := LevelN_nil true s1_T 1
def s1_d_2 : List (List Nat) := []
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := LevelN_nil true s1_T 2
def s1_d_3 : List (List Nat) := []
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := LevelN_nil true s1_T 3
def s1_d_4 : List (List Nat) := []
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := LevelN_nil true s1_T 4
def s1_x_4 := toC16 s1_d_4
theorem s1_n_4 : 0 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := s1_x_4) (decHints s1_P 1 [3582]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 17422441003834995144
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(3855,5,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,6,7,8,12,13,14,15],[0,1,2,4,5,9,10,11])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 8 8 72340172838076673 18446744073709551615 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_0 : List (List Nat) := []
theorem s2_l_0 : LevelN true s2_T 0 s2_d_0 := LevelN_nil true s2_T 0
def s2_d_1 : List (List Nat) := []
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := LevelN_nil true s2_T 1
def s2_d_2 : List (List Nat) := []
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := LevelN_nil true s2_T 2
def s2_d_3 : List (List Nat) := []
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := LevelN_nil true s2_T 3
def s2_d_4 : List (List Nat) := []
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := LevelN_nil true s2_T 4
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 0 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := s2_x_4) (decHints s2_P 1 [2558]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 14862105548056219200
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1,0,2,1]],[6,9,10,11,14,15],[0,1,2,3,4,5,7,8,12,13])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 1023 6 10 1127000493261825 1152921504606846975 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_0 : List (List Nat) := []
theorem s3_l_0 : LevelN true s3_T 0 s3_d_0 := LevelN_nil true s3_T 0
def s3_d_1 : List (List Nat) := []
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := LevelN_nil true s3_T 1
def s3_d_2 : List (List Nat) := []
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := LevelN_nil true s3_T 2
def s3_d_3 : List (List Nat) := []
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := LevelN_nil true s3_T 3
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 0 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := s3_x_3) (decHints s3_P 0 []) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 15623225498850613456
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[4,6,7,11,12,14,15],[0,1,2,3,5,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 511 7 9 18049651735527937 9223372036854775807 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_0 : List (List Nat) := []
theorem s4_l_0 : LevelN true s4_T 0 s4_d_0 := LevelN_nil true s4_T 0
def s4_d_1 : List (List Nat) := []
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := LevelN_nil true s4_T 1
def s4_d_2 : List (List Nat) := []
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := LevelN_nil true s4_T 2
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 0 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := s4_x_2) (decHints s4_P 0 []) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 14555856100399303168
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[9,11,14,15],[0,1,2,3,4,5,6,7,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 4095 4 12 68736258049 281474976710655 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_0 : List (List Nat) := []
theorem s5_l_0 : LevelN true s5_T 0 s5_d_0 := LevelN_nil true s5_T 0
def s5_d_1 : List (List Nat) := []
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := LevelN_nil true s5_T 1
def s5_d_2 : List (List Nat) := []
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := LevelN_nil true s5_T 2
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 0 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := s5_x_2) (decHints s5_P 0 []) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 18181309120455441488
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,6,10,11,12,13,14,15],[0,1,2,3,5,7,8,9])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 72340172838076673 18446744073709551615 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_0 : List (List Nat) := []
theorem s6_l_0 : LevelN true s6_T 0 s6_d_0 := LevelN_nil true s6_T 0
def s6_d_1 : List (List Nat) := []
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := LevelN_nil true s6_T 1
def s6_d_2 : List (List Nat) := []
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := LevelN_nil true s6_T 2
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 0 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := s6_x_2) (decHints s6_P 0 []) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 1057799103212031662
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,5,7,9,10,11],[0,4,6,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 72340172838076673 18446744073709551615 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_0 : List (List Nat) := []
theorem s7_l_0 : LevelN true s7_T 0 s7_d_0 := LevelN_nil true s7_T 0
def s7_d_1 : List (List Nat) := []
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := LevelN_nil true s7_T 1
def s7_d_2 : List (List Nat) := []
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := LevelN_nil true s7_T 2
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 0 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w6,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := s7_x_2) (decHints s7_P 0 []) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 17422264222981050624
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,10,14),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s8_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (4278255360,4,[0,1,2,4],true) := mkSlice (w := 8) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(252645135,6,[0,1,3,4],false),(4294901760,6,[0,1,2,3],false),(3435973836,5,[0,2,3,4],false),(1431655765,4,[1,2,3,4],false),(2863311530,4,[1,2,3,4],false),(4042322160,4,[0,1,3,4],false),(4278255360,4,[0,1,2,4],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(2,1,0)]),(1,[(0,0,1)]),(0,[(0,0,1)]),(0,[(2,1,0)]),(0,[(2,0,1)]),(1,[(2,0,1)]),(0,[(2,3,2)]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(0,0,2)]),(1,[(0,0,3)]),(0,[(2,0,2)]),(1,[(2,0,3)]),(0,[(0,0,3)]),(1,[(1,0,1)]),(0,[(1,0,1),(0,1,3)]),(1,[(1,2,3)]),(1,[(2,3,2)]),(0,[(0,2,3)]),(0,[(2,1,0),(0,1,3)]),(1,[(1,0,2)]),(0,[(0,0,2),(0,0,3)]),(0,[(2,2,0)]),(1,[(2,3,2),(1,0,2)]),(0,[(2,2,0),(0,0,3)]),(0,[(2,3,2),(2,2,0)]),(0,[(2,0,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(2,3,1)]),(0,[(0,1,3)]),(0,[(2,3,0)]),(0,[(1,0,2)]),(1,[(2,0,2),(2,1,2)]),(0,[(1,0,3)]),(1,[(2,3,0)]),(1,[(1,0,3)]),(0,[(2,3,2),(1,0,2)]),(0,[(2,2,0),(2,0,2)]),(0,[(0,1,2)]),(0,[(2,2,1)]),(0,[(2,3,1)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(1,[(2,1,2)]),(0,[(0,0,3),(1,0,1)]),(0,[(2,1,2)]),(1,[(2,2,1)]),(0,[(2,1,2),(2,2,1)]),(0,[(0,1,2),(0,1,3)]),(0,[(0,1,3),(2,2,1)]),(0,[(2,3,2),(2,2,1)]),(0,[(2,1,3)]),(0,[(1,1,2)]),(0,[(1,1,3)]),(1,[(0,1,2)]),(0,[(2,2,3)]),(1,[(2,2,0)]),(1,[(0,0,2)]),(1,[(2,2,3)]),(1,[(0,2,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[8,12,14,19,22,23,24,28,29,30,31],[0,1,2,3,4,5,6,7,9,10,11,13,15,16,17,18,20,21,25,26,27])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 69 69 2097151 11 21 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,4,3,5,0,1,6,13,43,20,34,27,17,15,7,44],[16,22,29,19,36,38,18,24,8,35,54,37,14,21,25,47],[52,9,48,61,10,49,12,23,39,40,51,137,146,87,136,155],[519,79,130,184,220,619,28,50,70,71,76,80,82,84,86,97],[100,105,106,151,157,237,242,243,245,11,69,72,73,74,75,77],[78,99,104,121,122,159,161,164,186,215,226,236,244,280,285,287],[295,299,300,338,340,346,381,56,83,85,88,90,92,96,98,103],[107,108,110,114,116,119,125,126,128,134,135,148,156,160,162,163],[170,172,182,188,200,205,212,218,222,223,227,257,262,264,265,274],[275,286,291,297,301,304,328,329,341,345,347,358,362,413,441,451],[453,455,460,30,33,60,81,93,109,111,113,115,118,120,123,124],[131,133,138,139,144,165,166,167,168,169,171,177,183,185,189,201],[207,213,214,216,219,229,232,233,234,255,258,263,267,269,273,276],[278,279,292,293,294,298,302,303,307,310,313,314,323,324,325,326],[330,331,336,342,343,344,348,353,355,356,364,373,375,378,380,392],[396,397,405,406,410,461,470,473,486,511,550,568,581,723,763,886],[909,988,995,1192,32,64,89,91,94,95,102]]
def s8_d_0 : List (List Nat) := []
theorem s8_l_0 : LevelN true s8_T 0 s8_d_0 := LevelN_nil true s8_T 0
def s8_d_1 : List (List Nat) := []
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := LevelN_nil true s8_T 1
def s8_d_2 : List (List Nat) := []
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := LevelN_nil true s8_T 2
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 0 = s8_d_2.length := rfl
def s8_d_3_0 : List (List Nat) := [[w18,w19,w20,w17],[w21,w22,w23,w17],[w21,w6,w24,w25],[w26,w6,w24,w17],[w22,w23,w17,w27],[w22,w23,w17,w28],[w29,w23,w17,w27],[w23,w30,w6,w27],[w23,w30,w6,w28],[w23,w31,w6,w27],[w23,w6,w32,w17],[w23,w6,w33,w28],[w34,w6,w35,w17],[w34,w6,w36,w17],[w19,w6,w20,w37],[w38,w2,w39,w35],[w38,w2,w40,w17],[w6,w20,w24,w41],[w6,w42,w35,w17],[w6,w43,w35,w17],[w6,w2,w40,w17],[w6,w44,w4,w17],[w6,w45,w4,w17],[w6,w46,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3_0 : LevelN true s8_T 3 s8_d_3_0 := levelStep_fast (nl := 0) (nx := s8_x_2) (decHints s8_P 0 []) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_d_3_1 : List (List Nat) := [[w6,w4,w25,w47],[w6,w4,w41,w27],[w6,w4,w48,w17],[w49,w20,w24,w17],[w49,w4,w17,w27],[w20,w50,w51,w17],[w20,w50,w4,w37],[w2,w4,w35,w52],[w2,w4,w53,w17],[w2,w4,w36,w54],[w2,w4,w55,w17],[w2,w35,w56,w52],[w2,w56,w53,w17],[w2,w57,w16,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3_1 : LevelN true s8_T 3 s8_d_3_1 := levelStep_fast (nl := 0) (nx := s8_x_2) (decHints s8_P 0 []) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_d_3 : List (List Nat) := (s8_d_3_0 ++ s8_d_3_1)
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := (LevelN_append s8_l_3_0 s8_l_3_1)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 38 = s8_d_3.length := rfl
def s8_d_4_0 : List (List Nat) := [[w58,w19,w6,w20,w17],[w58,w20,w50,w4,w17],[w59,w60,w6,w4,w17],[w61,w60,w6,w4,w17],[w61,w6,w2,w56,w17],[w62,w63,w6,w4,w17],[w62,w64,w2,w4,w17],[w62,w65,w2,w4,w17],[w62,w6,w2,w35,w17],[w66,w38,w2,w56,w17],[w66,w67,w2,w56,w17],[w66,w6,w42,w56,w17],[w66,w6,w2,w68,w17],[w66,w6,w2,w35,w17],[w66,w6,w69,w56,w17],[w70,w60,w6,w4,w17],[w71,w72,w2,w4,w17],[w73,w74,w6,w4,w17],[w73,w60,w6,w4,w17],[w73,w72,w2,w4,w17],[w73,w6,w75,w4,w17],[w73,w6,w4,w76,w17],[w77,w60,w6,w4,w17],[w78,w19,w6,w20,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_0 : LevelN true s8_T 4 s8_d_4_0 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 9 [3310979289947385707,3975167789]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_1 : List (List Nat) := [[w78,w6,w79,w20,w4],[w80,w60,w6,w4,w17],[w81,w6,w2,w4,w17],[w18,w19,w2,w17,w82],[w18,w83,w2,w4,w17],[w18,w20,w8,w4,w17],[w18,w2,w84,w4,w17],[w18,w2,w4,w85,w17],[w21,w22,w2,w4,w17],[w21,w23,w6,w24,w17],[w21,w19,w6,w17,w82],[w21,w6,w4,w25,w82],[w86,w23,w6,w87,w17],[w86,w23,w6,w33,w17],[w86,w23,w6,w88,w82],[w86,w19,w6,w89,w82],[w86,w19,w6,w90,w82],[w86,w91,w6,w25,w82],[w86,w6,w4,w89,w82],[w86,w6,w4,w92,w82],[w86,w6,w4,w41,w82],[w86,w49,w4,w17,w82],[w93,w19,w6,w17,w82],[w93,w6,w84,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_1 : LevelN true s8_T 4 s8_d_4_1 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 7 [17140117290485874447]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_2 : List (List Nat) := [[w93,w6,w4,w25,w82],[w93,w6,w4,w94,w17],[w93,w95,w4,w17,w82],[w96,w6,w20,w4,w17],[w97,w38,w2,w4,w85],[w98,w38,w2,w4,w82],[w99,w6,w20,w4,w17],[w100,w38,w101,w2,w4],[w100,w38,w2,w4,w102],[w100,w38,w2,w4,w85],[w100,w38,w2,w4,w103],[w104,w2,w4,w36,w17],[w105,w2,w4,w94,w17],[w106,w6,w4,w17,w27],[w26,w6,w4,w17,w82],[w74,w91,w6,w17,w82],[w74,w6,w24,w17,w82],[w74,w6,w4,w85,w17],[w74,w6,w4,w41,w82],[w74,w6,w4,w17,w82],[w74,w6,w4,w107,w82],[w108,w6,w4,w17,w82],[w109,w6,w4,w85,w17],[w109,w6,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_2 : LevelN true s8_T 4 s8_d_4_2 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 4 [136851738411]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_3 : List (List Nat) := [[w110,w6,w2,w4,w17],[w111,w2,w4,w35,w17],[w111,w2,w35,w56,w17],[w111,w2,w33,w16,w17],[w112,w113,w2,w17,w82],[w0,w23,w6,w17,w27],[w22,w114,w2,w4,w17],[w22,w83,w2,w4,w17],[w22,w115,w2,w4,w17],[w22,w2,w116,w4,w17],[w22,w2,w84,w4,w17],[w22,w2,w4,w17,w27],[w22,w2,w4,w17,w28],[w29,w2,w4,w17,w27],[w117,w6,w4,w17,w27],[w23,w118,w6,w17,w27],[w23,w118,w6,w28,w82],[w23,w119,w6,w17,w27],[w23,w91,w6,w17,w27],[w23,w120,w6,w33,w17],[w23,w121,w6,w33,w17],[w23,w15,w6,w17,w27],[w23,w6,w122,w33,w17],[w23,w6,w20,w33,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_3 : LevelN true s8_T 4 s8_d_4_3 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 14 [2445770199634408719,5904236073398247211,61455]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_4 : List (List Nat) := [[w23,w6,w20,w102,w17],[w23,w6,w39,w17,w27],[w23,w6,w123,w17,w27],[w23,w6,w124,w17,w82],[w23,w6,w24,w17,w27],[w23,w6,w24,w17,w28],[w23,w6,w33,w17,w107],[w23,w6,w125,w17,w82],[w126,w6,w4,w17,w27],[w34,w127,w4,w17,w82],[w34,w72,w4,w17,w82],[w34,w6,w83,w4,w17],[w34,w6,w84,w4,w17],[w34,w6,w4,w17,w27],[w34,w6,w4,w128,w82],[w129,w6,w2,w4,w17],[w130,w67,w2,w17,w82],[w131,w60,w6,w17,w82],[w131,w67,w6,w132,w17],[w133,w134,w6,w20,w17],[w19,w60,w6,w17,w82],[w19,w134,w6,w20,w17],[w19,w135,w2,w17,w82],[w19,w6,w20,w136,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_4 : LevelN true s8_T 4 s8_d_4_4 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 9 [17446941735204888427,7040321]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_5 : List (List Nat) := [[w19,w6,w20,w137,w17],[w19,w6,w20,w17,w138],[w19,w6,w139,w17,w82],[w19,w6,w140,w17,w82],[w19,w6,w141,w17,w82],[w19,w6,w2,w37,w82],[w19,w6,w2,w142,w82],[w19,w6,w17,w143,w82],[w19,w6,w17,w28,w82],[w144,w6,w83,w2,w17],[w145,w6,w4,w17,w82],[w118,w38,w2,w85,w17],[w118,w67,w2,w85,w17],[w30,w6,w2,w4,w27],[w30,w6,w2,w4,w28],[w146,w6,w20,w137,w17],[w113,w60,w6,w17,w82],[w113,w6,w83,w2,w17],[w113,w6,w140,w17,w82],[w113,w6,w2,w37,w82],[w113,w6,w2,w17,w147],[w113,w2,w148,w17,w82],[w149,w6,w2,w17,w82],[w150,w6,w2,w84,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_5 : LevelN true s8_T 4 s8_d_4_5 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 6 [1161071615217423]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_6 : List (List Nat) := [[w151,w60,w6,w17,w82],[w152,w127,w2,w17,w82],[w153,w60,w6,w17,w82],[w154,w60,w6,w17,w82],[w154,w6,w75,w17,w82],[w155,w2,w4,w85,w17],[w155,w2,w4,w156,w82],[w157,w2,w4,w17,w158],[w157,w2,w4,w17,w147],[w159,w160,w2,w4,w82],[w159,w114,w2,w4,w17],[w159,w2,w4,w17,w161],[w159,w2,w4,w28,w82],[w162,w6,w2,w24,w17],[w163,w38,w2,w56,w82],[w160,w6,w2,w4,w33],[w160,w6,w2,w56,w82],[w164,w6,w4,w85,w17],[w121,w6,w4,w41,w82],[w121,w49,w4,w17,w82],[w165,w6,w4,w17,w82],[w166,w6,w2,w4,w82],[w167,w6,w2,w4,w82],[w168,w6,w4,w17,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_6 : LevelN true s8_T 4 s8_d_4_6 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 1 [5]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_7 : List (List Nat) := [[w169,w38,w20,w4,w137],[w169,w38,w4,w17,w27],[w169,w170,w4,w17,w82],[w169,w67,w132,w4,w17],[w169,w67,w4,w17,w27],[w169,w67,w4,w28,w82],[w169,w171,w4,w17,w82],[w169,w172,w4,w17,w82],[w173,w6,w4,w17,w27],[w174,w6,w4,w17,w82],[w175,w6,w4,w17,w82],[w63,w6,w24,w4,w17],[w60,w127,w4,w17,w82],[w60,w176,w4,w17,w82],[w60,w177,w4,w17,w82],[w60,w67,w4,w85,w17],[w60,w6,w83,w4,w17],[w60,w6,w178,w4,w82],[w60,w6,w179,w4,w17],[w60,w6,w180,w17,w82],[w60,w6,w181,w17,w82],[w60,w6,w132,w4,w17],[w60,w6,w84,w4,w17],[w60,w6,w182,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_7 : LevelN true s8_T 4 s8_d_4_7 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 0 []) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_8 : List (List Nat) := [[w60,w6,w183,w17,w82],[w60,w6,w184,w17,w82],[w60,w6,w185,w17,w82],[w60,w6,w4,w33,w17],[w60,w6,w4,w25,w82],[w60,w6,w4,w186,w17],[w60,w6,w4,w85,w17],[w60,w6,w4,w41,w82],[w60,w6,w4,w94,w17],[w60,w6,w4,w17,w27],[w60,w6,w4,w17,w187],[w60,w6,w4,w17,w158],[w60,w6,w4,w17,w147],[w60,w6,w4,w188,w82],[w60,w6,w4,w28,w82],[w60,w189,w4,w17,w82],[w60,w190,w4,w17,w82],[w60,w191,w4,w17,w82],[w60,w192,w4,w17,w82],[w60,w50,w4,w17,w82],[w60,w4,w193,w17,w82],[w194,w6,w83,w4,w17],[w195,w6,w4,w17,w82],[w196,w6,w4,w17,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_8 : LevelN true s8_T 4 s8_d_4_8 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 0 []) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_9 : List (List Nat) := [[w1,w6,w2,w35,w17],[w1,w6,w2,w87,w17],[w197,w75,w4,w17,w82],[w198,w6,w2,w4,w17],[w199,w6,w20,w4,w17],[w38,w200,w134,w2,w4],[w38,w83,w2,w56,w17],[w38,w2,w4,w35,w17],[w38,w2,w4,w36,w17],[w38,w2,w4,w201,w85],[w38,w2,w4,w85,w137],[w38,w2,w4,w202,w82],[w38,w2,w4,w203,w82],[w38,w2,w4,w204,w82],[w38,w2,w35,w56,w17],[w38,w2,w56,w137,w82],[w38,w2,w56,w17,w147],[w38,w2,w205,w137,w82],[w38,w2,w205,w17,w82],[w38,w2,w33,w16,w17],[w206,w2,w4,w137,w82],[w207,w2,w4,w137,w82],[w208,w20,w2,w4,w137],[w208,w2,w4,w137,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_9 : LevelN true s8_T 4 s8_d_4_9 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 9 [17343560348232671455,7764813418336]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_10 : List (List Nat) := [[w127,w43,w4,w17,w82],[w127,w140,w4,w17,w82],[w127,w2,w209,w17,w82],[w127,w2,w51,w17,w82],[w127,w2,w4,w33,w17],[w127,w2,w4,w37,w82],[w127,w2,w4,w210,w82],[w127,w2,w4,w17,w187],[w127,w2,w211,w17,w82],[w212,w2,w4,w94,w17],[w213,w75,w4,w17,w82],[w176,w75,w4,w17,w82],[w177,w83,w2,w4,w17],[w177,w2,w4,w17,w147],[w177,w75,w4,w17,w82],[w214,w2,w4,w17,w82],[w200,w6,w83,w2,w4],[w215,w2,w4,w17,w82],[w31,w6,w2,w4,w27],[w216,w2,w4,w17,w82],[w217,w2,w4,w17,w82],[w218,w6,w2,w4,w33],[w219,w83,w2,w4,w17],[w219,w2,w4,w85,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_10 : LevelN true s8_T 4 s8_d_4_10 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 1 [1311]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_11 : List (List Nat) := [[w220,w2,w4,w33,w17],[w221,w6,w4,w17,w27],[w222,w6,w83,w4,w17],[w223,w224,w2,w17,w82],[w225,w6,w2,w4,w17],[w226,w6,w2,w4,w17],[w227,w6,w2,w4,w17],[w67,w134,w2,w4,w28],[w67,w2,w4,w35,w17],[w67,w2,w4,w36,w17],[w67,w2,w4,w228,w17],[w67,w2,w35,w56,w17],[w67,w2,w33,w16,w17],[w67,w75,w4,w85,w17],[w229,w2,w4,w85,w17],[w230,w6,w2,w4,w27],[w64,w2,w24,w4,w17],[w231,w83,w2,w4,w17],[w231,w2,w84,w4,w17],[w232,w2,w4,w85,w17],[w65,w2,w24,w4,w17],[w72,w83,w2,w4,w17],[w72,w43,w4,w17,w82],[w72,w2,w4,w33,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_11 : LevelN true s8_T 4 s8_d_4_11 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 0 []) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_12 : List (List Nat) := [[w72,w2,w4,w233,w17],[w72,w2,w4,w85,w17],[w72,w2,w4,w17,w187],[w72,w2,w4,w17,w147],[w234,w2,w4,w94,w17],[w134,w224,w20,w4,w17],[w134,w2,w235,w4,w17],[w6,w236,w2,w4,w17],[w6,w83,w2,w237,w17],[w6,w83,w2,w68,w17],[w6,w83,w2,w182,w17],[w6,w83,w2,w56,w17],[w6,w83,w238,w4,w17],[w6,w83,w239,w4,w17],[w6,w83,w75,w4,w17],[w6,w83,w4,w240,w17],[w6,w241,w20,w4,w17],[w6,w224,w2,w33,w17],[w6,w224,w4,w17,w27],[w6,w242,w2,w24,w17],[w6,w79,w141,w4,w82],[w6,w79,w2,w185,w82],[w6,w79,w4,w17,w27],[w6,w79,w4,w28,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_12 : LevelN true s8_T 4 s8_d_4_12 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 1 [0]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_13 : List (List Nat) := [[w6,w243,w4,w17,w82],[w6,w244,w4,w17,w82],[w6,w245,w2,w35,w17],[w6,w245,w2,w87,w17],[w6,w245,w2,w246,w17],[w6,w245,w2,w36,w17],[w6,w247,w2,w35,w17],[w6,w248,w4,w17,w27],[w6,w249,w4,w33,w17],[w6,w250,w2,w33,w17],[w6,w251,w4,w85,w17],[w6,w20,w4,w25,w137],[w6,w20,w4,w41,w82],[w6,w42,w56,w17,w82],[w6,w2,w252,w24,w17],[w6,w2,w235,w4,w137],[w6,w2,w253,w4,w17],[w6,w2,w84,w68,w17],[w6,w2,w84,w254,w17],[w6,w2,w84,w56,w17],[w6,w2,w255,w4,w17],[w6,w2,w39,w35,w17],[w6,w2,w39,w36,w17],[w6,w2,w39,w228,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_13 : LevelN true s8_T 4 s8_d_4_13 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 6 [76480869444014863]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_14 : List (List Nat) := [[w6,w2,w68,w35,w17],[w6,w2,w32,w4,w17],[w6,w2,w256,w17,w27],[w6,w2,w24,w257,w17],[w6,w2,w24,w41,w82],[w6,w2,w4,w33,w258],[w6,w2,w4,w33,w28],[w6,w2,w4,w57,w17],[w6,w2,w4,w259,w17],[w6,w2,w4,w94,w54],[w6,w2,w4,w94,w260],[w6,w2,w4,w261,w17],[w6,w2,w262,w17,w27],[w6,w2,w263,w17,w82],[w6,w2,w56,w17,w147],[w6,w2,w264,w17,w82],[w6,w69,w56,w17,w82],[w6,w265,w4,w33,w17],[w6,w50,w4,w17,w27],[w6,w266,w4,w17,w82],[w6,w267,w4,w17,w82],[w6,w75,w185,w17,w82],[w6,w75,w4,w33,w17],[w6,w75,w4,w85,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_14 : LevelN true s8_T 4 s8_d_4_14 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 6 [14947711111278894957,11]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_15 : List (List Nat) := [[w6,w75,w4,w17,w187],[w6,w75,w4,w17,w147],[w6,w4,w25,w92,w82],[w6,w4,w25,w17,w27],[w6,w4,w25,w143,w82],[w6,w4,w25,w268,w82],[w6,w4,w269,w17,w82],[w6,w4,w92,w17,w82],[w6,w4,w270,w17,w82],[w6,w4,w271,w17,w27],[w6,w4,w85,w272,w17],[w6,w4,w85,w76,w17],[w6,w4,w41,w107,w82],[w6,w4,w273,w17,w82],[w6,w4,w274,w17,w82],[w6,w4,w275,w17,w27],[w190,w75,w4,w17,w82],[w83,w2,w4,w17,w103],[w276,w2,w4,w17,w82],[w49,w20,w4,w17,w82],[w49,w2,w24,w17,w82],[w49,w4,w17,w107,w82],[w277,w75,w4,w17,w82],[w278,w2,w4,w33,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_15 : LevelN true s8_T 4 s8_d_4_15 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 7 [17455913657464782031,266019]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4_16 : List (List Nat) := [[w140,w50,w4,w17,w82],[w2,w279,w4,w17,w82],[w2,w280,w4,w17,w147],[w2,w281,w4,w17,w82],[w2,w50,w51,w17,w82],[w2,w50,w4,w37,w82],[w2,w282,w56,w17,w82],[w2,w4,w35,w193,w17],[w2,w4,w283,w17,w82],[w2,w4,w36,w193,w17],[w2,w4,w284,w17,w27],[w2,w4,w285,w17,w82],[w2,w4,w85,w17,w286],[w2,w4,w193,w17,w27],[w2,w4,w94,w287,w17],[w2,w35,w56,w193,w17],[w2,w33,w16,w288,w17],[w95,w4,w17,w289,w82],[w239,w4,w17,w290,w82],[w75,w4,w193,w17,w82],[w75,w4,w17,w291,w82],[w75,w4,w17,w290,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4_16 : LevelN true s8_T 4 s8_d_4_16 := levelStep_fast (nl := 38) (nx := s8_x_3) (decHints s8_P 3 [190968639]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_d_4 : List (List Nat) := (s8_d_4_0 ++ (s8_d_4_1 ++ (s8_d_4_2 ++ (s8_d_4_3 ++ (s8_d_4_4 ++ (s8_d_4_5 ++ (s8_d_4_6 ++ (s8_d_4_7 ++ (s8_d_4_8 ++ (s8_d_4_9 ++ (s8_d_4_10 ++ (s8_d_4_11 ++ (s8_d_4_12 ++ (s8_d_4_13 ++ (s8_d_4_14 ++ (s8_d_4_15 ++ s8_d_4_16))))))))))))))))
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := (LevelN_append s8_l_4_0 (LevelN_append s8_l_4_1 (LevelN_append s8_l_4_2 (LevelN_append s8_l_4_3 (LevelN_append s8_l_4_4 (LevelN_append s8_l_4_5 (LevelN_append s8_l_4_6 (LevelN_append s8_l_4_7 (LevelN_append s8_l_4_8 (LevelN_append s8_l_4_9 (LevelN_append s8_l_4_10 (LevelN_append s8_l_4_11 (LevelN_append s8_l_4_12 (LevelN_append s8_l_4_13 (LevelN_append s8_l_4_14 (LevelN_append s8_l_4_15 s8_l_4_16))))))))))))))))
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 406 = s8_d_4.length := by decide +kernel
def s8_d_5_0 : List (List Nat) := [[w292,w60,w6,w4,w17,w82],[w58,w19,w6,w2,w17,w82],[w58,w113,w6,w2,w17,w82],[w58,w127,w2,w4,w17,w82],[w58,w2,w50,w4,w17,w82],[w293,w60,w6,w4,w17,w82],[w293,w6,w2,w56,w17,w82],[w59,w67,w6,w75,w4,w17],[w62,w60,w6,w4,w17,w82],[w62,w127,w2,w4,w17,w82],[w62,w72,w2,w4,w17,w82],[w62,w6,w75,w4,w17,w82],[w66,w294,w6,w2,w56,w17],[w66,w6,w2,w56,w17],[w66,w6,w2,w56,w17,w82],[w73,w295,w6,w2,w4,w17],[w73,w5,w6,w2,w4,w17],[w73,w67,w2,w4,w16,w17],[w73,w6,w250,w2,w4,w17],[w73,w6,w2,w4,w296,w17],[w78,w19,w6,w2,w17,w82],[w78,w113,w6,w2,w17,w82],[w78,w60,w6,w4,w17,w82],[w78,w127,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_0 : LevelN true s8_T 5 s8_d_5_0 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 56 [1004514780966036639,3733730317048012604,16134691078891002096,17685366315585240369,15321014874916494365,3593598659279789566,13183963148917255941,17662956321042922799,15073848095892527645,1441064877657359355]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_1 : List (List Nat) := [[w78,w72,w2,w4,w17,w82],[w78,w6,w79,w2,w4,w82],[w78,w6,w2,w4,w128,w82],[w78,w6,w2,w56,w17,w82],[w78,w6,w75,w4,w17,w82],[w297,w6,w2,w4,w17,w82],[w298,w6,w2,w4,w17,w27],[w299,w6,w2,w4,w17,w27],[w300,w6,w2,w4,w17,w82],[w301,w6,w2,w4,w17,w82],[w302,w6,w2,w24,w4,w17],[w294,w19,w6,w2,w17,w82],[w294,w163,w38,w2,w4,w82],[w294,w160,w6,w2,w4,w82],[w294,w38,w83,w2,w4,w17],[w294,w38,w2,w4,w137,w82],[w294,w38,w2,w4,w17,w147],[w294,w6,w83,w2,w4,w17],[w294,w6,w2,w84,w4,w17],[w294,w6,w2,w4,w35,w17],[w294,w6,w2,w4,w33,w17],[w294,w6,w2,w4,w25,w82],[w294,w6,w2,w4,w85,w17],[w294,w6,w2,w4,w94,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_1 : LevelN true s8_T 5 s8_d_5_1 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 36 [10511148771435398897,10373183144377510759,4746638939049434618,16133615633641215474,8931717720963936401,460521722739]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_2 : List (List Nat) := [[w294,w6,w2,w35,w56,w17],[w294,w224,w2,w4,w17,w82],[w294,w2,w282,w4,w17,w82],[w18,w100,w6,w2,w4,w17],[w18,w303,w2,w4,w17,w82],[w18,w38,w2,w4,w137,w82],[w18,w38,w2,w4,w17,w82],[w18,w6,w20,w2,w4,w17],[w18,w2,w8,w4,w17,w82],[w18,w2,w4,w16,w17,w82],[w304,w6,w2,w4,w305,w82],[w21,w23,w6,w4,w17,w82],[w21,w160,w6,w2,w4,w82],[w21,w169,w6,w4,w17,w82],[w21,w134,w6,w2,w4,w17],[w21,w6,w2,w24,w4,w17],[w21,w6,w8,w4,w17,w82],[w21,w6,w4,w306,w17,w82],[w86,w106,w6,w4,w17,w82],[w86,w0,w23,w6,w17,w82],[w86,w117,w6,w4,w17,w82],[w86,w23,w118,w6,w17,w82],[w86,w23,w91,w6,w17,w82],[w86,w23,w6,w4,w25,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_2 : LevelN true s8_T 5 s8_d_5_2 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 44 [13969954602317773487,11475438685445168632,4554253488180152827,2253223729664304115,17681377539367369975,17605680311764795388,32638388369371011]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_3 : List (List Nat) := [[w86,w23,w6,w4,w188,w82],[w86,w23,w6,w307,w17,w82],[w86,w19,w6,w4,w17,w82],[w86,w19,w6,w17,w82],[w86,w160,w6,w2,w4,w82],[w86,w168,w6,w4,w17,w82],[w86,w169,w38,w4,w17,w82],[w86,w169,w67,w4,w17,w82],[w86,w169,w232,w4,w17,w82],[w86,w169,w6,w79,w4,w82],[w86,w169,w6,w4,w17,w82],[w86,w169,w6,w4,w128,w82],[w86,w169,w308,w4,w17,w82],[w86,w173,w6,w4,w17,w82],[w86,w60,w6,w4,w17,w82],[w86,w309,w6,w4,w17,w82],[w86,w218,w6,w2,w4,w82],[w86,w6,w310,w2,w4,w17],[w86,w6,w83,w2,w4,w17],[w86,w6,w224,w4,w17,w82],[w86,w6,w79,w2,w4,w82],[w86,w6,w79,w4,w17,w82],[w86,w6,w311,w4,w17,w82],[w86,w6,w248,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_3 : LevelN true s8_T 5 s8_d_5_3 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 17 [16087966238686379055,18437982229827613888,3191662977728]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_4 : List (List Nat) := [[w86,w6,w2,w4,w87,w17],[w86,w6,w2,w4,w33,w17],[w86,w6,w2,w4,w25,w82],[w86,w6,w2,w4,w88,w82],[w86,w6,w2,w4,w85,w17],[w86,w6,w312,w4,w17,w82],[w86,w6,w313,w4,w17,w82],[w86,w6,w50,w4,w17,w82],[w86,w6,w4,w25,w17,w82],[w86,w6,w4,w25,w82],[w86,w6,w4,w314,w17,w82],[w86,w6,w4,w271,w17,w82],[w86,w6,w4,w315,w17,w82],[w86,w6,w4,w316,w17,w82],[w86,w6,w4,w275,w17,w82],[w93,w23,w6,w4,w17,w82],[w93,w317,w6,w4,w17,w82],[w93,w163,w6,w4,w17,w82],[w93,w169,w6,w4,w17,w82],[w93,w6,w318,w4,w17,w82],[w93,w6,w319,w4,w17,w82],[w93,w6,w20,w4,w137,w17],[w93,w6,w8,w4,w17,w82],[w93,w6,w4,w306,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_4 : LevelN true s8_T 5 s8_d_5_4 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 27 [3486312868913149455,11664049316434140937,17816172994228089343,4558426729338586306,1647454486346]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_5 : List (List Nat) := [[w320,w6,w2,w84,w4,w17],[w96,w6,w2,w4,w17,w82],[w321,w60,w6,w4,w17,w82],[w321,w6,w83,w2,w4,w17],[w321,w6,w79,w2,w4,w82],[w321,w6,w2,w322,w4,w82],[w321,w6,w2,w84,w4,w17],[w321,w6,w75,w4,w17,w82],[w97,w6,w2,w4,w85,w17],[w295,w163,w6,w2,w4,w82],[w295,w38,w2,w4,w82],[w295,w6,w2,w4,w85,w17],[w98,w6,w2,w4,w17,w82],[w323,w6,w2,w4,w94,w17],[w324,w38,w6,w2,w4,w82],[w99,w6,w2,w4,w17,w82],[w100,w0,w38,w2,w4,w82],[w100,w19,w6,w2,w17,w82],[w100,w169,w38,w2,w4,w82],[w100,w63,w6,w4,w17,w82],[w100,w60,w6,w4,w17,w82],[w100,w38,w7,w2,w4,w82],[w100,w38,w134,w6,w2,w4],[w100,w38,w134,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_5 : LevelN true s8_T 5 s8_d_5_5 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 44 [16509616950526027765,17378742112540815649,2440685334579614709,17695193935476755992,13006220093820714807,342116200355852724]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_6 : List (List Nat) := [[w100,w38,w134,w2,w4,w17],[w100,w38,w6,w83,w2,w4],[w100,w38,w6,w2,w4,w137],[w100,w38,w2,w4,w16,w82],[w100,w325,w134,w6,w2,w4],[w100,w325,w6,w2,w4,w17],[w100,w218,w6,w2,w4,w82],[w100,w326,w6,w2,w4,w17],[w100,w67,w134,w2,w4,w17],[w100,w229,w134,w2,w4,w17],[w100,w134,w6,w2,w4,w327],[w100,w134,w6,w2,w4,w305],[w100,w134,w328,w2,w4,w17],[w100,w6,w83,w2,w4,w17],[w100,w6,w101,w2,w4,w17],[w100,w6,w2,w322,w4,w82],[w100,w6,w2,w84,w4,w17],[w100,w6,w2,w4,w25,w82],[w100,w6,w2,w4,w329,w17],[w100,w6,w2,w4,w88,w82],[w100,w6,w2,w4,w102,w17],[w100,w6,w2,w4,w85,w17],[w100,w6,w2,w4,w94,w17],[w100,w6,w75,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_6 : LevelN true s8_T 5 s8_d_5_6 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 30 [4583803186712915739,8210141222426188684,4566398506490343647,802585]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_7 : List (List Nat) := [[w100,w6,w330,w4,w17,w82],[w104,w6,w2,w4,w94,w17],[w331,w6,w2,w4,w94,w17],[w331,w6,w2,w4,w17,w82],[w332,w6,w2,w4,w17,w82],[w106,w121,w6,w4,w17,w82],[w106,w67,w2,w4,w17,w82],[w106,w6,w20,w4,w17,w82],[w106,w6,w4,w17,w107,w82],[w333,w6,w2,w4,w85,w17],[w333,w6,w2,w4,w17,w82],[w334,w60,w6,w4,w17,w82],[w74,w6,w2,w4,w17,w82],[w74,w6,w4,w296,w17,w82],[w74,w6,w4,w16,w17,w82],[w74,w6,w4,w17,w82],[w335,w6,w2,w4,w85,w17],[w335,w6,w2,w4,w17,w82],[w336,w67,w2,w4,w17,w82],[w337,w6,w2,w4,w17,w82],[w338,w38,w2,w4,w17,w82],[w339,w6,w2,w4,w17,w82],[w340,w6,w2,w4,w17,w82],[w111,w6,w2,w4,w33,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_7 : LevelN true s8_T 5 s8_d_5_7 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 42 [16797863187145506752,11166388432203025904,16084318069578014197,15114113284860009137,7493777630856888064,16089949494081519839,18000829931883198113,151]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_8 : List (List Nat) := [[w341,w6,w2,w4,w17,w82],[w342,w38,w2,w4,w17,w82],[w0,w23,w121,w6,w17,w82],[w0,w23,w38,w2,w17,w82],[w0,w23,w67,w2,w17,w82],[w0,w23,w6,w20,w17,w82],[w0,w23,w6,w17,w107,w82],[w0,w38,w83,w2,w4,w17],[w0,w38,w2,w4,w137,w82],[w0,w38,w2,w4,w17,w147],[w0,w127,w2,w4,w17,w82],[w0,w6,w83,w2,w4,w17],[w0,w6,w250,w2,w17,w82],[w0,w6,w2,w84,w4,w17],[w0,w6,w2,w4,w17,w27],[w0,w308,w2,w4,w17,w82],[w0,w328,w2,w4,w17,w82],[w0,w343,w2,w4,w17,w82],[w0,w2,w282,w4,w17,w82],[w0,w2,w4,w17,w290,w82],[w344,w6,w83,w2,w4,w17],[w345,w6,w2,w4,w17,w82],[w346,w6,w2,w4,w17,w82],[w347,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_8 : LevelN true s8_T 5 s8_d_5_8 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 16 [1007257143853646514,9358200934899183762,176596]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_9 : List (List Nat) := [[w117,w121,w6,w4,w17,w82],[w117,w6,w20,w4,w17,w82],[w117,w6,w4,w17,w107,w82],[w348,w6,w2,w4,w33,w17],[w348,w6,w2,w4,w17,w82],[w349,w6,w2,w4,w17,w82],[w23,w118,w121,w6,w17,w82],[w23,w118,w6,w20,w17,w82],[w23,w118,w6,w17,w107,w82],[w23,w91,w6,w17,w107,w82],[w23,w60,w6,w4,w17,w82],[w23,w206,w2,w4,w17,w82],[w23,w350,w6,w4,w17,w82],[w23,w351,w6,w2,w17,w82],[w23,w223,w6,w2,w17,w82],[w23,w352,w2,w4,w17,w82],[w23,w134,w6,w20,w4,w17],[w23,w6,w83,w2,w4,w17],[w23,w6,w20,w4,w329,w17],[w23,w6,w20,w4,w137,w17],[w23,w6,w20,w353,w17,w82],[w23,w6,w2,w354,w17,w82],[w23,w6,w2,w33,w17],[w23,w6,w2,w33,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_9 : LevelN true s8_T 5 s8_d_5_9 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 45 [17956097252269185935,12822650652175838237,9157224867497573407,17847557924767179261,7711498930048036619,17604346038342246144,50098282847764260]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_10 : List (List Nat) := [[w23,w6,w2,w88,w17,w82],[w23,w6,w2,w102,w17,w82],[w23,w6,w4,w17,w143,w82],[w23,w6,w4,w17,w268,w82],[w23,w6,w4,w17,w27],[w23,w6,w4,w17,w27,w82],[w23,w6,w4,w17,w28,w82],[w355,w6,w2,w4,w17,w82],[w356,w6,w2,w4,w17,w82],[w357,w6,w2,w4,w17,w82],[w358,w6,w2,w4,w17,w82],[w131,w67,w6,w2,w17,w82],[w131,w67,w6,w75,w17,w82],[w359,w6,w2,w84,w4,w17],[w133,w134,w6,w2,w17,w82],[w19,w67,w6,w2,w17,w82],[w19,w134,w6,w2,w17,w82],[w19,w6,w20,w4,w17,w82],[w19,w6,w20,w17,w82],[w19,w6,w2,w89,w17,w82],[w19,w6,w2,w136,w17,w82],[w19,w6,w2,w137,w17,w82],[w19,w6,w2,w17,w90,w82],[w19,w6,w2,w17,w82,w138]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_10 : LevelN true s8_T 5 s8_d_5_10 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 65 [2157701270640808944,5548572299926560555,1511941863331901919,18023379272828058751,8428292107324945552,7740511224278339983,16136675776685584607,13840673875349992896,17303939746581537777,16937472427091529479,28]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_11 : List (List Nat) := [[w19,w6,w2,w17,w82,w360],[w118,w160,w6,w2,w4,w82],[w118,w60,w6,w4,w17,w82],[w118,w38,w2,w16,w17,w82],[w118,w127,w2,w4,w17,w82],[w118,w361,w6,w2,w17,w82],[w118,w218,w6,w2,w4,w82],[w118,w67,w2,w16,w17,w82],[w118,w72,w2,w4,w17,w82],[w118,w6,w83,w2,w4,w17],[w118,w6,w224,w2,w17,w82],[w118,w6,w362,w2,w17,w82],[w118,w6,w363,w2,w17,w82],[w118,w6,w250,w2,w17,w82],[w118,w6,w364,w2,w17,w82],[w118,w6,w2,w84,w4,w17],[w118,w6,w2,w4,w17,w27],[w118,w6,w2,w4,w258,w82],[w118,w6,w2,w4,w28,w82],[w118,w6,w2,w329,w17,w82],[w118,w6,w2,w85,w17],[w118,w6,w2,w85,w17,w82],[w118,w6,w2,w17,w365,w82],[w118,w6,w75,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_11 : LevelN true s8_T 5 s8_d_5_11 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 53 [13897857421563010547,2737909157063422977,14059667731682469366,16089389353388691359,8205412250822571873,5578818172249185782,10511291516030025392,5258075268114059515,15716984661222574415,762335]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_12 : List (List Nat) := [[w366,w169,w6,w2,w17,w82],[w366,w6,w2,w17,w82],[w367,w368,w6,w2,w17,w82],[w367,w6,w2,w17,w82],[w369,w38,w2,w4,w17,w82],[w369,w67,w2,w4,w17,w82],[w119,w6,w2,w4,w17,w27],[w146,w6,w2,w137,w17,w82],[w370,w6,w20,w2,w17,w82],[w370,w6,w2,w17,w82],[w113,w38,w6,w2,w17,w82],[w113,w368,w6,w2,w17,w82],[w113,w371,w6,w2,w17,w82],[w113,w67,w6,w2,w17,w82],[w113,w134,w6,w2,w17,w82],[w113,w6,w372,w2,w17,w82],[w113,w6,w2,w373,w17,w82],[w113,w6,w2,w137,w17,w82],[w113,w6,w2,w17,w82,w374],[w113,w6,w2,w17,w82,w375],[w91,w60,w6,w4,w17,w82],[w91,w38,w2,w16,w17,w82],[w91,w207,w2,w4,w17,w82],[w91,w127,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_12 : LevelN true s8_T 5 s8_d_5_12 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 21 [16134442491909136867,1063094827940527296,630944711016577615,11]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_13 : List (List Nat) := [[w91,w67,w2,w16,w17,w82],[w91,w64,w2,w4,w17,w82],[w91,w72,w2,w4,w17,w82],[w91,w6,w83,w2,w4,w17],[w91,w6,w224,w2,w17,w82],[w91,w6,w277,w2,w17,w82],[w91,w6,w376,w2,w17,w82],[w91,w6,w250,w2,w17,w82],[w91,w6,w2,w84,w4,w17],[w91,w6,w2,w4,w17,w27],[w91,w6,w2,w25,w17,w82],[w91,w6,w2,w296,w17,w82],[w91,w6,w75,w4,w17,w82],[w377,w6,w2,w4,w17,w82],[w378,w6,w2,w4,w17,w82],[w379,w6,w2,w84,w4,w17],[w380,w6,w2,w84,w4,w17],[w380,w6,w2,w4,w17,w82],[w381,w6,w2,w4,w17,w82],[w382,w6,w2,w4,w17,w82],[w13,w6,w83,w2,w4,w17],[w13,w6,w364,w4,w17,w82],[w13,w6,w2,w4,w33,w17],[w13,w6,w2,w4,w85,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_13 : LevelN true s8_T 5 s8_d_5_13 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 13 [17816040148145361375,7903478302733]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_14 : List (List Nat) := [[w13,w277,w2,w4,w17,w82],[w13,w2,w4,w17,w290,w82],[w155,w383,w2,w4,w17,w82],[w155,w169,w20,w4,w17,w82],[w155,w169,w2,w4,w17,w82],[w155,w134,w20,w2,w4,w17],[w155,w6,w2,w24,w4,w17],[w155,w2,w4,w16,w17,w82],[w155,w2,w4,w17,w305,w82],[w384,w6,w83,w2,w4,w17],[w157,w168,w2,w4,w17,w82],[w157,w169,w2,w4,w17,w82],[w157,w1,w2,w4,w17,w82],[w157,w38,w2,w4,w17,w82],[w157,w2,w4,w17,w82,w375],[w159,w318,w2,w4,w17,w82],[w159,w319,w2,w4,w17,w82],[w159,w20,w2,w4,w17,w82],[w159,w2,w4,w137,w17,w82],[w159,w2,w4,w17,w82],[w385,w6,w2,w4,w17,w82],[w386,w6,w2,w4,w17,w82],[w387,w6,w2,w4,w17,w82],[w388,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_14 : LevelN true s8_T 5 s8_d_5_14 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 18 [7790660347552660319,17428101499788946161,1008330288360476628,872222]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_15 : List (List Nat) := [[w14,w60,w6,w4,w17,w82],[w14,w6,w83,w2,w4,w17],[w14,w6,w389,w4,w17,w82],[w390,w6,w2,w56,w17,w82],[w120,w6,w2,w4,w33,w17],[w391,w6,w2,w4,w85,w17],[w5,w6,w2,w4,w85,w17],[w162,w6,w2,w4,w17,w82],[w392,w6,w2,w4,w17,w82],[w163,w60,w6,w4,w17,w82],[w163,w350,w6,w4,w17,w82],[w163,w230,w6,w2,w4,w82],[w163,w134,w6,w20,w4,w17],[w163,w6,w83,w2,w4,w17],[w163,w6,w376,w4,w17,w82],[w163,w6,w250,w4,w17,w82],[w163,w6,w20,w4,w137,w17],[w163,w6,w2,w4,w33,w17],[w163,w6,w2,w4,w296,w82],[w163,w6,w2,w4,w85,w17],[w163,w6,w2,w4,w393,w82],[w163,w6,w2,w56,w17,w82],[w163,w6,w4,w17,w143,w82],[w160,w67,w6,w2,w4,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_15 : LevelN true s8_T 5 s8_d_5_15 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 20 [1319400570715685343,2193780723802718687,5699077364960768479,31]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_16 : List (List Nat) := [[w160,w6,w318,w2,w4,w82],[w160,w6,w319,w20,w4,w82],[w160,w6,w319,w2,w4,w82],[w160,w6,w20,w2,w4,w137],[w160,w6,w2,w4,w394,w82],[w395,w6,w2,w4,w17,w82],[w396,w6,w2,w4,w17,w82],[w121,w168,w6,w4,w17,w82],[w121,w169,w38,w4,w17,w82],[w121,w169,w67,w4,w17,w82],[w121,w60,w6,w4,w17,w82],[w121,w6,w83,w2,w4,w17],[w121,w6,w224,w4,w17,w82],[w121,w6,w79,w4,w17,w82],[w121,w6,w248,w4,w17,w82],[w121,w6,w397,w4,w17,w82],[w121,w6,w389,w4,w17,w82],[w121,w6,w364,w4,w17,w82],[w121,w6,w2,w4,w33,w17],[w121,w6,w2,w4,w85,w17],[w121,w6,w2,w56,w17,w82],[w121,w6,w50,w4,w17,w82],[w121,w6,w4,w25,w17,w82],[w121,w6,w4,w271,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_16 : LevelN true s8_T 5 s8_d_5_16 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 16 [8336989840437728500,17560061734551532019,11037]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_17 : List (List Nat) := [[w121,w6,w4,w275,w17,w82],[w398,w6,w2,w4,w17,w82],[w399,w6,w2,w4,w17,w82],[w400,w6,w2,w4,w17,w82],[w401,w6,w2,w4,w17,w82],[w402,w6,w2,w4,w17,w82],[w403,w6,w319,w4,w17,w82],[w403,w6,w4,w17,w82],[w114,w134,w6,w2,w4,w17],[w114,w6,w318,w2,w4,w17],[w114,w6,w319,w20,w4,w17],[w114,w6,w20,w2,w4,w17],[w114,w6,w2,w24,w4,w17],[w114,w6,w2,w4,w137,w17],[w404,w6,w2,w4,w17,w82],[w405,w6,w2,w4,w17,w82],[w406,w6,w2,w4,w17,w82],[w407,w6,w2,w4,w17,w82],[w408,w6,w2,w4,w17,w82],[w409,w6,w2,w4,w17,w82],[w410,w6,w2,w4,w17,w82],[w411,w6,w2,w4,w17,w82],[w412,w6,w2,w4,w17,w82],[w413,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_17 : LevelN true s8_T 5 s8_d_5_17 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 10 [6135091324464811841]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_18 : List (List Nat) := [[w414,w60,w6,w4,w17,w82],[w168,w60,w6,w4,w17,w82],[w168,w6,w20,w4,w17,w82],[w168,w6,w4,w17,w107,w82],[w415,w6,w2,w4,w17,w82],[w416,w6,w83,w2,w4,w17],[w416,w6,w2,w4,w17,w82],[w417,w6,w2,w4,w17,w82],[w383,w67,w2,w4,w17,w82],[w169,w60,w67,w4,w17,w82],[w169,w60,w6,w4,w17,w82],[w169,w38,w20,w4,w17,w82],[w169,w38,w2,w4,w137,w82],[w169,w38,w4,w17,w107,w82],[w169,w418,w6,w4,w17,w82],[w169,w419,w6,w4,w17,w82],[w169,w420,w2,w4,w17,w82],[w169,w67,w20,w4,w17,w82],[w169,w67,w2,w4,w17,w82],[w169,w67,w75,w4,w17,w82],[w169,w67,w4,w17,w107,w82],[w169,w229,w2,w4,w17,w82],[w169,w232,w2,w4,w17,w82],[w169,w72,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_18 : LevelN true s8_T 5 s8_d_5_18 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 27 [6813665989363705247,10096490788843057631,1126175470349478390,1004497266841357820,63084539771150095]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_19 : List (List Nat) := [[w169,w421,w2,w4,w17,w82],[w169,w134,w6,w20,w4,w17],[w169,w6,w422,w4,w17,w82],[w169,w6,w101,w20,w4,w17],[w169,w6,w376,w4,w17,w82],[w169,w6,w20,w4,w137,w17],[w169,w6,w2,w4,w33,w17],[w169,w6,w2,w56,w17,w82],[w169,w6,w423,w4,w17,w82],[w169,w6,w4,w17,w424,w82],[w169,w6,w4,w17,w143,w82],[w169,w6,w4,w17,w268,w82],[w169,w6,w4,w17,w258,w82],[w169,w6,w4,w17,w27],[w169,w6,w4,w17,w27,w82],[w169,w6,w4,w17,w28,w82],[w169,w20,w282,w4,w17,w82],[w169,w2,w192,w4,w17,w82],[w173,w38,w2,w4,w17,w82],[w173,w67,w2,w4,w17,w82],[w173,w134,w6,w20,w4,w17],[w173,w6,w2,w24,w4,w17],[w173,w6,w4,w17,w107,w82],[w425,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_19 : LevelN true s8_T 5 s8_d_5_19 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 24 [1011954454713278508,18118507979729187295,3102764634162011917,219096576]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_20 : List (List Nat) := [[w426,w60,w6,w4,w17,w82],[w426,w6,w2,w4,w17,w82],[w427,w6,w2,w4,w17,w82],[w63,w6,w2,w4,w17,w82],[w63,w6,w4,w17,w82],[w60,w1,w6,w4,w17,w82],[w60,w428,w6,w4,w17,w82],[w60,w38,w6,w4,w17,w82],[w60,w368,w67,w4,w17,w82],[w60,w368,w6,w4,w17,w82],[w60,w429,w6,w4,w17,w82],[w60,w67,w4,w16,w17,w82],[w60,w67,w4,w17,w305,w82],[w60,w6,w430,w4,w17,w82],[w60,w6,w79,w4,w17,w82],[w60,w6,w431,w4,w17,w82],[w60,w6,w245,w4,w17,w82],[w60,w6,w319,w4,w17,w82],[w60,w6,w20,w4,w17,w82],[w60,w6,w2,w4,w17,w82],[w60,w6,w75,w4,w17,w82],[w60,w6,w8,w4,w17,w82],[w60,w6,w39,w4,w17,w82],[w60,w6,w24,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_20 : LevelN true s8_T 5 s8_d_5_20 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 31 [17938082583934793055,14919860351527416353,6868604357763133663,17147727499889603077,16069392134799159391,2822296032689]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_21 : List (List Nat) := [[w60,w6,w4,w432,w17,w82],[w60,w6,w4,w433,w17,w82],[w60,w6,w4,w16,w17,w82],[w60,w6,w4,w306,w17,w82],[w60,w6,w4,w137,w17,w82],[w60,w6,w4,w17,w305,w82],[w60,w6,w4,w17,w107,w82],[w60,w6,w4,w17,w394,w82],[w60,w6,w4,w17,w82],[w60,w6,w4,w17,w82,w434],[w60,w6,w4,w17,w82,w435],[w60,w6,w4,w17,w82,w375],[w60,w6,w4,w17,w82,w436],[w60,w6,w4,w17,w82,w437],[w60,w6,w4,w17,w82,w360],[w194,w6,w2,w4,w17,w82],[w194,w6,w4,w137,w17,w82],[w194,w6,w4,w17,w82],[w438,w6,w2,w4,w17,w82],[w439,w6,w2,w4,w17,w82],[w440,w6,w2,w4,w17,w82],[w441,w6,w2,w4,w17,w82],[w442,w6,w2,w4,w17,w82],[w443,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_21 : LevelN true s8_T 5 s8_d_5_21 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 28 [3022708781302284767,5710597286831008975,10326786921512050170,12896040902357770022,2455175313922919922,3]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_22 : List (List Nat) := [[w444,w6,w2,w4,w17,w82],[w445,w6,w83,w2,w4,w17],[w1,w72,w2,w4,w17,w82],[w1,w6,w2,w4,w17,w27],[w1,w6,w75,w4,w17,w82],[w446,w6,w2,w4,w33,w17],[w447,w72,w2,w4,w17,w82],[w428,w6,w75,w4,w17,w82],[w197,w67,w2,w4,w17,w82],[w448,w6,w2,w4,w94,w17],[w309,w67,w2,w4,w17,w82],[w309,w6,w20,w4,w17,w82],[w199,w6,w2,w4,w17,w82],[w449,w6,w2,w4,w17,w82],[w38,w177,w2,w4,w17,w82],[w38,w429,w6,w2,w4,w82],[w38,w200,w6,w2,w4,w82],[w38,w450,w2,w4,w17,w82],[w38,w418,w2,w4,w17,w82],[w38,w451,w2,w4,w17,w82],[w38,w7,w83,w2,w4,w17],[w38,w7,w2,w4,w137,w82],[w38,w7,w2,w4,w17,w82],[w38,w7,w2,w4,w17,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_22 : LevelN true s8_T 5 s8_d_5_22 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 20 [4746529307861917173,17443037244884709934,2158261203814523933,442226564898]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_23 : List (List Nat) := [[w38,w219,w2,w4,w17,w82],[w38,w452,w2,w4,w17,w82],[w38,w453,w2,w4,w17,w82],[w38,w223,w2,w4,w17,w82],[w38,w9,w2,w4,w17,w82],[w38,w326,w6,w83,w2,w4],[w38,w72,w2,w4,w17,w82],[w38,w134,w83,w2,w4,w17],[w38,w134,w20,w2,w4,w17],[w38,w6,w83,w2,w4,w137],[w38,w6,w20,w2,w4,w137],[w38,w6,w2,w4,w33,w17],[w38,w6,w2,w4,w315,w82],[w38,w6,w2,w4,w94,w17],[w38,w6,w2,w4,w17,w27],[w38,w6,w2,w4,w454,w82],[w38,w6,w2,w56,w17,w82],[w38,w6,w75,w4,w17,w82],[w38,w101,w2,w4,w17,w82],[w38,w248,w2,w4,w17,w82],[w38,w250,w2,w4,w17,w82],[w38,w397,w2,w4,w17,w82],[w38,w389,w2,w4,w17,w82],[w38,w2,w280,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_23 : LevelN true s8_T 5 s8_d_5_23 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 37 [17465486597040924335,6178810466253794077,2157406705160157711,16139492246553112330,2337895122285522656,7241614714700997087,26353]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_24 : List (List Nat) := [[w38,w2,w4,w56,w17,w82],[w38,w2,w4,w271,w17,w82],[w38,w2,w4,w102,w17,w82],[w38,w2,w4,w455,w17,w82],[w38,w2,w4,w456,w17,w82],[w38,w2,w4,w85,w17],[w38,w2,w4,w85,w17,w82],[w38,w2,w4,w457,w17,w82],[w38,w2,w4,w16,w137,w82],[w38,w2,w4,w137,w290,w82],[w38,w2,w4,w137,w305,w82],[w38,w2,w4,w17,w454,w82],[w38,w2,w4,w17,w458,w82],[w38,w2,w4,w17,w103,w82],[w38,w2,w4,w128,w82],[w38,w2,w56,w17,w82],[w325,w6,w83,w2,w4,w17],[w325,w6,w20,w2,w4,w17],[w206,w2,w4,w17,w82],[w207,w2,w4,w17,w82],[w459,w6,w2,w4,w17,w27],[w208,w20,w2,w4,w17,w82],[w208,w2,w4,w17,w82],[w127,w15,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_24 : LevelN true s8_T 5 s8_d_5_24 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 69 [17776819024623968479,1007628606922158473,3413930963413585905,5978844112786015221,1252553810865413990,17759374892599893862,3409777076467720180,6995800090575233383,16274315459231423990,105061873]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_25 : List (List Nat) := [[w127,w460,w2,w4,w17,w82],[w127,w67,w2,w4,w17,w82],[w127,w134,w2,w4,w17,w82],[w127,w461,w2,w4,w17,w82],[w127,w2,w39,w4,w17,w82],[w127,w2,w24,w4,w17,w82],[w127,w2,w4,w462,w17,w82],[w127,w2,w4,w137,w17,w82],[w127,w2,w4,w17,w82,w463],[w127,w2,w4,w17,w82,w437],[w464,w6,w2,w4,w17,w82],[w361,w7,w2,w4,w17,w82],[w361,w134,w2,w4,w17,w82],[w465,w6,w2,w4,w17,w82],[w368,w420,w2,w4,w17,w82],[w368,w67,w75,w4,w17,w82],[w368,w232,w2,w4,w17,w82],[w368,w72,w2,w4,w17,w82],[w368,w421,w2,w4,w17,w82],[w368,w6,w2,w4,w33,w17],[w368,w6,w2,w4,w94,w17],[w368,w6,w2,w4,w17,w27],[w368,w6,w2,w56,w17,w82],[w368,w6,w75,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_25 : LevelN true s8_T 5 s8_d_5_25 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 21 [1927516511130291696,6966920151654403743,13470315685664731615,0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_26 : List (List Nat) := [[w466,w6,w2,w4,w17,w82],[w467,w72,w2,w4,w17,w82],[w467,w6,w2,w4,w17,w82],[w177,w67,w2,w4,w17,w82],[w177,w6,w2,w4,w17,w82],[w177,w6,w2,w4,w82],[w177,w2,w4,w17,w82],[w170,w6,w2,w4,w17,w82],[w468,w6,w2,w4,w17,w82],[w469,w6,w2,w4,w17,w82],[w429,w6,w2,w24,w4,w17],[w429,w6,w2,w4,w137,w17],[w429,w6,w2,w4,w305,w82],[w429,w6,w75,w4,w17,w82],[w470,w6,w2,w4,w17,w82],[w471,w6,w2,w4,w17,w82],[w472,w6,w2,w4,w17,w82],[w473,w6,w2,w4,w17,w82],[w474,w6,w2,w4,w17,w82],[w475,w6,w2,w4,w17,w82],[w476,w6,w2,w4,w17,w82],[w477,w6,w2,w4,w17,w82],[w478,w6,w2,w4,w17,w82],[w479,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_26 : LevelN true s8_T 5 s8_d_5_26 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 22 [18306554193430649584,1521641781167346722,1398085457]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_27 : List (List Nat) := [[w480,w6,w4,w17,w82],[w481,w6,w2,w4,w17,w82],[w482,w6,w2,w4,w17,w82],[w483,w6,w2,w4,w17,w82],[w218,w6,w319,w2,w4,w82],[w218,w6,w2,w4,w137,w82],[w218,w6,w2,w4,w17,w82],[w218,w6,w2,w4,w394,w82],[w484,w6,w2,w4,w17,w82],[w485,w6,w2,w4,w17,w82],[w486,w6,w2,w4,w17,w82],[w487,w6,w2,w4,w17,w82],[w488,w6,w2,w4,w17,w82],[w489,w6,w2,w4,w17,w82],[w490,w6,w2,w4,w17,w82],[w418,w67,w2,w4,w17,w82],[w418,w6,w20,w2,w4,w17],[w418,w6,w8,w4,w17,w82],[w491,w6,w2,w4,w17,w82],[w492,w2,w50,w4,w17,w82],[w493,w6,w2,w4,w17,w82],[w494,w6,w2,w4,w17,w82],[w495,w6,w2,w4,w17,w82],[w451,w6,w2,w24,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_27 : LevelN true s8_T 5 s8_d_5_27 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 9 [16993102330745413]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_28 : List (List Nat) := [[w451,w2,w282,w4,w17,w82],[w7,w6,w83,w2,w4,w17],[w7,w6,w364,w4,w17,w82],[w7,w6,w2,w4,w33,w17],[w7,w6,w2,w4,w36,w17],[w7,w6,w2,w4,w85,w17],[w7,w308,w2,w4,w17,w82],[w7,w328,w2,w4,w17,w82],[w7,w224,w2,w4,w17,w82],[w7,w2,w280,w4,w17,w82],[w7,w2,w50,w4,w17,w82],[w7,w2,w282,w4,w17,w82],[w219,w2,w4,w16,w17,w82],[w452,w67,w2,w4,w17,w82],[w452,w134,w6,w2,w4,w17],[w496,w6,w2,w4,w17,w82],[w497,w6,w83,w2,w4,w17],[w497,w6,w2,w4,w17,w82],[w498,w6,w2,w4,w17,w82],[w499,w6,w2,w4,w17,w82],[w350,w6,w83,w2,w4,w17],[w350,w6,w319,w4,w17,w82],[w350,w6,w2,w4,w17,w82],[w350,w6,w2,w4,w17,w147]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_28 : LevelN true s8_T 5 s8_d_5_28 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 8 [4746612560977140575,76]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_29 : List (List Nat) := [[w350,w6,w4,w306,w17,w82],[w500,w6,w2,w4,w17,w82],[w501,w6,w2,w4,w17,w82],[w502,w6,w2,w4,w17,w82],[w503,w6,w2,w4,w17,w82],[w504,w6,w2,w4,w17,w82],[w505,w6,w2,w4,w17,w82],[w506,w6,w2,w4,w17,w82],[w15,w6,w83,w2,w4,w17],[w15,w6,w2,w84,w4,w17],[w15,w6,w2,w4,w17,w27],[w15,w2,w50,w4,w17,w82],[w507,w6,w2,w4,w33,w17],[w223,w6,w2,w4,w33,w17],[w223,w6,w2,w4,w17,w187],[w223,w2,w8,w4,w17,w82],[w508,w6,w83,w2,w4,w17],[w509,w6,w83,w2,w4,w17],[w509,w6,w2,w4,w17,w147],[w420,w2,w4,w17,w305,w82],[w510,w319,w2,w4,w17,w82],[w510,w2,w4,w17,w82],[w511,w6,w2,w4,w94,w17],[w512,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_29 : LevelN true s8_T 5 s8_d_5_29 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 19 [3816591637066407681,12622201093560169331,84]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_30 : List (List Nat) := [[w513,w6,w2,w4,w17,w82],[w326,w6,w83,w2,w4,w17],[w326,w6,w20,w2,w4,w17],[w326,w2,w4,w17,w290,w82],[w67,w134,w20,w2,w4,w17],[w67,w6,w83,w2,w4,w17],[w67,w6,w2,w132,w4,w17],[w67,w6,w2,w84,w4,w17],[w67,w6,w2,w4,w33,w17],[w67,w6,w2,w4,w25,w82],[w67,w6,w2,w4,w85,w17],[w67,w6,w2,w4,w94,w17],[w67,w6,w2,w4,w17,w27],[w67,w6,w2,w4,w188,w82],[w67,w6,w2,w4,w28,w82],[w67,w6,w180,w75,w17,w82],[w67,w6,w132,w75,w4,w17],[w67,w277,w2,w4,w17,w82],[w67,w311,w2,w4,w17,w82],[w67,w101,w2,w4,w17,w82],[w67,w343,w2,w4,w17,w82],[w67,w248,w2,w4,w17,w82],[w67,w250,w2,w4,w17,w82],[w67,w397,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_30 : LevelN true s8_T 5 s8_d_5_30 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 44 [1287791028053432367,2159809357893721866,1084804075145453367,8297314561152785904,1269955849891479135,17433680311219137008,2159809289568776517,5112024346864357120,0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_31 : List (List Nat) := [[w67,w389,w2,w4,w17,w82],[w67,w2,w192,w4,w17,w82],[w67,w2,w50,w4,w17,w82],[w67,w2,w4,w56,w17,w82],[w67,w2,w4,w271,w17,w82],[w67,w2,w4,w102,w17,w82],[w67,w2,w4,w455,w17,w82],[w67,w2,w4,w456,w17,w82],[w67,w2,w4,w85,w16,w17],[w67,w2,w4,w85,w17],[w67,w2,w4,w85,w17,w82],[w67,w2,w4,w457,w17,w82],[w67,w2,w4,w17,w454,w82],[w67,w2,w4,w17,w291,w82],[w67,w2,w4,w17,w458,w82],[w67,w2,w4,w17,w290,w82],[w67,w2,w56,w17,w82],[w67,w75,w4,w16,w17,w82],[w67,w75,w4,w17,w305,w82],[w229,w6,w2,w24,w4,w17],[w229,w2,w4,w16,w17,w82],[w230,w6,w2,w4,w107,w82],[w352,w2,w4,w17,w82],[w64,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_31 : LevelN true s8_T 5 s8_d_5_31 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 38 [13645663834585634463,795957418099968754,14698571266215886097,3417575666020438495,6868991146722304756,225132830985531167]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_32 : List (List Nat) := [[w232,w2,w4,w16,w17,w82],[w514,w6,w2,w4,w17,w27],[w65,w20,w2,w4,w17,w82],[w65,w2,w4,w17,w82],[w72,w2,w39,w4,w17,w82],[w72,w2,w24,w4,w17,w82],[w72,w2,w4,w515,w17,w82],[w72,w2,w4,w16,w17,w82],[w72,w2,w4,w137,w17,w82],[w72,w2,w4,w17,w82,w516],[w72,w2,w4,w17,w82,w375],[w72,w2,w4,w17,w82,w437],[w517,w6,w2,w4,w17,w82],[w518,w6,w2,w4,w17,w82],[w134,w6,w83,w2,w4,w17],[w134,w6,w319,w20,w4,w17],[w134,w6,w115,w2,w4,w17],[w134,w6,w20,w519,w4,w17],[w134,w6,w20,w8,w4,w17],[w134,w6,w20,w4,w306,w17],[w134,w6,w2,w116,w4,w17],[w134,w6,w2,w84,w4,w17],[w134,w6,w2,w4,w33,w17],[w134,w6,w2,w4,w329,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_32 : LevelN true s8_T 5 s8_d_5_32 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 27 [18287695512230453727,7052391627263446512,13318640477364282101,4911523304559091]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_33 : List (List Nat) := [[w134,w6,w2,w4,w94,w17],[w134,w6,w2,w4,w17,w393],[w134,w6,w2,w4,w17,w27],[w134,w6,w2,w4,w17,w28],[w134,w6,w2,w4,w17,w365],[w134,w308,w2,w4,w17,w82],[w134,w224,w2,w4,w17,w82],[w134,w20,w2,w282,w4,w17],[w6,w520,w2,w4,w17,w82],[w6,w461,w2,w4,w17,w82],[w6,w171,w2,w4,w17,w82],[w6,w310,w2,w4,w17],[w6,w310,w2,w4,w17,w82],[w6,w521,w2,w4,w17,w82],[w6,w83,w245,w2,w4,w17],[w6,w83,w319,w2,w4,w17],[w6,w83,w20,w2,w4,w17],[w6,w83,w2,w522,w4,w17],[w6,w83,w2,w523,w4,w17],[w6,w83,w2,w39,w4,w17],[w6,w83,w2,w24,w4,w17],[w6,w83,w2,w4,w524,w17],[w6,w83,w2,w4,w525,w17],[w6,w83,w2,w4,w306,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_33 : LevelN true s8_T 5 s8_d_5_33 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 31 [5878632578475297104,12613473150425756015,17780457439577047391,9435328126123984669,8671]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_34 : List (List Nat) := [[w6,w83,w2,w4,w137,w17],[w6,w83,w2,w4,w17],[w6,w83,w2,w4,w17,w107],[w6,w83,w2,w4,w17,w394],[w6,w526,w2,w4,w17,w82],[w6,w527,w2,w4,w17,w82],[w6,w528,w2,w4,w17,w82],[w6,w529,w2,w4,w17,w82],[w6,w530,w2,w4,w17,w82],[w6,w241,w2,w4,w17,w82],[w6,w224,w20,w4,w17,w82],[w6,w224,w4,w17,w107,w82],[w6,w531,w2,w4,w17,w82],[w6,w532,w2,w4,w17,w82],[w6,w533,w2,w4,w17,w82],[w6,w242,w2,w4,w17,w82],[w6,w277,w2,w4,w33,w17],[w6,w277,w2,w4,w17,w187],[w6,w534,w2,w4,w17,w82],[w6,w535,w2,w4,w17,w82],[w6,w536,w2,w4,w17,w82],[w6,w79,w319,w2,w4,w82],[w6,w79,w20,w4,w17,w82],[w6,w79,w2,w39,w4,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_34 : LevelN true s8_T 5 s8_d_5_34 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 32 [16109286885613847567,17356908229527732065,17663609249051275019,14336012324248454941,1]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_35 : List (List Nat) := [[w6,w79,w2,w4,w17,w82],[w6,w79,w2,w4,w82,w360],[w6,w79,w4,w17,w107,w82],[w6,w178,w20,w2,w4,w82],[w6,w178,w2,w4,w17,w82],[w6,w178,w2,w4,w82],[w6,w431,w2,w4,w17,w82],[w6,w537,w2,w4,w17,w82],[w6,w538,w2,w4,w17,w82],[w6,w539,w2,w4,w17,w82],[w6,w311,w20,w4,w17,w82],[w6,w540,w2,w4,w17,w82],[w6,w101,w20,w2,w4,w17],[w6,w101,w2,w24,w4,w17],[w6,w179,w319,w2,w4,w17],[w6,w179,w2,w4,w17],[w6,w179,w2,w4,w17,w82],[w6,w541,w2,w4,w17,w82],[w6,w245,w389,w4,w17,w82],[w6,w542,w2,w4,w17,w82],[w6,w247,w2,w4,w17,w82],[w6,w247,w2,w56,w17,w82],[w6,w122,w2,w4,w33,w17],[w6,w122,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_35 : LevelN true s8_T 5 s8_d_5_35 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 17 [13194968753947926290,13339085410461094946,279799]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_36 : List (List Nat) := [[w6,w543,w2,w4,w17,w82],[w6,w376,w319,w4,w17,w82],[w6,w376,w2,w4,w33,w17],[w6,w376,w2,w4,w17,w187],[w6,w376,w8,w4,w17,w82],[w6,w544,w2,w4,w17,w82],[w6,w545,w2,w4,w17,w82],[w6,w546,w2,w4,w17,w82],[w6,w547,w2,w4,w17,w82],[w6,w548,w2,w4,w17,w82],[w6,w248,w20,w4,w17,w82],[w6,w248,w4,w17,w107,w82],[w6,w549,w2,w4,w17,w82],[w6,w550,w2,w4,w17,w82],[w6,w550,w4,w17,w82],[w6,w551,w2,w4,w17,w82],[w6,w552,w2,w4,w17,w82],[w6,w553,w2,w4,w85,w17],[w6,w553,w2,w4,w17,w82],[w6,w554,w2,w4,w17,w82],[w6,w250,w319,w4,w17,w82],[w6,w250,w2,w4,w85,w17],[w6,w555,w2,w4,w17,w82],[w6,w556,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_36 : LevelN true s8_T 5 s8_d_5_36 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 18 [16083018240672150388,1496763069617281]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_37 : List (List Nat) := [[w6,w557,w2,w4,w17,w82],[w6,w558,w2,w4,w17,w82],[w6,w318,w2,w4,w28,w82],[w6,w318,w4,w17,w289,w82],[w6,w319,w20,w4,w137,w17],[w6,w319,w20,w4,w28,w82],[w6,w319,w2,w4,w33,w17],[w6,w319,w2,w4,w25,w82],[w6,w319,w2,w4,w559,w17],[w6,w319,w2,w4,w88,w82],[w6,w319,w2,w4,w85,w17],[w6,w319,w2,w4,w560,w82],[w6,w319,w2,w4,w188,w82],[w6,w319,w2,w4,w128,w82],[w6,w319,w2,w4,w258,w82],[w6,w319,w2,w4,w28,w82],[w6,w319,w2,w56,w17,w82],[w6,w319,w4,w17,w143,w82],[w6,w319,w4,w17,w561,w82],[w6,w319,w4,w17,w27],[w6,w319,w4,w17,w27,w82],[w6,w115,w2,w24,w4,w17],[w6,w115,w2,w4,w137,w17],[w6,w562,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_37 : LevelN true s8_T 5 s8_d_5_37 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 17 [416859766928826591,2157276423045270575,23711960813003]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_38 : List (List Nat) := [[w6,w563,w2,w4,w17,w82],[w6,w564,w2,w4,w17,w82],[w6,w565,w2,w4,w17,w82],[w6,w566,w2,w4,w17,w82],[w6,w567,w2,w4,w17,w82],[w6,w397,w20,w4,w17,w82],[w6,w397,w2,w68,w17,w82],[w6,w397,w2,w4,w17,w82],[w6,w397,w2,w56,w17,w82],[w6,w568,w2,w4,w17,w82],[w6,w569,w2,w4,w17,w82],[w6,w570,w2,w4,w17,w82],[w6,w571,w2,w4,w17,w82],[w6,w389,w20,w4,w17,w82],[w6,w389,w2,w4,w17,w82],[w6,w572,w2,w4,w17,w82],[w6,w573,w2,w4,w17,w82],[w6,w574,w2,w4,w17,w82],[w6,w575,w2,w4,w17,w82],[w6,w576,w2,w4,w17,w82],[w6,w364,w20,w4,w17,w82],[w6,w577,w2,w4,w17,w82],[w6,w578,w2,w4,w17,w82],[w6,w579,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_38 : LevelN true s8_T 5 s8_d_5_38 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 12 [92502070989330]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_39 : List (List Nat) := [[w6,w580,w2,w4,w17,w82],[w6,w580,w4,w17,w82],[w6,w20,w2,w4,w33,w17],[w6,w20,w2,w4,w329,w17],[w6,w20,w2,w4,w102,w17],[w6,w20,w2,w4,w85,w17],[w6,w20,w2,w4,w137,w305],[w6,w20,w2,w4,w137,w28],[w6,w20,w2,w4,w17,w143],[w6,w20,w2,w4,w17,w454],[w6,w20,w2,w4,w17,w458],[w6,w20,w2,w4,w17,w365],[w6,w20,w2,w4,w156,w82],[w6,w20,w2,w56,w17,w82],[w6,w20,w312,w4,w17,w82],[w6,w20,w50,w4,w17,w82],[w6,w20,w8,w4,w137,w17],[w6,w20,w4,w25,w17,w82],[w6,w20,w4,w314,w17,w82],[w6,w20,w4,w271,w17,w82],[w6,w20,w4,w315,w17,w82],[w6,w20,w4,w275,w17,w82],[w6,w20,w4,w306,w137,w17],[w6,w20,w4,w137,w17,w289]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_39 : LevelN true s8_T 5 s8_d_5_39 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 44 [17645349326201828886,11460622126969697473,7114594469022851149,234008877641628303,13808896237478867855,17317953679472659956,213966647]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_40 : List (List Nat) := [[w6,w2,w581,w4,w17,w82],[w6,w2,w582,w68,w17,w82],[w6,w2,w582,w56,w17,w82],[w6,w2,w116,w24,w4,w17],[w6,w2,w116,w4,w137,w17],[w6,w2,w583,w4,w17,w82],[w6,w2,w584,w4,w17,w82],[w6,w2,w585,w4,w17,w82],[w6,w2,w252,w4,w17,w82],[w6,w2,w586,w4,w33,w17],[w6,w2,w586,w4,w17,w187],[w6,w2,w587,w4,w17,w82],[w6,w2,w588,w4,w17,w82],[w6,w2,w322,w39,w4,w82],[w6,w2,w322,w4,w137,w82],[w6,w2,w589,w4,w17,w82],[w6,w2,w590,w4,w17,w82],[w6,w2,w280,w4,w17,w82],[w6,w2,w235,w4,w17,w82],[w6,w2,w522,w4,w17,w147],[w6,w2,w591,w4,w17,w82],[w6,w2,w423,w24,w4,w17],[w6,w2,w423,w4,w137,w17],[w6,w2,w592,w84,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_40 : LevelN true s8_T 5 s8_d_5_40 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 30 [13267029686695137503,7052375676378297203,36293779880932699]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_41 : List (List Nat) := [[w6,w2,w593,w4,w17,w82],[w6,w2,w594,w4,w17,w82],[w6,w2,w595,w84,w4,w17],[w6,w2,w595,w4,w17,w82],[w6,w2,w596,w4,w17,w82],[w6,w2,w597,w4,w17,w82],[w6,w2,w192,w4,w17,w82],[w6,w2,w598,w4,w17,w82],[w6,w2,w599,w4,w17,w82],[w6,w2,w172,w4,w17,w82],[w6,w2,w600,w4,w17,w82],[w6,w2,w84,w39,w4,w17],[w6,w2,w84,w24,w4,w17],[w6,w2,w84,w4,w601,w17],[w6,w2,w84,w4,w137,w17],[w6,w2,w84,w4,w17,w602],[w6,w2,w84,w4,w17,w394],[w6,w2,w8,w4,w33,w17],[w6,w2,w8,w56,w17,w82],[w6,w2,w39,w4,w17,w27],[w6,w2,w39,w4,w424,w82],[w6,w2,w39,w4,w128,w82],[w6,w2,w354,w16,w17,w82],[w6,w2,w68,w17,w454,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_41 : LevelN true s8_T 5 s8_d_5_41 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 52 [1819179505054118996,9340433957453840,666358955457416964,4014114101151318316,656949106409600703,1004504969880994079,827]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_42 : List (List Nat) := [[w6,w2,w68,w17,w82,w603],[w6,w2,w604,w4,w17,w82],[w6,w2,w123,w4,w17,w27],[w6,w2,w124,w4,w17,w82],[w6,w2,w24,w4,w17,w458],[w6,w2,w24,w4,w17,w327],[w6,w2,w24,w4,w17,w27],[w6,w2,w24,w4,w17,w28],[w6,w2,w4,w373,w17,w82],[w6,w2,w4,w605,w17,w82],[w6,w2,w4,w35,w17],[w6,w2,w4,w35,w17,w82],[w6,w2,w4,w87,w17],[w6,w2,w4,w87,w17,w82],[w6,w2,w4,w33,w288,w17],[w6,w2,w4,w33,w606,w17],[w6,w2,w4,w33,w137,w17],[w6,w2,w4,w33,w17,w305],[w6,w2,w4,w33,w17,w107],[w6,w2,w4,w89,w17,w82],[w6,w2,w4,w136,w17,w82],[w6,w2,w4,w607,w17,w82],[w6,w2,w4,w608,w17,w82],[w6,w2,w4,w609,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_42 : LevelN true s8_T 5 s8_d_5_42 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 69 [15712479283840532959,5860546487093521535,11591993384187534835,17983118549368956925,4621040392225509322,18257566561066758899,10511192568303312761,584894415384814642,18014028279934950899,4676694418134368127,58368]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_43 : List (List Nat) := [[w6,w2,w4,w610,w17,w82],[w6,w2,w4,w25,w137,w82],[w6,w2,w4,w611,w17,w82],[w6,w2,w4,w612,w17,w82],[w6,w2,w4,w613,w17,w82],[w6,w2,w4,w559,w17],[w6,w2,w4,w559,w17,w82],[w6,w2,w4,w614,w17,w82],[w6,w2,w4,w615,w17,w82],[w6,w2,w4,w616,w17,w82],[w6,w2,w4,w617,w17,w82],[w6,w2,w4,w88,w137,w82],[w6,w2,w4,w618,w17,w82],[w6,w2,w4,w125,w17,w82],[w6,w2,w4,w619,w17,w82],[w6,w2,w4,w524,w17,w147],[w6,w2,w4,w246,w17],[w6,w2,w4,w246,w17,w82],[w6,w2,w4,w620,w17,w82],[w6,w2,w4,w621,w17,w82],[w6,w2,w4,w622,w17,w82],[w6,w2,w4,w36,w17],[w6,w2,w4,w36,w17,w82],[w6,w2,w4,w201,w85,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_43 : LevelN true s8_T 5 s8_d_5_43 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 34 [369546222082919924,3567377717698774607,11496279449802765268,17384801787376573944,2391966574288720]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_44 : List (List Nat) := [[w6,w2,w4,w201,w17,w82],[w6,w2,w4,w623,w17,w82],[w6,w2,w4,w296,w85,w17],[w6,w2,w4,w296,w107,w82],[w6,w2,w4,w257,w17,w82],[w6,w2,w4,w624,w17,w82],[w6,w2,w4,w625,w17,w82],[w6,w2,w4,w626,w17,w82],[w6,w2,w4,w627,w17,w82],[w6,w2,w4,w85,w628,w17],[w6,w2,w4,w85,w137,w17],[w6,w2,w4,w85,w17,w107],[w6,w2,w4,w85,w17,w629],[w6,w2,w4,w16,w17,w27],[w6,w2,w4,w630,w17],[w6,w2,w4,w630,w17,w82],[w6,w2,w4,w41,w17,w82],[w6,w2,w4,w41,w82],[w6,w2,w4,w228,w17],[w6,w2,w4,w228,w17,w82],[w6,w2,w4,w631,w94,w17],[w6,w2,w4,w631,w17,w82],[w6,w2,w4,w632,w17,w82],[w6,w2,w4,w315,w305,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_44 : LevelN true s8_T 5 s8_d_5_44 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 67 [16076680235499708164,6336618350887827633,4982938319598424543,17550816856388210489,17834781262355685158,16055094042391309837,2161515851607389939,11165436255173402520,9286208155506253297,18288312065]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_45 : List (List Nat) := [[w6,w2,w4,w633,w17,w82],[w6,w2,w4,w634,w17,w82],[w6,w2,w4,w635,w17,w82],[w6,w2,w4,w636,w17,w82],[w6,w2,w4,w94,w637,w17],[w6,w2,w4,w94,w137,w17],[w6,w2,w4,w94,w17,w305],[w6,w2,w4,w94,w17,w638],[w6,w2,w4,w137,w17,w27],[w6,w2,w4,w137,w560,w82],[w6,w2,w4,w137,w188,w82],[w6,w2,w4,w137,w424,w82],[w6,w2,w4,w137,w258,w82],[w6,w2,w4,w17,w639,w82],[w6,w2,w4,w17,w202,w82],[w6,w2,w4,w17,w640,w82],[w6,w2,w4,w17,w641,w82],[w6,w2,w4,w17,w642,w82],[w6,w2,w4,w17,w643,w82],[w6,w2,w4,w17,w644,w82],[w6,w2,w4,w17,w645,w82],[w6,w2,w4,w17,w646,w82],[w6,w2,w4,w17,w203,w82],[w6,w2,w4,w17,w204,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_45 : LevelN true s8_T 5 s8_d_5_45 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 21 [16111097633995625556,16074224426325888561,926472099268641]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_46 : List (List Nat) := [[w6,w2,w4,w17,w647,w82],[w6,w2,w4,w17,w648,w82],[w6,w2,w4,w17,w649,w82],[w6,w2,w4,w17,w650,w82],[w6,w2,w4,w17,w27,w651],[w6,w2,w4,w17,w27,w652],[w6,w2,w4,w17,w653,w82],[w6,w2,w4,w17,w654,w82],[w6,w2,w4,w17,w655],[w6,w2,w4,w17,w655,w82],[w6,w2,w4,w656,w82],[w6,w2,w4,w156,w82],[w6,w2,w4,w454,w305,w82],[w6,w2,w657,w17,w82],[w6,w2,w35,w56,w17],[w6,w2,w35,w56,w17,w82],[w6,w2,w658,w17,w82],[w6,w2,w56,w137,w17,w82],[w6,w2,w56,w17,w454,w82],[w6,w2,w56,w17,w82],[w6,w2,w56,w17,w82,w603],[w6,w2,w56,w17,w82,w375],[w6,w2,w56,w17,w82,w436],[w6,w2,w205,w137,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_46 : LevelN true s8_T 5 s8_d_5_46 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 44 [7090370151900919318,3671550860062744371,3535100865400732335,3702540478360752607,13399099624480188207]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_47 : List (List Nat) := [[w6,w2,w205,w17,w82],[w6,w2,w33,w16,w17],[w6,w2,w33,w16,w17,w82],[w6,w2,w88,w16,w17,w82],[w6,w2,w102,w16,w17,w82],[w6,w50,w4,w17,w107,w82],[w6,w239,w4,w137,w17,w82],[w6,w75,w39,w4,w17,w82],[w6,w75,w24,w4,w17,w82],[w6,w75,w4,w433,w17,w82],[w6,w75,w4,w16,w17,w82],[w6,w75,w4,w137,w17,w82],[w6,w75,w4,w17,w305,w82],[w6,w75,w4,w17,w394,w82],[w6,w75,w4,w17,w82,w435],[w6,w75,w4,w17,w82,w375],[w6,w75,w4,w17,w82,w437],[w6,w75,w4,w17,w82,w360],[w6,w8,w4,w17,w143,w82],[w6,w8,w4,w17,w258,w82],[w6,w8,w4,w17,w28,w82],[w6,w4,w25,w17,w107,w82],[w6,w4,w271,w17,w107,w82],[w6,w4,w296,w76,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_47 : LevelN true s8_T 5 s8_d_5_47 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 45 [4005940675311028722,17441938338283388511,179332509574578822,14564063457893138655,17518422981898795983,11664052150748847602,6633226935409118714,17343889668391412191,4025117]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5_48 : List (List Nat) := [[w6,w4,w16,w76,w17,w82],[w6,w4,w275,w17,w107,w82],[w6,w4,w306,w17,w143,w82],[w6,w4,w306,w17,w28,w82],[w49,w319,w2,w4,w17,w82],[w49,w2,w4,w17,w82],[w318,w2,w95,w4,w17,w82],[w319,w2,w95,w4,w17,w82],[w20,w2,w95,w4,w17,w82],[w2,w95,w4,w137,w17,w82],[w2,w95,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5_48 : LevelN true s8_T 5 s8_d_5_48 := levelStep_fast (nl := 406) (nx := s8_x_4) (decHints s8_P 16 [2160797492633448927,16105983606899601595,3044206581877633217,10746815]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_d_5 : List (List Nat) := (s8_d_5_0 ++ (s8_d_5_1 ++ (s8_d_5_2 ++ (s8_d_5_3 ++ (s8_d_5_4 ++ (s8_d_5_5 ++ (s8_d_5_6 ++ (s8_d_5_7 ++ (s8_d_5_8 ++ (s8_d_5_9 ++ (s8_d_5_10 ++ (s8_d_5_11 ++ (s8_d_5_12 ++ (s8_d_5_13 ++ (s8_d_5_14 ++ (s8_d_5_15 ++ (s8_d_5_16 ++ (s8_d_5_17 ++ (s8_d_5_18 ++ (s8_d_5_19 ++ (s8_d_5_20 ++ (s8_d_5_21 ++ (s8_d_5_22 ++ (s8_d_5_23 ++ (s8_d_5_24 ++ (s8_d_5_25 ++ (s8_d_5_26 ++ (s8_d_5_27 ++ (s8_d_5_28 ++ (s8_d_5_29 ++ (s8_d_5_30 ++ (s8_d_5_31 ++ (s8_d_5_32 ++ (s8_d_5_33 ++ (s8_d_5_34 ++ (s8_d_5_35 ++ (s8_d_5_36 ++ (s8_d_5_37 ++ (s8_d_5_38 ++ (s8_d_5_39 ++ (s8_d_5_40 ++ (s8_d_5_41 ++ (s8_d_5_42 ++ (s8_d_5_43 ++ (s8_d_5_44 ++ (s8_d_5_45 ++ (s8_d_5_46 ++ (s8_d_5_47 ++ s8_d_5_48))))))))))))))))))))))))))))))))))))))))))))))))
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := (LevelN_append s8_l_5_0 (LevelN_append s8_l_5_1 (LevelN_append s8_l_5_2 (LevelN_append s8_l_5_3 (LevelN_append s8_l_5_4 (LevelN_append s8_l_5_5 (LevelN_append s8_l_5_6 (LevelN_append s8_l_5_7 (LevelN_append s8_l_5_8 (LevelN_append s8_l_5_9 (LevelN_append s8_l_5_10 (LevelN_append s8_l_5_11 (LevelN_append s8_l_5_12 (LevelN_append s8_l_5_13 (LevelN_append s8_l_5_14 (LevelN_append s8_l_5_15 (LevelN_append s8_l_5_16 (LevelN_append s8_l_5_17 (LevelN_append s8_l_5_18 (LevelN_append s8_l_5_19 (LevelN_append s8_l_5_20 (LevelN_append s8_l_5_21 (LevelN_append s8_l_5_22 (LevelN_append s8_l_5_23 (LevelN_append s8_l_5_24 (LevelN_append s8_l_5_25 (LevelN_append s8_l_5_26 (LevelN_append s8_l_5_27 (LevelN_append s8_l_5_28 (LevelN_append s8_l_5_29 (LevelN_append s8_l_5_30 (LevelN_append s8_l_5_31 (LevelN_append s8_l_5_32 (LevelN_append s8_l_5_33 (LevelN_append s8_l_5_34 (LevelN_append s8_l_5_35 (LevelN_append s8_l_5_36 (LevelN_append s8_l_5_37 (LevelN_append s8_l_5_38 (LevelN_append s8_l_5_39 (LevelN_append s8_l_5_40 (LevelN_append s8_l_5_41 (LevelN_append s8_l_5_42 (LevelN_append s8_l_5_43 (LevelN_append s8_l_5_44 (LevelN_append s8_l_5_45 (LevelN_append s8_l_5_46 (LevelN_append s8_l_5_47 s8_l_5_48))))))))))))))))))))))))))))))))))))))))))))))))
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 1163 = s8_d_5.length := by decide +kernel
def s8_d_6_0 : List (List Nat) := [[w73,w6,w2,w4,w16,w17],[w659,w6,w2,w4,w17,w82],[w660,w6,w2,w4,w17,w82],[w661,w6,w2,w4,w17,w82],[w662,w6,w2,w4,w17,w82],[w663,w6,w2,w4,w17,w82],[w664,w6,w2,w4,w17,w82],[w302,w6,w2,w4,w17,w82],[w294,w23,w6,w2,w4,w17,w82],[w294,w118,w6,w2,w4,w17,w82],[w294,w91,w6,w2,w4,w17,w82],[w294,w163,w6,w2,w4,w17,w82],[w294,w121,w6,w2,w4,w17,w82],[w294,w169,w6,w2,w4,w17,w82],[w294,w38,w6,w2,w4,w17,w82],[w294,w38,w6,w2,w4,w82],[w294,w38,w2,w4,w17,w82],[w294,w368,w6,w2,w4,w17,w82],[w294,w67,w2,w4,w17,w82],[w294,w6,w319,w2,w4,w17,w82],[w294,w6,w397,w2,w4,w17,w82],[w294,w6,w20,w2,w4,w17,w82],[w294,w6,w2,w582,w4,w17,w82],[w294,w6,w2,w8,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 290 [3571648122170945803,1432972694578590177,63633200893606255,6135636412714597872,16378520994075940063,2383027322337186656,7837214307551932419,1590917767506039011,4463069298358017877,2369285591977243726,4765552634239569678,2742170544447497764,11880269656170102798,4566899109421924901,1726060822098028724,17507454054480494434,2157472570531817501,9818497203797036,16087666752170021343,17992689323499974693,17375211991248656173,16222466332927634221,12889080229587456544,3311696996942929771,8007973180424676937,4570626815604184061,2458336144628849510,4463124264335433508,6981304266646414035,2584869219950060511,17491204688167510540,12483398162841751629,11814898813078533087,17799597286253596514,17459878670071128141,2461185676652828]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := [[w294,w6,w2,w68,w17,w82],[w294,w6,w2,w4,w56,w17,w82],[w294,w6,w2,w4,w16,w17,w82],[w294,w6,w2,w4,w306,w17,w82],[w294,w6,w2,w4,w137,w17,w82],[w294,w6,w2,w4,w17,w454,w82],[w294,w6,w2,w4,w17,w82],[w294,w6,w2,w4,w305,w82],[w294,w6,w2,w56,w17,w82],[w18,w6,w2,w4,w137,w17,w82],[w18,w6,w2,w4,w17,w82],[w21,w6,w20,w2,w4,w17,w82],[w21,w6,w2,w4,w17,w82],[w86,w0,w6,w2,w4,w17,w82],[w86,w23,w6,w2,w4,w17,w82],[w86,w23,w6,w4,w17,w82],[w86,w118,w6,w2,w4,w17,w82],[w86,w91,w6,w2,w4,w17,w82],[w86,w163,w6,w4,w17,w82],[w86,w169,w6,w2,w4,w17,w82],[w86,w169,w6,w4,w17,w82],[w86,w38,w6,w2,w4,w17,w82],[w86,w368,w6,w2,w4,w17,w82],[w86,w7,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 308 [12879518620556587234,5616643279528561915,5454457505862181443,573562670384443615,13348642142474617739,17743983843371273720,16087788019915920189,17520248228474409380,1020264679697818252,2455053668949503526,15266964163686904799,16080565222827670317,18117795543409108900,2270362132736166477,2633829458097874937,5918052359914278387,2174182175095346469,2880255047076881279,1234409469852770218,15456242932271762018,16097787007024715767,17467793754829730944,4914515157735899721,940776989709526067,16128498594740702708,1004531480806094641,11592223719480680408,14447542622437498814,17543767398924997448,2157339117308262429,11591988704414400590,17370960943763120143,18356475271566503981,6417059444686967324,12744905956584312834,7569979849781933040,14640625767193834319,1409872570138762518,14928767418756936415,10445678165793567251]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := [[w86,w67,w6,w2,w4,w17,w82],[w86,w232,w6,w2,w4,w17,w82],[w86,w134,w6,w2,w4,w17,w82],[w86,w6,w308,w2,w4,w17,w82],[w86,w6,w319,w2,w4,w17,w82],[w86,w6,w319,w4,w17,w82],[w86,w6,w20,w2,w4,w17,w82],[w86,w6,w2,w4,w307,w17,w82],[w86,w6,w2,w4,w16,w17,w82],[w86,w6,w2,w4,w137,w17,w82],[w86,w6,w2,w4,w17,w143,w82],[w86,w6,w2,w4,w17,w82],[w86,w6,w8,w4,w17,w82],[w86,w6,w4,w306,w17,w82],[w93,w6,w2,w4,w137,w17,w82],[w93,w6,w2,w4,w17,w82],[w665,w6,w2,w4,w17,w82],[w295,w6,w2,w4,w16,w17,w82],[w295,w6,w2,w4,w17,w82],[w324,w6,w2,w4,w17,w82],[w100,w0,w6,w2,w4,w17,w82],[w100,w23,w6,w2,w4,w17,w82],[w100,w118,w6,w2,w4,w17,w82],[w100,w13,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 288 [7066235007578629087,2784981530660697296,12181656817102906335,16793344463757767190,5759046150275719323,11913709921080570326,4855321162444693338,16076085399718363359,4542835558365541699,6828547024436848639,6197026977981993574,2453906522205260213,1151599850812215167,382691616984342024,18320377213886612494,16143417825488305229,1237679948533650785,13066719352394655954,12745051643515178489,148946140301043956,670461669268468766,17371252051437420561,17295553261711003540,6995324478731603261,8939071390079049557,4620994909982952950,12127619121299010564,13915544724514278902,14480683544203091750,15272673021332208207,8638149649529529392,6947543354447312077,319711]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_3 : List (List Nat) := [[w100,w163,w6,w2,w4,w17,w82],[w100,w169,w6,w2,w4,w17,w82],[w100,w38,w6,w2,w4,w17,w82],[w100,w38,w6,w2,w4,w82],[w100,w7,w6,w2,w4,w17,w82],[w100,w67,w6,w2,w4,w17,w82],[w100,w229,w6,w2,w4,w17,w82],[w100,w134,w6,w2,w4,w17],[w100,w6,w328,w2,w4,w17,w82],[w100,w6,w319,w2,w4,w17,w82],[w100,w6,w115,w2,w4,w17,w82],[w100,w6,w2,w666,w4,w17,w82],[w100,w6,w2,w8,w4,w17,w82],[w100,w6,w2,w4,w667,w17,w82],[w100,w6,w2,w4,w16,w17,w82],[w100,w6,w2,w4,w306,w17,w82],[w100,w6,w2,w4,w137,w17],[w100,w6,w2,w4,w305,w82],[w106,w6,w2,w4,w17,w82],[w668,w6,w2,w4,w17,w82],[w336,w6,w2,w4,w17,w82],[w338,w6,w2,w4,w17,w82],[w669,w6,w2,w4,w17,w82],[w342,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_3 : LevelN true s8_T 6 s8_d_6_3 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 323 [206903217582182506,5864167819707746266,3310636243208269599,1033688875075511894,5731100521113974671,18000756546463403514,3234392836711248540,17307160206997690614,7070036647745166605,5721152096419314191,18001253793544532477,6043645970419359245,1008330904304507285,17357119104401297309,16096452984662080781,7349980995153056224,17295518564184478687,3916601069961421389,17372146366845900660,4565963311519077965,6620537568053167630,2880567994864188918,7300940149703565814,1005623096677780325,1375498810256935890,16093417491444064097,16106928290036520564,18392649139947116404,3962211379384082,1217398357133997023,1014289818549777631,7268552594924232448,16302398093105535258,6138218134523554240,2368926528380626143,2860403943357461471,3266481805698666066,3610547627283854770,6849450233681539682,238625457]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_4 : List (List Nat) := [[w0,w23,w6,w2,w17,w82],[w0,w163,w6,w2,w4,w17,w82],[w0,w121,w6,w2,w4,w17,w82],[w0,w169,w6,w2,w4,w17,w82],[w0,w38,w6,w2,w4,w17,w82],[w0,w38,w2,w4,w17,w82],[w0,w368,w6,w2,w4,w17,w82],[w0,w67,w2,w4,w17,w82],[w0,w6,w248,w2,w4,w17,w82],[w0,w6,w319,w2,w4,w17,w82],[w0,w6,w20,w2,w4,w17,w82],[w0,w6,w2,w670,w4,w17,w82],[w0,w6,w2,w8,w4,w17,w82],[w0,w6,w2,w4,w88,w17,w82],[w0,w6,w2,w4,w102,w17,w82],[w0,w6,w2,w4,w137,w17,w82],[w0,w6,w2,w4,w17,w560,w82],[w0,w6,w2,w4,w17,w305,w82],[w0,w6,w2,w4,w17,w107,w82],[w0,w6,w2,w16,w17,w82],[w117,w6,w319,w2,w4,w17,w82],[w117,w6,w2,w4,w17,w82],[w671,w6,w20,w2,w4,w17,w82],[w671,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_4 : LevelN true s8_T 6 s8_d_6_4 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 253 [3593647103634640387,6860658176258121525,4402824030316531186,211139149329727967,4403939902272434243,13745339833272968607,17753998886306913778,16075025341718126341,1021156159750686594,11885737352003060191,4463703033032351967,2464558672964334242,3888209753123594818,4463806437313823264,5616670698706821050,17724547388132946608,3026945800994234173,17488707932550085056,1967495223435463501,16081655938297279013,2519857310018172500,17297898744240548338,2157968925621619517,2514182140132958192,1235184442899739871,1432035065094814194,4465965809505918785,1928911813735550300,4017461535630941987,17461827075256290899,16087786075663043906,3607711725043711792,12411714823531674223,58283]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_5 : List (List Nat) := [[w23,w118,w6,w2,w17,w82],[w23,w91,w6,w2,w17,w82],[w23,w121,w6,w4,w17,w82],[w23,w169,w6,w2,w4,w17,w82],[w23,w38,w6,w2,w4,w17,w82],[w23,w368,w6,w2,w4,w17,w82],[w23,w7,w6,w2,w4,w17,w82],[w23,w420,w6,w2,w4,w17,w82],[w23,w67,w6,w2,w4,w17,w82],[w23,w134,w6,w2,w4,w17,w82],[w23,w6,w224,w2,w4,w17,w82],[w23,w6,w319,w2,w4,w17,w82],[w23,w6,w20,w2,w4,w17,w82],[w23,w6,w20,w4,w17,w82],[w23,w6,w2,w4,w25,w17,w82],[w23,w6,w2,w4,w329,w17,w82],[w23,w6,w2,w4,w137,w17,w82],[w23,w6,w2,w4,w17,w188,w82],[w23,w6,w2,w4,w17,w305,w82],[w23,w6,w4,w17,w107,w82],[w19,w6,w2,w4,w17,w82],[w19,w6,w2,w17,w82],[w672,w6,w2,w4,w137,w17,w82],[w672,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_5 : LevelN true s8_T 6 s8_d_6_5 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 381 [1024063430240251952,3765853946131800543,8644835243191295758,1737808975504996255,11471606372733236291,11093564564085866554,2157473870607927423,6616314737452584733,12442038958684374021,4774198975772934303,1399544098445078001,18131312069896573023,13415643931265069349,2396809879122690627,13903214338290888771,3770340688260113375,3908546401673356127,2394109549114285906,14114171547106422851,3527408486444187572,6058185321905589764,6183147479239754836,6671513308973746677,4590045381900049908,7758483261172133901,9286211546156523356,3676285229598060620,8668862230491530463,3793707301623186655,9286284021873998862,17371229553246352397,58811244331926861,1871457284724225071,11496568622912867328,1243010672911978425,4054610988367085636,17501009119073853269,2031619432025946125,7706536380244111811,16196619658549507571,2148563305905597169,2163770572018282976,17009528237683766703,1313983761205169652,12461710489257247521,13895481203]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_6 : List (List Nat) := [[w118,w91,w6,w2,w17,w82],[w118,w13,w6,w2,w4,w17,w82],[w118,w163,w6,w2,w4,w17,w82],[w118,w121,w6,w2,w4,w17,w82],[w118,w169,w6,w2,w4,w17,w82],[w118,w38,w6,w2,w4,w17,w82],[w118,w368,w6,w2,w4,w17,w82],[w118,w7,w6,w2,w4,w17,w82],[w118,w223,w6,w2,w4,w17,w82],[w118,w67,w6,w2,w4,w17,w82],[w118,w134,w6,w2,w4,w17,w82],[w118,w6,w277,w2,w4,w17,w82],[w118,w6,w376,w2,w4,w17,w82],[w118,w6,w319,w2,w4,w17,w82],[w118,w6,w20,w2,w4,w17,w82],[w118,w6,w2,w586,w4,w17,w82],[w118,w6,w2,w8,w4,w17,w82],[w118,w6,w2,w4,w33,w17],[w118,w6,w2,w4,w33,w17,w82],[w118,w6,w2,w4,w137,w17,w82],[w118,w6,w2,w4,w17,w305,w82],[w118,w6,w2,w4,w17,w107,w82],[w118,w6,w2,w4,w17,w187],[w118,w6,w2,w16,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_6 : LevelN true s8_T 6 s8_d_6_6 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 296 [9358254798093356627,4494367762458948675,8930703627493065526,17312752050007571394,16070038304037059357,4022241477763544305,3310166913961784820,1451306158720498449,18209241259392922335,16091709751235686282,18280729929171812530,3827494885926342189,3763324697890911009,1431893057151648066,17479301656303627005,4126340961311868989,302682623116042017,1023577421903028019,3730070823199769604,7346677071344885556,16137837770606632784,351275289138560577,865780827221413375,17495944550394995679,9502380515571065421,16086300275811540789,8320179540769781667,6067319858007470563,5617321017900064596,4962944777725100900,16083631838800631287,279001641934175569,1024749094457106235,14684897929110270925,1022918764040868067,5620392137904638159,9725645969263903978,14623858551338973743,51]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_7 : List (List Nat) := [[w118,w6,w2,w17,w394,w82],[w369,w6,w2,w4,w17,w305,w82],[w369,w6,w2,w4,w17,w82],[w113,w6,w2,w4,w17,w82],[w113,w6,w2,w17,w82],[w91,w13,w6,w2,w4,w17,w82],[w91,w163,w6,w2,w4,w17,w82],[w91,w169,w6,w2,w4,w17,w82],[w91,w38,w6,w2,w4,w17,w82],[w91,w7,w6,w2,w4,w17,w82],[w91,w351,w6,w2,w4,w17,w82],[w91,w67,w6,w2,w4,w17,w82],[w91,w6,w362,w2,w4,w17,w82],[w91,w6,w363,w2,w4,w17,w82],[w91,w6,w319,w2,w4,w17,w82],[w91,w6,w2,w673,w4,w17,w82],[w91,w6,w2,w8,w4,w17,w82],[w91,w6,w2,w354,w4,w17,w82],[w91,w6,w2,w4,w17,w674,w82],[w91,w6,w2,w4,w17,w305,w82],[w91,w6,w2,w4,w17,w107,w82],[w91,w6,w2,w16,w17,w82],[w13,w169,w6,w4,w17,w82],[w13,w38,w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_7 : LevelN true s8_T 6 s8_d_6_7 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 262 [12629288934504981310,234490721365521469,17677545959909375472,17047846362245358413,18018938596017715,3714576124455633764,4090267051090894988,3593897920044670451,17428943696697723958,3971611242235569949,17717168759486575071,4369018330455369501,16074525965356565552,17382419975146386770,17450305621765341461,5014462559309479997,2161322248223579939,3608424488459427736,351055734629412933,4874847749827452732,6349498562050457653,16126735991289688933,16073687110013288049,2159534153709864500,6233508776271658999,4842740918950961970,9358210693309607710,14041960113228791604,365599712493826573,2418960476331126256]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_8 : List (List Nat) := [[w13,w368,w6,w2,w4,w17,w82],[w13,w6,w2,w4,w16,w17,w82],[w13,w6,w2,w4,w137,w17,w82],[w13,w6,w2,w4,w17,w305,w82],[w13,w6,w2,w4,w17,w394,w82],[w155,w6,w20,w2,w4,w17,w82],[w155,w6,w2,w4,w17,w82],[w157,w6,w319,w2,w4,w17,w82],[w157,w6,w2,w4,w17,w82],[w5,w6,w2,w4,w16,w17,w82],[w317,w6,w2,w4,w137,w17,w82],[w163,w38,w6,w2,w4,w17,w82],[w163,w368,w6,w2,w4,w17,w82],[w163,w67,w6,w2,w4,w17,w82],[w163,w134,w6,w2,w4,w17,w82],[w163,w6,w20,w4,w17,w82],[w163,w6,w2,w4,w16,w17,w82],[w163,w6,w2,w4,w137,w17,w82],[w163,w6,w2,w4,w17,w305,w82],[w163,w6,w2,w4,w17,w394,w82],[w160,w6,w20,w2,w4,w17,w82],[w160,w6,w2,w4,w17,w82],[w675,w6,w2,w4,w17,w305,w82],[w676,w6,w2,w4,w17,w394,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_8 : LevelN true s8_T 6 s8_d_6_8 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 216 [10727305776308645083,1504070668886793986,7011526877912555347,72780933392887856,13801595482195043589,7080279104393728553,2157472733956492786,18141100109886250905,1022196027966142749,6133938994134044416,11664077439518381279,487015610008592161,10398242740692000241,3310444986291129840,18064464825057931510,17420450096363728992,2820343121755278109,17663233453294558704,16933667905897207101,14082562867023836127,12816976958972757600,14636134412517966029,873125211031674352,8426393567318331404,24290884367266271,16099275691029124853,17596484036745832641,17802531543488727638,4746684184692580198,13594432581451982]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_9 : List (List Nat) := [[w121,w169,w6,w4,w17,w82],[w121,w38,w6,w2,w4,w17,w82],[w121,w67,w6,w2,w4,w17,w82],[w121,w6,w319,w4,w17,w82],[w121,w6,w2,w4,w16,w17,w82],[w121,w6,w2,w4,w17,w305,w82],[w121,w6,w2,w4,w17,w394,w82],[w114,w6,w319,w2,w4,w17,w82],[w114,w6,w2,w4,w17,w82],[w168,w6,w319,w2,w4,w17,w82],[w168,w6,w2,w4,w17,w82],[w383,w6,w20,w2,w4,w17,w82],[w383,w6,w2,w4,w17,w82],[w169,w38,w2,w4,w17,w82],[w169,w7,w6,w2,w4,w17,w82],[w169,w7,w6,w4,w17,w82],[w169,w67,w6,w2,w4,w17,w82],[w169,w67,w2,w4,w17,w82],[w169,w134,w6,w2,w4,w17,w82],[w169,w6,w79,w2,w4,w17,w82],[w169,w6,w101,w2,w4,w17,w82],[w169,w6,w319,w2,w4,w17,w82],[w169,w6,w20,w2,w4,w17,w82],[w169,w6,w20,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_9 : LevelN true s8_T 6 s8_d_6_9 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 294 [12684409100017085936,16102333562994159619,16071869241060840145,5798100171377150162,2326458786399703519,13970161774640047071,12474401422668193550,1535730977041413999,1084439380665430751,17718250554486758907,13545670851214466333,1236204973545424464,15848260565245515106,2160195230683241978,18082760828248783518,17950769467679746109,6697205813493162269,14501025186747311377,2841629656482378207,10655245405173047259,4698621164825730841,17407502248997418513,63577189495417149,17731067754625171713,1153474756270438701,17550773077165544913,400556681525657645,3310753837100172350,17379038032293728816,1386530540284272941,17880381094964390927,16073891456936345645,17014025459467614466,6706262278741840172,148995442911997968,12411342327880094431,5872958492114584543,16183999659427886373,17379109821819540401,3311645165837319965,16107438470996029953,17563478753595487746,17562368246856663341,3875117]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_10 : List (List Nat) := [[w169,w6,w2,w4,w271,w17,w82],[w169,w6,w2,w4,w137,w17,w82],[w169,w6,w2,w4,w17,w128,w82],[w169,w6,w2,w4,w17,w394,w82],[w169,w6,w2,w4,w17,w82],[w169,w6,w4,w17,w107,w82],[w173,w134,w6,w2,w4,w17,w82],[w173,w6,w2,w4,w17,w82],[w60,w67,w6,w2,w4,w17,w82],[w60,w67,w6,w4,w17,w82],[w60,w6,w2,w4,w17,w82],[w60,w6,w4,w17,w82],[w309,w6,w2,w4,w17,w82],[w303,w6,w2,w4,w137,w17,w82],[w303,w6,w2,w4,w17,w82],[w38,w368,w2,w4,w17,w82],[w38,w7,w6,w2,w4,w17,w82],[w38,w7,w2,w4,w17,w82],[w38,w350,w6,w2,w4,w17,w82],[w38,w67,w6,w2,w4,w17,w82],[w38,w67,w6,w2,w4,w82],[w38,w134,w6,w2,w4,w17,w82],[w38,w134,w2,w4,w17,w82],[w38,w6,w83,w2,w4,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_10 : LevelN true s8_T 6 s8_d_6_10 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 391 [17835344228807283729,17370967462126817325,17996956479235936604,207035007014884893,6697241053549953053,9290950018123150673,2160900147887792187,3310409806468341647,16194994769410318224,11614215072527712497,5766034886463131872,4464872568138183714,16069456938415772040,12950822966751264530,3310811069083168243,185542582655197843,17501883089514601970,8371614198160077357,3310744078948380146,1017816617522881043,17681061067964367668,16135256872649374013,15716987856875287858,12817047951024468703,16078406210301406710,2158046631291727809,3665805911948189535,3311503910194060786,18379018752871292723,11686263734358131501,3310922178662510066,3313297888014889604,3665917031383883588,16111379126281317884,2093607370808488258,4463455638374334688,16082636462615777687,12826360449019682642,17294070517318761969,5546202394107637549,3310450639184662097,1045082920689262566,16078253288498533599,7124450522914747522,430519133974965756,7124543075336249190,16127159304018791930,7643698301264124402,1450477672869032671,2454783278963368210,1004617328960165041,17358423432895848253,16136729484679137069,8277353754380336258,10342781586672508805,16590681962798862214,4463391852701101553,16074599274800607712,6048582514810886498,2029155039]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_11 : List (List Nat) := [[w38,w6,w83,w2,w4,w17,w82],[w38,w6,w319,w2,w4,w17,w82],[w38,w6,w20,w2,w4,w17,w82],[w38,w6,w2,w522,w4,w17,w82],[w38,w6,w2,w4,w524,w17,w82],[w38,w6,w2,w4,w306,w17,w82],[w38,w6,w2,w4,w137,w17,w82],[w38,w6,w2,w4,w137,w82],[w38,w6,w2,w4,w17,w107,w82],[w38,w6,w2,w4,w17,w394,w82],[w38,w6,w2,w4,w17,w82],[w38,w6,w2,w4,w17,w147],[w38,w2,w4,w16,w17,w82],[w38,w2,w4,w17,w305,w82],[w325,w134,w6,w2,w4,w17,w82],[w325,w6,w2,w4,w17,w82],[w127,w6,w2,w4,w17,w82],[w127,w2,w4,w17,w82],[w361,w6,w2,w4,w17,w394,w82],[w361,w6,w2,w4,w17,w82],[w368,w7,w6,w2,w4,w17,w82],[w368,w452,w6,w2,w4,w17,w82],[w368,w67,w6,w2,w4,w17,w82],[w368,w67,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_11 : LevelN true s8_T 6 s8_d_6_11 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 373 [16105457701032040469,12623009350843692658,5616316518406438394,17656346806074601841,17294630814887171645,16085995952562722605,17586023083741673492,16071008488106476877,4467506044511198706,1006962294090030919,4464515637753077692,2261932375425937751,6161503012590726654,17366689017922745055,2246877158974674989,2159724478591793289,17830841552084005007,2159389396899864621,8349616927721840630,2599495966261122584,12761746481796239634,1503936298980090151,16076818087045947160,14280339165523156739,9335239709032570641,12779830637339153470,8869752708537585840,13897933495310202799,16073813460508663575,3310449265977392514,17883215130273976632,3836492410798026230,17428738236218208482,9305073672851943433,3310749149788561237,4698448518639052905,17429042974218592609,16802351798386018605,2162011434893832545,17393422027225443825,733507683951438125,17388925265873074656,17563847191504562733,1742665620429097517,4905567080966717454,1263873177396663570,13583691768270812691,17632401280262336784,2160096006482551341,7966642607003721695,5844866235961831974,5]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_12 : List (List Nat) := [[w368,w230,w6,w2,w4,w17,w82],[w368,w134,w6,w2,w4,w17],[w368,w6,w319,w2,w4,w17,w82],[w368,w6,w2,w677,w4,w17,w82],[w368,w6,w2,w4,w455,w17,w82],[w368,w6,w2,w4,w306,w17,w82],[w368,w6,w2,w4,w17,w393,w82],[w368,w6,w2,w4,w17,w107,w82],[w368,w6,w2,w4,w17,w394,w82],[w429,w67,w6,w2,w4,w17,w82],[w429,w6,w2,w4,w17,w82],[w218,w7,w6,w2,w4,w17,w82],[w218,w6,w2,w4,w17,w82],[w418,w7,w6,w2,w4,w17,w82],[w418,w6,w2,w4,w17,w82],[w492,w6,w319,w2,w4,w17,w82],[w492,w6,w2,w4,w17,w82],[w451,w6,w20,w2,w4,w17,w82],[w451,w6,w2,w4,w17,w82],[w7,w67,w2,w4,w17,w82],[w7,w6,w319,w2,w4,w17,w82],[w7,w6,w20,w2,w4,w17,w82],[w7,w6,w2,w4,w456,w17,w82],[w7,w6,w2,w4,w16,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_12 : LevelN true s8_T 6 s8_d_6_12 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 243 [3310520957299437846,17371040301465964863,3160120792661971277,1958489779158914065,15875665759602585877,16068863553178132959,512844941889499475,16079326150720139999,3310922939559649186,18154666635831730162,1969502622442512128,16078490782809644834,12467682357546172338,3694023718550438114,3455069424274240036,16090567591388327410,206982579355513681,4842736657722835491,16078481986794996447,3313755281865703122,3665681322826736246,14924402373930331638,17677240906387037424,16348028361809984813,3310816712554389029,3312506236086104669,3737808608300161870,2306631556365705764,16121828872043834066,6030694984807477714,16087106423791407839,989352519341554146]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_13 : List (List Nat) := [[w7,w6,w2,w4,w137,w17,w82],[w7,w6,w2,w4,w17,w258,w82],[w7,w6,w2,w4,w17,w305,w82],[w7,w6,w2,w4,w17,w394,w82],[w7,w6,w2,w4,w17,w82],[w7,w6,w8,w4,w17,w82],[w219,w6,w2,w4,w17,w82],[w452,w6,w2,w4,w17,w82],[w453,w6,w2,w4,w17,w82],[w350,w6,w2,w4,w17,w82],[w351,w6,w2,w4,w17,w82],[w223,w6,w2,w4,w17,w82],[w420,w6,w2,w4,w17,w82],[w9,w6,w2,w4,w17,w82],[w326,w6,w2,w4,w137,w17,w82],[w326,w6,w2,w4,w17,w82],[w67,w134,w2,w4,w17,w82],[w67,w6,w319,w2,w4,w17,w82],[w67,w6,w20,w2,w4,w17,w82],[w67,w6,w2,w75,w4,w17,w82],[w67,w6,w2,w8,w4,w17,w82],[w67,w6,w2,w4,w433,w17,w82],[w67,w6,w2,w4,w16,w17,w82],[w67,w6,w2,w4,w306,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_13 : LevelN true s8_T 6 s8_d_6_13 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 386 [9574631014898683378,10461292812009549305,12496695096280010530,17491187046026128886,3747573266959534637,1012664855774257730,5619862173095341346,6773730700020359692,15194905604423426277,2446262879920018720,1176862329624997362,14042054442970526529,3310975715961951535,3764447359454601190,11325978371196850754,3751781136937644544,17678584427635016259,16106558861926825261,3310146698845485810,14041984099777061941,17456197407500162377,3986208925065110,1459774099588010719,3171624561916858946,2751623536856588850,14041984099229630530,3819860795829736741,1012081620506721778,2576867291717386308,8277372229763915605,17878519622270840833,135843734232173613,2544044368347394574,12805725914522134564,2473927680175974865,1019540312721203935,17415907743446064923,16096760002236308749,17364739292285513507,16077272700592026413,17520092790304146143,17441589453784239133,16070002311519436845,17594994415603137299,16076655766637861725,17463591712318158516,1309336169906928461,9080724829180895,161565893051179743,27]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_14 : List (List Nat) := [[w67,w6,w2,w4,w137,w17,w82],[w67,w6,w2,w4,w17,w305,w82],[w67,w6,w2,w4,w17,w107,w82],[w67,w6,w2,w4,w17,w394,w82],[w67,w6,w2,w4,w17,w82],[w67,w6,w2,w4,w305,w82],[w67,w6,w75,w4,w17,w82],[w67,w2,w4,w16,w17,w82],[w67,w2,w4,w17,w305,w82],[w229,w6,w2,w4,w17,w82],[w230,w6,w2,w4,w17,w82],[w232,w6,w2,w4,w17,w82],[w72,w6,w2,w4,w17,w82],[w72,w2,w4,w17,w82],[w421,w6,w2,w4,w17,w394,w82],[w421,w6,w2,w4,w17,w82],[w134,w6,w319,w2,w4,w17,w82],[w134,w6,w20,w2,w4,w17],[w134,w6,w2,w519,w4,w17,w82],[w134,w6,w2,w8,w4,w17,w82],[w134,w6,w2,w4,w457,w17,w82],[w134,w6,w2,w4,w16,w17,w82],[w134,w6,w2,w4,w306,w17,w82],[w134,w6,w2,w4,w17,w327,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_14 : LevelN true s8_T 6 s8_d_6_14 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 391 [6347069496472679647,11190867569457283807,3310166183817396959,3310867203258244916,1950689700106689513,3325480907619087583,1315671340049440992,1019540141445854546,14041989110899597851,17446093053412385057,16658237525406673741,3310757251928247794,16353482782278934400,1449583089998769648,3665898477127541727,797625133294691360,3412359354905779979,4464531640201442745,4467165320849907571,17765343668491968499,2456421595390917421,3310724077327168479,1031926998590742402,4465885137857761810,12701240681409421844,2512727246715901217,16073658597503152967,135700743886598723,1153557246151544608,12695067781757793618,16202313127464092639,16092805291177099300,16081231526269683634,8277376590466198595,3318769054873018147,5971539201423573727,3333753492528375339,17755797633592898271,16099530006669287381,2528427004240199537,4910088269290471454,4396321539274790177,2676509474253906530,4989414312660038111,7295252014015176533,8159949364381540096,17409777494312522463,16109725503260161341,17689864724584682866,2553335646221468989,6043578883402232752,17559419858624119386,4662801498507683133,17393709902582093554,9594956790347302205,89679]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_15 : List (List Nat) := [[w134,w6,w2,w4,w17,w305,w82],[w134,w6,w2,w4,w17,w107,w82],[w134,w6,w2,w4,w17,w394,w82],[w6,w308,w2,w4,w17,w82],[w6,w83,w2,w4,w17],[w6,w83,w2,w4,w17,w82],[w6,w328,w2,w4,w17,w82],[w6,w224,w2,w4,w17,w82],[w6,w277,w2,w4,w17,w82],[w6,w362,w2,w4,w17,w82],[w6,w79,w2,w4,w17,w82],[w6,w311,w2,w4,w17,w82],[w6,w101,w2,w4,w17,w82],[w6,w343,w2,w4,w17,w82],[w6,w363,w2,w4,w17,w82],[w6,w376,w2,w4,w17,w82],[w6,w248,w2,w4,w17,w82],[w6,w250,w2,w4,w16,w17,w82],[w6,w250,w2,w4,w17,w82],[w6,w318,w319,w2,w4,w17,w82],[w6,w318,w20,w2,w4,w17,w82],[w6,w318,w2,w4,w137,w17,w82],[w6,w318,w2,w4,w17,w82],[w6,w319,w20,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_15 : LevelN true s8_T 6 s8_d_6_15 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 520 [2512728563977783330,11498498159959539747,16078736829879382495,1519470066672806562,4464778754014457329,10187254408212774,6130954068469997329,17396892925856923121,80485695301425437,6858403287832542705,18082480171192902623,16109690273539280957,10583443698429589074,16121185119661080053,11670924364294782625,17902898165925458399,3836487789272042509,5472400215190139265,9860136539878925363,9358348184103997919,3310461421385891312,17372659842331644366,1248944265627733805,2153528823412772088,18355513158734622,1592994295894311956,2661772373935354847,14532865433930789855,16082772018815573489,4833505896621348387,16135295013400560148,4463370755845788289,6996410140731703328,2317858068789220673,3687867619313918224,9502332719109828815,4466026974379111767,2160465440944103416,9502344585171689261,2162134906491165950,6166517583568651028,361703676760616981,13065525222281061343,17428761749568631619,13444334759698100508,4464649504745124787,16087724306948403602,3540147432037161347,17428762234899944771,3521800674867434817,2389845315296405247,3693850076504538609,17428742860302450756,18427517873434784563,18024495470856124445,7756288454402639917,2158734554810949110,11808369987542791166,12961141960117919231,16085158853255365338,16087478066945588003,6319640709770405043,2159955267529088501,16089142614572362955,11992849366954933444,11197815506349194687,5617519235081757151,18077975622002532332,5619301422442810429,10167054139182150396,12311698737113281691,8055881972609668693,3590]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_16 : List (List Nat) := [[w6,w319,w20,w4,w17,w82],[w6,w319,w2,w50,w4,w17,w82],[w6,w319,w2,w4,w16,w17,w82],[w6,w319,w2,w4,w275,w17,w82],[w6,w319,w2,w4,w137,w17,w82],[w6,w319,w2,w4,w17,w305,w82],[w6,w319,w2,w4,w17,w394,w82],[w6,w319,w2,w4,w17,w82],[w6,w319,w4,w17,w107,w82],[w6,w115,w2,w4,w17,w82],[w6,w678,w2,w4,w17,w82],[w6,w397,w2,w4,w17,w82],[w6,w389,w2,w4,w17,w305,w82],[w6,w389,w2,w4,w17,w82],[w6,w364,w2,w4,w17,w394,w82],[w6,w364,w2,w4,w17,w82],[w6,w20,w2,w282,w4,w17,w82],[w6,w20,w2,w4,w16,w17,w82],[w6,w20,w2,w4,w353,w17,w82],[w6,w20,w2,w4,w137,w17],[w6,w20,w2,w4,w17,w305,w82],[w6,w20,w2,w4,w17,w28,w82],[w6,w20,w2,w4,w17,w394,w82],[w6,w20,w8,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_16 : LevelN true s8_T 6 s8_d_6_16 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 352 [11841053582344123359,11531008488280297050,16097602562745818965,2035058116142302913,5421756041778834938,4463237921141546769,385694712780946044,17421013150528839157,4842502174019423773,13033146867530422784,4825260512840195570,6918903275507015424,1297051252384063232,5783523961938894610,11732967377189820933,3748490303408165855,2317842944454426691,4765515253259563552,16092906548452787251,17641127150548836833,4463314625153218605,2739370827941339090,4467520112525393392,16081859448030748665,3310463688438384081,4901098658190188414,7151384015453175280,16138073995682397686,163886593598232034,8880518732936320261,4466076795991613201,12344387597994997039,1431899687944970064,6158441541244241911,7372179217646636528,16071762881296253407,12816994116878595076,18248007824088413885,4463118074459053841,3312190677486657343,5963855576075329449,7279211040433109680,13969941186425242079,12836823809082146299,14186070282436075267,17816767113849759729,16081346382333525821,183795]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_17 : List (List Nat) := [[w6,w20,w4,w306,w17,w82],[w6,w2,w116,w4,w17,w82],[w6,w2,w322,w4,w17,w82],[w6,w2,w423,w4,w17,w82],[w6,w2,w312,w4,w17,w82],[w6,w2,w50,w4,w17,w82],[w6,w2,w84,w4,w17],[w6,w2,w84,w4,w17,w82],[w6,w2,w282,w4,w17,w82],[w6,w2,w8,w4,w137,w17,w82],[w6,w2,w8,w4,w17,w394,w82],[w6,w2,w354,w4,w17,w82],[w6,w2,w4,w56,w17,w82],[w6,w2,w4,w307,w17,w82],[w6,w2,w4,w33,w17],[w6,w2,w4,w33,w17,w82],[w6,w2,w4,w667,w17,w82],[w6,w2,w4,w11,w17,w82],[w6,w2,w4,w25,w17,w82],[w6,w2,w4,w314,w17,w82],[w6,w2,w4,w329,w17,w82],[w6,w2,w4,w679,w17,w82],[w6,w2,w4,w271,w17,w82],[w6,w2,w4,w88,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_17 : LevelN true s8_T 6 s8_d_6_17 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 673 [17604509730964123120,12686147072184840973,5787126641610943242,6043569097704230389,6171113743138705609,10398231856534192140,3694042556310618124,17987903942881570820,16082721449330024781,5919178126409008352,7350241778072608848,16121938122190655967,3314896858132499220,861277167652046159,2158719715684401972,1730471933597900792,74255594841646047,2160870062027879647,6063216198303290541,16074122935491747861,8006296086398309891,18024777629973471262,2657107622309602333,2656985576535701756,4463438159924694525,4842546098424955301,16069098685843121375,2656939190822029604,2166498463191319243,361714226189768351,5764913260899812116,4466357927480856657,1004305250761260255,8236506774200250603,16073930690949673008,3593607055940580148,3694451579130924813,4903844128736101716,16069756014176219698,3466151014468138370,1457956521034625568,6007578560390099782,3817715139125162805,5616903547254083124,16347843804340215588,3543756289662406136,17943431043619282743,16115337367641863245,9740722422961536275,5617013340541760375,14114029572599177028,4029347257625366003,18036344197710559031,16126206870018924839,17314719836397334706,16126207183551468061,3770994426126747601,2388939475772526067,3895103711952630641,16299710637944423223,4471808365411975744,4962744938277060111,9511061311854884187,14114004688945078020,16130220393497382388,4633027401402416800,4962741905377444656,1008319094956356956,18084772104600686,4017458254475927775,3841945274755302268,17673609056568152594,7052544674738474813,3612414008600949552,81385492025570755,5617022528590792000,289375192348845012,5315263956488631263,351011450510434114,3905840093890158064,5165827643359450335,11808248136163533121,15561840925020905227,17678410704617673780,203376715346205]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_18 : List (List Nat) := [[w6,w2,w4,w524,w17,w82],[w6,w2,w4,w102,w17,w82],[w6,w2,w4,w455,w17,w82],[w6,w2,w4,w456,w17,w82],[w6,w2,w4,w296,w16,w17,w82],[w6,w2,w4,w296,w17,w82],[w6,w2,w4,w433,w17,w82],[w6,w2,w4,w85,w16,w17],[w6,w2,w4,w85,w16,w17,w82],[w6,w2,w4,w85,w17],[w6,w2,w4,w85,w17,w82],[w6,w2,w4,w457,w17,w82],[w6,w2,w4,w16,w137,w17,w82],[w6,w2,w4,w16,w17,w107,w82],[w6,w2,w4,w315,w17,w82],[w6,w2,w4,w275,w17,w82],[w6,w2,w4,w94,w17],[w6,w2,w4,w94,w17,w82],[w6,w2,w4,w353,w17,w82],[w6,w2,w4,w306,w137,w17,w82],[w6,w2,w4,w306,w17,w305,w82],[w6,w2,w4,w137,w17,w290,w82],[w6,w2,w4,w137,w17,w305,w82],[w6,w2,w4,w137,w17,w289,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_18 : LevelN true s8_T 6 s8_d_6_18 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 551 [3515690575067354129,13064364470010622224,12982563655153218389,3109597962603197762,10308075304219689650,17523861578807762703,17488080993006282061,3311047185332965832,3524697775950998408,3113737030034698512,16087770412146025028,3945755893663451522,7268584824268256108,17385499115078962675,17372127914373373005,4463370851343889997,16113613317478412363,16106646813998447344,1246359871889297329,4675299491834062047,12923960952045690690,1393255289989651253,16074811478125514259,4112693810787588787,12977490763139993867,3310439386874907408,10489219507189313966,1599868519865977611,4465657244228194431,12817085170413002603,16134128574834425330,18207834737934045377,16094754499014379085,8304061617441889776,12961097909345682143,12732507235766296327,2746625281661672944,17225695065106495801,2511021434175020817,848979073804748101,10608547793674166027,4848568334891147059,7268586426688356113,4890732607191682837,16098227777862430748,5620123401010023524,3313651927267543847,17294958296972714135,63968762143830024,2387454119488474608,16099328479187449025,14068631567225189296,16155907769869025332,9574425475014670001,161564793552899569,13693883921558897887,8421509972431909739,18306563766617656825,3314596331550347794,12917240587719344155,17356704357662550838,16203948144240488448,12746107534028382507,3747051393342370618,12055558979796135940,5617440425432059376,4057162794989909703,5417411296466558795,17297268397942779381,6363016450218410061,5]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_19 : List (List Nat) := [[w6,w2,w4,w137,w17,w107,w82],[w6,w2,w4,w137,w17,w680,w82],[w6,w2,w4,w137,w17,w394,w82],[w6,w2,w4,w137,w305,w82],[w6,w2,w4,w17,w560,w82],[w6,w2,w4,w17,w188,w82],[w6,w2,w4,w17,w674,w82],[w6,w2,w4,w17,w424,w82],[w6,w2,w4,w17,w143,w82],[w6,w2,w4,w17,w268,w82],[w6,w2,w4,w17,w128,w82],[w6,w2,w4,w17,w454,w82],[w6,w2,w4,w17,w393,w82],[w6,w2,w4,w17,w258,w82],[w6,w2,w4,w17,w458,w305,w82],[w6,w2,w4,w17,w458,w82],[w6,w2,w4,w17,w290,w82],[w6,w2,w4,w17,w327,w82],[w6,w2,w4,w17,w305,w82],[w6,w2,w4,w17,w27],[w6,w2,w4,w17,w27,w82],[w6,w2,w4,w17,w28,w82],[w6,w2,w4,w17,w365,w394,w82],[w6,w2,w4,w17,w365,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_19 : LevelN true s8_T 6 s8_d_6_19 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 592 [8205343335389152223,12462642991524084150,13021019090925254690,7233452070449647096,6718797301302039572,7515929586383925344,2747826850859863542,17839566682229849590,452105301085559869,9574485153190970884,17731256964654196062,7148908084891453741,1005214061004408164,1019523114705700404,3761738468472783137,7300780158196440832,16073930297351058655,5115741591215929284,3761802422124911450,2389180351338906885,361802961521860353,7373970843115930437,17320879773105124881,2543953386591923261,14943243109184783942,16110288420235464190,2675299668475113892,4463345340547723813,2478692169325775727,16518628823032553750,435111794220856971,10020938109118854244,10461282237799553206,13564268201564463714,4849903868555853046,6154536087291032099,4463372217611791862,4463314970101342131,5440134977332048125,7085944218146780212,14068667095067856406,1441434334435520737,6207685786593465652,3748685818049417558,5432662921328254772,4616326992066126165,3315024583021699905,17470834527646126815,16097573975450902357,7059837578060364658,4463084406802322143,5899546201257533453,16091636985905761789,3310267455561923425,18356319498154414769,360802400081029933,13743636821109386757,7315217321342541310,18163825559798286059,6999020697568031293,14186315763282580191,7281877236032151032,4847649261969868037,16639607987998154595,6750620297802444464,4466657565133115955,4381034033710362750,3919350282106129839,3]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_20 : List (List Nat) := [[w6,w2,w4,w17,w680,w82],[w6,w2,w4,w17,w681,w82],[w6,w2,w56,w17,w82],[w6,w75,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6_20 : LevelN true s8_T 6 s8_d_6_20 := levelStep_fast (nl := 1163) (nx := s8_x_5) (decHints s8_P 118 [16373965681929949714,16240900325354323136,1157687054052507120,5620093070795158368,16082113335118861785,2797647906258232338,12271730955772588767,2158124325846855154,16081261313673912075,13532176822959995635,3401243422526141283,442468124847182077,17479928048182489662,14649632237628332877,16090039846496316914,6579194659506879156,5618664804915721439,51956197678987]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := (s8_d_6_0 ++ (s8_d_6_1 ++ (s8_d_6_2 ++ (s8_d_6_3 ++ (s8_d_6_4 ++ (s8_d_6_5 ++ (s8_d_6_6 ++ (s8_d_6_7 ++ (s8_d_6_8 ++ (s8_d_6_9 ++ (s8_d_6_10 ++ (s8_d_6_11 ++ (s8_d_6_12 ++ (s8_d_6_13 ++ (s8_d_6_14 ++ (s8_d_6_15 ++ (s8_d_6_16 ++ (s8_d_6_17 ++ (s8_d_6_18 ++ (s8_d_6_19 ++ s8_d_6_20))))))))))))))))))))
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append s8_l_6_0 (LevelN_append s8_l_6_1 (LevelN_append s8_l_6_2 (LevelN_append s8_l_6_3 (LevelN_append s8_l_6_4 (LevelN_append s8_l_6_5 (LevelN_append s8_l_6_6 (LevelN_append s8_l_6_7 (LevelN_append s8_l_6_8 (LevelN_append s8_l_6_9 (LevelN_append s8_l_6_10 (LevelN_append s8_l_6_11 (LevelN_append s8_l_6_12 (LevelN_append s8_l_6_13 (LevelN_append s8_l_6_14 (LevelN_append s8_l_6_15 (LevelN_append s8_l_6_16 (LevelN_append s8_l_6_17 (LevelN_append s8_l_6_18 (LevelN_append s8_l_6_19 s8_l_6_20))))))))))))))))))))
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 484 = s8_d_6.length := by decide +kernel
def s8_d_7_0 : List (List Nat) := [[w294,w6,w2,w4,w17,w82],[w86,w6,w2,w4,w17,w82],[w100,w6,w2,w4,w17,w82],[w0,w6,w2,w4,w17,w82],[w23,w6,w2,w4,w17,w82],[w118,w6,w2,w4,w17,w82],[w91,w6,w2,w4,w17,w82],[w13,w6,w2,w4,w17,w82],[w163,w6,w2,w4,w17,w82],[w121,w6,w2,w4,w17,w82],[w169,w6,w2,w4,w17,w82],[w38,w6,w2,w4,w17,w82],[w368,w6,w2,w4,w17,w82],[w7,w6,w2,w4,w17,w82],[w67,w6,w2,w4,w17,w82],[w134,w6,w2,w4,w17,w82],[w6,w319,w2,w4,w17,w82],[w6,w20,w2,w4,w17,w82],[w6,w2,w8,w4,w17,w82],[w6,w2,w4,w16,w17,w82],[w6,w2,w4,w306,w17,w82],[w6,w2,w4,w137,w17,w82],[w6,w2,w4,w17,w305,w82],[w6,w2,w4,w17,w107,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 484) (nx := s8_x_6) (decHints s8_P 1647 [923011366654964434,18288909235879923458,15164233446569498125,1359894631135247293,1359862740479114543,13487945674915921704,16353150595664667346,12979132215052937394,10055134922620203771,13514101067556305775,2878679112105594733,11664067884293861855,17617877744096346608,1108132141441920541,5849612351272540598,17325592964044359999,8133495914724588534,574694637047117413,17879015914745614587,12725769019935809681,17816129745148376687,16093910135850251971,10511182787365528497,9291032173026348910,16275913455740830175,16093911366325247853,1007822114458038672,16793349191841929192,2184333065092337142,17755037870411683063,6293920557224548365,17532268038778851118,12817202817917782797,16094473036289576269,5700979544804892946,16085465840625631730,10164146617424226033,5757837232778977508,17430329079573981989,9183105240617841831,6794945761193364987,17532285555876081887,1007151777853701133,15128506072094072652,1008475506036621535,6004925920868163516,270461302382313695,1005613274165415408,1004796256997183324,4615700064249863276,4563255627342237454,16070462690542522118,12744956338181656496,17604350488564507902,1004952758893088269,3480734942805409757,5336568410293538288,3844913958690812702,14852298591820451317,1006430997649809887,14482818899318359197,11023893513464247583,15491696562571637220,1029230620317122079,14685034379078421007,12817137946933016703,3999723680870113078,12614002223757523023,18343078764235960799,2161429711785505069,18298370954074580110,1004554474804555696,4748431140602371983,431203031232601886,5084333364886959935,1737808922163430670,16159162776314462688,16212147153995378160,2158033522700341328,2476748962596331568,16163451991008477663,16210583580061982969,18143807315893948348,17357025924597467149,16145156106881095709,16070256403153879104,13255520729792646865,80484317355335548,16643017487427880287,2268726759792855536,13890684276715866062,16189066205914992112,17428653484839280112,1010515915613408770,12408246968594186719,2158402540552659423,16077289804529364770,5787653295844626352,424896350524517422,17586980816564924174,5317096480587076381,17397737375225828081,4289099731226484497,3414559125887907093,15560389724272004615,18059171787364603377,17297215595885081033,17793846231004357405,3670498585509616112,11285191607717060508,16085516370043681595,5976823360270573184,7502424416555435951,2662013436960038721,17408978804352087163,18249112705504573466,12617711709212099613,8910918595411790579,6896683751737124337,12673958451152039708,17883648069682162421,4599862153304546317,7347780305132002808,17850153208982843259,9286291121390084048,9664153462596016127,17587825240205815824,5605608348895385117,17406744592465730289,501580840587878177,9159689766985386741,3094308234567986975,13897852254240966389,11459408905933553090,11024193283124108883,3431587842756576741,14073512379861638644,11614218779085238854,17444444600182714866,8205320055712766747,8283860301812719363,2159601224566062066,14623991890630603511,17336358208222916716,9358317356745224339,8002331104164566720,17497075050170137391,13339082180644303457,2160938230097260016,16087425345802854371,17607742977514271377,2673831901314965429,8205329143507066357,16081122360817163768,13788725678043952017,14266100892082084856,17707784139766983666,16725794752097634589,2158454948918432223,9880323311753960440,10308165265728032603,2013687727961257919,2160375280135807455,17437988307364430531,3313701406530226625,5795952056753705697,12258220709943844338,17703418833478087314,16121230771526821226,4605526509759731392,16109909586012886522,17316180422376267681,16275846454189180701,17667509130539048434,7418768005636593437,13970139784485445855,12275156712215802618,5536042280688247263,2245312707421806068,11848702467369878733,670760129217033637,2157234252439797518,17636133382612414284,1007298676161035293,16098413713253588927,6781846895629956721,9653503043365896671,2161058273617183423,16117250629440613187,17722823351309434753,15551456500242541085,13969966724598664693,2243406119670073073,405638397023969527,13897907230073621173,17309567949085990666,18067265088703948105,2186728375573984756,1279297120006315504,16073697889756319887,108332192054909089,16077292409340108272,2170154753886908880,16090831443330592992,2157716825537053665,1004798329463184510,13806081468982476767,16081871385698328339,16569285027278222225,16077359248330891743,16114425932518653617,18104224408832773633,1305464108862099741,17938650967086239044,4610544377968325087,2161149336907543550,1084050222755004367,795747548833715551,16188221777720238157,10389228822763675122,18433175695950803519,35217369852929046,17320351878219682271,206917109620420653,16068936930293722614,15851315080698251266,1004587349703258271,206985243656141899,4746587298254106106,1359999323965692658,13971734992735125744,3178964962236182003,9286237648189256815,207055760292584948,2186728376232821757,4883347715887330364,14916730367631413471,10445225846542547187,8426775941436371423,17388668808536755185,12815588650013880738,16135369391479974932,2157736453972847297,13766116335764439341,10333206026323801276,18365924754909646540,6918056708596891149,84999957745038879,16118715112711218358,17501025472353737746,16108277394906778634,17301173838716233617,2157458546116012573,16211549903869042661,14474758253408226801,17312083534182676072,16999835283445780237,16964218528397721695,360326311667691526,1360]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := [[w6,w2,w4,w17,w394,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 484) (nx := s8_x_6) (decHints s8_P 60 [2158173641713418719,17919654181429437571,15942671438689810973,14961484654467568095,13555256418602187980,3806068613693189990,14686765102764387632,1100181178355678412,3312059353139203658,140558015431630642]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (s8_d_7_0 ++ s8_d_7_1)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append s8_l_7_0 s8_l_7_1)
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 25 = s8_d_7.length := rfl
def s8_d_8 : List (List Nat) := [[w6,w2,w4,w17,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 25) (nx := s8_x_7) (decHints s8_P 40 [143885694548496655,2373414531332297460,16353715920101404501,5905717811363041599,4553689340432402164,972112]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def stop_T : Nat := 18375243692404441088
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,16,18),(2,16,20),(3,17,25),(4,0,16),(5,3,35)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[1,2,3,4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[0,1,0]],[16,24,25,28,29,35,38,39,41,43,44,45,46,47,48,56,57,58,59,60,61,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,26,27,30,31,32,33,34,36,37,40,42,49,50,51,52,53,54,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 2199023255551 23 41 (ofL [2199023255553,4194304,17592186044424,33554432,140737488355392,268435456,1125899906843136,2147483648,9007199254745088,17179869184,72057594037960704,137438953472,576460752303685632,1099511627776,2097152,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,8796093022207]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_0 : List (List Nat) := []
theorem stop_l_0 : LevelN true stop_T 0 stop_d_0 := LevelN_nil true stop_T 0
def stop_d_1 : List (List Nat) := []
theorem stop_l_1 : LevelN true stop_T 1 stop_d_1 := LevelN_nil true stop_T 1
def stop_d_2 : List (List Nat) := []
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := LevelN_nil true stop_T 2
def stop_d_3 : List (List Nat) := []
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := LevelN_nil true stop_T 3
def stop_d_4 : List (List Nat) := []
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := LevelN_nil true stop_T 4
def stop_d_5 : List (List Nat) := []
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := LevelN_nil true stop_T 5
def stop_d_6 : List (List Nat) := []
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := LevelN_nil true stop_T 6
def stop_d_7 : List (List Nat) := []
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := LevelN_nil true stop_T 7
def stop_d_8 : List (List Nat) := []
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := LevelN_nil true stop_T 8
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 0 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w6,w2,w4,w17,w82,w682]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := stop_x_8) (decHints stop_P 1 [12542]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 18375243692404441088
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [16, 12]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 16) (p1 := 17) (p2 := 25) (p3 := 27) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129714__k12

theorem PEqualNP.Outside.V_meta_129714__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375243692404441088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375243692404441088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129714__k12.upper, PEqualNP.Outside.V_meta_129714__k12.lower⟩
