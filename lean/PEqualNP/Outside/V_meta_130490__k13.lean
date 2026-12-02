import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130490__k13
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

def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 17216961135462248174
def w4 : Nat := 17580632354554835962
def w5 : Nat := 47851476196393130
def w6 : Nat := 17577817561837401072
def w7 : Nat := 868082074056920076
def w8 : Nat := 13524516048731159472
def w9 : Nat := 17215835218375274218
def w10 : Nat := 18442521884633399280
def w11 : Nat := 1080880403494997760
def w12 : Nat := 17072843748329581806
def w13 : Nat := 18085043209519168250
def w14 : Nat := 3396328892856938274
def w15 : Nat := 3674993371882992384
def w16 : Nat := 17364456273855836410
def w17 : Nat := 3722844848079385514
def w18 : Nat := 3688504376926679856
def w19 : Nat := 18374966859414961920
def w20 : Nat := 4919131752989213764
def w21 : Nat := 14754017507706719424
def w22 : Nat := 1012762419733073422
def w23 : Nat := 2459565876494606882
def w24 : Nat := 6147507294877799760
def w25 : Nat := 11577242446809702570
def w26 : Nat := 17506321826814554866
def w27 : Nat := 17940362863843014904
def w28 : Nat := 12658122850304700330
def w29 : Nat := 1082006320581971716
def w30 : Nat := 18394107449893519172
def w31 : Nat := 2461817710668554794
def w32 : Nat := 5711777382218878788
def w33 : Nat := 15983518966682279376
def w34 : Nat := 17578380520380888050
def w35 : Nat := 14699973487531969536
def w36 : Nat := 18422818335611355050
def w37 : Nat := 289360691352306692
def w38 : Nat := 18229723555195321596
def w39 : Nat := 9838263505978427528
def w40 : Nat := 1083695196212432650
def w41 : Nat := 1084258154755919628
def w42 : Nat := 3617008641903833650
def w43 : Nat := 3684563667122271010
def w44 : Nat := 13474975696904305408
def w45 : Nat := 6076574518398440532
def w46 : Nat := 6144129543616877892
def w47 : Nat := 12295014589755599520
def w48 : Nat := 12316969972951591662
def w49 : Nat := 12587190073825341102
def w50 : Nat := 14468034567615334600
def w51 : Nat := 14738254668489084040
def w52 : Nat := 17365019232399323388
def w53 : Nat := 17651002172490708212
def w54 : Nat := 18374403900871474942
def w55 : Nat := 57421771435671756
def w56 : Nat := 18432388630850633676
def w57 : Nat := 18388477864458649392
def w58 : Nat := 3472328296227680304
def w59 : Nat := 723401728380766730
def w60 : Nat := 5787213827046133840
def w61 : Nat := 768438411859724970
def w62 : Nat := 11596945995831746800
def w63 : Nat := 17316604797659443280
def w64 : Nat := 17721934948970067440
def w65 : Nat := 14766965554206919918
def w66 : Nat := 15982393049595305420
def w67 : Nat := 17072280789786094828
def w68 : Nat := 18216212550151634124
def w69 : Nat := 18062524867779689130
def w70 : Nat := 67555025218437360
def w71 : Nat := 6124988953138320640
def w72 : Nat := 11574427654092267680
def w73 : Nat := 12249977906276641280
def w74 : Nat := 17294086455919964160
def w75 : Nat := 70932776479359228
def w76 : Nat := 18374403832151998190
def w77 : Nat := 18446742978492890880
def w78 : Nat := 71776119077928960
def w79 : Nat := 221242707590382354
def w80 : Nat := 70932570320928972
def w81 : Nat := 1085102528146640640
def w82 : Nat := 18446462603027742720
def w83 : Nat := 18085042865921784490
def w84 : Nat := 1106213537951911770
def w85 : Nat := 3689067335470166834
def w86 : Nat := 17339123139398922400
def w87 : Nat := 18225219886847425772
def w88 : Nat := 18445336677350834170
def w89 : Nat := 18441958926089912302
def w90 : Nat := 216739039242486530
def w91 : Nat := 1229501458975559952
def w92 : Nat := 287952199776928512
def w93 : Nat := 18229723349036891340
def w94 : Nat := 1230064417519046930
def w95 : Nat := 4503530908942320
def w96 : Nat := 14355429974016048
def w97 : Nat := 22518341739479120
def w98 : Nat := 70369817935872250
def w99 : Nat := 3689348801857008432
def w100 : Nat := 6148914669761680720
def w101 : Nat := 71777149870080240
def w102 : Nat := 144680483115106850
def w103 : Nat := 217020505629328128
def w104 : Nat := 1229781834440708112
def w105 : Nat := 3674993578041422640
def w106 : Nat := 3679497040230888208
def w107 : Nat := 3617008573184356898
def w108 : Nat := 3684563735841747762
def w109 : Nat := 6148909172203540560
def w110 : Nat := 6148914326164296960
def w111 : Nat := 14974134298210127822
def w112 : Nat := 15987178124200500684
def w113 : Nat := 18158790778715962368
def w114 : Nat := 17723336826295808240
def w115 : Nat := 18374967890207113200
def w116 : Nat := 12297917687000660730
def w117 : Nat := 12320347724212513530
def w118 : Nat := 15986896717943201244
def w119 : Nat := 15987177093408349404
def w120 : Nat := 18432388837009063932
def w121 : Nat := 18436892299198529500
def w122 : Nat := 18397485201154441040
def w123 : Nat := 264913582878960
def w124 : Nat := 281406257299440
def w125 : Nat := 4222124651642880
def w126 : Nat := 23925716623360080
def w127 : Nat := 68962400102318320
def w128 : Nat := 71776462675312720
def w129 : Nat := 71777192819753210
def w130 : Nat := 361700842715546880
def w131 : Nat := 1082287778378878720
def w132 : Nat := 18446727516610621680
def w133 : Nat := 1229782865232859392
def w134 : Nat := 6124989296735704400
def w135 : Nat := 6148820867675914240
def w136 : Nat := 6148821211273298000
def w137 : Nat := 6193857894752256240
def w138 : Nat := 12295108391841366000
def w139 : Nat := 12297829726070418170
def w140 : Nat := 12297923184558800890
def w141 : Nat := 12321755099096394490
def w142 : Nat := 14756269341880667336
def w143 : Nat := 14771469222554815742
def w144 : Nat := 14771750688941657340
def w145 : Nat := 17216978796367773438
def w146 : Nat := 17221464803810143998
def w147 : Nat := 17361640450346250240
def w148 : Nat := 17723342323853948400
def w149 : Nat := 18085042135777344000
def w150 : Nat := 18374951397532692720
def w151 : Nat := 18446744009285042160
def w152 : Nat := 18374967933156786170
def w153 : Nat := 18398892576038322000
def w154 : Nat := 18422553765625859850
def w155 : Nat := 18422801799987261600
def w156 : Nat := 18422818679208738810
def w157 : Nat := 18442240478376099840
def w158 : Nat := 18443929259517280240
def w159 : Nat := 18446462594437808126
def w160 : Nat := 18229670572478745804
def w161 : Nat := 18084954904991541930
def w162 : Nat := 18446650250148948650
def w163 : Nat := 1030792151280
def w164 : Nat := 275951648832250
def w165 : Nat := 281105609588650
def w166 : Nat := 17294087486712115440
def w167 : Nat := 17365863605790044400
def w168 : Nat := 1085086035472220160
def w169 : Nat := 17361376567555522560
def w170 : Nat := 18446738554676574970
def w171 : Nat := 18379188984066604800
def w172 : Nat := 18398892232440938240
def w173 : Nat := 18446743708637331370
def w174 : Nat := 18442520853841248000
def w175 : Nat := 18446463633819894000
def w176 : Nat := 18446550907555369040
def w177 : Nat := 2497847057451721386
def w178 : Nat := 9857404096456984780
def w179 : Nat := 12288259087233755784
def w180 : Nat := 14719114078010526788
def w181 : Nat := 18226345803934399728
def w182 : Nat := 17197820544983690922
def w183 : Nat := 144680380035891722
def w184 : Nat := 14699973539071577100
def w185 : Nat := 3472329120861401328
def w186 : Nat := 17216960843404471978
def w187 : Nat := 3689349471871906764
def w188 : Nat := 14902074762830204426
def w189 : Nat := 434041037028460038
def w190 : Nat := 3746769490960921344
def w191 : Nat := 9838263798036203724
def w192 : Nat := 18229723503655714032
def w193 : Nat := 14699974363705298124
def w194 : Nat := 17159539948142128810
def w195 : Nat := 18302063706558561784
def w196 : Nat := 876173328588
def w197 : Nat := 3689348595698578176
def w198 : Nat := 225176545447116
def w199 : Nat := 57420895262343168
def w200 : Nat := 57421187320119364
def w201 : Nat := 14757394674852088900
def w202 : Nat := 14757394382794312704
def w203 : Nat := 724527645467740686
def w204 : Nat := 1085102579686248204
def w205 : Nat := 2459566460610159274
def w206 : Nat := 3689348741727466274
def w207 : Nat := 6148914618222073156
def w208 : Nat := 12297829236444146312
def w209 : Nat := 18389322083230547712
def w210 : Nat := 18446743854666219468
def w211 : Nat := 14757394966909865096
def w212 : Nat := 17361641524088074490
def w213 : Nat := 17363893315312349432
def w214 : Nat := 14757395404996529390
def w215 : Nat := 57421917464559854
def w216 : Nat := 66992066674950382
def w217 : Nat := 70932724939751664
def w218 : Nat := 18228597638108347640
def w219 : Nat := 71776995251257548
def w220 : Nat := 18374967735588290508
def w221 : Nat := 7378697629483820646
def w222 : Nat := 18378907569219370766
def w223 : Nat := 1012762402553204234
def w224 : Nat := 3675556330426479362
def w225 : Nat := 14757245141270676548
def w226 : Nat := 18374967589559402410
def w227 : Nat := 18413248040372076424
def w228 : Nat := 18446686903399861248
def w229 : Nat := 3746770367134249932
def w230 : Nat := 6153699838856156518
def w231 : Nat := 12278688791994477158
def w232 : Nat := 14699974071647521928
def w233 : Nat := 18446518678120772352
def w234 : Nat := 18229723538015452408
def w235 : Nat := 18302063672198823408
def w236 : Nat := 15987177832142724488
def w237 : Nat := 18374403883691605754
def w238 : Nat := 730144440490
def w239 : Nat := 187647121205930
def w240 : Nat := 281251638476748
def w241 : Nat := 9570295239278626
def w242 : Nat := 19140590478557252
def w243 : Nat := 12259548201515919906
def w244 : Nat := 38281180957114504
def w245 : Nat := 12297828652328593920
def w246 : Nat := 18446463479201071308
def w247 : Nat := 18446687779573189836
def w248 : Nat := 57608834441325294
def w249 : Nat := 71776411135705156
def w250 : Nat := 17366145149486297344
def w251 : Nat := 1084821113299406606
def w252 : Nat := 3490342969619263600
def w253 : Nat := 14757432788391882478
def w254 : Nat := 3674993517911880482
def w255 : Nat := 8608480056630015744
def w256 : Nat := 14757170374479970372
def w257 : Nat := 14757451480089559022
def w258 : Nat := 15987177248027172096
def w259 : Nat := 18374967881617178606
def w260 : Nat := 18432201129758315844
def w261 : Nat := 18432388046735081284
def w262 : Nat := 18432388776879521774
def w263 : Nat := 18384537154654240546
def w264 : Nat := 262705969688302
def w265 : Nat := 18446537661876225092
def w266 : Nat := 14757170082422194176
def w267 : Nat := 361700864190382080
def w268 : Nat := 18226345803934336000
def w269 : Nat := 14757170082422258426
def w270 : Nat := 64250
def w271 : Nat := 281470681743360
def w272 : Nat := 1011636502646099466
def w273 : Nat := 14754017507572499648
def w274 : Nat := 1011636502646096896
def w275 : Nat := 18446744073709486080
def w276 : Nat := 14754017507706719432
def w277 : Nat := 14754017507706684480
def w278 : Nat := 14754017507706717376
def w279 : Nat := 18446462603027786410
def w280 : Nat := 3692951691008606208
def w281 : Nat := 17723342345328783600
def w282 : Nat := 18299811893859449072
def w283 : Nat := 14757170082422195204
def w284 : Nat := 14757170082422245576
def w285 : Nat := 225125005804608
def w286 : Nat := 225125005837504
def w287 : Nat := 225125005839552
def w288 : Nat := 17361641481138404090
def w289 : Nat := 225125005839560
def w290 : Nat := 281470681807610
def w291 : Nat := 18446744069414584320
def w292 : Nat := 3689292520605548544
def w293 : Nat := 18446462603027806970
def w294 : Nat := 3692951690148839424
def w295 : Nat := 9836011671804479616
def w296 : Nat := 14753792382566662144
def w297 : Nat := 14753792382700879872
def w298 : Nat := 14753792382700914816
def w299 : Nat := 14753792383560646656
def w300 : Nat := 14754073849947488256
def w301 : Nat := 18446518948703698944
def w302 : Nat := 14699973484176475136
def w303 : Nat := 14699973487531918336
def w304 : Nat := 14757395258967589892
def w305 : Nat := 18226345803934397680
def w306 : Nat := 4294945450
def w307 : Nat := 4294966010
def w308 : Nat := 225176545395716
def w309 : Nat := 225176545446088
def w310 : Nat := 18374966855220593920
def w311 : Nat := 18374966859414897920
def w312 : Nat := 1085102592571146240
def w313 : Nat := 57421774791166156
def w314 : Nat := 57421771435671556
def w315 : Nat := 57421771435722956
def w316 : Nat := 1085097073538173450
def w317 : Nat := 3692670220326871594
def w318 : Nat := 3692670220461080576
def w319 : Nat := 3692726565143052288
def w320 : Nat := 14754017504271532032
def w321 : Nat := 14754017504271549504
def w322 : Nat := 18446462598732840960
def w323 : Nat := 18446687728033580224
def w324 : Nat := 14754017508566494954
def w325 : Nat := 14757395255531684932
def w326 : Nat := 18446687728033591018
def w327 : Nat := 18446687728033582272
def w328 : Nat := 17361658038237265920
def w329 : Nat := 14757394382794261504
def w330 : Nat := 17361652519204354810
def w331 : Nat := 18446744069414648570
def w332 : Nat := 4210752250
def w333 : Nat := 13892690936171643084
def w334 : Nat := 71776123272232960
def w335 : Nat := 723401728380764160
def w336 : Nat := 1080880403327223040
def w337 : Nat := 1080880403494995200
def w338 : Nat := 18446744069667228170
def w339 : Nat := 6148914691236495360
def w340 : Nat := 12297829382472990720
def w341 : Nat := 1085102592571148810
def w342 : Nat := 14757395258967606340
def w343 : Nat := 17361641481306831610
def w344 : Nat := 1085086035472222730
def w345 : Nat := 1085102592486932480
def w346 : Nat := 18446744073625272320
def w347 : Nat := 18085043209519104000
def w348 : Nat := 6149102338357701290
def w349 : Nat := 14757395258967623816
def w350 : Nat := 14757245141270675520
def w351 : Nat := 18442521884465624560
def w352 : Nat := 18442521884633396720
def w353 : Nat := 18442521884633399290
def w354 : Nat := 14757395255531668484
def w355 : Nat := 14757395255531718856
def w356 : Nat := 17723342345328721920
def w357 : Nat := 18446473641093696010
def w358 : Nat := 18446742978492826880
def w359 : Nat := 18374966856562791680
def w360 : Nat := 18374966859414918400
def w361 : Nat := 43690
def w362 : Nat := 2863311530
def w363 : Nat := 281470681805040
def w364 : Nat := 360304462947946240
def w365 : Nat := 360568345738673920
def w366 : Nat := 18446744070846218240
def w367 : Nat := 18446744073541058560
def w368 : Nat := 18446744073709488650
def w369 : Nat := 18446744073709529770
def w370 : Nat := 723401728464980490
def w371 : Nat := 12297829383904668330
def w372 : Nat := 18446744072277852160
def w373 : Nat := 18446744072277895850
def w374 : Nat := 1085086038167104170
def w375 : Nat := 18446744073456906480
def w376 : Nat := 1085102592402718720
def w377 : Nat := 6125175870115086080
def w378 : Nat := 6148914689889075200
def w379 : Nat := 18446744069667225600
def w380 : Nat := 6148914691152302160
def w381 : Nat := 18446556426588323840
def w382 : Nat := 6148914691236515920
def w383 : Nat := 12297829379778150400
def w384 : Nat := 12659530246663416490
def w385 : Nat := 17361641481391045370
def w386 : Nat := 18085043209519165680
def w387 : Nat := 18446556426588344400
def w388 : Nat := 18446727516610624250
def w389 : Nat := 18446744069498798080
def w390 : Nat := 18446744073625336570
def w391 : Nat := 18446744073709550330
def w392 : Nat := 4294901760
def w393 : Nat := 4294963440
def w394 : Nat := 11038065953290
def w395 : Nat := 361695345157406720
def w396 : Nat := 17723071912712929280
def w397 : Nat := 12297641735351828480
def w398 : Nat := 12659524727630441130
def w399 : Nat := 17361641481391042800
def w400 : Nat := 18085032171453214960
def w401 : Nat := 18446744073709547760
def w402 : Nat := 18084767257870336000

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 5 15 s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8536140394893047414
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 4681 32767 s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15336116641672254676
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,6,7],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 4369 65535 s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1446803456761533460
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4],[0,1,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 63 2 6 65 4095 s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 16348879061405328098
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[1,5,6,7],[0,2,3,4])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 4369 65535 s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 2095331698858532116
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,3,[0,1,2],true)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_3
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,8,10,11,12],[0,1,3,5,6,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 4 4 1023 6 10 1127000493261825 1152921504606846975 s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[1,2,3,0,4,7,10,5,6,8,9,13,32,11,12,19],[31,34,14,15,16,30,49,17,18,20,21,22,23,24,25,26],[27,28,29,33,46,51,52,53,35,36,37,38,39,40,41,42],[43,44,45,47,48,50]]
def s5_d_1 : List (List Nat) := [[w3,w4]]
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w3,w6],[w7,w0,w8],[w7,w9,w10],[w11,w12,w13],[w14,w1,w13],[w15,w3,w16],[w17,w3,w2]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 2 [228]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 7 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w5,w15,w3,w2],[w7,w18,w0,w19],[w7,w18,w0,w10],[w7,w20,w0,w10],[w7,w0,w21,w10],[w7,w0,w3,w10],[w7,w3,w13,w19],[w22,w0,w1,w10],[w11,w23,w1,w13],[w11,w24,w0,w1],[w11,w25,w1,w13],[w11,w0,w1,w16],[w11,w0,w1,w26],[w11,w0,w1,w27],[w11,w28,w1,w13],[w11,w1,w3,w13],[w29,w0,w1,w2],[w23,w1,w2,w30],[w31,w1,w2,w10],[w14,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 7) (nx := s5_x_2) (decHints s5_P 8 [2509796518]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w20,w0,w6,w19],[w32,w0,w1,w2],[w0,w8,w1,w2],[w0,w1,w33,w2],[w0,w1,w26,w10],[w0,w1,w34,w19],[w0,w3,w6,w19],[w35,w3,w2,w36],[w1,w9,w2,w19],[w1,w9,w2,w10],[w1,w3,w2,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 7) (nx := s5_x_2) (decHints s5_P 4 [34375]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := (s5_d_3_0 ++ s5_d_3_1)
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append s5_l_3_0 s5_l_3_1)
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 31 = s5_d_3.length := by decide +kernel
def s5_d_4_0 : List (List Nat) := [[w37,w0,w1,w2,w19],[w7,w20,w0,w2,w19],[w7,w0,w1,w13,w19],[w7,w0,w1,w38,w19],[w7,w0,w1,w19,w10],[w7,w0,w1,w10],[w7,w0,w3,w2,w19],[w22,w0,w1,w2,w19],[w11,w23,w0,w1,w2],[w11,w20,w0,w1,w2],[w11,w39,w0,w1,w2],[w11,w0,w1,w3,w2],[w11,w0,w1,w13],[w11,w0,w1,w13,w19],[w40,w0,w1,w2,w19],[w41,w0,w1,w2,w19],[w23,w0,w1,w2,w10],[w42,w0,w1,w2,w19],[w15,w20,w0,w2,w19],[w15,w0,w3,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 31) (nx := s5_x_3) (decHints s5_P 58 [11605784010239062802,14100940933880768661,5443488270341163795,6638424735978029115,320832979235]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w43,w0,w1,w2,w19],[w18,w0,w1,w2,w19],[w18,w0,w1,w2,w10],[w20,w0,w44,w1,w2],[w20,w0,w35,w2,w19],[w20,w0,w1,w2,w30],[w20,w0,w1,w2,w10],[w20,w0,w2,w38,w19],[w20,w1,w3,w2,w19],[w45,w0,w1,w2,w19],[w46,w0,w1,w2,w19],[w24,w0,w1,w2,w19],[w24,w0,w1,w2,w10],[w39,w0,w1,w2,w10],[w47,w0,w1,w2,w10],[w0,w48,w1,w2,w19],[w0,w49,w1,w2,w19],[w0,w50,w1,w2,w19],[w0,w35,w3,w2,w19],[w0,w51,w1,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 31) (nx := s5_x_3) (decHints s5_P 30 [2408073951482818684,801836455640642892,88880]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_2 : List (List Nat) := [[w0,w21,w1,w2,w19],[w0,w21,w1,w2,w10],[w0,w1,w3,w2,w10],[w0,w1,w2,w52,w19],[w0,w1,w2,w53,w19],[w0,w1,w2,w54,w19],[w0,w1,w2,w30],[w0,w3,w2,w38,w19],[w1,w3,w2,w13,w19],[w1,w3,w2,w19,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 31) (nx := s5_x_3) (decHints s5_P 29 [12727894929456628507,3524926731438858274,22760198]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ (s5_d_4_1 ++ s5_d_4_2))
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 (LevelN_append s5_l_4_1 s5_l_4_2))
def s5_x_4 := toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4 : 50 = s5_d_4.length := by decide +kernel
def s5_d_5 : List (List Nat) := [[w55,w0,w1,w2,w19],[w7,w0,w1,w2,w19],[w11,w0,w1,w2],[w20,w0,w1,w2,w19],[w0,w1,w3,w2,w19],[w0,w1,w2,w13,w19],[w0,w1,w2,w38,w19],[w0,w1,w2,w19,w36],[w0,w1,w2,w19,w56],[w0,w1,w2,w19,w10],[w0,w1,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 50) (nx := s5_x_4) (decHints s5_P 233 [1302106046895170003,1175443088287600929,47584685710598434,3161694993974753,1173697937288781979,12912298493790048892,3580611343013407861,14183713253598936091,14463804030321408769,18107764467070672443,13457074655494987827,23046107462613813,6710665887315923489,3608295553115499554,12691163601572031282,2418675108028748308,72358723793874194,2453650403485142976,1154260880773472492]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
theorem s5_n_5 : 11 = s5_d_5.length := rfl
def s5_d_6 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 11) (nx := s5_x_5) (decHints s5_P 26 [8503133315893777299,36318727445429008]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 8391460049216894068
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,4,5,6],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 4369 65535 s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 2239449085991198484
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,8,9,10,11,12],[0,1,3,5,6,7,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 511 7 9 18049651735527937 9223372036854775807 s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s7_d_3 : List (List Nat) := [[w20,w0,w2,w10],[w45,w1,w2,w19],[w0,w1,w2,w57],[w0,w3,w2,w10]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w58,w0,w1,w2,w19],[w0,w1,w2,w38,w19],[w0,w1,w2,w10]]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 8 [288768021]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 3 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 3) (nx := s7_x_4) (decHints s7_P 11 [3964006027242464]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 18235353140630191376
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,8,10,11,12,13,14,15],[0,1,2,3,5,6,7,9])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 255 8 8 72340172838076673 18446744073709551615 s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s8_d_3 : List (List Nat) := [[w59,w60,w1,w19],[w61,w1,w2,w19],[w42,w0,w2,w19],[w18,w0,w2,w19],[w24,w1,w2,w19],[w62,w0,w1,w19],[w47,w1,w2,w19],[w0,w1,w63,w19],[w0,w1,w16,w19],[w0,w1,w64,w19],[w0,w65,w2,w19],[w0,w66,w2,w19],[w0,w67,w2,w19],[w0,w2,w68,w19],[w1,w2,w69,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 15 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w5,w0,w1,w2,w19],[w70,w0,w1,w2,w19],[w59,w0,w1,w2,w19],[w11,w0,w1,w2,w19],[w60,w0,w1,w2,w19],[w71,w0,w1,w2,w19],[w72,w0,w1,w2,w19],[w73,w0,w1,w2,w19],[w0,w1,w74,w2,w19],[w0,w1,w2,w13,w19],[w0,w1,w2,w19,w36],[w0,w1,w2,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 15) (nx := s8_x_3) (decHints s8_P 22 [12694356530172563467,4421450742564]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 12 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 12) (nx := s8_x_4) (decHints s8_P 16 [10943853796618040288,16923]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 2094205781771558160
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (18374966859414961920,3,[0,1,2],true) := mkSlice (w := 8) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,8,10,11,12],[0,1,2,3,5,6,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 17600780175361 36028797018963967 s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_3 : List (List Nat) := [[w11,w0,w1,w2],[w1,w3,w2,w19]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 2 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [8451]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 76562361914229008
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[4,8],[0,1,2,3,5,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 16383 2 14 16385 268435455 s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2784]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 18303471124392115714
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,9,10,11,12,13,14,15],[0,2,3,4,5,6,7,8])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 8 8 72340172838076673 18446744073709551615 s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 143271931410186512
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_8 : SliceProp true s12_R s12_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_9 : SliceProp true s12_R s12_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_10 : SliceProp true s12_R s12_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_11 : SliceProp true s12_R s12_T (3689292520605548544,3,[0,2,3],true) := mkSlice (w := 16) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_12 : SliceProp true s12_R s12_T (1085086035472220160,3,[0,1,3],true) := mkSlice (w := 16) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,7,[0,2,3,4],false),(6148914691236517205,6,[1,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(1085102592571150095,5,[0,1,3,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,4,[0,1,2,3],true),(1229782938247303441,4,[2,3,4],false),(93823560602965,4,[1,2,3],false),(14355442858917939,4,[0,2,4],false),(56294136361779,4,[0,2,3],false),(361700864190383365,3,[1,3,4],false),(3689292520605548544,3,[0,2,3],true),(1085086035472220160,3,[0,1,3],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_12
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(0,[(1,0,1)]),(2,[(1,0,2)]),(0,[(1,0,1),(1,0,2)]),(0,[(1,0,1),(1,0,3)]),(0,[(1,0,1),(1,1,2)]),(1,[(1,1,2)]),(0,[(1,0,1),(2,1,2)]),(1,[(3,1,2)]),(2,[(3,0,2),(2,0,2)]),(0,[(1,0,1),(1,2,3)]),(0,[(3,2,3),(1,0,1)]),(3,[(3,2,3)]),(0,[(3,0,1)]),(2,[(3,0,2)]),(0,[(1,1,2),(3,0,1)]),(2,[(0,0,2)]),(0,[(1,2,3),(3,0,1)]),(0,[(3,2,3),(3,0,1)]),(0,[(1,0,2)]),(2,[(2,0,2)]),(0,[(3,2,3),(1,0,2)]),(2,[(3,0,3)]),(0,[(1,0,3)]),(2,[(1,0,3)]),(2,[(0,0,3)]),(0,[(1,1,2)]),(2,[(3,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(0,[(2,1,2)]),(2,[(0,2,3)]),(1,[(1,2,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(7,[(1,0,2)]),(7,[(1,0,1),(1,0,2)]),(7,[(3,0,2)]),(7,[(1,0,1)]),(7,[(3,0,1)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,2,3)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,8,16,18,19,20,21,22,23,24],[0,1,2,3,5,6,7,9,10,11,12,13,14,15,17,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 57 57 4194303 10 22 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[7,3,4,2,5,1,9,0,12,11,8,10,14,24,6,40],[18,47,26,34,41,58,38,44,45,60,69,13,31,57,33,64],[56,61,62,66,68,72,128,35,59,65,67,71,83,88,121,122],[15,17,20,22,23,39,42,46,63,70,74,75,76,77,82,87],[123,127,25,32,43,53,54,73,86,89,90,91,93,94,98,100],[103,106,108,109,118,120,126,129,130,133,137,27,29,30,55,78],[79,80,81,85,95,97,101,104,105,110,111,112,113,114,115,117],[125,131,132,134,135,136,16,19,84,92,96,99,102,107,116,119],[124,167,171,175,191,21,48,51,139,154,155,156,170,173,180,183],[188,189,28,36,37,49,50,52,138,140,141,142,143,144,145,146],[147,148,149,150,151,152,153,157,158,159,160,161,162,163,164,165],[166,168,169,172,174,176,177,178,179,181,182,184,185,186,187,190]]
def s12_d_2 : List (List Nat) := [[w75,w76,w77],[w78,w79,w0]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w80,w2,w76,w77],[w75,w81,w3,w82],[w75,w1,w83,w77],[w78,w84,w0,w1],[w78,w58,w43,w13],[w78,w42,w43,w2],[w78,w42,w38,w36],[w78,w85,w0,w86],[w78,w0,w87,w88],[w78,w13,w87,w36],[w78,w13,w38,w89],[w90,w91,w19,w82],[w79,w0,w19,w82],[w92,w0,w2,w93],[w94,w2,w19,w82],[w38,w76,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [740207404]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 16 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w95,w0,w1,w2,w19],[w96,w0,w38,w19,w82],[w96,w3,w2,w19,w82],[w97,w78,w40,w0,w1],[w98,w3,w38,w19,w82],[w80,w0,w2,w93,w77],[w75,w81,w0,w1,w82],[w78,w40,w1,w13,w36],[w78,w58,w1,w13,w36],[w78,w42,w1,w2,w36],[w78,w43,w1,w2,w13],[w78,w85,w0,w2,w19],[w78,w85,w0,w2,w36],[w78,w99,w0,w2,w19],[w78,w100,w1,w2,w19],[w78,w0,w1,w86,w88],[w78,w0,w2,w87,w36],[w78,w1,w86,w13,w36],[w78,w1,w2,w13,w89],[w78,w1,w2,w54,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 17 [14323643462282783979,14469723442910250183,15]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w78,w1,w13,w38,w36],[w101,w40,w0,w1,w82],[w101,w0,w38,w56,w82],[w101,w3,w2,w56,w82],[w101,w3,w38,w19,w82],[w102,w2,w93,w19,w77],[w90,w58,w0,w19,w82],[w90,w85,w0,w19,w82],[w90,w3,w2,w19,w82],[w103,w3,w2,w19,w82],[w40,w85,w0,w19,w82],[w40,w3,w38,w19,w82],[w81,w3,w38,w19,w82],[w84,w0,w1,w19,w82],[w91,w23,w2,w19,w82],[w91,w85,w2,w19,w82],[w91,w0,w38,w19,w82],[w104,w0,w38,w19,w82],[w23,w105,w2,w19,w82],[w23,w106,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 16 [12366890746763738333,429714427]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := [[w23,w85,w2,w19,w82],[w58,w85,w0,w19,w82],[w107,w1,w2,w19,w77],[w105,w0,w38,w19,w82],[w106,w0,w38,w19,w82],[w108,w0,w2,w19,w82],[w85,w24,w2,w19,w82],[w85,w47,w2,w19,w82],[w85,w0,w86,w19,w82],[w85,w0,w2,w19,w82],[w85,w0,w2,w19,w77],[w85,w0,w38,w19,w82],[w85,w3,w2,w19,w82],[w24,w3,w38,w19,w82],[w109,w3,w38,w19,w82],[w110,w3,w38,w19,w82],[w0,w111,w38,w19,w82],[w0,w112,w38,w19,w82],[w0,w2,w113,w93,w77],[w0,w114,w68,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 10 [11960522235192520921,237]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_3 : List (List Nat) := [[w0,w13,w93,w19,w77],[w0,w87,w19,w88,w82],[w0,w93,w19,w10,w77],[w0,w38,w115,w56,w82],[w116,w3,w38,w19,w82],[w117,w3,w38,w19,w82],[w1,w2,w76,w19,w77],[w1,w114,w69,w19,w82],[w1,w83,w38,w19,w77],[w1,w83,w19,w10,w77],[w118,w3,w2,w19,w82],[w119,w3,w2,w19,w82],[w112,w3,w2,w19,w82],[w3,w2,w19,w120,w82],[w3,w2,w19,w121,w82],[w3,w2,w115,w56,w82],[w3,w38,w19,w115,w82],[w3,w38,w19,w122,w82],[w3,w38,w19,w88,w82],[w2,w93,w76,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_3 : LevelN true s12_T 4 s12_d_4_3 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 14 [17491359500100955387,11992210100]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_4 : List (List Nat) := [[w13,w87,w19,w36,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_4 : LevelN true s12_T 4 s12_d_4_4 := levelStep_fast (nl := 16) (nx := s12_x_3) (decHints s12_P 1 [140]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := ((s12_d_4_0 ++ s12_d_4_1) ++ (s12_d_4_2 ++ (s12_d_4_3 ++ s12_d_4_4)))
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append (LevelN_append s12_l_4_0 s12_l_4_1) (LevelN_append s12_l_4_2 (LevelN_append s12_l_4_3 s12_l_4_4)))
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 81 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := [[w123,w40,w0,w1,w19,w82],[w124,w125,w0,w1,w2,w19],[w96,w0,w1,w2,w19,w82],[w97,w78,w0,w1,w2,w36],[w97,w40,w0,w1,w19,w82],[w126,w0,w1,w2,w19,w82],[w127,w0,w1,w2,w19,w82],[w98,w0,w1,w38,w19,w82],[w98,w1,w3,w2,w19,w82],[w78,w40,w0,w1,w2,w36],[w78,w0,w1,w86,w2,w36],[w78,w0,w1,w2,w36,w88],[w78,w1,w2,w13,w36],[w128,w0,w1,w2,w19,w82],[w101,w23,w1,w2,w19,w82],[w101,w58,w0,w1,w19,w82],[w101,w0,w1,w2,w36,w82],[w101,w0,w1,w2,w56,w82],[w101,w0,w1,w2,w10,w82],[w101,w0,w1,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 60 [3368428548752399404,4518450759929872562,12464740814385381328,70018068354495456,11137473223480639740,3707921970247249717,279017]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w101,w0,w1,w38,w19,w82],[w101,w1,w3,w2,w19,w82],[w129,w0,w1,w2,w19,w82],[w90,w0,w1,w2,w19,w82],[w103,w0,w1,w2,w19,w82],[w130,w0,w1,w2,w19,w82],[w130,w0,w1,w2,w19,w77],[w11,w0,w1,w114,w19,w82],[w131,w0,w1,w2,w19,w82],[w40,w58,w0,w1,w19,w82],[w40,w0,w1,w38,w19,w82],[w40,w0,w1,w19,w88,w82],[w40,w0,w1,w19,w82,w132],[w40,w1,w3,w2,w19,w82],[w40,w1,w13,w19,w36,w82],[w81,w23,w1,w2,w19,w82],[w81,w0,w1,w13,w19,w82],[w81,w0,w1,w13,w19,w77],[w81,w0,w1,w38,w19,w82],[w81,w1,w3,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 51 [3390585538039970475,2438751031299498743,15524258785151996147,15577743244337500018,9069703911522542786,235908367]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w91,w0,w1,w2,w19,w82],[w104,w0,w1,w2,w19,w82],[w133,w0,w1,w2,w19,w82],[w23,w1,w2,w19,w115,w82],[w58,w24,w0,w1,w19,w82],[w58,w109,w0,w1,w19,w82],[w58,w110,w0,w1,w19,w82],[w58,w0,w1,w19,w88,w82],[w105,w0,w1,w2,w19,w82],[w106,w0,w1,w2,w19,w82],[w85,w0,w1,w2,w19,w82],[w85,w0,w2,w13,w19,w82],[w85,w0,w2,w19,w36,w82],[w85,w0,w2,w19,w10,w82],[w85,w0,w2,w19,w88,w82],[w85,w0,w2,w19,w82],[w99,w0,w2,w19,w10,w82],[w99,w0,w2,w19,w82],[w99,w0,w2,w19,w77],[w71,w109,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 55 [13110860259477430052,17524060054750860023,17832899874291720082,1140240972059914113,4680681975626006452,14001642807683709487,4966700862363934361,0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := [[w134,w0,w1,w2,w19,w82],[w24,w135,w1,w2,w19,w82],[w24,w0,w1,w38,w19,w82],[w24,w1,w3,w2,w19,w82],[w24,w1,w2,w13,w19,w82],[w24,w1,w2,w19,w88,w82],[w24,w1,w13,w19,w10,w82],[w136,w0,w1,w2,w19,w82],[w109,w0,w1,w2,w19,w77],[w109,w0,w1,w38,w19,w82],[w109,w1,w3,w2,w19,w82],[w109,w1,w2,w13,w19,w82],[w110,w0,w1,w38,w19,w82],[w110,w1,w3,w2,w19,w82],[w100,w0,w1,w2,w19,w82],[w100,w0,w1,w2,w19,w77],[w100,w1,w2,w19,w10,w82],[w100,w1,w2,w19,w82],[w100,w1,w2,w19,w77],[w137,w0,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelN true s12_T 5 s12_d_5_3 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 39 [16354670382423285571,13615210841219866487,14190912412939973367,955300799435144223,1087652329]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := [[w138,w0,w1,w2,w19,w82],[w0,w139,w1,w2,w19,w77],[w0,w116,w1,w2,w19,w77],[w0,w116,w1,w38,w19,w82],[w0,w140,w1,w2,w19,w82],[w0,w117,w1,w38,w19,w82],[w0,w141,w1,w2,w19,w82],[w0,w142,w2,w19,w88,w82],[w0,w1,w143,w2,w19,w82],[w0,w1,w144,w2,w19,w82],[w0,w1,w111,w2,w19,w82],[w0,w1,w118,w2,w19,w82],[w0,w1,w119,w2,w19,w82],[w0,w1,w112,w2,w19,w82],[w0,w1,w145,w2,w19,w82],[w0,w1,w146,w2,w19,w82],[w0,w1,w74,w114,w19,w82],[w0,w1,w86,w19,w88,w82],[w0,w1,w147,w13,w19,w77],[w0,w1,w2,w114,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelN true s12_T 5 s12_d_5_4 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 26 [1437600402555865917,17455807155373826295,18243961084957773748,1139846384]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := [[w0,w1,w2,w148,w19,w82],[w0,w1,w2,w148,w19,w77],[w0,w1,w2,w149,w19,w77],[w0,w1,w2,w83,w19,w77],[w0,w1,w2,w150,w19,w132],[w0,w1,w2,w19,w115,w151],[w0,w1,w2,w19,w152,w82],[w0,w1,w2,w19,w153,w82],[w0,w1,w2,w19,w154,w82],[w0,w1,w2,w19,w155,w82],[w0,w1,w2,w19,w156,w82],[w0,w1,w2,w19,w120,w82],[w0,w1,w2,w19,w121,w82],[w0,w1,w2,w19,w157,w151],[w0,w1,w2,w19,w158,w82],[w0,w1,w2,w19,w159,w82],[w0,w1,w2,w115,w36,w82],[w0,w1,w2,w115,w56,w82],[w0,w1,w2,w115,w77],[w0,w1,w38,w19,w115,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelN true s12_T 5 s12_d_5_5 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 35 [17371781530936621124,4554570921675210705,16281414535564730871,2839673375]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := [[w0,w1,w38,w19,w122,w82],[w0,w1,w38,w19,w88,w82],[w0,w2,w87,w19,w36,w82],[w0,w2,w160,w19,w77],[w0,w2,w93,w19,w77],[w116,w1,w3,w2,w19,w82],[w116,w1,w2,w19,w36,w82],[w117,w1,w3,w2,w19,w82],[w1,w3,w2,w19,w115,w82],[w1,w3,w2,w19,w122,w82],[w1,w3,w2,w19,w88,w82],[w1,w86,w13,w19,w36,w82],[w1,w2,w161,w19,w77],[w1,w2,w83,w19,w77],[w1,w13,w19,w10,w82,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelN true s12_T 5 s12_d_5_6 := levelStep_fast (nl := 81) (nx := s12_x_4) (decHints s12_P 66 [17435529797717653567,2458508412226312479,5736195253417772095,15495622668664674692,2266434447894163507,2275434245490936189,6048932495890521976,36794821352837368]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := ((s12_d_5_0 ++ (s12_d_5_1 ++ s12_d_5_2)) ++ ((s12_d_5_3 ++ s12_d_5_4) ++ (s12_d_5_5 ++ s12_d_5_6)))
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append s12_l_5_0 (LevelN_append s12_l_5_1 s12_l_5_2)) (LevelN_append (LevelN_append s12_l_5_3 s12_l_5_4) (LevelN_append s12_l_5_5 s12_l_5_6)))
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 135 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := [[w163,w0,w1,w2,w19,w77],[w123,w78,w0,w1,w2,w19],[w123,w0,w1,w2,w19,w36,w82],[w123,w0,w1,w2,w19,w77],[w164,w0,w1,w2,w19,w82],[w165,w0,w1,w2,w19,w36,w82],[w165,w0,w1,w2,w19,w82],[w124,w0,w1,w2,w19,w10,w82],[w124,w0,w1,w2,w19,w82],[w125,w0,w1,w2,w19,w10,w82],[w97,w0,w1,w2,w19,w36,w82],[w70,w135,w0,w1,w2,w19,w82],[w70,w0,w1,w13,w19,w82],[w98,w0,w1,w2,w19,w82],[w78,w60,w0,w1,w2,w19],[w78,w0,w1,w166,w2,w19],[w78,w0,w1,w2,w167,w19],[w78,w0,w1,w2,w13,w19],[w78,w0,w1,w2,w19,w132],[w78,w0,w1,w2,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 135) (nx := s12_x_5) (decHints s12_P 411 [17993152253644822004,3117252372228293764,3655149533990100482,6079611423403811371,198518960687231583,11187823989571769588,4749383487108433999,6059392590800888964,290838641741337614,5782660749189202105,1032504400272782643,4630994559437456436,3563639596316470082,11189265744329249555,7787205005646383179,2035434965493346795,12758904723128127665,12804631750614155441,3842538823048565073,5480330905404971787,13267043760348007947,3133150785997830658,3108312637935461107,2500108171255198255,3612703454543243278,12838370705056934811,1038759652227435298,2441008948741622562,3099235071850905632,15752933824575549872,1953209502627117529,2190122023863460115,5755683013495253610,14559628388180296640,4369551336840930243,605248355388]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w78,w0,w1,w2,w77],[w101,w0,w1,w2,w19,w82],[w101,w0,w1,w2,w19,w82,w132],[w40,w0,w1,w2,w19,w36,w82],[w40,w0,w1,w2,w19,w82],[w168,w0,w1,w2,w19,w10,w82],[w168,w0,w1,w2,w19,w77],[w81,w0,w1,w2,w19,w82],[w81,w0,w1,w2,w19,w77],[w60,w0,w1,w2,w19,w77],[w60,w0,w1,w19,w10,w82],[w24,w0,w1,w2,w19,w10,w82],[w24,w0,w1,w2,w19,w82],[w135,w0,w1,w2,w19,w10,w82],[w135,w0,w1,w2,w19,w77],[w109,w0,w1,w2,w19,w82],[w109,w0,w1,w2,w19,w82,w132],[w110,w0,w1,w2,w19,w82],[w110,w0,w1,w2,w19,w82,w77],[w110,w0,w1,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 135) (nx := s12_x_5) (decHints s12_P 435 [289459655922301410,4937744424909825696,4025170195105541976,3400546555130037026,13824575377118392532,1221684047706259700,2239224359429416116,17685483125100430032,17457116904407881570,17874735192699993584,3713234939270795136,4801507913501905700,2454855482318402179,2541287135761338245,18320630027741528370,15584786271691798545,9458864541959051274,3423332970443802674,11653216681182408067,9531930713067782447,9308674899865432367,3679492688840812667,3387539618112959985,15352580983043371280,6314880586036336052,6602824903195448627,4970038141017348925,6854240378803436335,4044337100011874591,2478762131687879307,17533117475686119236,846783335619591223,4539651493183370480,8092835451964245253,4086262556095661809,288383758243942414,3684191382880109044,11599600988369052754,17294711745475866506,1098949277164030880,14721274]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_2 : List (List Nat) := [[w0,w116,w1,w2,w19,w82],[w0,w117,w1,w2,w19,w82],[w0,w1,w86,w2,w19,w36,w82],[w0,w1,w169,w2,w19,w77],[w0,w1,w147,w2,w19,w77],[w0,w1,w2,w167,w19,w82],[w0,w1,w2,w114,w19,w82],[w0,w1,w2,w13,w19,w10,w82],[w0,w1,w2,w13,w19,w88,w82],[w0,w1,w2,w13,w19,w82,w132],[w0,w1,w2,w13,w19,w82,w170],[w0,w1,w2,w13,w19,w82,w77],[w0,w1,w2,w13,w19,w77],[w0,w1,w2,w19,w115,w82],[w0,w1,w2,w19,w171,w82],[w0,w1,w2,w19,w122,w82],[w0,w1,w2,w19,w172,w82],[w0,w1,w2,w19,w36,w88,w82],[w0,w1,w2,w19,w36,w82,w132],[w0,w1,w2,w19,w36,w82,w173]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_2 : LevelN true s12_T 6 s12_d_6_2 := levelStep_fast (nl := 135) (nx := s12_x_5) (decHints s12_P 437 [17817370832139157265,3510080032881445782,1228725139565139013,17801463452780245135,2669257248873057190,6193911501766980164,2337299920783129983,17465522496861527840,3643679565050161717,17793916720077999746,1128421056059558136,3767455670323806091,13277887757621078287,7451036280253449858,3797715546620513058,5827765992904397618,13182641349501001812,5842644086539038015,1968269934921326687,3508506244291444021,2594280253627173829,802839278403997928,1044976458994487108,10207648856934980379,12804615545972005632,2240804705264365361,9170443080222582260,2103029840880434970,13007790570814509838,5827767017305898809,9458553620101226576,1301038987527381634,13050118584084574863,5842892164659525621,16168560549589750611,5698872629274891344,10038772656274681623,16019165283339280611,18162789564884304050,634283110450263]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_3 : List (List Nat) := [[w0,w1,w2,w19,w157,w10,w82],[w0,w1,w2,w19,w174,w82],[w0,w1,w2,w19,w10,w88,w82],[w0,w1,w2,w19,w10,w82,w162],[w0,w1,w2,w19,w10,w82,w132],[w0,w1,w2,w19,w10,w82,w151],[w0,w1,w2,w19,w88,w82],[w0,w1,w2,w19,w82,w175],[w0,w1,w2,w19,w82,w176],[w0,w1,w2,w19,w82,w170],[w0,w1,w2,w19,w82,w173],[w0,w1,w2,w19,w82,w151],[w0,w1,w2,w19,w162,w77],[w0,w1,w2,w19,w132,w77],[w0,w1,w2,w19,w77,w173],[w0,w1,w2,w19,w77,w151],[w0,w1,w13,w19,w10,w82],[w0,w2,w160,w19,w82],[w1,w2,w161,w19,w82],[w1,w2,w13,w19,w36,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_3 : LevelN true s12_T 6 s12_d_6_3 := levelStep_fast (nl := 135) (nx := s12_x_5) (decHints s12_P 463 [8169618032879080948,10444443553098503798,11877595446586175970,306408554842095151,12546847293887873267,4103414086782079295,2807927282412116827,9008324257619871735,11035017671149816621,1374045692948182341,1227531388131259411,16255539720640349444,17092339554747487552,4630992650613295377,4613948007295173380,4630968435554621760,5061857227444380672,9385300912982562879,2342031116422825092,3477905104455357522,10611964191474713412,1308652661871952905,1306342154653938708,10020017176375989299,4612821008788007316,17614691177851360320,5202770912281794963,15294522597283940366,5833669298759997142,5983930070531946831,1157706695629157715,16240281394944016398,16300202578835202342,2188996121838313744,2764997011452072418,6192760766819360014,1382940106121282033,2409786345456979]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_4 : List (List Nat) := [[w1,w2,w13,w19,w82,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_4 : LevelN true s12_T 6 s12_d_6_4 := levelStep_fast (nl := 135) (nx := s12_x_5) (decHints s12_P 31 [5716484871124126527,1302115474347196553,1426589729]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := ((s12_d_6_0 ++ s12_d_6_1) ++ (s12_d_6_2 ++ (s12_d_6_3 ++ s12_d_6_4)))
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append (LevelN_append s12_l_6_0 s12_l_6_1) (LevelN_append s12_l_6_2 (LevelN_append s12_l_6_3 s12_l_6_4)))
def s12_x_6 := toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6 : 81 = s12_d_6.length := by decide +kernel
def s12_d_7 : List (List Nat) := [[w123,w0,w1,w2,w19,w82],[w70,w0,w1,w2,w19,w82],[w78,w0,w1,w2,w19],[w78,w0,w1,w2,w19,w82],[w168,w0,w1,w2,w19,w82],[w60,w0,w1,w2,w19,w82],[w135,w0,w1,w2,w19,w82],[w0,w1,w169,w2,w19,w82],[w0,w1,w2,w13,w19,w82],[w0,w1,w2,w19,w36,w82],[w0,w1,w2,w19,w10,w82],[w0,w1,w2,w19,w82,w162],[w0,w1,w2,w19,w82,w132],[w0,w1,w2,w19,w82,w77],[w0,w1,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 81) (nx := s12_x_6) (decHints s12_P 938 [2076565495391383889,1373068123927615246,135509107859590577,1016917492262088924,4767026276447513814,5827994305321182443,16226784154201346417,15040857110434895088,13261726723021148587,12151242919358044608,2585943668918641597,17558457490853994528,1139592951326573344,11945175748971541261,2316298142275034204,5701881544950883598,5622181314509737505,7647677320044359731,11700600382575306406,2498125667340772130,16285669423448007139,3664560590025814608,16167923629447901938,1036142524408848400,1273695225061191265,1519135987708596514,17379688204060790551,2369267173008924931,1085805464762388309,4283191213189434903,17870386761651258296,1019545406134880464,4549516393210388775,1032096541974924833,16313082641500563003,140705102639986865,4544155186244878562,2440966460421772569,16244890142406439198,1377558198891897185,16223057814888519967,7949070293492953633,6854248123025659217,14356081515882922254,4254840670876053696,14047024450496117516,6226539112504863,3584531829506634507,17302948565843332896,16509164879177326449,4259933922997412850,8336694095111724060,12809277211001166876,14199607668199514883,5826589125724483359,1095766695718740750,13500590722525288390,16375353622054842138,17497992330472281521,13524856094150581216,8843868426439733675,16362109316393253819,4557133968879729938,14218581920089656612,4261903531249708636,14104363348598181068,9225426768330114092,2252083780420340255,4827899215984197963,990141068609799695,5405233251404945115,17374699010703500354,13176245743620305379,2141871582935663652,2252892801812705597,3401550615778751053,12011218313517548277,13976018890048696816,17673830576691293364,16387343863089602450,7730330571597629985,15128789556389132660,4576022001975373492,13406708335906016829,18210340052808808118,12628035510471877584,12013948176306957163,9435823245693674347,134963]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
theorem s12_n_7 : 15 = s12_d_7.length := rfl
def s12_d_8 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s12_l_8 : LevelN true s12_T 8 s12_d_8 := levelStep_fast (nl := 15) (nx := s12_x_7) (decHints s12_P 30 [14210418507848111079,13025443647110765913,994929440091194063]) s12_cfg s12_l_7 s12_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T : Nat := 18231975389369269508
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,8,10,11,12,13,14,15],[0,1,3,4,5,6,7,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 72340172838076673 18446744073709551615 s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,1,2,4,5,6,7,8,9,10,11,12,13,14,15]]
def s13_d_3 : List (List Nat) := [[w22,w0,w1,w19],[w41,w0,w1,w19],[w23,w20,w2,w19],[w177,w1,w2,w19],[w46,w1,w2,w19],[w178,w0,w2,w19],[w179,w1,w2,w19],[w0,w180,w2,w19],[w0,w1,w16,w19],[w0,w1,w64,w19],[w0,w1,w27,w19],[w0,w1,w181,w19],[w0,w65,w2,w19],[w0,w66,w2,w19],[w1,w182,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 15 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w5,w0,w1,w2,w19],[w55,w0,w1,w2,w19],[w23,w0,w1,w2,w19],[w15,w0,w1,w2,w19],[w20,w0,w1,w2,w19],[w71,w0,w1,w2,w19],[w39,w0,w1,w2,w19],[w73,w0,w1,w2,w19],[w0,w35,w1,w2,w19],[w0,w1,w3,w2,w19],[w0,w1,w2,w19,w36],[w0,w1,w2,w19,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 15) (nx := s13_x_3) (decHints s13_P 22 [12685244198707828779,3321922329412]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 12 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 12) (nx := s13_x_4) (decHints s13_P 18 [10655624519955272103,31474459]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 5931894172722287186
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,4,6],[0,2,3,5,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 3 5 1057 32767 s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [480]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3532001901837299972
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,8,12,13],[0,1,3,4,5,6,7,9,10,11,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 2 2 4095 4 12 68736258049 281474976710655 s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s15_d_3 : List (List Nat) := [[w55,w15,w0,w2],[w41,w0,w1,w19],[w46,w1,w2,w19],[w0,w1,w181,w19],[w1,w182,w2,w19]]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 5 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w55,w0,w1,w2,w19],[w15,w0,w1,w2,w19],[w0,w35,w1,w2,w19],[w0,w1,w2,w19,w56]]
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 5) (nx := s15_x_3) (decHints s15_P 10 [211528517154]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 4 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 4) (nx := s15_x_4) (decHints s15_P 13 [16227124895545299936,1]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 6868657189084618578
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,4,6,8,9,10,11,12,14],[0,2,3,5,7,13,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 127 9 7 72624976668147841 9223372036854775807 s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 5642533481369980494
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,6],[0,4,5,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 4 4 4369 65535 s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 5638592771565571648
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[6,9,10,11,14],[0,1,2,3,4,5,7,8,12,13,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 2 2 2047 5 11 17600780175361 36028797018963967 s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,3]]
def s18_d_3 : List (List Nat) := [[w11,w0,w1,w2],[w20,w0,w2,w19]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 4 [8496]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 14844653833208122882
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,3,[1,2,3],true) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,3,[1,2,3],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,9,10,11,14,15],[0,2,3,4,5,6,7,8,12,13])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 3602089171054571780
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s20_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_10 : SliceProp true s20_R s20_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_11 : SliceProp true s20_R s20_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_12 : SliceProp true s20_R s20_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_13 : SliceProp true s20_R s20_T (1085086035472220160,3,[0,1,3],true) := mkSlice (w := 16) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,7,[0,1,3,4],false),(71777214294589695,6,[0,1,2,4],false),(281470681808895,6,[0,1,2,3],false),(6148914691236517205,5,[1,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(18446462603027742720,4,[0,1,2,3],true),(361700864190383365,4,[1,3,4],false),(93823560602965,4,[1,2,3],false),(4222189076152335,4,[0,1,4],false),(16557098929935,4,[0,1,3],false),(5787213827046133840,3,[1,3,4],false),(11574427654092267680,3,[1,3,4],false),(12297641735351828480,3,[1,2,3],false),(1085086035472220160,3,[0,1,3],true)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_13
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(1,[(0,0,1)]),(7,[(2,0,1)]),(0,[(1,2,3),(0,0,1)]),(1,[(3,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(1,2,3),(1,0,1)]),(4,[(3,2,3)]),(0,[(3,2,3),(1,0,1)]),(6,[(1,1,2)]),(1,[(3,0,1),(2,0,1)]),(0,[(3,0,1)]),(0,[(1,2,3),(3,0,1)]),(0,[(3,2,3),(3,0,1)]),(0,[(1,0,2)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(0,[(1,1,2)]),(2,[(1,1,3)]),(0,[(2,1,2),(1,1,2)]),(1,[(3,1,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(0,[(2,1,2)]),(2,[(2,1,3)]),(0,[(2,1,2),(1,2,3)]),(2,[(3,1,3),(2,1,3)]),(2,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,1,4)]),(2,[(3,1,3)]),(1,[(0,0,3)]),(0,[(1,2,3),(3,0,4)]),(1,[(3,0,3)]),(7,[(2,1,2)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,2,3)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,8,12,13,16,18,19,20,21,22,23,24,28,29],[0,1,3,4,5,6,7,9,10,11,14,15,17,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 55 55 262143 14 18 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,3,2,5,4,7,12,6,0,8,10,11,13,35,40,37],[15,33,19,36,22,17,20,46,38,9,14,41,55,56,62,32],[39,66,47,94,58,31,43,57,59,61,63,64,65,67,85,92],[44,45,60,72,79,86,89,97,101,111,132,133,53,68,69,75],[76,77,78,80,81,82,83,84,87,90,96,99,105,127,24,48],[54,70,71,73,74,88,93,95,104,106,107,108,110,120,126,130],[134,135,145,155,18,30,42,91,98,100,102,103,112,113,114,115],[116,118,119,122,125,128,129,131,136,156,16,21,25,50,109,117],[121,123,124,137,139,140,141,143,150,151,153,154,157,180,185,187],[189,190,201,202,26,27,29,34,51,52,138,142,144,146,147,148],[149,152,166,167,168,176,186,191,194,195,207,208,209,23,28,49],[158,159,160,161,162,163,164,165,169,170,171,172,173,174,175,177],[178,179,181,182,183,184,188,192,193,196,197,198,199,200,203,204],[205,206,210]]
def s20_d_2 : List (List Nat) := [[w183,w184,w77]]
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w55,w185,w186,w77],[w55,w187,w0,w2],[w55,w188,w2,w77],[w189,w1,w19,w77],[w190,w191,w0,w2],[w190,w0,w1,w148],[w190,w0,w1,w192],[w190,w1,w186,w2],[w0,w184,w192,w77],[w0,w193,w192,w77],[w1,w194,w2,w77],[w1,w195,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 1 [28]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 12 = s20_d_3.length := rfl
def s20_d_4_0 : List (List Nat) := [[w196,w55,w197,w0,w2],[w198,w55,w197,w0,w2],[w5,w22,w1,w19,w77],[w5,w1,w148,w19,w77],[w199,w0,w1,w192,w77],[w199,w1,w186,w2,w77],[w200,w0,w201,w2,w77],[w200,w0,w1,w2,w77],[w55,w59,w197,w2,w82],[w55,w59,w197,w2,w77],[w55,w59,w202,w2,w77],[w55,w203,w0,w1,w77],[w55,w22,w0,w1,w77],[w55,w204,w0,w1,w77],[w55,w205,w202,w2,w77],[w55,w205,w1,w2,w77],[w55,w185,w0,w202,w77],[w55,w197,w0,w202,w2],[w55,w197,w2,w13,w82],[w55,w197,w2,w13,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 6 [1978937183532]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_1 : List (List Nat) := [[w55,w206,w0,w2,w77],[w55,w207,w1,w2,w77],[w55,w208,w1,w2,w77],[w55,w0,w202,w2,w209],[w55,w0,w202,w2,w210],[w55,w0,w202,w192,w77],[w55,w0,w201,w2,w77],[w55,w0,w211,w2,w77],[w55,w0,w1,w212,w77],[w55,w0,w1,w213,w77],[w55,w0,w1,w148,w77],[w55,w0,w1,w27,w77],[w55,w0,w1,w192,w77],[w55,w0,w214,w2,w77],[w55,w202,w186,w2,w77],[w55,w202,w2,w13,w77],[w55,w1,w186,w2,w77],[w215,w0,w1,w2,w77],[w215,w0,w214,w2,w77],[w216,w59,w1,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 2 [7212]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_2 : List (List Nat) := [[w217,w0,w1,w192,w77],[w75,w197,w0,w2,w82],[w78,w204,w0,w1,w19],[w78,w0,w1,w218,w19],[w78,w0,w1,w192,w19],[w78,w0,w1,w192,w77],[w219,w0,w1,w2,w220],[w183,w1,w192,w19,w77],[w189,w221,w1,w19,w82],[w189,w1,w19,w82],[w59,w7,w197,w19,w82],[w59,w7,w202,w19,w82],[w59,w1,w19,w222,w82],[w59,w1,w220,w10,w82],[w223,w1,w2,w19,w77],[w22,w224,w0,w19,w82],[w22,w39,w1,w19,w77],[w22,w0,w35,w1,w77],[w22,w180,w1,w19,w82],[w22,w225,w1,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 13 [6601339058383642620,10258536]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_3 : List (List Nat) := [[w22,w1,w19,w226,w82],[w22,w1,w19,w227,w82],[w204,w0,w35,w1,w77],[w205,w35,w1,w2,w77],[w205,w1,w2,w19,w228],[w205,w1,w192,w19,w77],[w185,w1,w186,w19,w82],[w185,w1,w186,w19,w77],[w197,w229,w0,w2,w82],[w197,w229,w0,w2,w77],[w197,w13,w38,w19,w82],[w187,w0,w1,w2,w19],[w110,w1,w27,w19,w77],[w207,w35,w1,w2,w77],[w230,w1,w2,w19,w82],[w221,w1,w2,w19,w77],[w39,w1,w148,w19,w77],[w191,w0,w35,w2,w77],[w231,w1,w2,w19,w82],[w208,w35,w1,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_3 : LevelN true s20_T 4 s20_d_4_3 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 10 [14324198629605234102,173]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_4 : List (List Nat) := [[w0,w35,w225,w2,w77],[w0,w35,w201,w2,w77],[w0,w35,w1,w212,w77],[w0,w35,w1,w148,w77],[w0,w35,w1,w27,w77],[w0,w35,w1,w192,w77],[w0,w35,w214,w2,w77],[w0,w35,w112,w2,w77],[w0,w232,w1,w2,w77],[w0,w1,w27,w19,w233],[w0,w1,w27,w19,w228],[w0,w1,w113,w192,w77],[w0,w1,w218,w19,w77],[w0,w1,w192,w19,w228],[w0,w1,w234,w19,w77],[w0,w1,w235,w19,w77],[w35,w1,w186,w2,w77],[w202,w13,w38,w19,w82],[w1,w188,w2,w19,w82],[w1,w236,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_4 : LevelN true s20_T 4 s20_d_4_4 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 7 [119244497677181]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4_5 : List (List Nat) := [[w1,w186,w192,w19,w77],[w1,w3,w27,w19,w77],[w1,w192,w237,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_5 : LevelN true s20_T 4 s20_d_4_5 := levelStep_fast (nl := 12) (nx := s20_x_3) (decHints s20_P 1 [156]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_d_4 : List (List Nat) := ((s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2)) ++ (s20_d_4_3 ++ (s20_d_4_4 ++ s20_d_4_5)))
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2)) (LevelN_append s20_l_4_3 (LevelN_append s20_l_4_4 s20_l_4_5)))
def s20_x_4 := toC16 s20_d_4
set_option maxHeartbeats 0 in
theorem s20_n_4 : 103 = s20_d_4.length := by decide +kernel
def s20_d_5_0 : List (List Nat) := [[w238,w55,w0,w1,w2,w77],[w196,w55,w0,w1,w2,w77],[w196,w219,w0,w1,w2,w19],[w196,w197,w0,w1,w2,w19],[w239,w55,w0,w1,w2,w77],[w239,w22,w1,w19,w82],[w198,w55,w0,w1,w2,w77],[w198,w219,w0,w1,w2,w19],[w198,w197,w0,w1,w2,w19],[w240,w55,w0,w1,w2,w82],[w241,w46,w1,w2,w19,w82],[w242,w55,w0,w1,w2,w77],[w242,w243,w1,w2,w19,w82],[w244,w55,w0,w1,w2,w77],[w244,w48,w1,w2,w19,w82],[w5,w22,w1,w19,w82],[w200,w0,w1,w2,w19,w82],[w55,w203,w0,w1,w19,w82],[w55,w22,w0,w1,w19,w82],[w55,w23,w0,w1,w2,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 65 [12869897475487382605,13962200287931384760,7684345221370313331,17492662499638641243,70299452129147827,13602951435191482891,34671206918143013]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_1 : List (List Nat) := [[w55,w197,w0,w1,w2,w82],[w55,w197,w0,w1,w2,w77],[w55,w197,w0,w2,w82],[w55,w197,w0,w2,w82,w77],[w55,w197,w0,w2,w77],[w55,w20,w0,w1,w2,w77],[w55,w110,w0,w1,w2,w77],[w55,w39,w0,w1,w2,w77],[w55,w243,w0,w1,w2,w77],[w55,w245,w0,w1,w2,w77],[w55,w0,w48,w1,w2,w77],[w55,w0,w202,w1,w2,w77],[w55,w0,w202,w2,w82,w77],[w55,w0,w202,w2,w77],[w55,w0,w1,w3,w2,w77],[w55,w0,w1,w2,w220,w82],[w55,w0,w1,w2,w209,w77],[w55,w0,w1,w2,w30,w82],[w55,w0,w1,w2,w227,w82],[w55,w0,w1,w2,w82,w210]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 64 [5412356206204481611,9366131712258668111,10055725097967111164,174683456348936479,10204485020085399484,1094651610549518379,11219232855819350494,12864656523224885293,2]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_2 : List (List Nat) := [[w55,w0,w1,w2,w246,w77],[w55,w0,w1,w2,w162,w77],[w55,w0,w1,w2,w247,w77],[w55,w0,w1,w2,w77,w173],[w55,w0,w1,w2,w77,w210],[w55,w0,w1,w213,w19,w82],[w55,w0,w1,w27,w19,w82],[w215,w0,w1,w2,w19,w82],[w248,w0,w1,w2,w19,w82],[w216,w59,w1,w2,w19,w82],[w216,w0,w1,w2,w56,w82],[w216,w0,w1,w2,w77],[w78,w22,w0,w1,w19],[w249,w0,w1,w2,w19,w82],[w219,w59,w1,w2,w19,w82],[w219,w0,w1,w2,w56,w82],[w219,w0,w1,w2,w77],[w219,w1,w2,w13,w19,w82],[w59,w43,w1,w2,w19,w82],[w59,w197,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 67 [17730429907524473525,13902905760916675920,2308249463503376651,11194653841321004130,9346561527326153563,9947196369231634912,264314773]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_3 : List (List Nat) := [[w59,w51,w1,w2,w19,w82],[w59,w202,w1,w2,w19,w82],[w59,w1,w2,w19,w220,w82],[w59,w1,w2,w19,w30,w82],[w7,w197,w0,w2,w19,w82],[w7,w0,w202,w2,w19,w82],[w22,w15,w0,w1,w19,w82],[w22,w39,w1,w19,w82],[w22,w0,w35,w1,w19,w82],[w22,w0,w1,w250,w19,w82],[w22,w0,w1,w19,w222,w82],[w22,w0,w1,w19,w56,w82],[w22,w0,w1,w19,w77],[w251,w0,w1,w19,w56,w82],[w204,w0,w1,w19,w56,w82],[w204,w0,w1,w19,w82],[w204,w0,w1,w19,w77],[w23,w20,w1,w2,w19,w77],[w23,w51,w1,w2,w19,w82],[w23,w1,w2,w19,w30,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 87 [3450313161168587689,8393645455377021568,8448547094564140470,1438256268155022710,5121427614647826036,15077883105545904207,7042736645646693986,5711395340110853199,6657]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_4 : List (List Nat) := [[w23,w1,w2,w19,w77,w173],[w205,w202,w1,w2,w19,w82],[w205,w202,w1,w2,w19,w77],[w205,w1,w2,w19,w77],[w185,w0,w202,w1,w19,w82],[w252,w0,w51,w1,w19,w82],[w15,w0,w225,w2,w19,w82],[w15,w0,w1,w27,w19,w82],[w15,w0,w253,w2,w19,w82],[w254,w0,w1,w2,w19,w82],[w197,w0,w202,w1,w2,w19],[w197,w0,w1,w2,w209,w77],[w197,w0,w2,w38,w19,w82],[w197,w1,w2,w13,w19,w82],[w206,w0,w1,w2,w19,w77],[w110,w39,w1,w2,w19,w77],[w207,w1,w2,w19,w56,w82],[w207,w1,w2,w19,w77],[w221,w1,w2,w19,w82],[w255,w0,w1,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 69 [2243626542320341087,1032203190352045043,4154983842125575743,3151403579164676463,2275436404094768120,12835192900186861656,17830765994394140513,5859137681155]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_5 : List (List Nat) := [[w39,w1,w3,w2,w19,w77],[w191,w0,w1,w2,w19,w77],[w179,w1,w2,w19,w89,w82],[w208,w1,w2,w19,w56,w82],[w208,w1,w2,w19,w77],[w0,w35,w225,w2,w19,w82],[w0,w35,w1,w27,w19,w82],[w0,w35,w253,w2,w19,w82],[w0,w232,w1,w2,w19,w82],[w0,w51,w1,w218,w19,w82],[w0,w256,w1,w2,w19,w82],[w0,w225,w1,w2,w19,w77],[w0,w202,w1,w2,w19,w247],[w0,w202,w1,w2,w19,w210],[w0,w202,w1,w192,w19,w82],[w0,w202,w1,w192,w19,w77],[w0,w202,w2,w38,w19,w82],[w0,w201,w1,w2,w19,w77],[w0,w201,w2,w19,w77],[w0,w211,w1,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_5 : LevelN true s20_T 5 s20_d_5_5 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 76 [6245155668129739823,1204202113641542959,1774478835028799354,13127777557850866928,9436289757939053299,6376112999959073327,3847596973359349846,17656739429549396979,160]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_6 : List (List Nat) := [[w0,w1,w214,w2,w19,w77],[w0,w1,w253,w2,w19,w77],[w0,w1,w257,w2,w19,w82],[w0,w1,w258,w2,w19,w77],[w0,w1,w112,w2,w19,w77],[w0,w1,w2,w19,w220,w247],[w0,w1,w2,w19,w220,w210],[w0,w1,w2,w19,w259,w82],[w0,w1,w2,w19,w260,w82],[w0,w1,w2,w19,w261,w82],[w0,w1,w2,w19,w262,w82],[w0,w1,w2,w226,w56,w82],[w0,w1,w2,w226,w77],[w0,w1,w2,w220,w10,w82],[w0,w1,w2,w220,w77],[w0,w1,w2,w263,w56,w82],[w0,w1,w2,w263,w77],[w0,w1,w212,w19,w77],[w0,w1,w148,w19,w77],[w0,w1,w27,w19,w56,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_6 : LevelN true s20_T 5 s20_d_5_6 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 73 [5715152610208643919,15928620210063614109,4378892148370640944,9224271582162071296,5707000080746173215,14277807663448699128,7263829227113]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5_7 : List (List Nat) := [[w0,w1,w27,w19,w77],[w0,w1,w218,w19,w82],[w0,w1,w192,w19,w82],[w0,w1,w192,w19,w82,w77],[w0,w1,w192,w19,w77],[w0,w214,w2,w19,w77],[w180,w1,w3,w2,w19,w82],[w225,w1,w3,w2,w19,w82],[w202,w1,w186,w2,w19,w82],[w202,w1,w186,w2,w19,w77],[w202,w1,w2,w13,w19,w82],[w1,w186,w2,w19,w77],[w1,w3,w2,w19,w226,w82],[w1,w3,w2,w19,w227,w82],[w1,w3,w27,w19,w82],[w1,w2,w13,w19,w220,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_7 : LevelN true s20_T 5 s20_d_5_7 := levelStep_fast (nl := 103) (nx := s20_x_4) (decHints s20_P 78 [15658771767139196479,12309168389869319514,5760932267491860348,16352605164838834426,2467708943627669334,4576489986828473151,7420090000303056120,17769909132384730703,2265512308884371011,90563581]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_d_5 : List (List Nat) := (((s20_d_5_0 ++ s20_d_5_1) ++ (s20_d_5_2 ++ s20_d_5_3)) ++ ((s20_d_5_4 ++ s20_d_5_5) ++ (s20_d_5_6 ++ s20_d_5_7)))
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append (LevelN_append s20_l_5_0 s20_l_5_1) (LevelN_append s20_l_5_2 s20_l_5_3)) (LevelN_append (LevelN_append s20_l_5_4 s20_l_5_5) (LevelN_append s20_l_5_6 s20_l_5_7)))
def s20_x_5 := toC16 s20_d_5
set_option maxHeartbeats 0 in
theorem s20_n_5 : 156 = s20_d_5.length := by decide +kernel
def s20_d_6_0 : List (List Nat) := [[w238,w0,w1,w2,w19,w77],[w196,w55,w0,w1,w2,w19,w82],[w196,w0,w1,w2,w19,w82],[w196,w0,w1,w2,w19,w77],[w239,w55,w0,w1,w2,w19,w82],[w239,w0,w1,w2,w19,w56,w82],[w239,w0,w1,w2,w19,w77],[w239,w1,w3,w2,w19,w82],[w198,w55,w0,w1,w2,w19,w82],[w198,w0,w1,w2,w19,w220,w82],[w198,w0,w1,w2,w19,w56,w82],[w198,w0,w1,w2,w19,w247],[w198,w0,w1,w2,w19,w77],[w264,w0,w1,w2,w19,w82],[w165,w0,w1,w2,w19,w82],[w240,w0,w1,w2,w19,w56,w82],[w240,w0,w1,w2,w19,w82],[w241,w0,w1,w2,w19,w56,w82],[w242,w55,w0,w1,w2,w19,w82],[w244,w55,w0,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 156) (nx := s20_x_5) (decHints s20_P 316 [17334129746045252435,12410112136504357656,14610613104919393375,4696193649175372625,13128955227959505684,12937492861631544113,15788321999570024753,17366989835379421996,17381063368329925745,3581336917539758744,4842495719547519753,2512072032633902592,1243309534122968561,1089874778304377060,12840648676156908302,2429272136484971064,662507580209445938,6918060092618571187,4903896610362940187,4627605882627297570,10318309856065635598,1026839442080169780,4906305713106863429,3675899403949965345,17849651446092247478,7794962257588065381,1086229192202451636,2]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w5,w1,w3,w2,w19,w82],[w55,w23,w0,w1,w2,w19,w82],[w55,w20,w0,w1,w2,w19,w82],[w55,w39,w0,w1,w2,w19,w82],[w55,w243,w0,w1,w2,w19,w82],[w55,w0,w48,w1,w2,w19,w82],[w55,w0,w1,w3,w2,w19,w82],[w55,w0,w1,w2,w19,w82,w246],[w55,w0,w1,w2,w19,w82,w162],[w55,w0,w1,w2,w19,w82,w247],[w55,w0,w1,w2,w56,w82],[w55,w0,w1,w2,w82,w77],[w55,w0,w1,w2,w77],[w216,w0,w1,w2,w19,w82],[w78,w20,w0,w1,w2,w19],[w78,w0,w1,w3,w2,w19],[w219,w0,w1,w2,w19,w82],[w219,w0,w1,w2,w19,w82,w247],[w22,w0,w1,w19,w82],[w23,w20,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 156) (nx := s20_x_5) (decHints s20_P 339 [16433095459628742129,2252216905207521136,4618457931233366089,15080882842653020480,4701069241079542002,14708513647504783803,15182530511680902152,13838541058879654092,4263996192938000600,1097484180448316450,15056587766164078031,13334197589800914828,1011919498831261699,3399093958650937545,907492444585201452,14524374661841615134,1093250983329108160,1225053868808509909,5557233252617988736,2861723061990396404,11184682039627896101,16544911781637368585,13381772353681564960,17994617855884491609,1459456239768379175,14051313522137629216,4272529507704107068,1022372414171073340,12067729048887030844,9508325484615674175,17748483627590743524,6582967822785716018,2256094445801185782,1509924490341048692,6279503]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_2 : List (List Nat) := [[w23,w0,w1,w2,w19,w56,w82],[w23,w0,w1,w2,w19,w77],[w23,w1,w2,w19,w36,w82],[w43,w0,w1,w2,w19,w82],[w197,w0,w1,w2,w19,w82],[w197,w0,w1,w2,w19,w82,w77],[w197,w0,w1,w2,w19,w77],[w20,w0,w1,w2,w19,w56,w82],[w20,w0,w1,w2,w19,w77],[w46,w0,w1,w2,w19,w56,w82],[w110,w0,w1,w2,w19,w77],[w39,w0,w1,w2,w19,w56,w82],[w39,w0,w1,w2,w19,w77],[w39,w1,w3,w2,w19,w82],[w179,w0,w1,w2,w19,w56,w82],[w245,w0,w1,w2,w19,w77],[w0,w180,w1,w2,w19,w82],[w0,w51,w1,w2,w19,w82],[w0,w225,w1,w2,w19,w82],[w0,w202,w1,w2,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 156) (nx := s20_x_5) (decHints s20_P 476 [17681384204413175391,5766116532871533873,13498167679887183667,1675714621840122613,5024629000250540288,2310637612274090005,13524503960602165811,12286718376989668971,16153039857787346696,3959578071402693104,17730437815930631999,2306408343599563585,3847855424262311819,1018498550468775827,2166502350375551019,14083593668117080875,6887506242896341817,15376805586417682794,6153747755138965359,7630213124363328833,6125494286404874831,3834205910934646095,16549494357205515615,12725296672725226848,17678932359483969631,4707846005738919411,1188687621277044545,5008838686950034965,2347894266907529567,9174735510816777474,1225268678498828532,4649817142195001183,12345962706432635396,4615982910121459733,18079976372130038772,795768456834222244,2909064757768551419,8611130363388825889,17830388780855103240,4175986355110367095,3836884322319417108,615110439561166723,18410481909114806306,13311447770780633890,8]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_3 : List (List Nat) := [[w0,w202,w1,w2,w19,w82,w77],[w0,w202,w1,w2,w19,w77],[w0,w1,w253,w2,w19,w82],[w0,w1,w65,w2,w19,w82],[w0,w1,w3,w2,w19,w56,w82],[w0,w1,w3,w2,w19,w77],[w0,w1,w2,w19,w226,w82],[w0,w1,w2,w19,w220,w82],[w0,w1,w2,w19,w263,w82],[w0,w1,w2,w19,w30,w82],[w0,w1,w2,w19,w227,w82],[w0,w1,w2,w19,w56,w89,w82],[w0,w1,w2,w19,w56,w82,w162],[w0,w1,w2,w19,w56,w82,w247],[w0,w1,w2,w19,w56,w82,w210],[w0,w1,w2,w19,w82,w246],[w0,w1,w2,w19,w82,w265],[w0,w1,w2,w19,w82,w210],[w0,w1,w2,w19,w162,w77],[w0,w1,w2,w19,w247,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 156) (nx := s20_x_5) (decHints s20_P 503 [1093002528075849558,17683934377290767933,17956833011516268420,628700507197635815,8970092330470259744,3717433555835259787,16244801756985866031,610100569588627312,1560200695354946399,6320722297484280065,6319169440827602821,17654462460057549121,6153741594422830466,2235182248345648507,3702207347731465874,1161964856513328470,17807010801646352113,5040561598993299222,4969615537589563475,17302880413995319654,12914787222780078885,7724650759856676669,4664433920809244416,14336570672513840960,4928051054393897557,12152964699568947264,1661968051650407236,8648042347003645982,6855378095104659832,6072278500171692865,16498232586165949168,7077038682241497387,9476138778843234587,4991469655583378234,9476508278504825892,3538532159059068218,3653381973029896513,3798420435870693432,18027681920486626830,3819950042875377136,3697936893367816741,3715719861308806326,226003741871976475,3632]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_4 : List (List Nat) := [[w0,w1,w2,w19,w77,w173],[w0,w1,w2,w19,w77,w210],[w0,w1,w27,w19,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_4 : LevelN true s20_T 6 s20_d_6_4 := levelStep_fast (nl := 156) (nx := s20_x_5) (decHints s20_P 81 [11741835182929765110,1960074567668530479,3926915791835182389,16399559110315930467,13564615248492180144,16219697647958838070,15985237152253927794,16566198028627497071,0]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := ((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ (s20_d_6_3 ++ s20_d_6_4)))
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 (LevelN_append s20_l_6_3 s20_l_6_4)))
def s20_x_6 := toC16 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6 : 83 = s20_d_6.length := by decide +kernel
def s20_d_7 : List (List Nat) := [[w239,w0,w1,w2,w19,w82],[w198,w0,w1,w2,w19,w82],[w5,w0,w1,w2,w19,w82],[w55,w0,w1,w2,w19,w82],[w78,w0,w1,w2,w19],[w23,w0,w1,w2,w19,w82],[w20,w0,w1,w2,w19,w82],[w39,w0,w1,w2,w19,w82],[w0,w1,w3,w2,w19,w82],[w0,w1,w2,w19,w36,w82],[w0,w1,w2,w19,w56,w82],[w0,w1,w2,w19,w82,w162],[w0,w1,w2,w19,w82,w247],[w0,w1,w2,w19,w82,w77],[w0,w1,w2,w19,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 83) (nx := s20_x_6) (decHints s20_P 878 [1314785096603930850,1014804221583562520,2657531566826266912,14828060824480653582,3522637610158071338,7862021671217280097,14715581107559904979,6257283661027877083,15483008154868247405,7786211107384704694,3260093477397901538,15051421315868000482,5845954925411375134,1015330904682340577,2162263412432703712,1810233753119621605,9875832807901579279,11597396878002036316,10445834506874307631,12817404955608544527,16183058304109162739,270158868452869072,15058577966111246622,13645360757798216160,10511565492087378421,9314254773355148575,63442856035017073,8149478897413607713,12819230348464149217,6189949592072602107,5206408620574896373,1028878177382844767,1459467606862807616,1446804014523226305,1149256519004156948,824359991650966198,1454130332944000343,17366311300955599128,1234234036461822355,18424762148010725423,17678290029953617889,1361231691704755697,1459431553973285188,13189648513128186180,9531136713352508407,16430403240479104584,2603345447267639792,2519294984156049591,1459532215919447894,8364331161515739999,17502135991065316107,5192166868178593234,2611525934893464415,2266434447202119908,3815077276572840700,2263988033639690993,4403967708922034130,10511519305331815136,14505132072753218760,18281221854842834948,1464026199774852639,3323971140280668484,18090715586592026807,13189764775275520674,1090526972343492128,5846327629082529312,7306504756583093846,15410953304488890850,2172067695660678837,2172070608634045036,3396379441740200171,3408384878961167909,14653787769488720428,5921883869335920137,2164485171156431921,4549248211324117165,143604792413074420,12936909418465731040,144152906691622972,13331779762423537422,17421663966943285740,17352635311263103249,11293090585445744467,131275]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
def s20_x_7 := toC16 s20_d_7
theorem s20_n_7 : 15 = s20_d_7.length := rfl
def s20_d_8 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := levelStep_fast (nl := 15) (nx := s20_x_7) (decHints s20_P 32 [14703412657369513020,703071846297005088,3526897976228365010,56352]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 9 := lowSearch s20_B s20_l_8 (by decide +kernel)

def s21_T : Nat := 1573187009824232768
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s21_B s5_B s5_L (by decide +kernel)
def s21_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,8,10,12,16,18,20,22,23,24,26,28],[0,1,2,3,4,5,7,9,11,13,14,15,17,19,21,25,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 1048575 12 20 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [122848]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 8680820740569200760
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,4,5,6],[0,1,2,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 4 4 4369 65535 s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [736]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 6278113676966778656
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s14_B s14_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[5,8,9,10,12,14],[0,1,2,3,4,6,7,11,13,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 3 3 1023 6 10 1127000493261825 1152921504606846975 s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2]]
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 6 [8094883296]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 1531247238284580160
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s24_B s22_B s22_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[6,8,10,12],[0,1,2,3,4,5,7,9,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4095 4 12 68736258049 281474976710655 s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2272]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 3819110759015658752
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[8,10,12,13],[0,1,2,3,4,5,6,7,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 4095 4 12 68736258049 281474976710655 s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 14900949687556820682
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := fun _ h => by cases h
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[1,3,6,7,9,10,11,14,15],[0,2,4,5,8,12,13])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide +kernel)
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 127 9 7 72624976668147841 9223372036854775807 s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := []
def s26_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 14612714913291487946
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := fun _ h => by cases h
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,3,6,7],[0,2,4,5])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide +kernel)
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 15 4 4 4369 65535 s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := []
def s27_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 3 := lowSearch s27_B s27_l_2 (by decide +kernel)

def s28_T : Nat := 3545744680496202752
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s28_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s28_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s28_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s28_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (18446462603027742720,4,[0,1,2,3],true) := mkSlice (w := 16) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s28_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (71776119077928960,3,[0,1,2],true) := mkSlice (w := 16) s28_B s27_B s27_L (by decide +kernel)
def s28_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(1085102592571150095,5,[0,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(18446462603027742720,4,[0,1,2,3],true),(4919131752989213764,4,[2,3,4],false),(361700864190383365,4,[1,3,4],false),(6124988953138320640,4,[1,2,4],false),(868082074056920076,4,[0,3,4],false),(1080880403494997760,4,[0,1,4],false),(71776119077928960,3,[0,1,2],true)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_11
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[10,16,18,20,21,24,28,29],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,17,19,22,23,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 12 12 16777215 8 24 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,9,2,7,6,0,1,4,5,10,11,8,12,13,14,15],[16,17,18]]
def s28_d_5 : List (List Nat) := [[w11,w168,w0,w1,w82],[w168,w1,w13,w19,w82],[w0,w35,w266,w2,w82]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 36 [6144054485905912678,1253761307089428736,2232746]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 3 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w198,w0,w1,w2,w19,w82],[w11,w0,w1,w2,w82],[w168,w0,w1,w2,w19,w82],[w0,w35,w1,w2,w82],[w0,w266,w1,w2,w19,w82],[w0,w1,w2,w19,w82,w132],[w1,w2,w13,w19,w82]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 3) (nx := s28_x_5) (decHints s28_P 210 [2483285528869886021,8302123190581333569,4141465465781294899,16149364968074240030,7381541772644798898,207450562574168071,2625849752578799886,1662233871934112798,1288657512692349553,1164196177122772254,16301801469600229121,9300874769761112705,465691588006412817,1203605981000238110,9093533870067029012,757945]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 7 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 7) (nx := s28_x_6) (decHints s28_P 26 [7257024273801786341,7710922213489269534,1991600]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T : Nat := 6340882596787869472
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[5,8,9,10,12,14,16,17,18,19,20,21,22,23,24,25,26,28,30],[0,1,2,3,4,6,7,11,13,15,27,29,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 8191 19 13 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_6 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [126944]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T : Nat := 18299537063197082624
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s30_B s8_B s8_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[10,16,18,20,21,22,23,24,26,27,28,29,30,31],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,17,19,25])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 262143 14 18 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_6 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [139232]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 4966419257029837824
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,17,21),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s31_B s18_B s18_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,5,[0,1,3,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[10,14,18,19,21,22,23,26,30],[0,1,2,3,4,5,6,7,8,9,11,12,13,15,16,17,20,24,25,27,28,29,31])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 8388607 9 23 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_5 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2016]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 3888072128325825792
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s32_B s9_B s9_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[8,10,12,13,16,18,20,21,22,23,24,26,28,29],[0,1,2,3,4,5,6,7,9,11,14,15,17,19,25,27,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 262143 14 18 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 4966420270642119916
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[2,3,5,6,7,10,14],[0,1,4,8,9,11,12,13,15])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide +kernel)
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 511 7 9 18049651735527937 9223372036854775807 s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 16873556423935191594
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
def s34_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[1,3,5,9,11,13,14,15],[0,2,4,6,7,8,10,12])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 255 8 8 72340172838076673 18446744073709551615 s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T : Nat := 14900724562550981130
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,1,5),(3,3,11),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,4,[1,2,3,4],true) := mkSlice (w := 1) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s35_B s34_B s34_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],true),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[1,3,9,17,19,22,23,25,26,27,30,31],[0,2,4,5,6,7,8,10,11,12,13,14,15,16,18,20,21,24,28,29])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 1048575 12 20 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[1,2,0]]
def s35_d_5 : List (List Nat) := [[w0,w1,w2,w19,w82]]
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 6 [17948690]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 9185231595533533048
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s36_B s1_B s1_L (by decide +kernel)
def s36_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[3,4,5,6,8,9,10,11,12,13,14],[0,1,2,7,15])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 31 11 5 1162219258676257 36028797018963967 s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [1248]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 15366516403020551488
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s37_B s2_B s2_L (by decide +kernel)
def s37_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[6,8,10,12,14,15],[0,1,2,3,4,5,7,9,11,13])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [736]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 9182979761359585136
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s38_B s6_B s6_L (by decide +kernel)
def s38_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[4,5,6,8,9,10,11,12,13,14],[0,1,2,3,7,15])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 63 10 6 18300341342965825 1152921504606846975 s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 5494475384432905280
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
def s39_Z : List SliceD := []
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := fun _ h => by cases h
def s39_C : List (Nat × List (Nat × Nat × Nat)) := []
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[6,10,11,14],[0,1,2,3,4,5,7,8,9,12,13,15])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide)) (by decide +kernel)
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 0 0 4095 4 12 68736258049 281474976710655 s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := []
def s39_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 0 []) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 14558670893116738058
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s40_B s4_B s4_L (by decide +kernel)
def s40_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[],[1,3,9,11,14,15],[0,2,4,5,6,7,8,10,12,13])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 1023 6 10 1127000493261825 1152921504606846975 s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0]]
def s40_d_3 : List (List Nat) := [[w0,w1,w2,w19]]
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 1 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def stop_T : Nat := 3546019511158506496
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,2,10),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,9,[0,2,3,4,5],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18374966859414961920,9,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085102592571150095,8,[0,1,3,4,5],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (4294967295,8,[0,1,2,3,4],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,7,[1,2,3,4,5],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681808895,7,[0,1,2,3,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (868082074056920076,7,[0,3,4,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1080880403494997760,7,[0,1,4,5],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (12297829382473034410,6,[1,2,3,4,5],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (71777214294589695,6,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,2,3,4],true) := mkSlice (w := 32) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4919131752989213764,6,[2,3,4,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (225176545447116,6,[0,2,3,5],false) := mkSlice (w := 2) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (280375465148160,6,[0,1,2,5],false) := mkSlice (w := 8) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (361700864190383365,5,[1,3,4,5],false) := mkSlice (w := 0) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (6124988953138320640,5,[1,2,4,5],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (57421771435671756,5,[0,2,4,5],false) := mkSlice (w := 2) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (16557098929935,5,[0,1,3,5],false) := mkSlice (w := 0) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (4294901760,4,[0,1,2,3],true) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (23925738098196565,4,[1,2,4,5],false) := mkSlice (w := 0) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (47851476196393130,4,[1,2,4,5],false) := mkSlice (w := 1) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (12297829379609722880,4,[1,2,3,4],false) := mkSlice (w := 33) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14757395255531667456,4,[0,2,3,4],true) := mkSlice (w := 34) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1085102592318504960,4,[0,1,3,4],true) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71777214277877760,4,[0,1,2,4],true) := mkSlice (w := 32) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (18374966855136706560,4,[0,1,2,4],true) := mkSlice (w := 40) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18446462598732840960,4,[0,1,2,3],true) := mkSlice (w := 48) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (22518341739479120,3,[1,4,5],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (45036683478958240,3,[1,4,5],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (5764695485306654720,3,[1,4,5],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (16711680,3,[0,1,2],true) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,9,[0,2,3,4,5],false),(18374966859414961920,9,[0,1,2,4,5],false),(1085102592571150095,8,[0,1,3,4,5],false),(4294967295,8,[0,1,2,3,4],false),(6148914691236517205,7,[1,2,3,4,5],false),(281470681808895,7,[0,1,2,3,5],false),(868082074056920076,7,[0,3,4,5],false),(1080880403494997760,7,[0,1,4,5],false),(12297829382473034410,6,[1,2,3,4,5],false),(71777214294589695,6,[0,1,2,4,5],false),(18446744069414584320,6,[0,1,2,3,4],true),(4919131752989213764,6,[2,3,4,5],false),(1431655765,6,[1,2,3,4],false),(225176545447116,6,[0,2,3,5],false),(280375465148160,6,[0,1,2,5],false),(4278255360,6,[0,1,2,4],false),(361700864190383365,5,[1,3,4,5],false),(6124988953138320640,5,[1,2,4,5],false),(12249977906276641280,5,[1,2,4,5],false),(57421771435671756,5,[0,2,4,5],false),(16557098929935,5,[0,1,3,5],false),(252645135,5,[0,1,3,4],false),(4294901760,4,[0,1,2,3],true),(23925738098196565,4,[1,2,4,5],false),(47851476196393130,4,[1,2,4,5],false),(12297829379609722880,4,[1,2,3,4],false),(14757395255531667456,4,[0,2,3,4],true),(1085102592318504960,4,[0,1,3,4],true),(16711935,4,[0,1,2,4],false),(71777214277877760,4,[0,1,2,4],true),(18374966855136706560,4,[0,1,2,4],true),(18446462598732840960,4,[0,1,2,3],true),(22518341739479120,3,[1,4,5],false),(45036683478958240,3,[1,4,5],false),(5764695485306654720,3,[1,4,5],false),(16711680,3,[0,1,2],true)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(3,[(1,0,2)]),(6,[(1,2,3)]),(7,[(1,2,3)]),(16,[(1,2,3)]),(6,[(1,2,3),(3,0,4)]),(7,[(1,2,3),(3,0,4)]),(1,[(1,0,2),(0,0,3)]),(0,[(1,0,1),(1,0,3)]),(2,[(1,0,3)]),(6,[(1,0,2)]),(12,[(3,1,3)]),(6,[(1,0,2),(1,2,3)]),(6,[(1,0,2),(3,2,3)]),(8,[(3,3,4)]),(7,[(1,2,3),(1,0,2)]),(7,[(3,2,3),(1,0,2)]),(1,[(1,0,2),(2,0,3)]),(6,[(1,2,3),(2,0,2)]),(7,[(1,2,3),(2,0,2)]),(0,[(1,0,1),(3,0,3)]),(6,[(3,0,2)]),(13,[(1,0,1)]),(0,[(1,0,1),(1,0,4)]),(2,[(1,0,4)]),(6,[(1,0,3),(1,2,3)]),(1,[(1,0,2),(2,0,4)]),(11,[(1,2,3)]),(7,[(1,2,3),(2,0,3)]),(6,[(2,0,2)]),(6,[(1,0,3)]),(12,[(2,1,3)]),(6,[(2,0,3)]),(12,[(3,1,2)]),(6,[(1,2,3),(1,0,4)]),(7,[(1,2,3),(1,0,4)]),(7,[(1,2,3),(2,0,4)]),(6,[(1,2,3),(0,0,4)]),(12,[(0,1,3)]),(0,[(3,3,4),(1,0,1)]),(1,[(1,0,2),(3,3,4)]),(2,[(3,3,4)]),(1,[(1,0,2),(0,3,5)]),(14,[(1,0,2)]),(13,[(1,0,1),(3,1,3)]),(3,[(1,0,2),(1,4,5)]),(1,[(1,0,2),(3,3,5)]),(3,[(1,0,2),(3,4,5)]),(7,[(1,2,3),(1,0,3)]),(18,[(1,2,3)]),(16,[(3,2,3)]),(1,[(1,0,2),(3,4,5)]),(19,[(1,0,1)]),(3,[(1,0,2),(2,3,5)]),(11,[(1,0,1)]),(16,[(0,0,1)]),(11,[(1,2,3),(1,0,1)]),(11,[(3,2,3),(1,0,1)]),(16,[(2,0,1)]),(6,[(1,2,3),(2,0,3)]),(3,[(1,0,2),(3,2,4)]),(6,[(1,2,3),(2,0,4)]),(7,[(1,0,2)]),(1,[(2,0,2),(3,0,3)]),(1,[(2,0,2),(2,3,5)]),(14,[(2,0,2)]),(0,[(2,0,1),(2,3,4)]),(0,[(2,0,1),(3,3,4)]),(11,[(3,0,1)]),(3,[(3,2,3)]),(0,[(1,0,3)]),(1,[(1,0,3)]),(3,[(3,2,4)]),(14,[(0,0,3)]),(5,[(3,0,4)]),(13,[(3,0,3)]),(5,[(1,0,4)]),(12,[(0,0,3)]),(0,[(1,0,3),(3,4,5)]),(5,[(2,0,4)]),(3,[(1,2,3),(1,0,4)]),(27,[(0,1,2)]),(14,[(2,0,3)]),(1,[(2,0,3)]),(14,[(3,0,3)]),(13,[(3,1,2)]),(13,[(3,1,3)]),(7,[(3,0,2)]),(6,[(3,0,2),(3,2,3)]),(0,[(1,0,4)]),(1,[(1,0,4)]),(0,[(1,0,4),(1,3,4)]),(1,[(1,0,4),(1,3,4)]),(1,[(2,0,4)]),(11,[(1,2,3),(3,0,1)]),(11,[(1,0,2)]),(12,[(1,1,2)]),(16,[(0,0,1),(3,2,3)]),(11,[(3,0,2)]),(18,[(3,2,3)]),(1,[(1,3,4),(2,0,4)]),(3,[(3,2,4),(3,2,3)]),(7,[(2,2,3)]),(7,[(3,2,3)]),(0,[(3,3,4),(3,1,2)]),(3,[(1,2,4)]),(6,[(2,2,3)]),(6,[(3,0,3)]),(6,[(1,2,3),(3,0,3)]),(6,[(1,2,3),(3,2,3)]),(6,[(3,2,3)]),(0,[(1,3,4)]),(1,[(1,3,4)]),(0,[(1,3,4),(3,0,5)]),(1,[(1,3,4),(3,0,5)]),(12,[(1,1,3)]),(12,[(1,1,2),(1,1,3)]),(1,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(1,0,5)]),(1,[(1,3,4),(1,0,5)]),(1,[(1,3,4),(2,0,5)]),(13,[(2,0,3)]),(13,[(2,0,1)]),(0,[(3,3,4)]),(1,[(3,3,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[10,16,18,20,21,24,28,29,32,34,36,37,38,39,40,42,43,44,45,46,47,48,50,52,53,56,60,61],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,17,19,22,23,25,26,27,30,31,33,35,41,49,51,54,55,57,58,59,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 160 160 68719476735 28 36 (ofL [68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,281474976714752,16777216,68719476737,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[12,20,16,10,8,5,4,14,25,27,2,11,18,37,3,13],[22,6,7,32,35,21,40,9,29,38,15,62,1,0,17,30],[26,24,33,48,39,57,44,45,31,68,36,47,46,69,91,41],[49,51,19,34,23,67,56,53,148,65,146,60,120,72,107,104],[64,84,76,97,140,160,161,59,74,78,82,89,96,103,169,171],[172,190,147,162,164,168,170,191,196,197,201,28,75,90,117,163],[165,166,173,174,176,177,178,182,184,185,202,85,92,100,105,108],[129,179,181,186,189,192,199,207,210,63,71,95,114,167,187,188],[193,195,200,215,50,87,94,116,149,175,183,194,198,203,204,209],[211,212,213,214,218,219,221,223,244,245,246,250,255,258,259,260],[66,80,111,113,124,138,142,180,206,216,222,224,226,227,237,247],[253,254,257,70,102,109,125,128,134,144,152,153,208,217,220,225],[228,229,233,235,238,239,241,249,251,54,101,106,126,136,143,145],[150,158,205,232,234,236,240,242,243,248,252,256,291,43,58,73],[77,81,83,86,110,115,118,131,133,141,230,231,285,290,292,296],[302,311,316,55,79,93,99,119,130,135,137,139,151,154,155,159],[261,264,265,266,272,274,282,283,288,299,300]]
def stop_d_2 : List (List Nat) := [[w267,w266,w268],[w267,w269,w181]]
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w270,w267,w266,w181],[w271,w272,w273,w82],[w267,w35,w269,w2],[w267,w1,w268,w82],[w274,w21,w82,w275],[w274,w276,w82,w275],[w272,w273,w82,w275],[w272,w277,w82,w275],[w272,w278,w82,w275],[w272,w21,w279,w275],[w280,w0,w21,w281],[w21,w282,w82,w275],[w283,w13,w181,w275],[w284,w13,w181,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 4 [177000159443727]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 14 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w270,w267,w35,w266,w2],[w270,w267,w1,w181,w82],[w239,w21,w281,w82,w275],[w285,w0,w277,w2,w275],[w285,w0,w21,w2,w275],[w286,w0,w273,w2,w275],[w286,w0,w278,w2,w275],[w287,w0,w21,w288,w275],[w287,w0,w21,w281,w275],[w289,w0,w276,w288,w275],[w271,w0,w21,w281,w275],[w271,w273,w9,w2,w82],[w290,w1,w13,w181,w275],[w267,w269,w1,w2,w19],[w272,w273,w82,w291],[w272,w21,w82,w279,w291],[w292,w13,w181,w293,w291],[w294,w0,w273,w2,w82],[w295,w21,w281,w82,w275],[w0,w296,w273,w2,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 13 [18090855198802114591,18090787048561057617,270129]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w0,w297,w277,w2,w275],[w0,w297,w278,w2,w275],[w0,w297,w21,w288,w275],[w0,w297,w21,w281,w275],[w0,w297,w276,w288,w275],[w0,w298,w21,w2,w275],[w0,w299,w273,w2,w291],[w0,w273,w300,w2,w82],[w0,w273,w2,w301,w291],[w302,w266,w2,w13,w275],[w303,w266,w2,w13,w275],[w35,w283,w2,w13,w275],[w35,w284,w2,w13,w275],[w273,w9,w2,w82,w275],[w277,w9,w2,w82,w275],[w278,w9,w2,w82,w275],[w21,w9,w2,w279,w275],[w21,w9,w288,w82,w275],[w276,w9,w288,w82,w275],[w283,w13,w181,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 12 [7131220563994073887,17667500336591532623,81]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w284,w13,w181,w82,w291],[w304,w13,w305,w82,w275],[w1,w13,w181,w293,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 3 [1928582959]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ (stop_d_4_1 ++ stop_d_4_2))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 (LevelN_append stop_l_4_1 stop_l_4_2))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 43 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w270,w198,w267,w1,w2,w19],[w270,w267,w35,w1,w2,w82],[w270,w267,w266,w1,w2,w19],[w306,w31,w21,w2,w82,w291],[w306,w1,w13,w181,w82,w291],[w307,w1,w13,w181,w82,w291],[w239,w1,w281,w10,w82,w275],[w285,w0,w21,w2,w82,w291],[w286,w0,w273,w2,w82,w291],[w308,w304,w2,w13,w19,w275],[w308,w1,w2,w13,w19,w275],[w309,w1,w2,w13,w19,w275],[w198,w1,w2,w13,w310,w275],[w198,w1,w2,w13,w311,w275],[w164,w271,w312,w1,w13,w19],[w271,w313,w1,w2,w13,w82],[w271,w0,w273,w2,w82],[w271,w0,w273,w2,w82,w291],[w271,w302,w1,w2,w13,w82],[w290,w35,w1,w2,w13,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 43) (nx := stop_x_4) (decHints stop_P 20 [13267500010773216015,17637438847358636543,17636447194463682369,1375477523]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w290,w1,w13,w181,w82,w291],[w314,w304,w2,w13,w82,w275],[w55,w1,w2,w13,w293,w275],[w315,w1,w2,w13,w82,w275],[w313,w1,w2,w13,w82,w275],[w316,w1,w281,w19,w82,w275],[w312,w1,w13,w19,w82,w293],[w292,w35,w2,w13,w293,w291],[w317,w0,w21,w2,w82,w291],[w318,w0,w273,w2,w82,w291],[w319,w0,w273,w2,w82,w291],[w0,w296,w273,w2,w82,w291],[w0,w298,w21,w2,w82,w291],[w0,w320,w273,w2,w82,w291],[w0,w321,w21,w2,w82,w291],[w0,w273,w2,w322,w82,w291],[w0,w273,w2,w82,w323,w291],[w0,w273,w2,w82,w275],[w0,w277,w2,w82,w275],[w0,w278,w2,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 43) (nx := stop_x_4) (decHints stop_P 59 [5510487648177438571,17857836610323018575,14319150364646919202,18096298741690412915,14178418284781957439,15014803331278136308,4826855274121643251,14113242457377653055,21414046309020868]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w0,w21,w324,w2,w82,w291],[w0,w21,w325,w2,w82,w291],[w0,w21,w2,w82,w326,w291],[w0,w21,w2,w279,w327,w291],[w0,w21,w2,w279,w275],[w0,w21,w288,w82,w275],[w0,w21,w281,w82,w291,w275],[w0,w21,w281,w82,w275],[w0,w276,w288,w82,w275],[w0,w1,w328,w281,w19,w82],[w302,w266,w2,w13,w82,w291],[w302,w1,w2,w13,w82,w275],[w303,w304,w2,w13,w82,w275],[w303,w1,w2,w13,w82,w275],[w35,w283,w2,w13,w82,w291],[w35,w284,w2,w13,w82,w291],[w35,w1,w2,w13,w293,w275],[w273,w9,w2,w82,w291],[w21,w9,w2,w82,w279,w291],[w266,w1,w2,w13,w310,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 43) (nx := stop_x_4) (decHints stop_P 78 [14178418284790150087,4557046850974114548,1437298929833395167,18095334779182780236,9364689772623564722,18266496731565061647,5497837363089465265,3387257505585429807,15429316901204759538,13208989497548562931,8952096834364351478,17590872094458739851,2482839524]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w266,w1,w2,w13,w311,w275],[w283,w1,w2,w13,w19,w275],[w284,w1,w2,w13,w19,w275],[w329,w2,w13,w310,w82,w291],[w1,w330,w281,w19,w82,w275],[w1,w13,w181,w82,w293,w291],[w1,w13,w181,w82,w291,w331]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 43) (nx := stop_x_4) (decHints stop_P 8 [13208937835610109471,9237238]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 67 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w270,w267,w1,w2,w19,w82],[w270,w312,w1,w13,w19,w82],[w332,w312,w1,w13,w19,w82],[w306,w0,w333,w1,w2,w82,w291],[w306,w0,w21,w1,w2,w82,w291],[w306,w0,w21,w2,w82,w291],[w306,w35,w1,w2,w13,w82,w291],[w307,w35,w1,w2,w13,w82,w291],[w239,w267,w1,w2,w19,w82,w275],[w239,w312,w1,w13,w19,w82,w275],[w239,w1,w2,w281,w19,w82,w275],[w308,w1,w2,w13,w19,w82,w291],[w309,w1,w2,w13,w19,w82,w291],[w198,w1,w2,w13,w310,w82,w291],[w164,w267,w1,w2,w19,w82,w275],[w164,w312,w1,w13,w19,w82,w291],[w164,w312,w1,w13,w19,w82,w275],[w271,w11,w316,w0,w1,w82],[w271,w316,w1,w13,w19,w82],[w290,w11,w1,w2,w13,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 104 [9364689727938483944,1294854499416513039,9996505256333279039,17777595353814041592,17638153657674890225,8341730198479923973,1953371405784387099,3388946829280489292,3425753128696263158,8579614267422837432,11172895973042785435,1048232398346637777,9526545]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w290,w35,w1,w2,w13,w82,w291],[w290,w1,w2,w13,w19,w82,w275],[w290,w1,w2,w13,w19,w275],[w55,w0,w1,w2,w82,w293,w291],[w55,w1,w2,w13,w82,w293,w291],[w55,w1,w2,w13,w82,w291,w331],[w313,w1,w2,w13,w82,w291],[w334,w1,w2,w13,w310,w82,w291],[w267,w11,w312,w0,w1,w82,w275],[w335,w11,w312,w0,w1,w82,w275],[w335,w312,w1,w13,w19,w82,w275],[w336,w0,w1,w2,w82,w275],[w337,w0,w1,w2,w82,w275],[w337,w0,w1,w288,w82,w275],[w11,w316,w0,w1,w82,w291,w338],[w11,w316,w0,w1,w82,w275],[w11,w312,w339,w0,w1,w82,w275],[w11,w312,w340,w0,w1,w82,w275],[w11,w341,w0,w1,w82,w291],[w11,w341,w0,w1,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 109 [2235544388845985643,11063480570347566580,7812774222538064360,16500397025448115339,13060398287838364088,13331492285536218781,11068532811963782141,4552749675104145455,15688132838865607093,11176168120605323536,13338416172459215281,12887491347721598841,39353]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w11,w0,w342,w2,w82,w275],[w11,w0,w1,w2,w279,w275],[w11,w0,w1,w288,w82,w275],[w168,w0,w1,w288,w19,w82,w275],[w168,w0,w1,w343,w19,w82,w275],[w168,w0,w1,w281,w19,w82,w275],[w344,w0,w1,w2,w19,w82,w275],[w344,w0,w1,w2,w19,w279,w275],[w316,w339,w1,w2,w19,w82,w275],[w316,w340,w1,w2,w19,w82,w275],[w316,w1,w13,w19,w82,w275],[w345,w1,w13,w19,w82,w346],[w312,w0,w1,w330,w19,w82,w275],[w312,w0,w1,w281,w19,w82,w275],[w312,w1,w347,w13,w19,w82],[w341,w1,w13,w19,w82,w275],[w292,w1,w2,w13,w19,w293,w291],[w339,w348,w1,w2,w19,w82,w275],[w339,w1,w2,w330,w19,w82,w275],[w0,w35,w349,w2,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 117 [11074667243755618267,4552749675104147897,8761739871103064501,5402519727926014441,17314919256360729267,940596463597558754,11239224481322373329,9928608775092101154,11279437525246140943,5730862996287983872,2052545681300684595,6641732390340033564,155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w273,w2,w82,w291],[w0,w21,w2,w82,w279,w291],[w0,w283,w1,w2,w19,w82,w291],[w0,w284,w1,w2,w19,w82,w291],[w0,w350,w1,w2,w19,w82,w291],[w0,w325,w1,w2,w10,w82,w291],[w0,w342,w2,w10,w82,w275],[w0,w1,w2,w351,w82,w275],[w0,w1,w2,w352,w82,w275],[w0,w1,w2,w10,w279,w275],[w0,w1,w288,w10,w82,w275],[w0,w1,w288,w353,w82,w275],[w0,w1,w281,w10,w82,w291,w275],[w0,w1,w281,w10,w82,w275],[w302,w1,w2,w13,w82,w291],[w35,w1,w2,w13,w82,w293,w291],[w35,w1,w2,w13,w82,w291,w331],[w266,w1,w2,w13,w310,w82,w291],[w283,w1,w2,w13,w19,w82,w291],[w284,w1,w2,w13,w19,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 234 [4333292851519503420,2288382592106373006,2255261441248436733,5486220740276200182,3408347459427994444,1025733245584511738,3671101358578055163,17451242888598059583,3403661987887672098,13654759242189894851,12924375710351684017,14110316332997527987,14823946981949052404,16281853863471084740,17637448236169776204,5497967108951304451,16790532961869577533,4412767100099412946,5493580756309822905,15784716281997215647,10325695315851562060,5498010673073145025,12812695830281490495,7130903884678798267,13029454390707993497,11886901364916348125,14463508006947490668,6195222294090217158,8028656941260143407,18248564260552046798,3065744049706797989,258966768]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w354,w1,w2,w13,w19,w82,w291],[w325,w1,w2,w13,w19,w82,w291],[w355,w1,w2,w13,w19,w82,w291],[w304,w2,w13,w19,w82,w275],[w342,w2,w13,w19,w82,w275],[w1,w2,w356,w19,w82,w357,w275],[w1,w2,w356,w19,w82,w162,w275],[w1,w2,w281,w19,w82,w162,w275],[w1,w2,w13,w310,w82,w358,w291],[w1,w2,w13,w310,w82,w275],[w1,w2,w13,w359,w82,w275],[w1,w2,w13,w311,w82,w275],[w1,w2,w13,w360,w82,w275],[w1,w2,w13,w19,w82,w279,w275],[w1,w2,w13,w19,w82,w293,w275],[w1,w2,w13,w19,w279,w275],[w1,w2,w13,w19,w293,w247,w291],[w1,w2,w13,w19,w293,w275],[w1,w288,w13,w19,w82,w275],[w1,w356,w13,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 124 [11063428871296906847,9912424844782465512,18185269416998330398,9894965145777823652,11024844927086487705,3402750235224572392,2165246529441994903,421155894553254144,8007402235975704076,16760578885823742718,612799130596589569,15600470312586283952,57476]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w1,w281,w13,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 67) (nx := stop_x_5) (decHints stop_P 10 [602787587600136379]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 101 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w361,w11,w0,w1,w2,w82,w275],[w361,w1,w2,w13,w19,w82,w275],[w270,w1,w2,w13,w19,w82,w275],[w362,w11,w0,w1,w2,w82,w275],[w362,w1,w2,w13,w19,w82,w275],[w332,w1,w2,w13,w19,w82,w275],[w306,w11,w0,w1,w2,w82,w291],[w306,w316,w0,w1,w2,w19,w82,w291],[w306,w0,w1,w2,w10,w82,w291],[w306,w1,w2,w13,w19,w82,w291],[w307,w1,w2,w13,w19,w82,w291],[w239,w11,w0,w1,w2,w82,w275],[w239,w312,w0,w1,w2,w19,w82,w275],[w239,w339,w1,w2,w19,w82,w275],[w239,w1,w2,w13,w19,w82,w275],[w164,w271,w0,w1,w2,w13,w19,w82],[w164,w271,w0,w1,w2,w19,w82],[w164,w271,w1,w2,w13,w19,w82],[w164,w0,w1,w2,w19,w82,w275],[w164,w1,w2,w13,w19,w82,w291,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 644 [11284402028742957977,10481267350814010265,11092921930449810169,1295238091874713563,13835817474380765595,9228157278845195760,17364190484367141632,9912424844782301015,17374755606413967390,12819515581417488857,17762071104785518270,1292849700614932599,1089461058718439817,18282818699987054842,11032499203778280385,16797150738281773425,12747997279529318256,18157275325263745457,12685144885625094832,6336565156275818174,16196092185598230895,5729343986620534785,4578168418055620891,1263391596062296318,18108943295186028676,4938231666974458036,8645727640886116424,2484467098642201083,11032441686712234423,169794970305764123,7740455995037037571,8192542234967123087,13339410426503477026,12650859538423698161,2182708339353021322,3405854228046641947,17777598926035354038,13238245007282444985,1966132557854548481,13382936358960777609,11177403046512146301,8149119325315899319,13230196606711330715,11668851232615732153,675271674258109215,11671957151090937264,13788627932404535376,72353157229709756,16123027476102310657,6138952616254446812,15379599286673743772,3320625402089659157,8481685863069431221,6565703885461848823,17365615188919491345,17357154553900354240,17226011143201189344,1572566983443786768,418073127442112849,12912859564683516752,14815535845856710163,9249010111218587057,1085159586303983624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w164,w1,w2,w13,w19,w82,w275],[w271,w11,w0,w1,w2,w82,w162],[w271,w316,w0,w1,w2,w19,w82],[w271,w316,w0,w1,w2,w19,w82,w162],[w271,w0,w1,w2,w19,w82,w170],[w271,w1,w2,w13,w19,w82,w162],[w271,w1,w2,w13,w19,w82,w170],[w363,w135,w0,w1,w2,w19,w291],[w363,w0,w1,w2,w19,w82,w275],[w363,w0,w1,w2,w19,w162,w291],[w363,w0,w1,w2,w19,w275],[w290,w0,w1,w2,w19,w82,w291],[w290,w1,w2,w13,w19,w82,w291],[w364,w0,w1,w2,w82,w291],[w365,w1,w2,w13,w82,w291],[w267,w312,w0,w1,w2,w19,w82,w275],[w267,w0,w1,w2,w19,w82,w275],[w267,w1,w2,w13,w19,w82,w275],[w335,w312,w0,w1,w2,w19,w82,w275],[w59,w339,w1,w2,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 588 [11244942988233354140,14842888012174453739,9336792028293157325,13767256185829825553,10131863291656106217,1851031789665491831,13382665761508145009,13382344011119950025,4817037244477907,17391648641039205653,15353017546209982210,12817559601890930449,12780394428797919993,4265947947265799609,5443749932986261851,8482251677466970971,13911210359488644529,15355919432774844904,15408457910670676309,8000029116318732294,3320790229384751302,6732052504854081373,12745580676750863709,8133355851909107221,17632923709016645147,3736711893561357799,1564350926233514929,1023972272783654811,3919738844808066481,14467744635836282467,12912125489714673607,2209889431306368746,1755424667546301363,12762700295460429483,16714201607777753786,4231890150735602524,12641371248075753086,13093174343017216512,11188162981257950131,17704181797846981403,2182557697670081361,2310081919057623835,1965098977509515327,3424775440940185151,8988261090047496076,2194909013901205195,14322545356572139133,1953293585650993866,1577070170156788753,17311291746782456862,13020161905654275189,4268108114449632180,11671224513559509125,10067844830592940936,18164381701164527547,13527549854665639952,15712811195180797320,10417940976205762181,13525207276998626224,13741838967242470066,406868329694]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w59,w1,w2,w356,w19,w82,w275],[w59,w1,w2,w19,w82,w357,w275],[w59,w1,w2,w19,w82,w162,w275],[w59,w1,w2,w19,w82,w366],[w59,w1,w2,w19,w82,w367],[w59,w1,w2,w19,w82,w275,w368],[w59,w1,w2,w19,w82,w275,w369],[w59,w1,w13,w19,w82,w275],[w370,w0,w1,w2,w19,w82,w291],[w336,w0,w1,w2,w82,w291],[w11,w316,w0,w1,w82,w162,w291],[w11,w316,w0,w1,w82,w291],[w11,w312,w0,w1,w82,w291],[w11,w312,w0,w1,w82,w291,w275],[w11,w312,w0,w1,w82,w275],[w11,w339,w0,w1,w2,w82,w291],[w11,w339,w0,w1,w2,w82,w291,w275],[w11,w339,w0,w1,w2,w82,w275],[w11,w340,w0,w1,w2,w82,w275],[w11,w0,w371,w1,w2,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 733 [6867154917173955504,13525067157278330894,13029735820516649906,1288114487576288958,1216202684895334624,10734014336904924429,6131616720109877583,940426454971576336,5758860323698969899,13970621245752741561,16247874866203360272,10237158157793726657,1864520558398517531,2167322965431949792,4539907772444098828,10417072807998650770,1290610704559366345,16207216493308934425,10572644193892601990,1936806884413085977,6785666982553778912,13324791786343883441,2215402811294515598,11909111779120875755,14750499964160060555,4878299675571827137,12806188613264032014,12883614898613587473,17717827775076640236,7815975175849113858,2457694825413831884,13957144257549246762,13169010958236496428,13986802899526726088,7825880443320585414,1953361750741595841,12837987704873192225,1304673568051365368,13380505799429829147,7276041955707755289,2056897950984108465,15792764740249029595,11437360872841882411,11004980652520762283,14461305980881841041,13374197256070613175,13338177320467012378,11363353405408914194,13411184905570598329,13380959519349782937,12802346953970661785,8780631327497648825,3160378893317930681,15788980039215471403,10686928940592504505,16335085381727992107,2098565147078138641,12878485899081128747,14392580530247772665,13165907243250926006,13814787439486274475,8942771979259940465,9205018684057951003,13747180383464140727,15833457537597685437,13482566390187137972,16985829330361479611,17360173270875879857,15847001519886757073,14526857848474963931,13193798414677226169,14538199712942292921,1090145754087537081,14662537230281734594,13218376198868921467,11609050270598762385,131922365755879]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w11,w0,w1,w2,w82,w279,w291],[w11,w0,w1,w2,w82,w162,w275],[w11,w0,w1,w2,w82,w291,w366],[w11,w0,w1,w2,w82,w291,w369],[w11,w0,w1,w2,w82,w366],[w11,w0,w1,w2,w82,w372],[w11,w0,w1,w2,w82,w373,w275],[w11,w0,w1,w2,w82,w275,w369],[w168,w0,w1,w2,w359,w82,w291],[w168,w0,w1,w343,w19,w82,w291],[w344,w0,w1,w2,w19,w82,w279,w291],[w344,w0,w1,w2,w19,w82,w291],[w374,w0,w1,w2,w19,w82,w291],[w316,w0,w1,w2,w19,w82,w162,w275],[w316,w0,w1,w2,w19,w82,w291,w338],[w316,w0,w1,w2,w19,w82,w291,w275],[w316,w0,w1,w2,w19,w82,w275],[w316,w0,w1,w19,w82,w132,w291],[w316,w0,w1,w19,w82,w291,w375],[w316,w1,w13,w19,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 633 [8920394577559560091,12837505788706716619,11684230477582901753,13230343288402272930,15814123577912562105,12747328205994318747,16225233172782873017,13382335764724251059,14514106613968648601,13385005666825715126,11091270747626871697,11646837963562749932,8920253290477551217,13164815428160814027,1581249048447002289,1953273729060026809,17370221107810888812,1989706394823354128,13972166116180564892,10452606734607028665,2171833561658102009,2446052307355443101,2195472776236225767,2443181468707354082,15851539295135590174,1122120868124285849,11056593379092173024,10563037877609732535,11086624076225240503,11037648881942849948,11219585500317849899,831866474110687673,14644646931646492427,10025576317719195682,7358093381924348557,3714100139811801867,6561226618435592843,2716237521218658082,17492764588102507583,7110253357632216026,4268158125359211022,15488483510125955874,12622512832120175389,7398483733784437421,2171777051202728890,9317979604824264075,17593377059132258737,13128620954957793285,5016363300766346,12779822984626767125,12336257633129183101,15067061242732298008,1253401134401130720,4947808621701173595,6564234712755081930,9489518815127676337,4904766594917022603,13320669986185579915,11875020028093040053,9849983443446505700,13915590462063657432,16265846046298217676,196751677192213]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w376,w0,w1,w2,w19,w82,w291],[w376,w0,w1,w2,w19,w82,w366],[w312,w339,w0,w1,w2,w19,w82,w275],[w312,w340,w0,w1,w2,w19,w82,w275],[w312,w0,w1,w2,w19,w82,w162,w275],[w312,w0,w1,w13,w19,w82,w291],[w312,w0,w1,w13,w19,w82,w275],[w312,w0,w1,w19,w82,w132,w291],[w312,w0,w1,w19,w82,w132,w275],[w312,w1,w13,w19,w82,w291],[w312,w1,w13,w19,w82,w291,w275],[w312,w1,w13,w19,w82,w275],[w341,w0,w1,w2,w19,w82,w291],[w341,w0,w1,w2,w19,w82,w275],[w377,w1,w2,w13,w82,w291],[w378,w0,w1,w2,w19,w82,w379],[w380,w0,w1,w2,w19,w82,w275],[w339,w0,w1,w2,w281,w19,w82,w275],[w339,w0,w1,w2,w19,w82,w381,w275],[w339,w0,w1,w2,w19,w82,w132,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 594 [12914401976287708219,6027288802449539532,2175486618059776270,7796738883806315521,16103765271063653495,580973224847612272,1731642925059151711,11207554032019235320,7364342620956963163,9851777092297460504,10052802620008008577,2126688059351686029,1238545975178429983,9335602397336221739,15789105183938056991,1565706565909329336,10199269631379256234,1564210540180084145,3142129015305089877,3556451817071777201,13157414245483776817,1349016219660422040,10199856607794834190,12360317274114067243,5740715476838299787,12328807190591830144,1401538752916360,3110729699511361929,9853515957809982344,12704561111558199512,9250949075135699642,358346145123168152,2173854209127133665,17877297718963503793,16940484579840459154,12181679534148334059,14646993253404642890,16475076320901667868,17417968545300190352,10952914620118686485,10916078130473676040,3713645574904565765,13095130551584744153,13958874326161806133,16289077714070027283,3678879311439470081,13220343691890439352,13242988307440983133,14396802672899246221,261010091777662263,12347565845985114939,4176542445958012469,9333871869804852127,2162672324091186947,95501147]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w339,w1,w2,w13,w19,w82,w275],[w339,w1,w2,w19,w82,w162,w275],[w382,w0,w1,w2,w19,w82,w275],[w383,w0,w1,w2,w19,w82,w379],[w340,w0,w1,w2,w19,w82,w132,w275],[w340,w1,w2,w13,w19,w82,w275],[w340,w1,w2,w19,w82,w162,w275],[w0,w384,w1,w2,w19,w82,w275],[w0,w35,w1,w2,w82,w291,w369],[w0,w342,w2,w19,w82,w275],[w0,w349,w1,w2,w19,w82,w291],[w0,w1,w2,w288,w19,w82,w275],[w0,w1,w2,w343,w19,w82,w275],[w0,w1,w2,w385,w19,w82,w291],[w0,w1,w2,w330,w19,w82,w275],[w0,w1,w2,w356,w19,w82,w275],[w0,w1,w2,w281,w19,w82,w291],[w0,w1,w2,w281,w19,w82,w291,w275],[w0,w1,w2,w281,w19,w82,w275],[w0,w1,w2,w347,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 747 [1766659804962194104,18164381703120062513,13527406037732930016,14499834114923400,267176193159431295,6600858385214667184,16166756187624814095,843497732830148017,3867285163095886011,3870202708678458142,5443460198946827187,13283498883825539147,15891192677514557530,12683134407096893667,16176938691973551029,11277031611033485328,10212063654665380040,12704742544105495387,6560718864481213189,16166756380898341951,5425480240667820850,3553346185482744584,13169009222670494995,12807312409435944897,17417044604054128332,1975721356747812005,1971481092021848939,14251990909801853920,14249605574622557632,14492079752991846592,17705261422201083892,3802645286722193677,4903327366407532590,3227704467942585802,6664302893508340736,12913427281350385435,175517242058814161,6632778138459838782,14525008064642335929,6583030308228692724,4601430768669831775,16181486367444523866,6655250425431262128,1050237979549811897,13978532290248258399,4880093307550938549,3714778290274997307,14635604548112833433,73662487122879035,14510317684137198862,57734105013212345,5842817399411569377,18136201368276251563,6867148365628497974,13525630107231752207,15789263518063389620,5570108673624497015,13422033706886410464,13311436845536621736,16263696415870989003,7832254311990802609,6483973670778088363,3726935093274777864,13311439118687994803,15207442712299783931,12748487246098199764,17643898833298832308,15813822432647494520,11458055043114457975,9446321781437389301,13279879581206612417,14455600440703590644,12648451584779845049,132]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w1,w2,w386,w19,w82,w275],[w0,w1,w2,w310,w82,w291],[w0,w1,w2,w359,w82,w132,w291],[w0,w1,w2,w359,w82,w275],[w0,w1,w2,w360,w82,w275],[w0,w1,w2,w19,w82,w279,w275],[w0,w1,w2,w19,w82,w279,w369],[w0,w1,w2,w19,w82,w293,w291],[w0,w1,w2,w19,w82,w357,w275],[w0,w1,w2,w19,w82,w387,w291],[w0,w1,w2,w19,w82,w388,w291],[w0,w1,w2,w19,w82,w170,w275],[w0,w1,w2,w19,w279,w275],[w0,w1,w2,w351,w82,w291],[w0,w1,w2,w10,w82,w279,w291],[w0,w1,w288,w19,w82,w275],[w0,w1,w330,w19,w82,w132,w291],[w1,w2,w347,w13,w19,w82,w275],[w1,w2,w13,w310,w82,w291],[w1,w2,w13,w359,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 714 [9286476858283556992,135324284642658312,13093520465686284736,2444530879054428250,14662909819520934686,1065994925753179773,3369505467500736994,15856008774921904738,14644804234823000587,8020351494792159804,15806522383921286656,6632689940692753420,10556240241048161500,12818145013156028379,17573098721012200653,13096685184516415737,12736397177929449677,6409969301243086261,16371417756297592249,9164876045889158577,11182494309376798213,6578365271513959436,1247316070783725387,15802105642624676187,15254730006538188215,15561561450537500165,2466618010412366235,14249195273753703483,11718896385530840565,6574747261233574450,1288051155996525371,12758024134576853216,1519153523604107477,3691594928694867377,17417869902127739963,12302333465312570375,12347537693823781803,10035062560781972283,6570227138883862413,13092564229759481266,11194641620936180661,1014635603730739469,12779834049312436571,10232582140503208885,6632917539600765923,890405458640899148,2295593977284518748,6618917321460898719,16301638891405003867,16412118954961780879,9007753202971247090,12636603979425167321,12818030676076035996,14654497691542223743,2787762713999307715,4331352593191805500,8840450136945402396,17573177322082778495,13096685184516415526,12736397177929449677,861534560322635189,16367758581595176377,16298577855644024241,12007338285330736656,3136928664564966956,576884618836375708,9826724406343878812,9928327250316069320,17781867744184928712,4032630692033220505,3371101320654289487,7797128222183525374,16135426113164915128,568032309821880400,4353921374818263582,3758552032]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w1,w2,w13,w19,w82,w279,w291],[w1,w2,w13,w19,w82,w293,w291],[w1,w2,w13,w19,w82,w162,w275],[w1,w2,w13,w19,w82,w170,w275],[w1,w2,w13,w19,w82,w291,w331],[w1,w2,w13,w19,w82,w291,w389],[w1,w2,w13,w19,w82,w291,w366],[w1,w2,w13,w19,w82,w291,w346],[w1,w2,w13,w19,w82,w389],[w1,w2,w13,w19,w82,w366],[w1,w2,w13,w19,w82,w372],[w1,w2,w13,w19,w82,w373,w275],[w1,w2,w13,w19,w82,w346],[w1,w2,w13,w19,w82,w390,w275],[w1,w2,w13,w19,w82,w275,w369],[w1,w2,w13,w19,w82,w275,w391],[w1,w114,w13,w19,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 101) (nx := stop_x_6) (decHints stop_P 567 [11664998594782113291,8893619069048185506,4926108966733578086,18333884690589085920,3038309234566458280,8893619068511207470,6703167723138350882,940426386219626308,1737614871177997192,9894276787315479941,15063710624559009464,15273973632783122640,13297246820558705025,11521046357605881886,1017990132934608572,1085235254324020260,14612081555670180868,11647119093511456442,16247610296537669185,13873340553782894625,11534001337229084346,8870685753716130209,12413053095797357339,6784312661278230542,1099514797596740138,16247699358032656526,13957187538002133057,1489715849573032378,1576745735306797492,16265525973982515246,16263629293415570961,16144865773400387090,4469789706561773744,1432210737045833186,11028761883829137632,1746054188244146176,108333265913914288,4516088022282143278,6845750893309772257,2166100445500644901,11024859751690334254,9834445587536707808,2309272966859882987,12253155904989217,16754789817551784089,1060747793571256337,9843049280656256334,16048727352226107273,16437602680320769925,9853064621906973105,2454776375905920189,1092219238760929]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ stop_d_7_7)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 stop_l_7_7)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 157 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w361,w0,w1,w2,w19,w82,w275],[w362,w11,w0,w1,w2,w82,w291],[w362,w168,w0,w1,w2,w19,w82,w291],[w362,w0,w1,w2,w19,w82,w132,w291],[w362,w0,w1,w2,w19,w82,w275],[w362,w1,w2,w13,w19,w82,w291],[w332,w0,w1,w2,w19,w82,w291],[w332,w1,w2,w13,w19,w82,w291],[w392,w59,w1,w2,w19,w82,w291],[w392,w11,w0,w1,w2,w82,w291],[w392,w0,w1,w2,w13,w19,w82,w291],[w392,w1,w2,w13,w19,w82,w291],[w306,w0,w1,w2,w19,w82,w162,w291],[w306,w0,w1,w2,w19,w82,w291],[w393,w0,w1,w2,w19,w82,w291],[w394,w0,w1,w2,w19,w82,w132,w291],[w239,w11,w0,w1,w2,w82,w291],[w239,w0,w1,w2,w19,w82,w132,w291],[w239,w0,w1,w2,w19,w82,w275],[w239,w1,w2,w13,w19,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 1514 [17348397152130183219,2440933534461055005,17429905954437144119,3728729747984867132,3471774900441833486,14178950991596013001,3873313063683802560,13375969865323825438,14246501567973094837,2861951993255046708,1018077073766031995,8260413854868484715,2174129360710285554,18135401936805932445,15707398787699809550,12896940423561228217,16355835775556591151,18128166763235520433,5936422293271369452,7562153648628370981,6411069844827056674,13309900961172559093,11383969135605764272,2572602882029992738,17450816210400422702,2498045023470361876,6583083476791570986,1324729814407849554,13452500878407949345,15865654536627214552,14826465398626049474,16378200077299299261,2175535736446398656,17524980388696548215,3329344526789885723,3750998076818710613,18090074991631307587,926716830148201723,18284542743916176220,18148132320557517122,7714209742790589403,2768040736826896614,18244327412159984102,12999095958723684076,568032363791270624,4630738640492970526,10516996105478900539,4265934322977681632,3907500305351360739,3585740635770665526,17374310477707738291,10137514402926819,4914626984052786180,6678023628155199011,16392576954074422445,16286954811211635458,432954877588219568,2484623289341840906,15140522378462623919,15767740210288529634,2441100548440699322,4774451406739218558,1984664361322537984,6988469874213290416,17938236535994409696,17400527633743274401,11385449514234142755,2593949294934946273,567768021845795102,8986666980207616286,16692012472260343675,12038393844886202144,18280870318910269207,15785381744350125051,14968170435862130959,12819283107335901438,13191309283513317791,16715974212161878431,1612363520385879987,4905868742957493099,1154829946231854405,576743524495000240,14175163029758476552,6374804663638432458,1013311031561401617,2423747633971900779,17400527633734779201,12402371038612087008,612518969333427336,16210954180402602270,16179183727350390296,12731878891950506256,6225412258280266533,13381289623693835072,17602771160368711409,16429231771541052196,3174531632649747251,3535852623610458819,4373870663170734606,4629716100872102715,4629771061632900928,15806657182365398083,13289942760043952239,1991138287652554165,2175607348793847771,4855732395721825243,16929924020711940931,14059178878980805539,16373744891885505329,5516262899792276208,14893363414933118488,16221457751832523973,7714139968915975735,13238245668933668715,16333189921117028648,799627188883564048,14245942329673386843,8875664684531913251,12856385095749806002,3153129066876702502,18001418753479197435,12819303918594805072,8638638136472992217,13230339260943594023,8206246985457532121,7731367660020309915,13234428164562373483,2748956411430074295,2762154777292157610,813756313687377478,383458971099485479,12745269468975137115,508344967761956356,4252245787545720590,1031340072374563808,6102911300658197216,6562278203466391115,1035921503543448049,7642153826722571883,7219515455637087782,4912876341994513990,2603608891919355403,10032916077375276324,964269695036]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w164,w0,w1,w2,w19,w82,w291],[w164,w1,w2,w13,w19,w82,w291],[w271,w59,w1,w2,w19,w82],[w271,w11,w0,w1,w2,w82],[w271,w0,w1,w2,w13,w19,w82],[w271,w0,w1,w2,w19,w82,w162],[w271,w0,w1,w2,w19,w82,w132],[w271,w1,w2,w13,w19,w82],[w363,w0,w1,w2,w19,w82,w291],[w395,w1,w2,w13,w19,w82,w291],[w59,w135,w1,w2,w19,w82,w291],[w59,w0,w1,w2,w19,w82,w275],[w59,w1,w2,w396,w19,w82,w291],[w59,w1,w2,w19,w82,w357,w291],[w59,w1,w2,w19,w82,w162,w291],[w59,w1,w2,w19,w82,w291,w275],[w59,w1,w2,w19,w82,w275],[w59,w1,w13,w19,w82,w291],[w11,w135,w0,w1,w2,w82,w291],[w11,w397,w0,w1,w2,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 1386 [3174516717576135778,3037156961160209090,12830276716284986059,16303666453262050083,4761503566437433920,1088493769540624962,13676805008926644661,13958258014033141285,2967690851777188285,1020669012556802830,5093333351104653862,16285264755586892302,1088493769462850626,1138655279711067349,2180344906688376021,7706149409495720993,17421882959269900059,14114328524031143920,1837341707808636431,1786098835716045183,17785120608835174284,13177445802732347760,10158973951221121279,17586309956845703163,12031043626687277888,15125241452676301007,17369531404207498998,14357318867205164912,8579630824138785150,6774452741619975953,6777089567213281323,85302340380266497,17405440664758267662,10146880254448046032,14776149353994981195,1366509395041356824,15073287307911034577,3412973234492501365,1238328359934485757,4255342753708249056,3337200673780594144,8495109295985491531,17703955301718769454,6805473137603318226,16481221540885213269,10445288380925276433,16478974164887223061,15199931447086890513,12746677150905209089,16676355660852393444,75066940447528277,1346839900725428476,17928002789107141772,13946751904677433296,7859114970219289288,1366515730880534287,12759532072241955825,13901124046641474410,4299707608365976242,12329918771079756715,12950868947356068636,10127565266706577971,13174957114665931935,4229811429751872281,10108885380094433971,4229261971909406573,12761717766359816883,13092433690659303706,2248509188709002005,5094814787590337334,8883266583924917437,16074224419767337396,2180324066385085489,15603796098758196507,2387219109012193611,6781046930576318753,16578847832578352097,4661426500334717764,8883266432765346074,17298330628556644123,1423703722335011877,4329016001445306642,12118837409354720,14917345493577162795,1287751330106248717,3106923751630638595,16937491401423195199,15488125481625252064,4479693919691731168,1347333981666927281,13740811297394600747,1612638727373253406,16192330586481104102,2385255348968666800,1288048327162667324,1039134247560393665,1423440810924314848,14116020665178115007,4602874420948729451,4332991391763314352,3152849322799514300,17374337382340086730,17874571970672016512,8880114368167754880,7701421379657032160,16190975119239046206,16192323783244857359,2387237414448675873,4328487817029401674,9292187480593480828,1094093296245963580,7989663150960935982,4479693919679963360,12106382695326385,12784359433433590571,3102419259908362930,12766466973926227984,16933793047242612414,1288165746628082155,13564608066391906016,11457455553072130818,1432902374587322119,12766344924529499691,16999701770583020210,16577365287846932145,298400754290386617,8133716362689754116,1953198533741361099,5655355472683456194,8919236979295575916,16651962579408087822,18095024047727634336,8219652205835920399,16654612804731564590,13035407515476683729,13210456060243442556,2278014310315531815,9136078277539471858,12043178919490283303,16665850542737647399,16298089960722988977,16653785748602625653,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w11,w0,w1,w2,w82,w162,w291],[w11,w0,w1,w2,w82,w291,w373],[w11,w0,w1,w2,w82,w291,w275],[w11,w0,w1,w2,w82,w275],[w168,w0,w1,w2,w19,w82,w291,w373],[w316,w0,w1,w2,w19,w82,w162,w291],[w316,w0,w1,w2,w19,w82,w291],[w312,w0,w1,w2,w19,w82,w291],[w312,w0,w1,w2,w19,w82,w291,w275],[w312,w0,w1,w2,w19,w82,w275],[w377,w0,w1,w2,w82,w291],[w135,w0,w1,w2,w19,w82,w291,w375],[w135,w1,w2,w13,w19,w82,w291],[w109,w0,w1,w2,w19,w82,w291],[w380,w0,w1,w2,w19,w82,w291],[w339,w0,w1,w2,w19,w82,w291],[w339,w0,w1,w2,w19,w82,w291,w275],[w339,w0,w1,w2,w19,w82,w275],[w397,w1,w2,w13,w19,w82,w291],[w340,w0,w1,w2,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 1748 [14730373659581591986,2002813716742137804,7825968054848396155,3153289543782871707,13986810116896335655,2003200757451925447,14757340966286007147,3153006533478061979,14014117233978755018,8356912575769153063,1973414174186535835,13839541228610368251,7816831411771334358,2002814286411315119,1955039956431477627,1955039615558356770,8970082970697183995,13375603000760925906,71725226680835807,3436998562245231211,18013203313008374202,13573598033367513367,13672574086162476145,2194012496299474366,13743274804951636891,13672006509351780031,11212680071654531767,18105307333344165815,18333918538314466319,13382924267070599556,3169174671957162866,8149099883909265678,13407989807879729659,7347445957951404450,4683660118225058679,8350432297826586363,1288788082227407646,10806178378792640043,8154658909003510399,3104969648927874603,1112657455469474091,14830020080393667684,4018251172308563661,6073039248791665678,12333866777233620052,8965396282716552206,10055316113546134140,15383260412920957819,827647844430627361,6225412258282130443,4703020311535684162,14144893524739080478,6583088315455615420,10322843275220237890,12302748023202378999,12883897796488664148,2002847352830608072,2791283764647172892,2105630299596044838,14026737859789210171,2603434907143513163,13603319266056846372,17060142040416567729,9294242925994818593,17920416388236780895,10023758344138506904,2097163987003869979,13309989074693045295,10020001991843589266,13376196195264874955,3842330977948121779,17920241330815738133,10028129579917323237,12802383175677886750,10199856607378585778,12336391901093661483,6911665929444700849,1216831797766648086,1923946000042236595,12875940881381405363,4268103443177247924,12948224091184905109,3688721394047689491,3692436675305714447,8502146187044006699,4518204548739849051,3679215602300927667,2159759004073112335,13342805642192506800,11438774593302868660,12902596969091399351,17722422226785801491,2227921799973015339,14552042574427706865,1288787323950064305,3110598533450511147,1014068484442185707,12915956408164487395,12731883618831315198,6292932444344594620,16602506720705563422,136548396806824120,1926814323159852318,16362615444130476449,1528183814205684480,8954921875155299243,16149909435069480381,9318318508438484672,13782902081507689295,5353124400580545096,7040387665327598158,4986011604395090958,1954070417466441758,12757308724833466559,2427917448951368448,4719279970027905307,1013311778833963822,5353605868623750160,14646203087963440453,1027739582032290916,1234800034819990587,9853064621906973106,2387225677896200893,4810939782268039457,11834126888982737964,16088349580302860516,13016709397476163873,3078969299017162307,3467409913112391451,3076709628465230339,3459661844611018923,15288668244127264943,1029651150327990861,4270455216677176348,4878600460417872996,3811177661544291904,16266388033304513460,12696504666632726513,3493873555329053409,278431542217153283,5845093824150078256,4252870549282715672,7134743804610171707,4612780034032142464,4454116114847294275,4300993781237611443,3675415818645211075,13279914486306897968,9660748381933133268,17836310426315111711,265777416529334112,5113852598392004101,959126590057919472,3462757976340716792,13537061524222058171,15977607760745192063,17643904113458264883,3727757816068291368,15345132544557841567,12746993504817794355,12818975626306415200,7379141533559056311,18159048485912976996,9088517820660329995,289393745959592416,16361015862146186260,16072784948528614912,9155262849219430417,995301031048578319,1116714620241841198,11241000270057999600,11244419192266165260,11283205365006070847,18275382559141119695,63125106804596291]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w371,w1,w2,w19,w82,w291],[w0,w398,w1,w2,w19,w82,w291],[w0,w1,w2,w343,w19,w82,w291],[w0,w1,w2,w399,w19,w82,w291],[w0,w1,w2,w330,w19,w82,w291],[w0,w1,w2,w114,w19,w82,w291],[w0,w1,w2,w400,w19,w82,w291],[w0,w1,w2,w13,w19,w82,w291,w275],[w0,w1,w2,w13,w19,w82,w275],[w0,w1,w2,w359,w82,w291],[w0,w1,w2,w19,w82,w279,w291],[w0,w1,w2,w19,w82,w357,w291],[w0,w1,w2,w19,w82,w162,w132,w291],[w0,w1,w2,w19,w82,w162,w291,w375],[w0,w1,w2,w19,w82,w162,w291,w275],[w0,w1,w2,w19,w82,w162,w275],[w0,w1,w2,w19,w82,w132,w170,w291],[w0,w1,w2,w19,w82,w132,w291,w373],[w0,w1,w2,w19,w82,w132,w291,w275],[w0,w1,w2,w19,w82,w132,w291,w401]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 1491 [2180838631388627173,5336276018804339779,2036124883951390478,4878589538350642500,3675471101501850382,16502086366538968688,3335977533891949313,16441589750465184741,4739136227859555488,4878706151264699420,16479204842116170510,16540358182501625457,4268957585616739953,795701886496187046,3714919026469317742,135959627385857547,14637292670217759922,4180763371481932895,3676002395356791604,5625528854188454656,4229413444036989974,12880546390738254515,8134990985590363108,14396725008309047598,13089049566399372401,6283491136176536083,11666190718164330046,16191220079686719206,5473529473706013376,2432537727028035810,217211412081189579,14933377574951271171,13768702823628475914,4945412073856450855,14331777981513811783,5412856043862549682,1302171761461224734,11918155678438161591,16517817030967125413,3052985686226706033,7929517765661695594,12818720132084665132,2162824184136098272,14638700388699045047,3475377423062553935,9240913508434161712,1189091589139652736,41077783388027904,3118819734750365436,12875940876332087371,9944370375104162694,13080561899320949386,231992021557990837,5207060858630454075,72193299895289984,195953874470371646,10281768648140587024,17319709543538536683,17339735943391744386,3110600526317156528,12771693195116119224,3103226620831011298,3105279419954147627,2213658543691579231,2159565850460401541,2215403582083577969,7984669250162493675,849805990690687950,2675665105832325934,3676502089139511243,57206163203411120,13722414456426974451,143564738149803579,13982325591178611500,6566873851750391283,12655726237254242082,4349136501627423743,2034724723840830363,4319827198084514608,3696911994460364851,7043185356379470592,16190975119316642410,2441147539508084767,13919431467130338364,1288237011790314027,14671386735665203215,7052668063897558076,217214985404735502,5050239778919889667,5434520298526032198,1880906319792917259,8626499355093719834,2756566525180978462,1562937479565912646,14734729347580682368,8938379433723063244,2308534101412055676,8558928894655049952,10662372541475391488,4054166255378838331,64463613003606851,6103701699107882526,5407498261171809867,108236961253799691,2193383868591777202,6573912953605711109,4268114695270128435,5405818959018812468,504951747391259824,9249141222932487767,16480161005127906767,12635712001597714041,15416203169368699153,4277018113710387685,4760623532348736347,14705859932436762945,6565705175563721579,6592015429195731839,6563347066982163067,5063871705917381547,859604220975458994,8970163152262859740,10064923790579346882,8925144402690374508,3691644743241751586,25689076739866939,13676805007489372450,9100460607186033445,16216988734114712427,13179581955095765409,13083232559470836599,12948186561190247194,4268033909131459491,10026615951722602837,6587406252202102155,1564351368204444011,1926048472161287051,303167542342430]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w0,w1,w2,w19,w82,w132,w275],[w0,w1,w2,w19,w82,w170,w291],[w0,w1,w2,w19,w82,w291,w379],[w0,w1,w2,w19,w82,w291,w366],[w0,w1,w2,w19,w82,w291,w390],[w0,w1,w2,w19,w82,w291,w369],[w0,w1,w2,w19,w82,w291,w401],[w0,w1,w2,w19,w82,w379],[w0,w1,w2,w19,w82,w366],[w0,w1,w2,w19,w82,w372],[w0,w1,w2,w19,w82,w373,w275],[w0,w1,w2,w19,w82,w375,w275],[w0,w1,w2,w19,w82,w275,w369],[w0,w1,w2,w19,w82,w275,w401],[w1,w2,w402,w13,w19,w82,w291],[w1,w2,w13,w19,w82,w162,w291],[w1,w2,w13,w19,w82,w170,w291],[w1,w2,w13,w19,w82,w291,w373],[w1,w2,w13,w19,w82,w291,w390],[w1,w2,w13,w19,w82,w291,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 1517 [1157958498166840907,8024107684549628335,8783344507515561139,16857783944246874414,12794996271037182437,4488899037639152403,2003005795984379457,16441600744684368158,12833881411945870016,6568540447485012929,12808488150438780443,17703961252713349601,2182903603579303122,1094908103336274817,12985623982958915123,12919470759920687076,16513343529081318452,12943595619006427441,2034698437688237650,6508745614893530291,2530446863736300859,3694081023144100864,9100442493102830404,3657849992660398565,3472809636479314958,2187517115714121774,4373870710133809923,16517890975837119772,13097116718134746688,15878827099774851880,3174548200904319836,12888224677018841522,12978866021585919544,4990039178350959692,18320764519462159630,13843486592649775360,2176863379160768027,1957955617932975604,4747775163999477550,2175768308124094026,4624688571886619828,12878069920175502400,1564351629444715192,1780541722867229411,13092346932777200603,1351329667179799317,16362454937007893324,4373807870512280242,12939108786680673052,16650338547710762554,5410779419912379985,3111552705591633278,6283491134198190565,2158354536705905589,4620222643954905171,8409122867894963011,16553247822687797038,4495636224175190897,12818790503552528863,3467301737058054960,13065986299989714179,7137707940613406211,15806509847806173411,17829570716517773727,3328219230353775641,15851534952957550128,208013817322180991,3328230208825045475,16406666447208918576,9259492325505521200,578729801019304832,13096782385816416305,12780138203821366034,5417323146468246978,16225303954353492451,18091867960857650097,3832061004698876891,3522859578671707422,9259541928818391642,12718306692635963871,3268650008004540421,6631819581479443292,3873253302070736751,3239435356720893742,16390558054705790393,5502092367394693906,3473123529605313251,1021052152118447664,3328542046411328945,12766398818302242352,6569368407450698429,1491504201211128667,16362454937007893324,4517923058588136115,7058060852444739374,4785966043523588323,16261561586956413988,18313371175073475265,6871070433819196168,2158123480858627648,2381914108388827779,6553213662660928578,13240778884124094235,12804209497079488064,7728932602931776272,12830298732000358628,16475313208502722993,4485629254679905441,6073682759967383109,1028989069039874532,6627047839546585211,2612966354873888513,2169552062352886667,12746430822817254593,1953195254555905222,12174562680604705202,2169484056377995906,4747277452600623540,9508909842742346050,13240778912582132740,12804209501374455360,12685233547155028720,12830305298357633088,559145832421204401,13250720421573338142,5336284228499480131,5166759199427900340,16430272762691484430,1954072455427450370,71723410905766893,5093822328091183232,10028407079451079232,568583868226668722,1963599240343172324,9885928399968290740,12772853128395575232,16334923272324584114,3169411227790065681,1216089732548048939,12326385245769247531,1349007008677761323,10284228997360331674,9885928465550950273,12774504633426773295,18162657669100347070,1187802323569142763,63347330584936720]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w1,w2,w13,w19,w82,w275]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 44 [1288787598828024497,12876120273786453547,16994600036629949970,2440700790187094302,13741012393884065273,64359426846]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 101 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w362,w0,w1,w2,w19,w82,w291],[w392,w0,w1,w2,w19,w82,w291],[w239,w0,w1,w2,w19,w82,w291],[w271,w0,w1,w2,w19,w82],[w59,w0,w1,w2,w19,w82,w291],[w59,w1,w2,w19,w82,w291],[w11,w0,w1,w2,w82,w291],[w168,w0,w1,w2,w19,w82,w291],[w135,w0,w1,w2,w19,w82,w291],[w397,w0,w1,w2,w19,w82,w291],[w0,w1,w2,w13,w19,w82,w291],[w0,w1,w2,w19,w82,w162,w291],[w0,w1,w2,w19,w82,w132,w291],[w0,w1,w2,w19,w82,w291,w373],[w0,w1,w2,w19,w82,w291,w375],[w0,w1,w2,w19,w82,w291,w275],[w0,w1,w2,w19,w82,w275],[w1,w2,w13,w19,w82,w291]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 101) (nx := stop_x_8) (decHints stop_P 1258 [6968806276057140795,2025527373267431274,12614132374032507334,5977374273201049199,13694054740141521126,18194537856007020091,9159824121419461296,13339449048642879420,1033028916577980643,16556909695379621164,2178463609254897056,18095186983018025909,4259937985142845505,2178427967799970590,2184777647445373671,14279857104343092795,16618535546874366818,7151547686466642368,7367676113291970107,5814346671892358574,10591251894451183115,2163266389560959733,18230850820958269189,17308737646308033712,1022128888589258690,11486981381188972789,17675303989758882998,4566456125709154160,13899813403760095480,7043883420643372130,7281864021201368604,16603380272563881531,16577378729350571696,16574918876304664496,12820060277121114608,17295484738269506470,12546930389293260993,478496830204372918,13540844599210273286,3389556656190719463,16695092050167719868,3419634266133358261,4682353769437926905,17506634550680662506,17682808841004249695,13054900408275756469,12084596312572798374,2185512224562590990,5901883654806387515,16875260616690044702,6262851677231244977,3744150584305800426,10329661832437088485,7444948383310679636,2188362227421263118,2262600618231610171,7234300893414704710,12733000717521958068,8121310298525185204,16501564999451369262,3198334079041828609,2191579980581462198,6227703637402328092,4268038523468538806,16192101296190649318,16551840129972117079,7738280501796216321,12546929737356195342,10805840278991648302,5748394074708514548,16623326068814604159,7686490844452795072,13236580346078149610,4252889463477191975,425506277145368052,7236491901071323775,7234016878230172772,13887909811362031190,12916166171483697340,3189462453499661136,807253397673292788,11481733190323402684,8789420701573209032,1970172055451012463,17798726047909036191,17318750258457370633,5129408653560099042,11480211685057129275,16499939619942802168,1099708988250349334,7734570299607948969,16870039091141094414,8887774378170100313,16870056614608706574,1747274565504569168,13335020997392895803,7233914013734954083,1093877051115725924,12734332115441602748,835119460146452223,13887253258520501819,2285576516684988658,16407563149764444415,18138229951296391681,17590004621462453119,1025420983918510263,13131154011139208272,17327863580015370726,12349949844446395221,7718672225508698207,11798844073721932814,13900274366402769850,4312464596314154929,4970484422541683470,3959366728307900650,11093898534585066736,4292479858963790672,9583219531941371963,15513772605737487147,16408299317233538239,4602630113166865584,8583705526922105644,1025504297084727275,17555791881822256527,4276015855643370485,17807016578147137294,2178366142713807729,3169772502483657653,2246119719961032079,6871137921763768183,3119634621878237690,18254426121053273419,13024362567772752715,13519615178315341682,6302020162304289618,12820074937827948319,16698198299699580902,18431332717182281713,3963103796254625574,3642069480559]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 18 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w19,w82,w291]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 18) (nx := stop_x_9) (decHints stop_P 39 [3427795874162023980,17879081558139083941,18315079347136838561,5739028098770148352,5709260427975208866,73614582846206]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14900724562551045119
def wit : Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [0, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [10, 17]⟩], 18⟩
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := by decide +kernel
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, by simp [PEqualNP.MetaComplexity.FanInTwo, wit], by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 10) (p2 := 11) (p3 := 43) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_130490__k13

theorem PEqualNP.Outside.V_meta_130490__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14900724562551045119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14900724562551045119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130490__k13.upper, PEqualNP.Outside.V_meta_130490__k13.lower⟩
