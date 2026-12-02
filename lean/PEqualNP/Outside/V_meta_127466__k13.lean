import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127466__k13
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
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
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
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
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
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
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
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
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
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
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
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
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
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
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
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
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
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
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
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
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
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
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
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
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
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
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
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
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
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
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
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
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
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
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
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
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
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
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
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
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
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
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
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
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
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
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
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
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
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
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
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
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
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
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
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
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
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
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
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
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
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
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
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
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
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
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
              | nil => intro _; exact List.nodup_nil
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
      · simp only [hkwu, ite_true] at hi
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
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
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
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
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
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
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
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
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
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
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
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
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
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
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
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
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
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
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
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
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
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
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
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
private lemma nm2_two_nots {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true)
    (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) :
    2 ≤ C.gates.countP isNot := by
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  by_contra hlt2
  have hle1 : C.gates.countP isNot ≤ 1 := by omega
  let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
  have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
    intro p hp
    rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  · have h1 : C.gates.countP isNot = 1 := by omega
    obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
    have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
    have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
      fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
    have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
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
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    have l23 : (preW p2).length = (preW p3).length := by
      dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
    cases hv1 : gval p1
    · have hv2 : gval p2 = false := by
        by_contra hv2t
        have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
        have := not_eval_anti g hgop hpre12 h2t
        change gval p1 = true at this
        rw [hv1] at this; exact Bool.noConfusion this
      have hv3 : gval p3 = false := by
        by_contra hv3t
        have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
        have := not_eval_anti g hgop hpre23 h3t
        change gval p2 = true at this
        rw [hv2] at this; exact Bool.noConfusion this
      have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
      have hw : (C.wires (x p3)).getD C.output false = true := by
        rw [wsplit p3]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
        rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
      have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
      have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
      have hw : (C.wires (x p1)).getD C.output false = true := by
        rw [wsplit p1]
        apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
        rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := nm2_two_nots hnm C legal correct
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 9838263505978427528
def w4 : Nat := 17216961135462248174
def w5 : Nat := 17506321826814554866
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 1012762419733073422
def w9 : Nat := 18374966859414961920
def w10 : Nat := 15914838024376868060
def w11 : Nat := 18085043209519168250
def w12 : Nat := 3472328296227680304
def w13 : Nat := 18446462603027742720
def w14 : Nat := 281406257299440
def w15 : Nat := 14757170133961801740
def w16 : Nat := 57646071807790284
def w17 : Nat := 18446742978492890880
def w18 : Nat := 18374967735588290508
def w19 : Nat := 876173328588
def w20 : Nat := 225176545447116
def w21 : Nat := 71776119077928960
def w22 : Nat := 18374686483949813760
def w23 : Nat := 14699974363705298124
def w24 : Nat := 14699973487531969536
def w25 : Nat := 18442521884633399280
def w26 : Nat := 280375465148160
def w27 : Nat := 10127624197330734220
def w28 : Nat := 4919131752989213764
def w29 : Nat := 9291067801709084912
def w30 : Nat := 47851476196393130
def w31 : Nat := 13898320521606512864
def w32 : Nat := 9799982325021313024
def w33 : Nat := 18413248040372076424
def w34 : Nat := 38281180957114504
def w35 : Nat := 8574984534393648896
def w36 : Nat := 12249977906276641280
def w37 : Nat := 2497847057451721386
def w38 : Nat := 14766965554206919918
def w39 : Nat := 14719114078010526788
def w40 : Nat := 12259548201515919906
def w41 : Nat := 9259542123273814144
def w42 : Nat := 768438411859724970
def w43 : Nat := 11574427654092267680
def w44 : Nat := 14757311369666396288
def w45 : Nat := 18446639212082995360
def w46 : Nat := 18446550907555369040
def w47 : Nat := 18446650250148948650
def w48 : Nat := 18446727516610621680
def w49 : Nat := 187647121205930
def w50 : Nat := 3526372316402430192
def w51 : Nat := 264913582878960
def w52 : Nat := 3674993371882992384
def w53 : Nat := 3675217672255110912
def w54 : Nat := 18374742559042843392
def w55 : Nat := 5787213827046133840
def w56 : Nat := 14757170082422194176
def w57 : Nat := 4539697694678990592
def w58 : Nat := 6124988953138320640
def w59 : Nat := 13889313184910721216
def w60 : Nat := 18229723555195321596
def w61 : Nat := 1080880403494997760
def w62 : Nat := 14916149568230969088
def w63 : Nat := 4557361348983324672
def w64 : Nat := 720762857523816960
def w65 : Nat := 1081144286285725440
def w66 : Nat := 17361376567555522560
def w67 : Nat := 6845575888801652480
def w68 : Nat := 15924971278159633664
def w69 : Nat := 868082074056920076
def w70 : Nat := 1085086035472220160
def w71 : Nat := 14974187289516638208
def w72 : Nat := 3689292520605548544
def w73 : Nat := 723578337436019370
def w74 : Nat := 14974412466062085324
def w75 : Nat := 13889326430589865164
def w76 : Nat := 4611404544524353536
def w77 : Nat := 13906834177581318144
def w78 : Nat := 17723336826295808240
def w79 : Nat := 18175679277322533888
def w80 : Nat := 13835338433968537344
def w81 : Nat := 723407225938906890
def w82 : Nat := 3746713415867891712
def w83 : Nat := 13835269164735971328
def w84 : Nat := 4539628425446424576
def w85 : Nat := 6148820867675914240
def w86 : Nat := 4539908800911572736
def w87 : Nat := 16927600444109941482
def w88 : Nat := 3038287259199220266
def w89 : Nat := 18392699782951862016
def w90 : Nat := 3038240899322216448
def w91 : Nat := 1519120449661108224
def w92 : Nat := 16909608860462546858
def w93 : Nat := 3074270426494009514
def w94 : Nat := 12297641735351828480
def w95 : Nat := 13889382454143287232
def w96 : Nat := 1152640029898506240
def w97 : Nat := 17294086455919964160
def w98 : Nat := 18229445395933298688
def w99 : Nat := 18229446478265057532
def w100 : Nat := 18158790778715962368
def w101 : Nat := 18446739679958006784
def w102 : Nat := 287948901242044416
def w103 : Nat := 14757170958595522764
def w104 : Nat := 18158513701785698304
def w105 : Nat := 868349255382531852
def w106 : Nat := 922126094231669964
def w107 : Nat := 14700029562624999168
def w108 : Nat := 18216198479838769152
def w109 : Nat := 17524614461899665408
def w110 : Nat := 868294004923223244
def w111 : Nat := 17581771474371280896
def w112 : Nat := 14920424469440757504
def w113 : Nat := 13889101254044418048
def w114 : Nat := 18446674533894045888
def w115 : Nat := 4340410370284600380
def w116 : Nat := 14699749187159851008
def w117 : Nat := 868346987639799036
def w118 : Nat := 277076930264064
def w119 : Nat := 216453157629263616
def w120 : Nat := 14915921969323966464
def w121 : Nat := 936467247734390784
def w122 : Nat := 17510262536618963712
def w123 : Nat := 864971504121609984
def w124 : Nat := 17578393774649966592
def w125 : Nat := 14771525306237779968
def w126 : Nat := 18226345803934399728
def w127 : Nat := 14920144093975609344
def w128 : Nat := 17294102948594384640
def w129 : Nat := 14920368394347727872
def w130 : Nat := 17361377598347673840
def w131 : Nat := 4543850550098067456
def w132 : Nat := 14973359357260730112
def w133 : Nat := 4543906625191097088
def w134 : Nat := 14915938461998386944
def w135 : Nat := 4539644918120845056
def w136 : Nat := 13889366167627297008
def w137 : Nat := 13835282358875507712
def w138 : Nat := 18226349102469283824
def w139 : Nat := 864707621330882304
def w140 : Nat := 922112900092133580
def w141 : Nat := 13892690936171643084
def w142 : Nat := 18229710309516177648
def w143 : Nat := 14757382013288497344
def w144 : Nat := 17361654726817545468
def w145 : Nat := 14757183328101338124
def w146 : Nat := 18446687779573189836
def w147 : Nat := 66992070667979980
def w148 : Nat := 12298955299627076620
def w149 : Nat := 280379743338240
def w150 : Nat := 18422818335611289600
def w151 : Nat := 4919131755279862988
def w152 : Nat := 12297829379609788160
def w153 : Nat := 6125175872967212800
def w154 : Nat := 12249790986447814400
def w155 : Nat := 18422818335611355050
def w156 : Nat := 18446744073709486080
def w157 : Nat := 12297829382472990720
def w158 : Nat := 12316782907091635404
def w159 : Nat := 18423855192245799948
def w160 : Nat := 18446744069414584320
def w161 : Nat := 18374966855136706560
def w162 : Nat := 18422743568809472768
def w163 : Nat := 57421774858276044
def w164 : Nat := 12297922838098149120
def w165 : Nat := 12297829379609722880
def w166 : Nat := 18378344610675821580
def w167 : Nat := 65866153513894080
def w168 : Nat := 4543075445939912460
def w169 : Nat := 18374779939586069760
def w170 : Nat := 12297642462644142250
def w171 : Nat := 4278255360
def w172 : Nat := 70644695842877680
def w173 : Nat := 63051360628687040
def w174 : Nat := 3940710039292940
def w175 : Nat := 4210749680
def w176 : Nat := 6124988953138364160
def w177 : Nat := 12587190073825299468
def w178 : Nat := 18085043209519104000
def w179 : Nat := 18085032214235054080
def w180 : Nat := 17578661999652569088
def w181 : Nat := 17365863670214492160
def w182 : Nat := 12297641732488604330
def w183 : Nat := 18374686479671688960
def w184 : Nat := 12249790989299875840
def w185 : Nat := 12541590431802854412
def w186 : Nat := 18398892593229332480
def w187 : Nat := 18446744069414649600
def w188 : Nat := 12297641732488560640
def w189 : Nat := 6149102341220925440
def w190 : Nat := 18398892597513093120
def w191 : Nat := 47851480480153770
def w192 : Nat := 48132221017456810
def w193 : Nat := 5787390436101386480
def w194 : Nat := 17216923606038006988
def w195 : Nat := 5787213829741015280
def w196 : Nat := 17216961134889585868
def w197 : Nat := 12249790990726004480
def w198 : Nat := 12250071361912897280
def w199 : Nat := 65280
def w200 : Nat := 12297641736777957120
def w201 : Nat := 18422817605466914560
def w202 : Nat := 18374966855136771840
def w203 : Nat := 18422818335600213760
def w204 : Nat := 18422818332748087040
def w205 : Nat := 9857254564016475340
def w206 : Nat := 18446744070840712960
def w207 : Nat := 12321568202151755520
def w208 : Nat := 6124988955990490880
def w209 : Nat := 47851479048563370
def w210 : Nat := 6125175870115086080
def w211 : Nat := 71777218572779520
def w212 : Nat := 12297642465496268970
def w213 : Nat := 6125175872967147520
def w214 : Nat := 12321568200742338560
def w215 : Nat := 6148914691236495360
def w216 : Nat := 18374966859414896640
def w217 : Nat := 71777214294589440
def w218 : Nat := 18422818335611354880
def w219 : Nat := 12316782907091583180
def w220 : Nat := 57421771435723980
def w221 : Nat := 12587190071096773644
def w222 : Nat := 18446650250148904960
def w223 : Nat := 6148820870539182080
def w224 : Nat := 18422724877111787520
def w225 : Nat := 16927554084232937664
def w226 : Nat := 18378077429350272012
def w227 : Nat := 18374966855992357632
def w228 : Nat := 18085043209350738160
def w229 : Nat := 18085032171453214960
def w230 : Nat := 14757395255531667456
def w231 : Nat := 12587011257156897804
def w232 : Nat := 12297828652328593920
def w233 : Nat := 12321568203588894720
def w234 : Nat := 47851476196436650
def w235 : Nat := 67555025218498800
def w236 : Nat := 18432388630850620620
def w237 : Nat := 18422818335611333290
def w238 : Nat := 48038396025285290
def w239 : Nat := 71776123356119040
def w240 : Nat := 16927600444109930688
def w241 : Nat := 18428941610357145792
def w242 : Nat := 18432388630850633676
def w243 : Nat := 57421771435671756
def w244 : Nat := 12249977906276597760
def w245 : Nat := 57421775713914060
def w246 : Nat := 72057589742960640
def w247 : Nat := 18374967950353432320
def w248 : Nat := 4294967040
def w249 : Nat := 71777218556067840
def w250 : Nat := 72057589759672320
def w251 : Nat := 18446463479201123532
def w252 : Nat := 18389041704342847488
def w253 : Nat := 67555029245030640
def w254 : Nat := 72057594037862400
def w255 : Nat := 18374686479671623680
def w256 : Nat := 18378344606598958092
def w257 : Nat := 4919131752989248716
def w258 : Nat := 18085043209519165680
def w259 : Nat := 18442505391958978800
def w260 : Nat := 70369822130237680
def w261 : Nat := 47851480474648320
def w262 : Nat := 4289396480
def w263 : Nat := 18378344610675883788
def w264 : Nat := 4293980400
def w265 : Nat := 12541412310919154700
def w266 : Nat := 12587011950213073932
def w267 : Nat := 18085032210192199930
def w268 : Nat := 868082078149708812
def w269 : Nat := 1080880407538241280
def w270 : Nat := 4294901760
def w271 : Nat := 18084768331612160240
def w272 : Nat := 4957412933946363084
def w273 : Nat := 18082228416801730800
def w274 : Nat := 14719114078010526924
def w275 : Nat := 17364456273855836400
def w276 : Nat := 17216923751496469742
def w277 : Nat := 16204163530820206816
def w278 : Nat := 1012760220676262926
def w279 : Nat := 4919281288852327492
def w280 : Nat := 18085032214235115770
def w281 : Nat := 17348130476094714048
def w282 : Nat := 1084258154755919628
def w283 : Nat := 17577817561837401072
def w284 : Nat := 13902824189954408688
def w285 : Nat := 14770906264011328764
def w286 : Nat := 14703351238792891404
def w287 : Nat := 14973571339666640844
def w288 : Nat := 4919337364800995140
def w289 : Nat := 18084768327417856250
def w290 : Nat := 18446462598732840960
def w291 : Nat := 6125175872967169280
def w292 : Nat := 18422537225712500650
def w293 : Nat := 281474976645120
def w294 : Nat := 6125176968200541440
def w295 : Nat := 5787213827046174960
def w296 : Nat := 17216961135462239436
def w297 : Nat := 913681716079365132
def w298 : Nat := 6182410724574022860
def w299 : Nat := 6196766170285015040
def w300 : Nat := 12249790990742650880
def w301 : Nat := 12249790989299919360
def w302 : Nat := 6196766167432888320
def w303 : Nat := 3435973836
def w304 : Nat := 18398611856975790080
def w305 : Nat := 18446742978492825600
def w306 : Nat := 18446462603027808000
def w307 : Nat := 6149102336926023680
def w308 : Nat := 47851480474648490
def w309 : Nat := 6148914694099763200
def w310 : Nat := 12297641735351872170
def w311 : Nat := 18446744073692774400
def w312 : Nat := 12297829379620864170
def w313 : Nat := 6148914329027608320
def w314 : Nat := 4919281870686178508
def w315 : Nat := 18374686483949879040
def w316 : Nat := 6124895497502064640
def w317 : Nat := 18446556061516168960
def w318 : Nat := 1426128640
def w319 : Nat := 12321568200725626880
def w320 : Nat := 12321567105525678080
def w321 : Nat := 6196765075068419840
def w322 : Nat := 12321568203594465280
def w323 : Nat := 18446744072277852160
def w324 : Nat := 47851479048519850
def w325 : Nat := 12297829382461893120
def w326 : Nat := 18422817604040785920
def w327 : Nat := 48038393173158570
def w328 : Nat := 12321754752646840320
def w329 : Nat := 12249790989299941120
def w330 : Nat := 18442521884633395440
def w331 : Nat := 18374779942438196480
def w332 : Nat := 18374966856562791680
def w333 : Nat := 18374686483960998570
def w334 : Nat := 2863311530
def w335 : Nat := 71776121930099370
def w336 : Nat := 18374967950353367040
def w337 : Nat := 18432388629994982604
def w338 : Nat := 12249790989311060650
def w339 : Nat := 12297641732499701760
def w340 : Nat := 6148820870528040960
def w341 : Nat := 47850748904123050
def w342 : Nat := 187649984473770
def w343 : Nat := 47851476196392960
def w344 : Nat := 6124988955990447360
def w345 : Nat := 18442521884381737200
def w346 : Nat := 67818908009165040
def w347 : Nat := 18432332555757604044
def w348 : Nat := 18446744073692839680
def w349 : Nat := 71776123356184320
def w350 : Nat := 18446744069431296000
def w351 : Nat := 71777218556133120
def w352 : Nat := 12297642465496268800
def w353 : Nat := 18446463698244403200
def w354 : Nat := 18374686483966590720
def w355 : Nat := 71776123339407360
def w356 : Nat := 18374686479688335360
def w357 : Nat := 18374966859431608320
def w358 : Nat := 71776119077994240
def w359 : Nat := 12249977903435612330
def w360 : Nat := 18374686483966525440
def w361 : Nat := 4919281286570626116
def w362 : Nat := 18085032214402887930
def w363 : Nat := 4919131755270950092
def w364 : Nat := 12297829379620864000
def w365 : Nat := 18085032214402887920
def w366 : Nat := 57420898684947660
def w367 : Nat := 5787389751590973520
def w368 : Nat := 67555025218437360
def w369 : Nat := 6124988953138298880
def w370 : Nat := 2852170240
def w371 : Nat := 18446744070857359360
def w372 : Nat := 6196671613727866880
def w373 : Nat := 281470681743360
def w374 : Nat := 18374873400926535680
def w375 : Nat := 18374686483960954880
def w376 : Nat := 4278255530
def w377 : Nat := 71776121930055680
def w378 : Nat := 18374686483949857280
def w379 : Nat := 18446744069414628010
def w380 : Nat := 18446462600164474880
def w381 : Nat := 18446462603011031040
def w382 : Nat := 18446462598749552640
def w383 : Nat := 12249977906287782570
def w384 : Nat := 71777214277877760
def w385 : Nat := 12249977903424471040
def w386 : Nat := 6148821232748134400
def w387 : Nat := 12249977906276641450
def w388 : Nat := 18374967954631622400
def w389 : Nat := 18446649520004508160
def w390 : Nat := 18446463333172183210
def w391 : Nat := 18374966859426103210
def w392 : Nat := 18446462603027786410
def w393 : Nat := 4278190080
def w394 : Nat := 18446744073709551360
def w395 : Nat := 16711680
def w396 : Nat := 12297829383899119530
def w397 : Nat := 71776119061217280
def w398 : Nat := 18446742978476179200
def w399 : Nat := 12297829379609766570
def w400 : Nat := 18374966859431673600

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 9114861777597660798
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s1_d_2 : List (List Nat) := [[w3,w4,w2],[w0,w1,w5],[w6,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w3,w0,w1,w2],[w0,w1,w4,w2],[w7,w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 4 [8448]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 3 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 12 [205163978892336]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 14033993530586874562
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,64,128]
def s2_QM : List Nat := [1,4,8,16,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,2,1]]
def s2_d_1 : List (List Nat) := [[w8,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w1,w4,w2],[w7,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 10484539913901478272
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(17361641481138401520,4,[3,0,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[7,8,12,15],[0,3,4,5,6,9,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [128,256,4096,32768]
def s3_QM : List Nat := [1,8,16,32,64,512,1024,2048,8192,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 4 10 1024 1074791425 1099511627775 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [1504]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 8536140394893047414
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [2,4,16,32,64]
def s4_QM : List Nat := [1,8,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,3]]
def s4_d_1 : List (List Nat) := [[w0,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w0,w1,w11],[w12,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 1 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12321]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 9186357512620507004
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s5_QM : List Nat := [1,2,128,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 10 4 16 73300775185 1099511627775 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 17708423943926379968
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [64,128,1024,8192,16384]
def s6_QM : List Nat := [4,16,2048]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16091607007031779152
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[4,6,8,9,10,12],[0,2,5,7,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [16,64,256,512,1024,4096]
def s7_QM : List Nat := [1,4,32,128,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 31 6 5 32 34636833 1073741823 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 18407618454937206644
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,16,32,256,512,2048]
def s8_QM : List Nat := [1,2,8,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 6 4 16 1118481 16777215 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 18408450579081196612
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,4,3],false) := mkSlice (w := 4) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false),(1085102592571150095,4,[0,3,1,4],false),(17361641481138401520,4,[0,1,4,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[6,10,12,15,17,18,20,24,27],[4,7,8,11,19])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [64,1024,4096,32768,131072,262144,1048576,16777216,134217728]
def s9_QM : List Nat := [16,128,256,2048,524288]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 3 3 31 9 5 32 1134979744801 35184372088831 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,2,3,0]]
def s9_d_4 : List (List Nat) := [[w3,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decHints s9_P 6 [69682]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 9186920471163993982
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,2,4,8,11,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16,256,2048,8192,16384]
def s10_QM : List Nat := [1,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 3 7 2 4 5461 16383 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_5 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 17296338290093912072
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,12,13,15],[1,2,4,5,6,7,8,9,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,4096,8192,32768]
def s11_QM : List Nat := [2,4,16,32,64,128,256,512,2048]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 4 9 512 134480385 68719476735 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2784]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 4608378636984401908
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,4,7,8,11,13],[0,3,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,128,256,2048,8192]
def s12_QM : List Nat := [1,8,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 7 6 3 8 37449 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3746994186470031196
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,6,[1,3,4,2],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (14757395258967641292,5,[0,2,3,4],true) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (12297829382473034410,6,[2,1,3,4],false) := mkSlice (w := 1) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (13889313184910721216,4,[0,3,4],true) := mkSlice (w := 6) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(723401728380766730,5,[1,3,4],false),(6148914691236517205,6,[1,3,4,2],false),(1095216660735,3,[0,2,1],false),(71777214294589695,4,[0,2,1,4],false),(14757395258967641292,5,[0,2,3,4],true),(12297829382473034410,6,[2,1,3,4],false),(13889313184910721216,4,[0,3,4],true)]
set_option maxRecDepth 16384 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2),(3,3,0)]),(1,[(2,0,2),(1,4,1)]),(2,[]),(0,[(2,0,2),(1,3,1)]),(3,[]),(4,[]),(1,[(1,1,3),(2,4,2)]),(5,[(1,0,2),(2,4,3)]),(6,[]),(0,[]),(1,[(0,1,2),(1,1,2)]),(5,[(0,2,3),(1,2,3)]),(1,[(3,1,2),(3,4,0)]),(5,[(3,2,3),(3,4,1)]),(1,[]),(5,[]),(5,[(2,1,3)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(1,[(1,1,3)]),(4,[(1,1,2)]),(1,[(0,1,2)]),(5,[(0,2,3)]),(1,[(1,1,2)]),(5,[(1,2,3)]),(1,[(2,1,2)]),(5,[(2,2,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[],[3]],[2,3,4,6,8,11,13,14,15,16,19,21,22,23,25,28,29],[0,1,5,7,27,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,64,256,2048,8192,16384,32768,65536,524288,2097152,4194304,8388608,33554432,268435456,536870912]
def s13_QM : List Nat := [1,2,32,128,134217728,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 27 27 127 17 7 128 (ofL [72624976668147841,4539061041759240]) (ofL [1152921504606846975,576460752303423487]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,4,9,8,15,5,14,28,20,27,29,19,33,16,17,18],[30,31,32,38,0,1,3,6,7,10,11,12,13,21,22,23],[24,43,44,25,26,39,34,35]]
def s13_d_4 : List (List Nat) := [[w14,w0,w15,w9,w13],[w16,w0,w1,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [155]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 2 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w9,w18,w13],[w19,w0,w1,w2,w9,w13],[w20,w0,w1,w2,w9,w17],[w20,w21,w0,w1,w2,w9],[w14,w0,w1,w9,w13],[w16,w0,w1,w2,w9,w13],[w0,w1,w2,w22,w17],[w0,w23,w1,w2,w9,w13],[w0,w23,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 2) (nx := s13_x_4) (decHints s13_P 40 [2971738814795198635,2287466872236278578,126311964536672257,126]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 9 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w24,w1,w2,w9,w13],[w20,w0,w1,w2,w9,w13],[w0,w1,w9,w25,w13],[w0,w1,w2,w22,w9,w13],[w0,w1,w2,w9,w13,w17],[w26,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 9) (nx := s13_x_5) (decHints s13_P 233 [5836684028989030726,3819335424142291730,7225480257519046997,3112925327150756432,3797472714235259707,16288149909535046219,9476562639908839605,14034178641216148002,13046929307537249379,1224997867957072471,7052738498236449025,6291705198370907140,1274539723293139424,5842964512342347776,1306346468755816789,1273410391552606225,69888]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 6 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 6) (nx := s13_x_6) (decHints s13_P 33 [2171969653400953572,3326509033194896473,2453795173966540]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 8970181431921507452
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,8,16,32,64]
def s14_QM : List Nat := [1,2,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1]]
def s14_d_1 : List (List Nat) := [[w27,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 1 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w3,w1,w2],[w28,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 1) (nx := s14_x_1) (decHints s14_P 1 [0]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12321]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 9214505439794855904
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s15_B s1_B s1_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,5,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(2,[(2,1,2),(3,3,0)]),(1,[]),(0,[]),(2,[]),(0,[(3,0,2)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[5,6,7,8,9,10,11,12,13,14],[1,2,3,4,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384]
def s15_QM : List Nat := [2,4,8,16,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 11 11 31 10 5 32 36319351833633 1125899906842623 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[5,6,4,3,16,9,10,1,2,11,8,12,13,15,0,7],[14,26,28,18,19,31,32]]
def s15_d_3 : List (List Nat) := [[w29,w0,w1,w9],[w30,w0,w31,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1851]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w32,w0,w1,w2,w9],[w0,w1,w2,w9,w33],[w34,w0,w1,w2,w9],[w35,w0,w1,w2,w9],[w30,w3,w1,w2,w9],[w30,w36,w1,w2,w9],[w37,w0,w1,w2,w9],[w30,w0,w38,w2,w9],[w30,w0,w39,w2,w9],[w40,w0,w1,w2,w9],[w40,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 19 [9765776673723131960,1978891]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 11 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w0,w1,w2,w9],[w36,w0,w1,w2,w9],[w30,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 11) (nx := s15_x_4) (decHints s15_P 73 [410303352385699842,318386280793244160,24488344739623465,11178541968718647360,4638754896820485035,417792]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 3 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 3) (nx := s15_x_5) (decHints s15_P 26 [121609353555935753,8464324701065745]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 4412469063850933564
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,4,8,11,13],[0,6,9])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [4,16,256,2048,8192]
def s16_QM : List Nat := [1,64,512]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [2784]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 7989507649167191776
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,4,[3,0,1],false) := mkSlice (w := 4) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[2,0,1],false) := mkSlice (w := 8) s17_B s14_B s14_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[3,0,1],false),(18374966859414961920,4,[2,0,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[(0,0,1)]),(1,[]),(2,[(3,0,1)]),(3,[]),(2,[]),(3,[(0,0,1)]),(0,[]),(1,[(0,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[],[1,2,0,1],[2],[0,2],[0],[1,2,0,1,0],[0,1,2,0,1],[0,1,2,0,1,0]],[5,6,7,9,10,11,13,14],[1,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [32,64,128,512,1024,2048,8192,16384]
def s17_QM : List Nat := [2,4,16,256,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 9 9 63 8 6 64 4467856773185 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[7,5,2,4,9,6,14,16,0,1,15,3,17,30,23,13],[39,8,12,10,18,11]]
def s17_d_3 : List (List Nat) := [[w29,w0,w1,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [8]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 1 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w41,w0,w1,w2,w9],[w42,w0,w1,w2,w9],[w37,w0,w1,w2,w9],[w43,w36,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 1) (nx := s17_x_3) (decHints s17_P 7 [1362147881]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 4 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w3,w0,w1,w2,w9],[w43,w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 4) (nx := s17_x_4) (decHints s17_P 41 [12159616684392450,3696048173165318176,5843147494301020251]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 2 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w0,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 2) (nx := s17_x_5) (decHints s17_P 24 [3003954140608659972,1312836232993]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 9464173881634291712
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (18446462603027742720,7,[0,3,1,2],true) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(18446462603027742720,7,[0,3,1,2],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[15,17,18,20,22,24,25,31],[6,7,9,11,13,14,19,21,23,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [32768,131072,262144,1048576,4194304,16777216,33554432,2147483648]
def s18_QM : List Nat := [64,128,512,2048,8192,16384,524288,2097152,8388608,67108864,134217728,268435456,536870912,1073741824]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 16383 8 14 16384 (ofL [72061992352890881,274894685184]) (ofL [1152921504606846975,4503599627370495]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_7 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [94176]) s18_cfg (LevelN_nil true s18_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 17296074407303184392
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[3,19,28,29,31],[1,2,7,11,12,13,15,17,18,20,21,22,23,24,25,27])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,524288,268435456,536870912,2147483648]
def s19_QM : List Nat := [2,4,128,2048,4096,8192,32768,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 65535 5 16 65536 (ofL [281479271743489,16]) (ofL [1152921504606846975,1048575]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [3808]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 3746958950558326608
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s20_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (17294086455919964160,4,[0,1,4],true) := mkSlice (w := 12) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (13889313184910721216,4,[0,3,4],true) := mkSlice (w := 6) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (12249977906276641280,4,[2,1,4],true) := mkSlice (w := 9) s20_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (6148914691236517205,5,[1,3,4,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (14757395258967641292,5,[0,3,4,2],false) := mkSlice (w := 2) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_9 : SliceProp true s20_R s20_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s20_B s14_B s14_L (by decide +kernel)
def s20_Z : List SliceD := [(723401728380766730,4,[1,3,4],false),(17294086455919964160,4,[0,1,4],true),(13889313184910721216,4,[0,3,4],true),(12249977906276641280,4,[2,1,4],true),(6148914691236517205,5,[1,3,4,2],false),(14757395258967641292,5,[0,3,4,2],false),(56294136361779,3,[0,2,3],false),(4919131752989213764,4,[3,4,2],false),(281470681808895,4,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(1,0,2)]),(2,[(1,0,2)]),(0,[]),(3,[]),(4,[]),(5,[(3,0,3),(1,4,2)]),(2,[(2,0,2)]),(6,[]),(7,[]),(0,[(0,0,1)]),(8,[]),(1,[(2,0,2)]),(2,[(2,0,1)]),(2,[]),(1,[]),(5,[]),(0,[(3,0,1)]),(9,[(3,0,1)]),(9,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[4,6,8,9,10,12,14,15,16,18,21,22,23,24,25,28,29],[0,1,2,5,7,13,26,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,256,512,1024,4096,16384,32768,65536,262144,2097152,4194304,8388608,16777216,33554432,268435456,536870912]
def s20_QM : List Nat := [1,2,4,32,128,8192,67108864,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 20 20 511 17 9 512 (ofL [18049651735527937,144397213884223496,16810048]) (ofL [1152921504606846975,1152921504606846975,8589934591]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[4,14,8,3,16,5,15,11,7,1,10,9,20,2,17,22],[23,24,19,25,28,29,30,12,21,26,27,31,32,33,0,6],[13,18]]
def s20_d_4 : List (List Nat) := [[w44,w2,w9,w13,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [60]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 1 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w1,w2,w9,w13,w45],[w1,w2,w9,w13,w46],[w1,w9,w13,w47,w48],[w49,w24,w2,w9,w13],[w49,w1,w9,w13,w48],[w49,w26,w1,w2,w9,w13],[w37,w24,w2,w9,w13],[w50,w0,w24,w9,w13],[w51,w0,w24,w9,w13],[w26,w0,w24,w2,w13],[w51,w52,w0,w9,w13],[w53,w0,w1,w2,w9,w13],[w0,w1,w2,w54,w9,w13],[w51,w26,w0,w1,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 1) (nx := s20_x_4) (decHints s20_P 153 [649419478683818905,3711811102002431315,4078347670287243347,36626974480939315,14660034996399637032,2450770327019237939,4479411585458251200,16289983994989519377,27584552352506129,1590073805951345250,147140821937]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 14 = s20_d_5.length := rfl
def s20_d_6_0 : List (List Nat) := [[w43,w1,w2,w9,w13],[w55,w1,w2,w9,w13],[w1,w2,w9,w13,w47],[w49,w1,w2,w9,w13],[w0,w24,w1,w2,w9,w13],[w0,w24,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 14) (nx := s20_x_5) (decHints s20_P 187 [7125069894875677669,6944888042834682112,16212973724747780832,86097524332510723,16153042658909086494,11410397628542006071,13258697511145586259,8878486266068871280,4613134075325624440,4913747019276747012,4775012166816330279,6921665253484859458,4922353123714251232,16148138468272112098,2737]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6_1 : List (List Nat) := [[w52,w0,w2,w9,w13],[w0,w56,w1,w2,w9,w13],[w20,w0,w1,w2,w9,w13],[w0,w1,w9,w13,w48],[w51,w0,w1,w9,w13],[w0,w1,w2,w22,w9,w13],[w26,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 14) (nx := s20_x_5) (decHints s20_P 203 [16144171016403552228,8432714453710741010,3563157952260030981,1473877899806294023,4737789136209248343,2166816654957355284,7269151436191265254,1246988241423199201,3919030058703087155,2412717058159770414,393220564046759537,1402332617721923440,2612738716353824630,12693589089560518934,120348682]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_d_6 : List (List Nat) := (s20_d_6_0 ++ s20_d_6_1)
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append s20_l_6_0 s20_l_6_1)
def s20_x_6 := toC16 s20_d_6
theorem s20_n_6 : 13 = s20_d_6.length := rfl
def s20_d_7 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := levelStep_fast (nl := 13) (nx := s20_x_6) (decHints s20_P 48 [361936159623152965,10046195141304470277,3530932726079075332,30789575850673]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T : Nat := 4611674749506942400
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,7,[1,3,2,4],false) := mkSlice (w := 1) s21_B s15_B s15_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,7,[1,3,2,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,8,10,12,13,15,18,20,23,27,29],[2,4,5,9,11,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,256,1024,4096,8192,32768,262144,1048576,8388608,134217728,536870912]
def s21_QM : List Nat := [4,16,32,512,2048,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 63 12 6 64 (ofL [18300341342965825,65]) (ofL [1152921504606846975,4095]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [126944]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 4413339619362297088
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,20,22),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (5787213827046133840,3,[1,4,3],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (18374686483949813760,4,[0,1,2],true) := mkSlice (w := 24) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (12297641735351828480,4,[3,1,2],true) := mkSlice (w := 17) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (4919131752989213764,3,[2,4,3],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(5787213827046133840,3,[1,4,3],false),(217020518514230019,3,[0,3,4],false),(18374686483949813760,4,[0,1,2],true),(12297641735351828480,4,[3,1,2],true),(4919131752989213764,3,[2,4,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,2)]),(3,[]),(3,[(2,0,2)]),(2,[]),(4,[]),(2,[(2,0,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[],[1]],[8,10,12,14,16,17,18,19,20,21,24,26,27,28,29],[0,1,2,4,6,9,11,13,15,22,23,25,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [256,1024,4096,16384,65536,131072,262144,524288,1048576,2097152,16777216,67108864,134217728,268435456,536870912]
def s22_QM : List Nat := [1,2,4,16,64,512,2048,8192,32768,4194304,8388608,33554432,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 8 8 16383 15 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,65540]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,5,0,1,6,4,12,9,10,18,11,13,14,8,17,7],[15,19,20,31,32,33,16,23,49,26,29,30,2,37,38,42],[43,44,45,47,48,50,51,46,22,34,35,21]]
def s22_d_4 : List (List Nat) := [[w57,w58,w1,w2,w13],[w58,w59,w60,w9,w13],[w61,w58,w59,w1,w13],[w58,w1,w62,w2,w13],[w63,w0,w60,w9,w13],[w64,w65,w1,w2,w13],[w64,w65,w1,w66,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 4 [115490]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 7 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w67,w0,w1,w2,w9,w13],[w67,w0,w1,w2,w13],[w0,w1,w68,w2,w9,w13],[w36,w59,w1,w2,w9,w13],[w58,w59,w1,w2,w9,w13],[w58,w1,w2,w60,w9,w13],[w69,w58,w1,w2,w9,w13],[w61,w58,w1,w2,w13],[w57,w0,w1,w2,w9,w13],[w63,w0,w1,w2,w9,w13],[w0,w59,w60,w9,w13],[w61,w0,w59,w1,w9,w13],[w70,w0,w59,w1,w9,w13],[w0,w1,w62,w2,w9,w13],[w0,w1,w71,w2,w9,w13],[w69,w72,w0,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 65 [2450579636948903200,4779041727530627761,6918287558196731410,9377377757818921523,3162274]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w73,w1,w2,w9,w13],[w65,w0,w1,w2,w13],[w70,w0,w1,w66,w9],[w73,w1,w66,w9,w13],[w65,w0,w1,w66,w13],[w70,w0,w1,w74,w9,w13],[w70,w0,w75,w1,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 7) (nx := s22_x_4) (decHints s22_P 47 [3536745305883324928,5404373433746202131,3536762778628928331,34803998]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ s22_d_5_1)
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 s22_l_5_1)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 23 = s22_d_5.length := rfl
def s22_d_6_0 : List (List Nat) := [[w3,w0,w1,w2,w9,w13],[w7,w0,w1,w2,w9,w13],[w36,w0,w1,w2,w9,w13],[w36,w1,w2,w9,w13],[w58,w1,w2,w9,w13],[w0,w59,w1,w2,w9,w13],[w0,w1,w2,w60,w9,w13],[w69,w0,w1,w2,w9,w13],[w0,w24,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 23) (nx := s22_x_5) (decHints s22_P 237 [700505528473878530,2603117831147094590,2305880258040111107,16299162573973110784,72059801684819457,1153202987674518190,1225082521522356778,12733397988194459137,6570210760183386817,3613756286205700576,3644031879566004531,144813612896892099,2531659758718562482,2464067139624182035,2428041065079947538,16213523958434837042,1230380999560602161,7699]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w61,w0,w1,w2,w9,w13],[w0,w56,w1,w2,w9,w13],[w0,w56,w2,w9,w13],[w70,w0,w1,w2,w9,w13],[w70,w0,w1,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 23) (nx := s22_x_5) (decHints s22_P 122 [1153222844650496002,351598608905867793,3612731331148563246,135422656274051809,89520879001338624,16216812155504288606,16150437129686793729,152577084360208402,12690599229599834347,35467914521951758]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (s22_d_6_0 ++ s22_d_6_1)
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 s22_l_6_1)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 14 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 14) (nx := s22_x_6) (decHints s22_P 44 [75013566021546027,1277891288003976710,12758926231232493963,72076112595433907]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 4467003483391654912
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (12249977906276641280,4,[4,1,2],false) := mkSlice (w := 9) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (6124988953138320640,5,[1,2,4],false) := mkSlice (w := 8) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (18374966859414961920,6,[0,4,1,2],false) := mkSlice (w := 8) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (12297641735351828480,4,[3,1,2],false) := mkSlice (w := 17) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (18374686483949813760,4,[0,1,2],true) := mkSlice (w := 24) s23_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(11574427654092267680,4,[1,3,4],false),(5787213827046133840,4,[1,3,4],false),(12249977906276641280,4,[4,1,2],false),(6124988953138320640,5,[1,2,4],false),(9838263505978427528,4,[2,3,4],false),(4919131752989213764,4,[2,3,4],false),(6148914691236517205,7,[1,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(3689348814741910323,4,[0,3,2,4],false),(18374966859414961920,6,[0,4,1,2],false),(12297641735351828480,4,[3,1,2],false),(18374686483949813760,4,[0,1,2],true),(1085102592571150095,4,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)]),(1,[(3,0,2),(3,3,1)]),(2,[]),(3,[(0,1,2)]),(1,[(0,0,1)]),(4,[(0,0,1)]),(4,[(0,0,2)]),(5,[(0,0,1)]),(6,[]),(7,[]),(8,[]),(5,[(3,0,1)]),(9,[(0,2,3),(1,2,3)]),(0,[(3,0,1)]),(1,[(0,0,2)]),(4,[(3,0,2)]),(0,[]),(4,[(3,0,2),(3,3,1)]),(1,[(3,0,2)]),(9,[]),(1,[]),(6,[(0,0,2),(0,1,2)]),(9,[(3,2,3)]),(9,[(2,2,3)]),(4,[]),(10,[]),(0,[(0,0,2)]),(9,[(1,2,3)]),(3,[(2,0,1)]),(9,[(3,2,3),(3,4,1)]),(3,[(3,1,2)]),(6,[(3,1,3),(3,4,2)]),(3,[(0,0,2)]),(11,[]),(1,[(3,0,1)]),(6,[(3,0,3),(3,4,2)]),(9,[(2,1,3)]),(12,[]),(6,[(0,0,1),(0,4,2)]),(7,[(0,0,1),(0,4,2)]),(7,[(0,0,1),(3,4,2)]),(9,[(0,2,3)]),(6,[(0,0,1),(3,4,2)]),(6,[(0,0,1),(0,4,3)]),(7,[(0,0,1),(0,4,3)]),(7,[(0,0,1),(3,4,3)]),(6,[(0,0,1),(1,4,3)]),(6,[(0,0,1)]),(6,[(0,0,1),(3,4,3)]),(0,[(3,0,2)]),(7,[(3,1,3)]),(6,[(2,2,3)]),(6,[(3,0,1),(3,4,2)]),(6,[(3,0,1),(3,4,3)]),(7,[(2,0,1),(0,0,2)]),(6,[(2,0,1),(3,0,3)]),(6,[(0,1,2)]),(7,[(0,1,2),(3,4,0)]),(6,[(0,1,2),(3,4,0)]),(7,[(0,0,2),(0,4,3)]),(6,[(0,0,2),(0,4,3)]),(7,[(0,1,2),(3,4,3)]),(7,[(0,0,2),(0,0,3)]),(6,[(0,0,2),(0,0,3)]),(6,[(3,1,3),(0,1,2)]),(7,[(0,1,2),(0,0,2)]),(6,[(3,1,3)]),(7,[(2,2,3),(0,0,2)]),(6,[(2,2,3),(0,0,2)]),(6,[(0,0,3)]),(7,[(0,1,3),(3,4,0)]),(6,[(0,1,3),(3,4,0)]),(7,[(0,1,3),(3,4,2)]),(7,[(0,0,3),(0,1,3)]),(6,[(2,0,3),(1,4,1)]),(6,[(2,1,3),(3,4,0)]),(6,[(3,1,3),(3,4,0)]),(6,[(2,2,3),(3,4,0)]),(7,[(0,0,1)]),(7,[(0,0,2)]),(6,[(0,0,2)]),(6,[(3,1,2)]),(7,[(0,0,3)]),(6,[(1,0,3)]),(6,[(2,0,3)]),(7,[(0,1,3)]),(7,[(0,2,3)]),(6,[(0,2,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[],[1]],[10,11,12,13,14,15,16,18,19,20,21,22,23,24,26,27,28,29],[0,2,3,4,5,6,7,8,9,17,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [1024,2048,4096,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,134217728,268435456,536870912]
def s23_QM : List Nat := [1,4,8,16,32,64,128,256,512,131072,33554432,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 89 89 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[17,25,26,20,11,34,10,9,5,38,1,51,4,12,16,22],[7,21,89,27,48,37,70,92,36,2,93,35,46,90,91,98],[6,28,50,96,99,100,15,97,108,110,120,67,94,95,104,105],[112,113,24,115,117,121,31,41,42,13,103,107,114,125,167,124],[49,52,66,81,102,111,118,119,122,123,32,164,128,43,59,62],[69,76,77,79,80,83,0,18,19,101,106,148,109,23,161,30],[165,33,127,129,130,54,141,142,145,57,58,156,158,68,71,72],[73,3,14,154,116,159,160,157,201,126,204,131,53,132,136,139],[144,146,147,155,65,245,169,262,174,175,177,170,178,137,85,87],[88,8,149,29,39,40,44,45,47,206,207,203,209,210,200,220],[205,223,224,135,227,228,138,55,140,229,134,143,225,56,222,226],[239,150,151,60,61,152,153,230,63,64,238,237,246,247,244,240],[241,242,252,163,255,256,253,258,233,74,260,259,75,261,250,263],[266,243,268,172,78,251,173,176,179,185,82,190,191,192,193,188],[181,84,196,198,199,202,86,187,171,183]]
def s23_d_3 : List (List Nat) := [[w26,w76,w0,w60],[w77,w1,w78,w9],[w63,w0,w79,w13],[w80,w1,w78,w13],[w81,w80,w1,w13],[w65,w82,w0,w60]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 3 [699167]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 6 = s23_d_3.length := rfl
def s23_d_4_0 : List (List Nat) := [[w0,w80,w1,w2,w13],[w76,w0,w60,w9,w13],[w26,w76,w0,w1,w2],[w26,w0,w83,w60,w13],[w84,w0,w60,w9,w13],[w85,w77,w1,w2,w9],[w0,w77,w60,w9,w13],[w86,w0,w60,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 11 [2246324966167116714,45563]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_1 : List (List Nat) := [[w80,w1,w87,w2,w13],[w88,w80,w1,w2,w13],[w0,w80,w59,w60,w13],[w63,w0,w60,w89,w13],[w90,w80,w1,w2,w13],[w91,w80,w1,w2,w13],[w63,w0,w80,w60,w13],[w0,w80,w60,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 14 [2011811557283704506,2931477324]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_2 : List (List Nat) := [[w80,w1,w92,w2,w13],[w93,w80,w1,w2,w13],[w80,w1,w4,w2,w13],[w7,w80,w1,w2,w13],[w94,w80,w1,w2,w13],[w85,w80,w1,w2,w13],[w0,w80,w60,w13],[w0,w95,w60,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_2 : LevelN true s23_T 4 s23_d_4_2 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 17 [12444798971522562716,131780488890]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_3 : List (List Nat) := [[w96,w0,w56,w60,w9],[w0,w24,w97,w98,w13],[w65,w0,w24,w60,w13],[w0,w24,w2,w99,w13],[w0,w56,w66,w100,w13],[w0,w56,w2,w100,w101],[w102,w0,w56,w2,w100],[w0,w103,w2,w100,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_3 : LevelN true s23_T 4 s23_d_4_3 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 5 [24458414252]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_4 : List (List Nat) := [[w0,w1,w2,w104,w101],[w105,w0,w24,w2,w13],[w106,w0,w107,w2,w13],[w65,w82,w0,w1,w2],[w0,w24,w2,w108,w13],[w0,w24,w2,w109,w13],[w110,w0,w107,w2,w13],[w0,w107,w1,w2,w111]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_4 : LevelN true s23_T 4 s23_d_4_4 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 3 [10903325]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4_5 : List (List Nat) := [[w0,w1,w112,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4_5 : LevelN true s23_T 4 s23_d_4_5 := levelStep_fast (nl := 6) (nx := s23_x_3) (decHints s23_P 0 []) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_d_4 : List (List Nat) := ((s23_d_4_0 ++ (s23_d_4_1 ++ s23_d_4_2)) ++ (s23_d_4_3 ++ (s23_d_4_4 ++ s23_d_4_5)))
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append (LevelN_append s23_l_4_0 (LevelN_append s23_l_4_1 s23_l_4_2)) (LevelN_append s23_l_4_3 (LevelN_append s23_l_4_4 s23_l_4_5)))
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 41 = s23_d_4.length := rfl
def s23_d_5_0 : List (List Nat) := [[w76,w0,w1,w2,w9,w13],[w0,w83,w60,w9,w13],[w26,w0,w83,w1,w2,w13],[w57,w0,w59,w60,w9,w13],[w84,w0,w1,w2,w9,w13],[w0,w77,w1,w2,w9,w13],[w57,w0,w60,w9,w13],[w86,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 41 [9537531664157932391,4358301285463376564,3251031012850221003,4543616550556674859,146977463]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_1 : List (List Nat) := [[w0,w113,w60,w9,w13],[w0,w59,w60,w9,w13,w114],[w0,w80,w59,w1,w2,w13],[w63,w0,w59,w60,w9,w13],[w63,w0,w1,w2,w89,w13],[w63,w0,w80,w1,w2,w13],[w0,w80,w1,w2,w9,w13],[w0,w80,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 53 [14148979327092765787,5533862949209979720,2250564980667367930,1144471515991841613,71810535665368377,13978822704703403871,3254427898]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_2 : List (List Nat) := [[w63,w0,w60,w9,w13],[w115,w0,w59,w9,w13],[w0,w59,w60,w22,w9,w13],[w26,w0,w59,w60,w9,w13],[w0,w95,w1,w2,w9,w13],[w0,w116,w2,w60,w9,w13],[w96,w0,w1,w60,w9,w13],[w0,w24,w97,w60,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 52 [17573004856583765279,3331487193992901792,15568860377725798064,14326025582959577925,9380818273843043461,135329917]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_3 : List (List Nat) := [[w0,w24,w66,w60,w9,w13],[w0,w24,w2,w98,w9,w13],[w26,w0,w24,w2,w60,w13],[w117,w0,w1,w66,w9,w13],[w65,w0,w1,w60,w9,w13],[w0,w56,w66,w60,w9,w13],[w0,w56,w2,w100,w9,w13],[w0,w56,w2,w100,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_3 : LevelN true s23_T 5 s23_d_5_3 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 31 [13348406577083548660,1861593826429971633,13389502669456454076,202354936]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_4 : List (List Nat) := [[w0,w1,w2,w104,w9,w13],[w102,w0,w1,w2,w9,w13],[w0,w1,w2,w100,w22,w13],[w26,w0,w1,w2,w100,w13],[w0,w1,w2,w104,w100,w13],[w0,w1,w2,w100,w13,w101],[w118,w0,w1,w2,w100,w13],[w102,w0,w1,w2,w100,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_4 : LevelN true s23_T 5 s23_d_5_4 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 36 [3670710876349949814,11813342804775196672,590799466664743020,11795471]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_5 : List (List Nat) := [[w119,w0,w1,w2,w9,w13],[w0,w103,w2,w60,w9,w13],[w0,w1,w2,w99,w9,w13],[w0,w1,w120,w2,w9,w13],[w121,w0,w1,w2,w9,w13],[w0,w56,w2,w122,w9,w13],[w70,w0,w1,w62,w9,w13],[w26,w0,w1,w62,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_5 : LevelN true s23_T 5 s23_d_5_5 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 9 [4569843390443460]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_6 : List (List Nat) := [[w123,w0,w1,w2,w9,w13],[w0,w24,w2,w124,w9,w13],[w61,w0,w1,w71,w9,w13],[w69,w82,w0,w2,w9,w13],[w26,w69,w0,w24,w2,w13],[w69,w0,w125,w2,w9,w13],[w69,w53,w0,w2,w9,w13],[w69,w0,w107,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_6 : LevelN true s23_T 5 s23_d_5_6 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 12 [86045378859991158]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_7 : List (List Nat) := [[w69,w0,w107,w2,w13],[w105,w0,w1,w2,w9,w13],[w0,w24,w1,w97,w126,w13],[w106,w0,w24,w97,w2,w13],[w0,w1,w127,w2,w9,w13],[w106,w72,w0,w2,w9,w13],[w26,w106,w0,w1,w2,w13],[w26,w96,w0,w1,w97,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_7 : LevelN true s23_T 5 s23_d_5_7 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 26 [1114111742548447649,4824313450941926285,12402191]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_8 : List (List Nat) := [[w96,w0,w1,w128,w2,w13],[w96,w0,w56,w1,w2,w9],[w0,w24,w56,w97,w2,w13],[w70,w0,w24,w1,w97,w13],[w0,w1,w2,w108,w9,w13],[w65,w0,w24,w1,w2,w13],[w0,w1,w129,w2,w9,w13],[w0,w24,w1,w128,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_8 : LevelN true s23_T 5 s23_d_5_8 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 37 [1396951982864928527,17825397068977766927,17525327548034167072,2253930267471920]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_9 : List (List Nat) := [[w0,w24,w1,w130,w2,w13],[w131,w0,w1,w2,w9,w13],[w70,w0,w1,w125,w2,w9],[w0,w1,w132,w2,w9,w13],[w110,w52,w0,w2,w9,w13],[w133,w0,w1,w2,w9,w13],[w61,w0,w107,w1,w2,w13],[w0,w1,w134,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_9 : LevelN true s23_T 5 s23_d_5_9 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 23 [12842877709545009435,732768678427244146]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_10 : List (List Nat) := [[w110,w72,w0,w2,w9,w13],[w0,w107,w1,w66,w2,w13],[w135,w0,w1,w2,w9,w13],[w70,w0,w136,w1,w9,w13],[w0,w137,w1,w128,w2,w13],[w0,w107,w1,w2,w138,w13],[w139,w0,w107,w1,w2,w13],[w140,w0,w1,w128,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_10 : LevelN true s23_T 5 s23_d_5_10 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 27 [1021010289771616047,12815863561222819586,770380452592688989]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_d_5_11 : List (List Nat) := [[w0,w116,w107,w1,w2,w13],[w70,w0,w107,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_5_11 : LevelN true s23_T 5 s23_d_5_11 := levelStep_fast (nl := 41) (nx := s23_x_4) (decHints s23_P 8 [2950552100756913]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_d_5 : List (List Nat) := (((s23_d_5_0 ++ (s23_d_5_1 ++ s23_d_5_2)) ++ (s23_d_5_3 ++ (s23_d_5_4 ++ s23_d_5_5))) ++ ((s23_d_5_6 ++ (s23_d_5_7 ++ s23_d_5_8)) ++ (s23_d_5_9 ++ (s23_d_5_10 ++ s23_d_5_11))))
set_option maxRecDepth 16384 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append (LevelN_append (LevelN_append s23_l_5_0 (LevelN_append s23_l_5_1 s23_l_5_2)) (LevelN_append s23_l_5_3 (LevelN_append s23_l_5_4 s23_l_5_5))) (LevelN_append (LevelN_append s23_l_5_6 (LevelN_append s23_l_5_7 s23_l_5_8)) (LevelN_append s23_l_5_9 (LevelN_append s23_l_5_10 s23_l_5_11))))
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 90 = s23_d_5.length := by decide +kernel
def s23_d_6_0 : List (List Nat) := [[w0,w83,w1,w2,w9,w13],[w57,w0,w59,w1,w2,w9,w13],[w57,w0,w1,w2,w9,w13],[w0,w113,w1,w2,w9,w13],[w0,w59,w1,w2,w9,w13,w114],[w63,w0,w59,w1,w2,w9,w13],[w63,w0,w1,w2,w9,w13],[w0,w59,w60,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 190 [17969249557301126247,9546261548521243813,874257786876020780,3531719817894249515,15141045997267534867,14037934154748731900,5076812725012939440,3695560064048167316,6856084798519231628,15933906232828758461,18069642061481450652,72357169647220560,18271371092402614539,1103647737370133565,10683584797114347973,2246740659508289033,14754968630396634127,15919381322444680260,237]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_1 : List (List Nat) := [[w0,w59,w1,w2,w22,w9,w13],[w26,w0,w59,w1,w2,w9,w13],[w0,w24,w2,w60,w9,w13],[w0,w56,w2,w60,w9,w13],[w0,w1,w2,w100,w9,w13],[w0,w1,w2,w100,w13],[w0,w1,w2,w98,w9,w13],[w0,w1,w2,w60,w22,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 199 [17481566447209890226,1737759695326822930,3425036462470143512,6731897986674856210,7787021942738414984,14502079058644025741,1446207429886212428,18212822475358122095,8554412012712501521,13903422601028115974,3084965843312848945,16171371790743884018,16239424659441377297,17428973382507831234,8070733241809518368,2166759647643137542,14988247780060893455,17005857939766047546,17467962886731505]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_2 : List (List Nat) := [[w26,w0,w1,w2,w60,w9,w13],[w0,w1,w62,w2,w9,w13],[w0,w1,w71,w2,w9,w13],[w69,w0,w24,w2,w9,w13],[w69,w52,w0,w2,w9,w13],[w69,w0,w56,w2,w9,w13],[w69,w72,w0,w2,w9,w13],[w69,w0,w1,w2,w22,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 206 [355786874269397376,1387378544700317938,3472579814325909105,2460356386987513872,5702393235825596015,3392924067382128915,293168351861121786,12029424045073430795,5412909140667896911,5435713030050034488,15489024279362073064,12757590608259808648,17402350856204136721,1450761904724165058,14463508408026754881,1711667472253601979,10453173696439850945,9186239455509672209,355687800615442]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_3 : List (List Nat) := [[w26,w69,w0,w1,w2,w9,w13],[w0,w24,w1,w2,w126,w9,w13],[w106,w0,w1,w97,w2,w9,w13],[w106,w0,w1,w2,w9,w13],[w0,w116,w1,w2,w9,w13],[w96,w0,w1,w97,w2,w9,w13],[w96,w0,w1,w2,w9,w13],[w0,w24,w56,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_3 : LevelN true s23_T 6 s23_d_6_3 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 198 [17537283312115148016,1769990182838939463,17510841850350630131,5116926541534797810,230809769814214246,2302170938862616627,17617317875078345203,5076812724978023783,6093374824229341172,217053366194596948,8924585892129788959,793549515488763751,4752863360812559107,18194437995268153277,5208488083379819907,12908199808845315915,1243896781425938760,5593167]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_4 : List (List Nat) := [[w70,w0,w1,w97,w9,w13],[w0,w24,w1,w97,w2,w13],[w0,w24,w1,w66,w2,w9,w13],[w70,w0,w24,w1,w2,w9,w13],[w26,w0,w24,w1,w2,w13],[w0,w141,w1,w2,w9,w13],[w0,w1,w125,w2,w9,w13],[w61,w0,w56,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_4 : LevelN true s23_T 6 s23_d_6_4 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 229 [3688536080443649792,12947947124683638016,8139600064070484979,5436113807261890635,86537002076802891,10310251921007767808,9580784086302130928,1945625016747110799,10315786602944966939,93349573345858579,9282124712098662975,6129704022710962416,13051189772585751825,17455760793942041585,7563045222917297489,7442022906188724437,4623845736032436288,4805869087444225331,1541059448927224029,6413285419610477358,8731602197746995,39293179982774596]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_5 : List (List Nat) := [[w61,w72,w0,w1,w2,w9,w13],[w61,w0,w1,w66,w9,w13],[w0,w56,w1,w2,w142,w9,w13],[w110,w0,w1,w66,w2,w9,w13],[w110,w0,w1,w2,w9,w13],[w65,w0,w1,w66,w2,w9,w13],[w65,w0,w1,w2,w9,w13],[w0,w56,w1,w66,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_5 : LevelN true s23_T 6 s23_d_6_5 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 152 [12721418946416257264,360388211155989250,12705131393263009829,5261535976429400754,10683650193499467809,25654112194815097,17600086089403679268,6582929219334192947,13060159898153987913,2536161096304661905,1969183222839586905,384377256301010261,4724293622386372891,2831]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_6 : List (List Nat) := [[w70,w0,w56,w1,w2,w9,w13],[w0,w143,w1,w2,w9,w13],[w0,w1,w144,w9,w13],[w0,w145,w1,w2,w9,w13],[w0,w145,w2,w9,w13],[w0,w75,w1,w2,w9,w13],[w0,w107,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_6 : LevelN true s23_T 6 s23_d_6_6 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 188 [15041898871716381115,465126431692726016,81651053457580036,188590017311024464,7430420279276463454,17448668178420287330,5967431860347489,2747017797397941057,2186859034381262638,2267006565802201570,2233910721366722167,1243731489577459207,8509125225843122204,1375038374105147355,6120764855966239025,8535574620795361]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6_7 : List (List Nat) := [[w0,w107,w1,w2,w13],[w70,w72,w0,w1,w2,w9,w13],[w0,w103,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6_7 : LevelN true s23_T 6 s23_d_6_7 := levelStep_fast (nl := 90) (nx := s23_x_5) (decHints s23_P 79 [16274621313113240033,17651190120399718901,6858451370737311573,17374237558540989776,12360674582556440004,2604897485280489823,3554243423586101663,25507717712523027]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_d_6 : List (List Nat) := (((s23_d_6_0 ++ s23_d_6_1) ++ (s23_d_6_2 ++ s23_d_6_3)) ++ ((s23_d_6_4 ++ s23_d_6_5) ++ (s23_d_6_6 ++ s23_d_6_7)))
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append (LevelN_append (LevelN_append s23_l_6_0 s23_l_6_1) (LevelN_append s23_l_6_2 s23_l_6_3)) (LevelN_append (LevelN_append s23_l_6_4 s23_l_6_5) (LevelN_append s23_l_6_6 s23_l_6_7)))
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 58 = s23_d_6.length := rfl
def s23_d_7_0 : List (List Nat) := [[w0,w59,w1,w2,w9,w13],[w0,w1,w2,w60,w9,w13],[w69,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_0 : LevelN true s23_T 7 s23_d_7_0 := levelStep_fast (nl := 58) (nx := s23_x_6) (decHints s23_P 207 [6951789377917771892,12718710708063706881,698229032427232009,4890200289782532127,15119220548250616515,1446803443548946690,5538807455913937172,8097578189398859997,10088395246592352368,2169260444774044384,17573067679873626592,18230574796340006881,8100934957007904768,16184530196993435136,17293857753507311667,1648435790078926930,1449811715695959104,35304757293615631]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_1 : List (List Nat) := [[w0,w24,w1,w2,w9,w13],[w61,w0,w1,w2,w9,w13],[w0,w56,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_1 : LevelN true s23_T 7 s23_d_7_1 := levelStep_fast (nl := 58) (nx := s23_x_6) (decHints s23_P 229 [1693625363149578612,1117161751082781462,16363846063296170776,4842374489993966769,1429043642168840059,1510109535529180483,1522150788768318620,17680585809650990495,434042124106851136,3467277203425787911,482413930463895552,17789336183962050398,3474579154936128304,7022270918547402798,2238677673771231775,1998395502440332058,2495540795715703227,1941243871116643138,1230519722208090580,12616024858338569236,1294034678333972756,90319503893327]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_2 : List (List Nat) := [[w0,w1,w2,w9,w13,w146],[w20,w0,w1,w2,w9,w13],[w70,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_2 : LevelN true s23_T 7 s23_d_7_2 := levelStep_fast (nl := 58) (nx := s23_x_6) (decHints s23_P 185 [8174843817852860385,6116213617900745057,2310645777725252126,1666649831729352990,2174027127624963682,2493578774776530160,2393083909128729138,1302139668438315553,5917186894718910786,819856827347231262,3386708019412428299,12321073425596763660,15195339558213103360,5705499842475974832,2460650602857447675,12333869712385314095]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7_3 : List (List Nat) := [[w0,w1,w2,w22,w9,w13],[w26,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_7_3 : LevelN true s23_T 7 s23_d_7_3 := levelStep_fast (nl := 58) (nx := s23_x_6) (decHints s23_P 130 [17445578671959437851,7094685043269770053,17713744498617819619,2674629471211476229,5900565799514731858,7072660439044338978,5701875033802155558,2175871110327837222,2175908166269727202,2374482182221906914,2171267093609980387,189219]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_d_7 : List (List Nat) := ((s23_d_7_0 ++ s23_d_7_1) ++ (s23_d_7_2 ++ s23_d_7_3))
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := (LevelN_append (LevelN_append s23_l_7_0 s23_l_7_1) (LevelN_append s23_l_7_2 s23_l_7_3))
def s23_x_7 := toC16 s23_d_7
theorem s23_n_7 : 11 = s23_d_7.length := rfl
def s23_d_8 : List (List Nat) := [[w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 11) (nx := s23_x_7) (decHints s23_P 35 [12819060822964072934,2106897150082532039,2255735189103479853,63510969843967]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def stop_T : Nat := 6174153266250530572
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,2,6),(3,0,8),(4,1,17),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (65535,3,[2,1,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (2459565876494606882,5,[3,4,5],false) := mkSlice (w := 1) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395255531667456,5,[0,3,4,2],true) := mkSlice (w := 34) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592318504960,5,[4,0,3,1],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,6,[2,1,0,5,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,3,1,4,5],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1431655765,4,[2,4,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (723401728380766730,6,[3,4,5,1],false) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689292520605548544,4,[5,0,3],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3472328296227680304,7,[4,5,0,3],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,5,0,2],true) := mkSlice (w := 10) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (1085086035472220160,5,[5,0,3,1],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,0,3,1],false) := mkSlice (w := 48) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,3,4,5],false) := mkSlice (w := 5) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (93823560602965,4,[2,5,1,3],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757170082422194176,5,[0,3,5,2],true) := mkSlice (w := 18) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,2,4,5],true) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (4042322160,4,[1,0,4,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (13889313184910721216,7,[0,3,4,5],false) := mkSlice (w := 6) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14757395258967641292,8,[0,4,5,3,2],true) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374966859414961920,6,[1,2,4,5,0],true) := mkSlice (w := 8) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12297735558912431445,8,[2,5,1,3,0],false) := mkEqSlice (src := 0) (dst := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (217020518514230019,7,[4,5,0,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (12297829381041378645,8,[2,4,1,3,0],false) := mkEqSlice (src := 0) (dst := 5) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121205930,4,[2,1,3,5],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294967295,6,[2,1,0,4,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14757226376558555955,8,[2,5,0,1,3],false) := mkEqSlice (src := 1) (dst := 4) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (2863311530,4,[2,1,3,4],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (3689348813882916864,4,[4,0,3],false) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (12273903644374837845,8,[2,4,5,1,0],false) := mkEqSlice (src := 0) (dst := 3) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (9838263505978427528,5,[4,5,3,2],true) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (17361641481138401520,9,[1,4,5,0,3],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (17294086455919964160,5,[4,5,0,1],true) := mkSlice (w := 12) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14714328930390887475,9,[2,4,5,0,1],false) := mkEqSlice (src := 1) (dst := 3) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (264913582878960,4,[1,0,5,3],false) := mkSlice (w := 4) stop_B s6_B s6_L (by decide +kernel)
def stop_Z : List SliceD := [(65535,3,[2,1,3],false),(2459565876494606882,5,[3,4,5],false),(14757395255531667456,5,[0,3,4,2],true),(1085102592318504960,5,[4,0,3,1],false),(281470681808895,6,[2,1,0,5,3],false),(12297829382473034410,8,[2,3,1,4,5],false),(1431655765,4,[2,4,1,3],false),(723401728380766730,6,[3,4,5,1],false),(3689292520605548544,4,[5,0,3],false),(3472328296227680304,7,[4,5,0,3],false),(14699973487531969536,5,[4,5,0,2],true),(1085086035472220160,5,[5,0,3,1],false),(18446462598732840960,5,[2,0,3,1],false),(11574427654092267680,6,[1,3,4,5],false),(93823560602965,4,[2,5,1,3],false),(14757170082422194176,5,[0,3,5,2],true),(12249977906276641280,5,[1,2,4,5],true),(4042322160,4,[1,0,4,3],false),(13889313184910721216,7,[0,3,4,5],false),(14757395258967641292,8,[0,4,5,3,2],true),(18374966859414961920,6,[1,2,4,5,0],true),(12297735558912431445,8,[2,5,1,3,0],false),(217020518514230019,7,[4,5,0,3],false),(12297829381041378645,8,[2,4,1,3,0],false),(187647121205930,4,[2,1,3,5],false),(4294967295,6,[2,1,0,4,3],false),(14757226376558555955,8,[2,5,0,1,3],false),(2863311530,4,[2,1,3,4],false),(3689348813882916864,4,[4,0,3],false),(12273903644374837845,8,[2,4,5,1,0],false),(9838263505978427528,5,[4,5,3,2],true),(17361641481138401520,9,[1,4,5,0,3],false),(17294086455919964160,5,[4,5,0,1],true),(14714328930390887475,9,[2,4,5,0,1],false),(264913582878960,4,[1,0,5,3],false)]
set_option maxRecDepth 16384 in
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2),(1,0,2)]),(2,[(2,0,2),(3,4,1)]),(2,[(2,1,2),(3,4,0)]),(3,[(3,0,2),(3,4,1)]),(4,[(1,2,4)]),(5,[]),(2,[(0,0,2)]),(6,[]),(7,[(0,1,2),(1,1,2)]),(8,[(0,0,1)]),(9,[(0,0,2),(0,1,2)]),(1,[(2,1,2)]),(7,[(3,0,2),(3,4,1)]),(1,[(0,0,2)]),(1,[(0,0,1)]),(10,[(0,1,2)]),(3,[(0,0,1)]),(11,[(0,0,1)]),(12,[(3,0,3),(1,4,1)]),(13,[(3,2,3)]),(1,[(3,0,2),(1,3,1)]),(2,[(0,1,2)]),(8,[]),(8,[(3,0,2),(3,3,1)]),(14,[]),(15,[(2,1,2)]),(15,[(0,1,2)]),(12,[(1,0,1)]),(12,[(3,0,3)]),(12,[(3,2,3)]),(2,[]),(12,[(0,0,3)]),(9,[]),(4,[(0,0,1)]),(4,[(3,0,1)]),(15,[]),(16,[(0,0,1)]),(16,[(2,0,1)]),(17,[]),(18,[(3,1,2)]),(19,[]),(20,[(0,0,1)]),(10,[]),(5,[(3,3,4),(3,5,1)]),(21,[(0,0,2),(0,3,4)]),(21,[(3,1,3),(0,3,4)]),(21,[(3,0,2),(0,3,4)]),(5,[(2,2,4),(0,1,4)]),(5,[(2,0,4),(0,1,4)]),(1,[(2,0,2)]),(12,[]),(5,[(0,0,2)]),(5,[(3,3,4),(0,1,4)]),(5,[(2,3,4),(3,5,1)]),(5,[(1,3,4),(0,5,1)]),(5,[(1,3,4),(0,1,4)]),(9,[(2,2,3),(0,0,2)]),(5,[(2,1,3),(2,5,4)]),(22,[(2,2,3),(0,0,2)]),(23,[(0,0,2),(0,3,4)]),(24,[]),(23,[(3,0,2),(0,3,4)]),(18,[(0,0,3),(0,0,2)]),(7,[(1,2,3),(2,0,2)]),(25,[(0,0,1)]),(3,[(1,1,3)]),(9,[(0,1,2)]),(18,[(2,1,3),(0,0,3)]),(26,[(0,2,3),(2,3,4)]),(12,[(3,1,3)]),(16,[(2,0,3)]),(22,[(0,0,2),(0,1,2)]),(22,[(2,2,3),(0,1,2)]),(11,[]),(3,[(0,0,2)]),(7,[(2,1,2),(3,4,0)]),(5,[(0,0,2),(1,3,4)]),(7,[(3,1,2),(3,4,0)]),(5,[(2,3,4),(0,0,2)]),(9,[(0,0,2)]),(18,[(1,2,3),(0,0,2)]),(9,[(0,0,2),(1,4,3)]),(5,[(2,1,3),(1,5,4)]),(9,[(3,1,3),(3,4,2)]),(25,[]),(4,[]),(15,[(2,0,2)]),(13,[(0,2,3),(1,2,3)]),(21,[(0,3,4),(0,1,3)]),(13,[(3,2,3),(3,4,1)]),(23,[(0,0,2),(3,1,4)]),(23,[(3,0,2),(3,1,4)]),(10,[(0,0,2)]),(5,[(3,3,4),(0,0,2)]),(5,[(2,1,4),(1,5,3)]),(3,[]),(7,[(1,1,2)]),(5,[(3,0,2),(3,3,4)]),(5,[(3,0,2),(2,3,4)]),(18,[(2,1,3),(3,4,0)]),(16,[(1,1,3)]),(27,[]),(1,[(3,0,1),(1,3,2)]),(21,[(2,1,4),(3,5,3)]),(7,[(3,0,1)]),(9,[(3,1,2)]),(18,[(2,0,3),(0,1,3)]),(16,[(2,1,3)]),(22,[(3,1,2)]),(8,[(0,0,2)]),(18,[(2,1,2),(3,4,0)]),(8,[(3,0,1)]),(3,[(3,0,2)]),(8,[(3,0,2)]),(18,[(1,2,3),(0,4,0)]),(18,[(1,2,3),(0,4,1)]),(22,[(3,0,1),(0,4,3)]),(15,[(3,1,3)]),(26,[(0,1,4),(3,5,3)]),(9,[(3,0,3),(1,4,1)]),(22,[(3,0,3),(1,4,1)]),(9,[(2,0,3),(1,4,1)]),(22,[(2,0,3),(1,4,1)]),(28,[]),(22,[]),(11,[(0,0,2)]),(9,[(3,1,3),(1,4,0)]),(23,[(2,3,4),(0,1,3)]),(3,[(3,1,3)]),(2,[(1,0,3)]),(21,[(3,1,3),(1,0,4)]),(5,[(2,1,4),(1,3,4)]),(1,[(3,0,1),(3,3,2)]),(9,[(2,1,3),(3,4,0)]),(9,[(0,0,1),(1,0,1)]),(22,[(0,0,1),(1,0,1)]),(18,[(0,2,3),(1,2,3)]),(12,[(1,0,2)]),(7,[(1,1,2),(1,4,3)]),(15,[(3,0,3)]),(29,[(1,1,2),(3,5,4)]),(5,[(3,0,2),(1,3,4)]),(21,[(1,3,4),(2,5,1)]),(3,[(1,2,3)]),(30,[]),(9,[(1,2,3),(0,4,0)]),(9,[(1,2,3),(0,4,1)]),(9,[(3,2,3),(3,4,0)]),(9,[(3,2,3),(3,4,1)]),(5,[(0,1,4),(0,0,2)]),(18,[(0,0,1)]),(9,[(0,2,3)]),(5,[(0,0,2),(2,1,3)]),(5,[(3,0,2),(2,1,3)]),(5,[(0,0,2),(0,1,3)]),(31,[(0,1,3),(0,5,4)]),(9,[(3,1,3),(3,0,1)]),(31,[(3,2,4),(3,1,2)]),(5,[(2,1,4),(0,1,3)]),(5,[(1,3,4),(2,1,3)]),(5,[(1,3,4),(0,1,3)]),(29,[(0,1,4)]),(9,[(3,0,3),(3,4,2)]),(16,[]),(5,[(2,1,3)]),(5,[(3,1,3),(0,0,2)]),(31,[(0,3,4),(3,5,1)]),(9,[(2,0,1),(0,0,3)]),(9,[(2,0,1)]),(23,[]),(5,[(2,1,4),(3,3,4)]),(5,[(0,3,4),(3,5,1)]),(31,[(1,1,2),(0,1,2)]),(5,[(0,3,4),(1,3,4)]),(9,[(1,0,1)]),(29,[(1,1,2)]),(9,[(1,0,1),(0,4,2)]),(7,[(0,0,2)]),(31,[(2,3,4),(3,5,1)]),(9,[(2,2,3),(3,4,1)]),(21,[(0,3,4)]),(18,[(2,0,1),(0,0,2)]),(5,[(2,2,4),(2,1,4)]),(22,[(3,1,3),(3,4,2)]),(5,[(2,0,4)]),(5,[(0,1,4)]),(5,[(2,1,4)]),(32,[(0,1,2)]),(5,[(2,1,4),(0,0,2)]),(7,[(2,0,2)]),(5,[(0,3,4),(0,0,2)]),(29,[(0,1,2),(3,5,4)]),(29,[(2,1,2),(3,5,4)]),(29,[(3,1,2),(3,5,4)]),(5,[(3,3,4)]),(29,[(1,1,2),(3,1,4)]),(29,[(2,1,2),(3,1,4)]),(23,[(0,3,4)]),(29,[(3,1,2),(0,5,4)]),(19,[(0,0,2),(3,5,4)]),(5,[(2,0,4),(1,2,4)]),(18,[(0,0,3),(3,4,1)]),(19,[(0,0,2),(3,5,3)]),(18,[(0,0,3),(3,4,2)]),(5,[(2,3,4),(1,2,4)]),(19,[(0,0,2),(3,5,1)]),(5,[(1,2,4)]),(15,[(0,0,2)]),(9,[(3,1,3),(0,1,2)]),(5,[(2,1,4),(1,2,4)]),(9,[(1,1,3)]),(18,[(1,1,3)]),(18,[(2,1,3)]),(5,[(1,2,3),(1,3,4)]),(9,[(0,1,2),(1,4,3)]),(9,[(0,1,2),(3,4,3)]),(9,[(0,1,2),(3,4,0)]),(5,[(2,2,4),(2,3,4)]),(9,[(1,0,3)]),(22,[(1,0,3)]),(9,[(0,1,2),(1,0,1)]),(5,[(2,2,4),(1,3,4)]),(5,[(2,1,4),(2,0,4)]),(5,[(2,0,4),(2,3,4)]),(12,[(2,0,1)]),(21,[(1,3,4)]),(18,[(0,0,2),(1,4,1)]),(5,[(0,1,4),(1,5,3)]),(32,[(0,0,2)]),(21,[(2,3,4)]),(23,[(2,3,4)]),(22,[(0,1,2),(3,4,3)]),(29,[(3,2,4),(1,1,2)]),(5,[(2,3,4),(2,1,3)]),(31,[(0,1,2),(0,5,3)]),(19,[(0,0,1),(0,5,2)]),(9,[(0,0,1),(0,4,2)]),(5,[(1,3,4)]),(18,[(0,0,2),(1,4,3)]),(9,[(0,0,2),(1,4,1)]),(7,[(2,1,2)]),(31,[(0,2,3),(3,5,1)]),(23,[(3,1,4)]),(7,[(0,0,1)]),(13,[(1,2,3)]),(5,[(2,3,4)]),(21,[]),(31,[(0,1,3),(0,1,4)]),(9,[(3,1,2),(0,1,3)]),(9,[(2,0,3)]),(31,[(2,1,2),(0,1,3)]),(9,[(2,0,1),(0,0,2)]),(5,[(0,1,3),(1,5,4)]),(9,[(0,0,2),(0,1,3)]),(19,[(0,0,1),(0,1,3)]),(9,[(0,0,2),(0,0,3)]),(9,[(3,1,3),(0,0,2)]),(9,[(0,1,3),(1,0,1)]),(31,[(1,1,2),(0,2,4)]),(7,[(3,0,2),(1,4,1)]),(9,[(2,1,3),(1,4,0)]),(31,[(2,2,4),(1,5,1)]),(9,[(1,0,1),(0,4,3)]),(23,[(2,1,4)]),(21,[(2,1,4)]),(9,[(1,0,1),(0,0,2)]),(9,[(3,0,1),(3,4,3)]),(31,[(3,1,2),(3,5,4)]),(23,[(0,1,3)]),(9,[(3,1,2),(3,4,3)]),(31,[(3,2,3),(3,5,1)]),(9,[(3,1,2),(3,4,0)]),(31,[(3,2,3),(0,2,4)]),(31,[(3,2,3),(3,1,2)]),(9,[(3,1,2),(3,0,1)]),(9,[(3,1,2),(0,0,3)]),(22,[(2,0,3),(3,4,1)]),(12,[(2,0,2)]),(18,[(0,1,3),(3,4,0)]),(9,[(0,1,3),(3,4,2)]),(31,[(0,2,4),(3,5,3)]),(31,[(0,1,2),(0,5,4)]),(19,[(0,1,2),(0,5,3)]),(9,[(0,0,1),(0,4,3)]),(18,[(0,1,2),(1,4,3)]),(9,[(0,0,3),(1,4,1)]),(18,[(0,1,3),(3,4,2)]),(9,[(0,1,3),(3,4,0)]),(19,[(0,2,3),(3,5,1)]),(31,[(0,2,4),(3,5,1)]),(18,[(1,2,3),(0,1,2)]),(19,[(0,1,3),(0,2,3)]),(31,[(2,1,2),(0,1,4)]),(31,[(1,2,4),(0,5,1)]),(31,[(3,2,4),(3,5,1)]),(9,[(3,1,3),(3,4,0)]),(9,[(2,1,3),(3,4,2)]),(31,[(0,1,2),(3,5,3)]),(19,[(0,1,2),(3,5,0)]),(9,[(0,0,1),(3,4,2)]),(31,[(0,1,2),(3,5,4)]),(19,[(0,1,2),(3,5,3)]),(9,[(0,0,1),(3,4,3)]),(31,[(3,1,2),(3,5,3)]),(9,[(3,0,1),(3,4,2)]),(31,[(0,2,4)]),(19,[(0,2,3),(3,5,4)]),(10,[(3,1,3)]),(22,[(0,0,3)]),(33,[(0,1,4),(3,2,4)]),(9,[(0,1,3),(1,4,0)]),(9,[(2,0,1),(3,4,3)]),(26,[(0,1,4)]),(22,[(0,1,3)]),(31,[(0,1,4)]),(9,[(0,1,3)]),(31,[(0,1,4),(1,5,2)]),(34,[]),(32,[]),(9,[(0,0,3),(1,0,1)]),(5,[(2,1,4),(0,1,4)]),(21,[(0,1,3)]),(7,[(3,0,1),(3,4,2)]),(9,[(1,0,1),(2,4,2)]),(9,[(1,0,1),(2,4,3)]),(22,[(1,0,1),(0,4,2)]),(23,[(1,3,4)]),(22,[(1,0,1),(0,4,3)]),(29,[(2,1,2),(0,5,4)]),(22,[(0,2,3)]),(5,[(0,1,3)]),(9,[(0,0,2),(0,4,3)]),(19,[(0,0,1),(0,5,3)]),(9,[(0,2,3),(3,4,0)]),(19,[(0,0,3),(3,5,1)]),(31,[(0,3,4),(0,1,4)]),(31,[(0,3,4),(3,2,4)]),(9,[(0,0,1)]),(31,[(0,1,2)]),(5,[(0,3,4)]),(31,[(0,3,4),(0,1,2)]),(31,[(0,3,4),(1,1,2)]),(31,[(0,3,4),(2,1,2)]),(18,[(2,2,3)]),(31,[(3,1,4),(3,5,3)]),(9,[(2,2,3),(3,4,0)]),(31,[(2,3,4),(0,1,3)]),(29,[(3,1,4)]),(31,[(2,3,4)]),(9,[(2,2,3)]),(22,[(2,2,3)]),(29,[(0,2,4)]),(31,[(2,3,4),(0,1,2)]),(31,[(2,3,4),(1,1,2)]),(31,[(2,1,2),(2,3,4)]),(18,[(0,0,2)]),(5,[(1,2,3)]),(5,[(2,2,4)]),(22,[(0,0,2),(1,4,3)]),(31,[(0,2,3),(3,5,4)]),(29,[(3,2,4)]),(31,[(0,1,3),(1,5,2)]),(31,[(0,1,3),(1,1,2)]),(31,[(0,2,3),(0,1,3)]),(22,[(0,0,2)]),(31,[(1,1,4)]),(9,[(3,1,3)]),(31,[(0,2,3),(3,2,4)]),(19,[(0,2,3)]),(31,[(0,1,3),(0,2,4)]),(31,[(1,2,4),(0,1,3)]),(9,[(0,0,2),(1,1,3)]),(31,[(3,2,4),(0,1,3)]),(22,[(2,0,3)]),(31,[(2,1,4),(0,2,3)]),(9,[(2,0,3),(0,1,2)]),(31,[(1,1,2),(0,5,4)]),(31,[(3,1,3),(3,5,4)]),(9,[(3,0,2),(3,4,3)]),(31,[(3,2,3),(0,1,4)]),(31,[(3,2,3),(2,1,4)]),(9,[(3,1,2),(2,0,3)]),(18,[(0,1,2)]),(9,[(0,0,3)]),(18,[(0,2,3)]),(5,[(0,1,4),(3,5,2)]),(31,[(0,1,4),(1,1,2)]),(31,[(2,1,2),(3,5,4)]),(31,[(2,1,4),(3,5,2)]),(31,[(0,1,4),(0,2,4)]),(31,[(3,2,4),(0,1,4)]),(31,[(2,2,4),(3,5,1)]),(31,[(1,1,4),(0,5,3)]),(31,[(2,1,4),(1,5,2)]),(5,[(2,1,4),(3,5,3)]),(31,[(2,2,4),(3,5,3)]),(31,[(1,1,2),(0,5,3)]),(29,[]),(31,[(0,3,4)]),(31,[(0,1,3)]),(31,[(3,2,3)]),(31,[(3,1,4)]),(31,[(2,1,4)]),(31,[(3,2,4)]),(31,[(1,2,4)]),(31,[(2,1,2)]),(31,[(3,1,2)]),(31,[(1,1,2)]),(31,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[],[4]],[3,8,9,10,11,12,13,17,18,21,23,24,25,27,28,29,30,31,33,34,37,39,40,41,43,44,45,46,47,49,50,51,55,56,58,60,62],[1,4,5,7,14,15,16,20,22,32,36,38,48,54,57,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,256,512,1024,2048,4096,8192,131072,262144,2097152,8388608,16777216,33554432,134217728,268435456,536870912,1073741824,2147483648,8589934592,17179869184,137438953472,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,2251799813685248,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [2,16,32,128,16384,32768,65536,1048576,4194304,4294967296,68719476736,274877906944,281474976710656,18014398509481984,144115188075855872,576460752303423488,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 410 410 131071 37 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,562954248421376,144116287595872320,281477124210688,72058143797936160,140738562105344,36029071898968080,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,536870911]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[31,43,36,8,51,34,25,42,33,6,32,65,86,74,85,75],[7,37,164,22,41,0,52,125,23,96,93,16,26,115,13,4],[77,80,67,61,187,11,9,87,152,189,40,155,102,79,106,134],[10,162,170,250,315,249,150,158,55,39,84,238,247,216,339,110],[68,63,344,3,165,166,168,191,94,111,281,177,273,290,306,17],[29,242,182,356,383,57,71,122,153,156,188,282,107,116,291,157],[248,268,113,35,203,235,301,73,163,297,44,217,293,298,304,331],[167,251,279,280,288,294,316,345,274,186,209,295,81,174,206,289],[349,70,176,179,377,58,78,97,132,338,384,413,414,416,425,59],[169,175,246,263,319,385,415,421,422,424,30,38,45,460,129,185],[267,271,277,5,24,469,151,161,172,173,181,183,367,394,398,411],[471,487,108,392,410,444,419,423,452,426,427,429,431,60,64,72],[456,461,95,491,495,502,114,126,537,588,135,184,231,232,307,365],[2,443,418,428,433,417,82,437,450,88,465,470,496,507,514,520],[595,613,227,234,403,449,28,432,453,630,54,441,447,462,475,467],[482,445,498,499,503,508,509,510,525,128,533,543,549,568,572,584],[618,160,200,213,693,283,284,302,303,305,780]]
def stop_d_3 : List (List Nat) := [[w147,w148,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w149,w36,w1,w2,w150],[w151,w94,w152,w2,w9],[w153,w1,w2,w9,w150],[w154,w1,w2,w155,w156],[w154,w157,w1,w2,w9],[w0,w158,w2,w9,w156],[w94,w1,w9,w159,w160],[w94,w1,w2,w161,w162]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 3 [4309625771]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w163,w94,w164,w2,w9],[w94,w165,w1,w9,w166],[w167,w157,w1,w9,w13],[w168,w0,w169,w13,w160],[w168,w170,w9,w13,w160],[w171,w172,w157,w1,w9],[w173,w147,w157,w9,w13],[w174,w147,w157,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 3 [40793863583]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w175,w172,w157,w1,w9],[w176,w177,w1,w22,w160],[w170,w1,w2,w178,w9],[w170,w1,w2,w9,w150],[w170,w1,w2,w179,w9],[w170,w1,w2,w180,w9],[w170,w141,w2,w9,w156],[w170,w1,w2,w181,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w182,w1,w2,w9,w150],[w0,w1,w2,w183,w150]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 0 []) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3))
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 26 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w171,w184,w1,w2,w155,w156],[w149,w36,w1,w2,w155,w156],[w0,w185,w1,w9,w13,w160],[w36,w177,w1,w9,w13,w160],[w94,w1,w2,w9,w186,w187],[w30,w188,w59,w1,w9,w156],[w30,w69,w188,w1,w9,w156],[w30,w153,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 5 [2374399467028395]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w30,w189,w1,w2,w9,w156],[w94,w59,w1,w9,w190,w160],[w191,w94,w59,w1,w9,w160],[w69,w94,w1,w9,w190,w160],[w191,w69,w94,w1,w9,w160],[w192,w0,w1,w2,w9,w156],[w171,w193,w165,w194,w9,w13],[w171,w195,w94,w196,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 1 [76]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w197,w194,w2,w155,w13,w160],[w94,w164,w194,w2,w9,w160],[w94,w164,w196,w2,w9,w160],[w151,w198,w2,w155,w13,w160],[w151,w94,w164,w2,w9,w160],[w199,w151,w94,w165,w2,w9],[w151,w200,w165,w2,w9,w13],[w151,w152,w0,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 2 [4715647]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w195,w94,w164,w1,w9,w160],[w195,w200,w165,w1,w9,w13],[w197,w165,w1,w2,w201,w13],[w94,w1,w2,w202,w203,w160],[w94,w1,w2,w9,w204,w156],[w205,w0,w2,w9,w13,w206],[w0,w207,w1,w2,w9,w13],[w208,w0,w59,w1,w22,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 1 [9]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w209,w210,w1,w2,w9,w156],[w208,w1,w2,w22,w155,w156],[w69,w208,w0,w1,w22,w156],[w211,w210,w0,w1,w2,w156],[w208,w212,w1,w2,w9,w156],[w153,w170,w1,w2,w9,w156],[w153,w0,w59,w1,w9,w156],[w69,w153,w0,w1,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 5 [141788761995375]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w153,w1,w2,w9,w155,w156],[w213,w0,w1,w2,w9,w156],[w0,w214,w1,w2,w9,w156],[w153,w157,w1,w2,w9,w156],[w153,w215,w1,w2,w9,w156],[w153,w0,w1,w2,w216,w156],[w217,w153,w0,w1,w2,w156],[w154,w0,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 12 [13025758900137353036,385954262338234]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w189,w1,w2,w9,w155,w156],[w189,w157,w1,w2,w9],[w188,w1,w2,w9,w218,w156],[w0,w219,w1,w2,w9,w156],[w220,w188,w0,w2,w9,w156],[w94,w221,w1,w9,w222,w160],[w223,w94,w221,w1,w9,w160],[w223,w200,w165,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 19 [12912764706560323679,15765619463832745397,3222141637]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w94,w59,w1,w9,w224,w160],[w94,w164,w59,w1,w9,w160],[w94,w165,w1,w225,w9,w156],[w94,w165,w59,w1,w216,w9],[w69,w94,w1,w9,w224,w160],[w171,w94,w1,w2,w9,w224],[w94,w221,w1,w161,w9,w13],[w94,w221,w1,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 10 [1005941398783736925,263942832283616]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w94,w165,w1,w9,w226,w160],[w94,w165,w1,w2,w22,w227],[w94,w164,w1,w2,w161,w9],[w171,w16,w94,w165,w2,w9],[w94,w164,w1,w228,w9,w160],[w94,w164,w1,w229,w9,w160],[w69,w94,w164,w1,w9,w160],[w94,w164,w230,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 11 [1006166444679754335,17442687071712190448,23975]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w199,w94,w165,w1,w229,w9],[w171,w165,w231,w1,w9,w13],[w171,w94,w221,w1,w9,w13],[w94,w165,w231,w1,w9,w156],[w69,w94,w165,w1,w216,w9],[w209,w94,w59,w1,w9,w156],[w163,w0,w164,w2,w9,w13],[w163,w94,w0,w2,w9,w187]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 11 [6715163868845367133,11482874719678763231,7]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w0,w1,w9,w159,w13,w160],[w209,w69,w94,w1,w9,w156],[w232,w221,w1,w9,w13,w160],[w212,w221,w1,w9,w13,w160],[w0,w233,w1,w2,w54,w160],[w234,w220,w94,w2,w9,w160],[w234,w235,w94,w1,w9,w160],[w94,w0,w1,w9,w166,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 5 [828469976860316255]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w235,w94,w0,w9,w236,w160],[w220,w94,w2,w9,w237,w160],[w238,w0,w59,w1,w9,w156],[w239,w212,w59,w1,w9,w160],[w157,w59,w1,w22,w161,w9],[w157,w1,w240,w22,w9,w160],[w157,w59,w1,w22,w218,w160],[w176,w157,w59,w1,w22,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 5 [4136224693136299]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w157,w1,w22,w9,w241,w160],[w0,w59,w169,w242,w13,w160],[w0,w59,w1,w169,w9,w156],[w170,w0,w59,w1,w9,w156],[w69,w170,w59,w9,w13,w160],[w170,w59,w9,w242,w13,w160],[w243,w170,w59,w9,w13,w160],[w170,w59,w1,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 13 [15417164712596234203,9293194385167939599,2415]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w244,w59,w1,w218,w13,w160],[w245,w246,w0,w2,w9,w13],[w245,w0,w2,w22,w9,w156],[w163,w0,w2,w9,w247,w13],[w248,w16,w246,w0,w2,w9],[w163,w249,w0,w2,w9,w13],[w163,w211,w0,w2,w22,w9],[w171,w16,w157,w2,w22,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 1 [171]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w171,w16,w250,w0,w2,w9],[w163,w211,w0,w2,w9,w251],[w163,w211,w0,w2,w9,w252],[w253,w211,w0,w1,w22,w9],[w238,w69,w0,w1,w9,w156],[w254,w0,w1,w2,w216,w9],[w220,w0,w2,w255,w9,w156],[w239,w69,w212,w1,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 3 [700870]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w69,w157,w1,w22,w161,w9],[w212,w1,w9,w256,w13,w160],[w171,w0,w1,w2,w22,w150],[w171,w257,w157,w2,w22,w9],[w171,w157,w1,w258,w22,w9],[w171,w157,w1,w2,w22,w218],[w171,w157,w1,w22,w9,w259],[w0,w177,w1,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 3 [209693579]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w147,w157,w2,w9,w13],[w260,w157,w1,w2,w9,w13],[w260,w157,w1,w258,w9,w13],[w260,w157,w1,w9,w13],[w175,w157,w1,w258,w22,w9],[w176,w1,w2,w22,w218,w160],[w261,w157,w1,w2,w9,w13],[w69,w157,w1,w22,w218,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 13 [12758128961338605151,16715866116420632491]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w261,w157,w1,w2,w218,w13],[w262,w157,w1,w2,w22,w218],[w69,w176,w157,w1,w22,w160],[w157,w1,w2,w22,w263,w160],[w157,w1,w2,w122,w22,w160],[w157,w177,w1,w22,w9,w160],[w157,w1,w22,w9,w226,w160],[w264,w157,w1,w22,w9,w259]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 5 [241858160476031]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w157,w141,w2,w22,w9,w160],[w211,w0,w1,w9,w256,w13],[w220,w211,w0,w2,w9,w13],[w212,w265,w1,w9,w13,w160],[w153,w212,w1,w2,w9,w156],[w212,w266,w1,w9,w13,w160],[w212,w1,w2,w267,w9,w160],[w268,w212,w1,w2,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 2 [23884]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w269,w212,w1,w2,w9,w160],[w270,w212,w141,w2,w9,w160],[w171,w257,w157,w258,w9,w13],[w157,w1,w271,w258,w9,w160],[w171,w272,w157,w2,w9,w13],[w171,w157,w1,w273,w9,w13],[w171,w244,w1,w2,w218,w13],[w171,w157,w274,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 2 [765772]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w171,w157,w1,w275,w9,w13],[w69,w52,w0,w169,w13,w160],[w69,w0,w1,w169,w9,w156],[w69,w170,w0,w1,w9,w156],[w28,w170,w1,w2,w9,w156],[w170,w1,w2,w11,w9,w156],[w170,w1,w2,w9,w155,w156],[w58,w170,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 9 [17698963969916664927,20410485897]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w69,w170,w276,w9,w13,w160],[w170,w1,w277,w9,w13,w160],[w278,w170,w1,w9,w13,w160],[w69,w279,w170,w9,w13,w160],[w279,w170,w1,w2,w9,w156],[w170,w1,w2,w280,w9,w156],[w69,w170,w1,w2,w9,w156],[w69,w170,w1,w124,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 13 [8034690875316630815,1798278542985762553,528204]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w69,w170,w24,w9,w13,w160],[w69,w52,w170,w9,w13,w160],[w69,w170,w1,w9,w156],[w170,w24,w1,w2,w9,w156],[w170,w1,w281,w9,w13,w160],[w282,w170,w1,w9,w13,w160],[w243,w170,w1,w2,w9,w156],[w170,w1,w283,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 22 [14415831045479201135,17973726446664873156,17637442009972608896,2268940894948502]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w170,w284,w1,w9,w13,w160],[w170,w1,w2,w9,w25,w156],[w170,w285,w2,w9,w13,w160],[w170,w286,w2,w9,w13,w160],[w170,w287,w2,w9,w13,w160],[w170,w141,w2,w9,w13,w160],[w61,w170,w1,w2,w9,w156],[w288,w0,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 9 [14625457154305232460,80322380]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w0,w1,w2,w289,w9,w156],[w149,w0,w1,w2,w178,w9],[w149,w0,w1,w2,w9,w150],[w149,w0,w1,w2,w180,w9],[w149,w0,w141,w2,w9,w156],[w149,w0,w1,w2,w181,w9],[w220,w157,w0,w2,w9,w290],[w220,w157,w2,w9,w290]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 19 [12617108680085118796,13671444949943163388,4326847428292621]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w220,w217,w0,w2,w9,w290],[w291,w0,w1,w2,w9,w156],[w182,w1,w2,w9,w155,w156],[w0,w1,w2,w183,w155,w156],[w58,w0,w1,w2,w183,w156],[w0,w1,w2,w9,w292,w156],[w293,w0,w1,w2,w9,w150],[w294,w0,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 7 [11795454275339210591,253905514975]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w295,w176,w296,w9,w13,w160],[w69,w244,w1,w218,w13,w160],[w262,w244,w1,w2,w218,w13],[w157,w185,w1,w9,w13,w160],[w244,w177,w1,w9,w13,w160],[w297,w157,w1,w9,w13,w160],[w176,w177,w1,w9,w13,w160],[w298,w0,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 6 [240790896630582]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12)))) ++ (((stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15)) ++ ((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19))) ++ ((stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22)) ++ ((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ stop_d_5_26)))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15)) (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19))) (LevelN_append (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22)) (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 stop_l_5_26)))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 216 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w209,w36,w59,w1,w9,w13,w160],[w209,w69,w36,w1,w9,w13,w160],[w36,w0,w265,w1,w9,w13,w160],[w184,w0,w59,w1,w9,w160,w156],[w171,w184,w0,w1,w2,w9,w156],[w299,w0,w1,w2,w9,w13,w156],[w69,w184,w0,w1,w9,w160,w156],[w36,w212,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 13 [12864584448971330952,1725]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w69,w36,w212,w1,w9,w13,w160],[w300,w0,w59,w1,w9,w160],[w69,w300,w0,w1,w9,w160],[w36,w0,w59,w1,w9,w290,w156],[w244,w0,w59,w1,w9,w13,w160],[w36,w157,w59,w1,w9,w13,w160],[w301,w0,w59,w1,w9,w13,w160],[w171,w36,w157,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 36 [13166325447161284344,3453424139621959414,15784798736975102712,9923641129356033189,119]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w149,w36,w0,w1,w2,w9,w156],[w302,w0,w1,w2,w9,w290,w156],[w69,w36,w0,w1,w9,w290,w156],[w293,w36,w0,w1,w2,w9,w156],[w69,w244,w0,w1,w9,w13,w160],[w69,w36,w157,w1,w9,w13,w160],[w69,w301,w0,w1,w9,w13,w160],[w94,w59,w1,w9,w186,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 20 [5906522818665247578,1226659820490317626,2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w69,w94,w1,w9,w186,w13,w160],[w303,w165,w1,w2,w9,w304,w13],[w171,w165,w1,w2,w9,w304,w13],[w0,w59,w1,w9,w304,w160,w156],[w0,w1,w2,w9,w304,w305,w160],[w0,w1,w2,w22,w9,w186,w156],[w0,w1,w2,w9,w304,w306,w160],[w171,w0,w1,w2,w9,w304,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 15 [12678476280210784479,17822690915143456510,57869]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w69,w0,w1,w9,w304,w160,w156],[w30,w151,w208,w2,w9,w13,w160],[w171,w30,w151,w165,w2,w9,w13],[w30,w195,w208,w1,w9,w13,w160],[w171,w30,w195,w165,w1,w9,w13],[w30,w208,w165,w59,w1,w13,w160],[w30,w69,w208,w165,w1,w13,w160],[w303,w30,w208,w165,w1,w2,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 8 [1004356453437219039,3521554384229031683,2297330]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w30,w188,w59,w1,w9,w13,w160],[w30,w69,w188,w1,w9,w13,w160],[w30,w188,w1,w2,w9,w156],[w30,w223,w59,w1,w9,w13,w160],[w30,w69,w223,w1,w9,w13,w160],[w171,w30,w307,w1,w2,w9,w13],[w30,w94,w59,w1,w9,w160,w156],[w270,w30,w94,w59,w1,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 29 [14097466563881842170,8787554167186734027,5984703842517121887,196832501352609778]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w171,w308,w165,w1,w2,w9,w13],[w30,w94,w1,w2,w9,w160,w187],[w199,w30,w94,w1,w2,w9,w160],[w171,w30,w94,w1,w2,w9,w156],[w94,w1,w2,w9,w190,w160],[w30,w309,w1,w2,w9,w13,w156],[w30,w69,w94,w1,w9,w160,w156],[w30,w94,w1,w2,w216,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 22 [4048982209496964971,2525498734694097692,18023305627931376735,69]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w191,w94,w1,w2,w9,w160],[w30,w94,w1,w2,w202,w9,w160],[w270,w30,w69,w94,w1,w9,w160],[w30,w0,w59,w1,w9,w290,w156],[w0,w59,w1,w9,w190,w13,w160],[w30,w157,w59,w1,w9,w13,w160],[w191,w0,w59,w1,w9,w13,w160],[w30,w310,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 24 [15417125405126472047,17699887539559987311,8007601545585605557,2517353271041]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w30,w94,w1,w2,w9,w160,w311],[w308,w312,w1,w2,w9,w13,w160],[w171,w30,w157,w1,w2,w9,w13],[w171,w30,w310,w1,w2,w9,w13],[w149,w30,w0,w1,w2,w9,w156],[w0,w1,w2,w9,w190,w290,w156],[w30,w69,w0,w1,w9,w290,w156],[w293,w30,w0,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 24 [17422228893020577195,4228942469680587277,9162001899077873829,940]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w69,w0,w1,w9,w190,w13,w160],[w30,w69,w157,w1,w9,w13,w160],[w191,w69,w0,w1,w9,w13,w160],[w30,w69,w310,w1,w9,w13,w160],[w195,w94,w196,w9,w13,w160],[w195,w0,w196,w9,w13,w17,w160],[w171,w193,w0,w194,w9,w13,w160],[w171,w195,w0,w196,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 52 [15780764541075310064,17914161591812754930,1096897405649105621,9430373521463141174,1004500144524320560,2598000359426460708,6868258876698623100,14579]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w208,w312,w196,w2,w9,w13,w160],[w208,w0,w196,w2,w9,w13,w156],[w197,w0,w194,w2,w9,w13,w160],[w171,w307,w0,w194,w2,w9,w13],[w171,w94,w165,w196,w2,w9,w13],[w171,w94,w165,w194,w2,w9,w13],[w94,w165,w194,w2,w9,w156],[w313,w0,w196,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 29 [410815886358677088,12963031377299501919,12890905098466308917,96122298]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w200,w0,w194,w2,w9,w13,w160],[w94,w0,w194,w2,w216,w9,w160],[w151,w94,w2,w9,w203,w13,w160],[w151,w208,w312,w2,w9,w13,w160],[w151,w208,w0,w2,w9,w13,w156],[w151,w198,w0,w2,w9,w13,w160],[w171,w314,w307,w0,w2,w9,w13],[w151,w165,w2,w9,w201,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 19 [6869130702068309840,647145494461870948,1587]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w171,w314,w94,w165,w2,w9,w13],[w171,w151,w94,w165,w2,w9,w13],[w151,w94,w165,w2,w9,w156],[w151,w313,w0,w2,w9,w13,w160],[w248,w151,w165,w0,w2,w9,w13],[w151,w0,w164,w2,w9,w13,w160],[w199,w151,w165,w0,w2,w9,w13],[w171,w314,w94,w0,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 34 [14624964217518064351,12420185994311172495,10352556404957721516,858531643363228340,3648838039967]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w171,w151,w165,w312,w2,w9,w13],[w151,w165,w0,w2,w9,w13,w306],[w151,w309,w0,w2,w9,w13,w156],[w151,w165,w0,w2,w216,w9,w13],[w195,w94,w1,w9,w203,w13,w160],[w195,w208,w312,w1,w9,w13,w160],[w195,w208,w0,w1,w9,w13,w156],[w195,w198,w0,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 17 [18066126868157954847,1005365277638735554,196]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w171,w193,w307,w0,w1,w9,w13],[w195,w165,w1,w9,w201,w13,w160],[w171,w193,w94,w165,w1,w9,w13],[w171,w195,w94,w165,w1,w9,w13],[w195,w94,w165,w1,w9,w156],[w195,w313,w0,w1,w9,w13,w160],[w195,w0,w164,w1,w9,w13,w160],[w195,w165,w0,w1,w216,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 38 [17632753248248313395,3701760165355315173,3689507774209933811,18066975798836016159,14606233257467919425,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w94,w1,w2,w9,w203,w222,w160],[w197,w0,w1,w2,w201,w13,w160],[w223,w94,w1,w2,w9,w203,w160],[w94,w165,w1,w2,w9,w201,w156],[w0,w231,w1,w9,w201,w13,w160],[w94,w0,w1,w2,w216,w201,w160],[w94,w1,w2,w9,w203,w160,w156],[w270,w94,w1,w2,w9,w203,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 27 [3311467200395986486,5723050019350828232,12946682909362731505,203595330258384330]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w0,w1,w2,w22,w203,w160,w156],[w0,w1,w2,w216,w201,w13,w160],[w0,w1,w2,w315,w201,w13,w160],[w208,w312,w1,w228,w9,w13,w160],[w208,w198,w0,w1,w2,w13,w160],[w94,w1,w2,w9,w204,w13,w160],[w208,w94,w165,w1,w2,w9,w156],[w208,w0,w1,w228,w9,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 18 [2776179827688517814,13314257342694104569,6711989]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w208,w165,w0,w1,w2,w216,w13],[w208,w312,w59,w1,w9,w13,w160],[w69,w208,w312,w1,w9,w13,w160],[w208,w312,w1,w2,w9,w13,w156],[w270,w210,w212,w1,w2,w9,w160],[w208,w0,w1,w2,w9,w13,w311],[w316,w0,w1,w2,w9,w317,w160],[w208,w0,w1,w2,w22,w317,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 13 [3311560153603494059,2464099320]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w208,w0,w1,w2,w9,w317,w156],[w318,w0,w319,w1,w2,w9,w13],[w208,w0,w320,w1,w2,w9,w156],[w208,w0,w59,w1,w22,w13,w160],[w21,w208,w0,w59,w1,w13,w160],[w208,w0,w59,w1,w9,w13,w156],[w270,w210,w0,w59,w1,w9,w160],[w209,w210,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 16 [2357219857669241690,16106827250506182847,2737]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w208,w0,w1,w2,w22,w9,w156],[w69,w208,w0,w1,w22,w13,w160],[w208,w0,w1,w2,w22,w160,w156],[w208,w0,w1,w2,w22,w156],[w208,w212,w1,w2,w9,w13,w160],[w171,w210,w0,w1,w2,w9,w156],[w208,w321,w0,w1,w2,w13,w160],[w21,w69,w208,w0,w1,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 32 [3062208736667760011,7365127789028700342,6426059315801538475,2032973768748113402,60684]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w208,w0,w1,w2,w216,w13,w160],[w0,w322,w1,w2,w9,w160,w156],[w208,w157,w1,w2,w9,w13,w156],[w69,w208,w0,w1,w9,w13,w156],[w208,w0,w1,w2,w216,w13,w156],[w217,w208,w0,w1,w2,w13,w156],[w208,w0,w1,w2,w202,w13,w160],[w270,w69,w210,w0,w1,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 17 [3389722383572757288,173521217528]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w153,w170,w1,w2,w9,w13,w160],[w153,w0,w59,w1,w9,w13,w160],[w69,w153,w0,w1,w9,w13,w160],[w153,w0,w1,w2,w9,w156],[w188,w0,w59,w1,w9,w156],[w189,w0,w1,w2,w9,w156],[w188,w157,w1,w2,w9,w156],[w69,w188,w0,w1,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 102 [9592399054186979775,6144066567759638427,12246371453073867231,12317558146194079151,16081893322057564639,14246499016112820417,16094558627852301755,18068968738771563457,14564179108477383545,13969984889615693244,3340470473425368507,13899753522861923260,17714272264152505179,2737800838876147586,61662387035]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w188,w0,w24,w1,w2,w9,w156],[w243,w188,w0,w1,w2,w9,w156],[w188,w0,w1,w2,w216,w9,w156],[w217,w188,w0,w1,w2,w9,w156],[w94,w165,w59,w1,w9,w13,w323],[w69,w94,w165,w1,w9,w13,w323],[w0,w1,w2,w22,w161,w9,w222],[w197,w0,w1,w229,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 29 [13969978944203903932,3167643194049175027,13082882381977472671,1005910018747936245,44306500757]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w197,w94,w165,w1,w2,w9,w13],[w223,w94,w165,w59,w1,w9,w160],[w69,w223,w94,w165,w1,w9,w160],[w303,w223,w94,w165,w1,w2,w9],[w171,w223,w94,w165,w1,w2,w9],[w171,w307,w0,w1,w229,w9,w13],[w223,w165,w0,w1,w2,w9,w306],[w324,w198,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 15 [13894131908609963444,13547073264287610298,36231707125]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w197,w0,w59,w1,w9,w13,w160],[w69,w197,w0,w1,w9,w13,w160],[w171,w307,w0,w59,w1,w9,w13],[w171,w69,w307,w0,w1,w9,w13],[w94,w165,w59,w1,w22,w9,w160],[w171,w94,w165,w59,w1,w9,w13],[w94,w165,w59,w1,w9,w156],[w94,w1,w2,w9,w224,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 53 [5827547419935022011,16121528016965012986,13415649047621907153,6727073054204123997,6727073591343824143,6727036698336516909,1106793030694689627,9199480064439033341,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w69,w94,w165,w1,w22,w9,w160],[w303,w94,w165,w1,w2,w22,w9],[w94,w165,w1,w2,w9,w305],[w171,w94,w165,w1,w2,w22,w9],[w94,w200,w165,w1,w2,w9,w13],[w94,w164,w1,w2,w9,w160],[w199,w94,w165,w1,w2,w9],[w171,w94,w165,w1,w229,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 86 [3085493085630673631,6624810422739447564,2282463053834600283,6727583292028366388,12889121664314158252,16139590381150451124,7506924996825054673,9160985369908785887,13271544953794211327,17635888680434019828,4760550280185974301,1005911918127141343,6619547341573282613,1798541672984314591,12889121106064749279,196041718]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w171,w94,w165,w1,w228,w9,w13],[w171,w69,w94,w165,w1,w9,w13],[w171,w94,w165,w56,w1,w2,w9],[w151,w94,w165,w1,w2,w9,w156],[w94,w165,w1,w229,w9,w156],[w309,w94,w1,w2,w9,w156],[w69,w94,w165,w1,w9,w156],[w94,w165,w24,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 70 [12889279779000791775,351807703795217880,12420185995384583455,17524540431329483611,12420186204010099521,6570008563862711212,15411844652589812827,6727070924972699125,17714264487065771355,16117308136395322893,6415519692513]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w243,w94,w165,w1,w2,w9,w156],[w94,w165,w1,w2,w216,w9],[w94,w165,w1,w2,w315,w9,w13],[w0,w59,w1,w9,w224,w13,w160],[w209,w94,w59,w1,w9,w13,w160],[w94,w0,w59,w1,w161,w9,w156],[w313,w0,w59,w1,w9,w13,w160],[w94,w325,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 40 [12361447129579629403,12442227984490459051,12338925354807438507,13655722730752162895,9162744483636436805,8143015960406]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w200,w0,w59,w1,w9,w13,w160],[w94,w312,w59,w1,w9,w13,w160],[w0,w233,w59,w1,w9,w13,w160],[w94,w0,w59,w1,w216,w9,w160],[w94,w0,w59,w1,w202,w9,w160],[w94,w0,w1,w2,w161,w9,w311],[w0,w1,w2,w22,w9,w326,w160],[w200,w0,w1,w2,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 26 [1004507423563094971,2718855719021464390,12350782995290695415,1160037077922527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w171,w165,w312,w1,w228,w9,w13],[w94,w0,w1,w229,w9,w160,w187],[w94,w0,w1,w2,w161,w9,w187],[w199,w94,w0,w1,w229,w9,w160],[w171,w0,w1,w2,w9,w224,w13],[w171,w327,w165,w1,w2,w9,w13],[w69,w0,w1,w9,w224,w13,w160],[w209,w69,w94,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 16 [13394232327470932191,12546457664053049538,9871328391701662456]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w303,w327,w165,w1,w2,w9,w13],[w209,w94,w1,w2,w9,w156],[w69,w94,w0,w1,w161,w9,w156],[w211,w94,w0,w1,w2,w9,w156],[w313,w0,w1,w228,w9,w13,w160],[w69,w313,w0,w1,w9,w13,w160],[w69,w94,w325,w1,w9,w13,w160],[w248,w165,w0,w1,w228,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 23 [16090863059303596255,17883663237587483313,17994251004065827117,1374768173]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w200,w0,w1,w229,w9,w13,w160],[w69,w200,w0,w1,w9,w13,w160],[w200,w0,w56,w1,w2,w9,w160],[w69,w94,w312,w1,w9,w13,w160],[w94,w312,w1,w2,w9,w156],[w171,w94,w0,w1,w229,w9,w156],[w69,w0,w233,w1,w9,w13,w160],[w0,w233,w56,w1,w2,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 37 [16094628669194892684,6642239572087535794,13051366908811346173,12927914722268521909,2670879875805696741,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w303,w0,w328,w1,w2,w9,w13],[w309,w0,w1,w228,w9,w13,w156],[w329,w0,w1,w2,w9,w160,w156],[w94,w1,w2,w9,w218,w160,w156],[w94,w0,w1,w229,w216,w9,w160],[w234,w94,w1,w2,w216,w9,w160],[w69,w94,w0,w1,w216,w9,w160],[w94,w0,w2,w216,w9,w236,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 27 [7687846190607942367,14606060843860619733,17982756823832901061,12856772111128190746,7109626]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w220,w94,w0,w2,w216,w9,w160],[w94,w0,w1,w216,w9,w330,w160],[w235,w94,w0,w1,w216,w9,w160],[w324,w94,w1,w2,w202,w9,w160],[w69,w94,w0,w1,w202,w9,w160],[w270,w0,w59,w1,w331,w9,w160],[w0,w1,w2,w22,w332,w9,w156],[w270,w69,w0,w1,w331,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 20 [14606404411809396927,5041709049477055430,181771437817]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w0,w59,w1,w333,w9,w13,w160],[w334,w246,w0,w59,w1,w9,w13],[w335,w0,w59,w1,w9,w13,w160],[w334,w0,w59,w1,w9,w336,w13],[w334,w0,w59,w1,w315,w9,w13],[w69,w0,w1,w333,w9,w13,w160],[w334,w246,w69,w0,w1,w9,w13],[w335,w69,w0,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 7 [5631034604919]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_35 : List (List Nat) := [[w334,w69,w0,w1,w9,w336,w13],[w334,w253,w0,w9,w337,w13],[w334,w163,w239,w0,w2,w9,w13],[w334,w253,w239,w0,w1,w9,w13],[w334,w220,w0,w2,w216,w9,w13],[w334,w0,w1,w216,w9,w330,w13],[w334,w69,w0,w1,w315,w9,w13],[w209,w0,w59,w1,w9,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_35 : LevelN true stop_T 6 stop_d_6_35 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 14 [18095202654883613501,6040386880814398839,1663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_36 : List (List Nat) := [[w270,w327,w0,w59,w1,w9,w160],[w238,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w255,w9,w156],[w338,w0,w59,w1,w9,w13,w160],[w171,w246,w0,w59,w1,w9,w13],[w0,w59,w1,w22,w161,w9,w156],[w212,w59,w1,w161,w9,w13,w160],[w157,w0,w59,w1,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_36 : LevelN true stop_T 6 stop_d_6_36 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 26 [13310587649620505055,13050398245948119220,13695262550157700600,1142801105607469]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_37 : List (List Nat) := [[w157,w59,w1,w22,w9,w160],[w211,w0,w59,w1,w161,w9,w13],[w310,w0,w59,w1,w161,w9,w13],[w270,w212,w0,w59,w1,w9,w160],[w184,w212,w59,w1,w9,w13,w160],[w339,w312,w59,w1,w9,w13,w160],[w340,w312,w59,w1,w9,w13,w160],[w270,w212,w59,w1,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_37 : LevelN true stop_T 6 stop_d_6_37 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 41 [2159741965081360831,3292935822729468831,4680382923945222875,12997634178922954255,2949958589108780292,3676458018]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_38 : List (List Nat) := [[w171,w310,w0,w59,w1,w9,w13],[w341,w0,w59,w1,w9,w13,w160],[w341,w0,w59,w1,w9,w336,w13],[w0,w59,w1,w169,w9,w13,w160],[w342,w0,w59,w1,w9,w156],[w170,w0,w59,w1,w9,w13,w160],[w170,w59,w1,w9,w13,w160],[w149,w0,w59,w1,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_38 : LevelN true stop_T 6 stop_d_6_38 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 40 [12392311521662699959,17325593837195501260,3314633792223494075,17431828940065131008,2169703273702023099,7912880003467055]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_39 : List (List Nat) := [[w293,w0,w59,w1,w9,w290],[w176,w0,w59,w1,w9,w13,w160],[w244,w157,w59,w1,w9,w13,w160],[w157,w59,w1,w9,w218,w13,w160],[w343,w157,w59,w1,w9,w13,w160],[w176,w157,w59,w1,w9,w13,w160],[w234,w0,w59,w1,w9,w13,w160],[w344,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_39 : LevelN true stop_T 6 stop_d_6_39 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 38 [15793149385963002624,17428889891818372528,15793004325607648760,16130489303585205680,151389496801777]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_40 : List (List Nat) := [[w324,w0,w59,w1,w9,w13,w160],[w209,w0,w2,w9,w337,w13,w156],[w209,w163,w0,w2,w9,w13,w156],[w209,w253,w0,w1,w9,w13,w156],[w209,w0,w1,w9,w345,w13,w156],[w171,w327,w0,w1,w2,w9,w156],[w209,w69,w0,w1,w9,w13,w156],[w270,w327,w69,w0,w1,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_40 : LevelN true stop_T 6 stop_d_6_40 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 18 [2104080234077565392,150599523645635]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_41 : List (List Nat) := [[w253,w0,w22,w9,w337,w13,w160],[w171,w346,w0,w9,w347,w13,w160],[w239,w0,w2,w22,w9,w337,w160],[w171,w246,w0,w2,w9,w347,w13],[w0,w2,w22,w161,w9,w347,w156],[w157,w2,w22,w9,w347,w160],[w163,w0,w2,w22,w9,w305,w160],[w163,w239,w0,w2,w9,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_41 : LevelN true stop_T 6 stop_d_6_41 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 32 [7549564453754384365,12352198260819390687,2172536166035762677,48150578287323942]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_42 : List (List Nat) := [[w163,w239,w0,w2,w22,w9,w160],[w171,w16,w246,w0,w2,w9,w13],[w163,w239,w0,w2,w9,w13,w348],[w163,w0,w2,w161,w9,w13,w311],[w163,w0,w2,w22,w161,w9,w156],[w163,w349,w0,w2,w9,w13,w160],[w163,w0,w2,w161,w9,w13,w187],[w171,w16,w0,w2,w22,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_42 : LevelN true stop_T 6 stop_d_6_42 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 19 [3311556259253547231,840960428971581421,6239471169441830063,11007456980465]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_43 : List (List Nat) := [[w163,w0,w2,w161,w9,w13,w350],[w163,w351,w0,w2,w9,w13],[w248,w16,w0,w2,w22,w9,w160],[w163,w157,w2,w161,w9,w13],[w163,w211,w0,w2,w9,w13,w156],[w163,w211,w0,w2,w9,w13],[w253,w239,w0,w1,w22,w9,w160],[w171,w346,w246,w0,w1,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_43 : LevelN true stop_T 6 stop_d_6_43 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 43 [18190284872256069425,6930474483722733325,3460421478933335859,18066947133212175275,4324264540007305024,15195953605702103987,355518]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_44 : List (List Nat) := [[w253,w239,w0,w1,w9,w13,w348],[w253,w0,w1,w22,w161,w9,w156],[w253,w349,w0,w1,w9,w13,w160],[w253,w351,w0,w1,w9,w13],[w253,w157,w1,w161,w9,w13],[w253,w211,w0,w1,w9,w13],[w352,w1,w2,w161,w9,w353],[w238,w69,w0,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_44 : LevelN true stop_T 6 stop_d_6_44 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 59 [13672659826776800399,1099144269677854384,18066949991119601332,4266012667689570248,12912941397270541067,12969030968918371135,13813456819167903679,14691839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_45 : List (List Nat) := [[w238,w0,w1,w2,w9,w156],[w157,w1,w2,w255,w9,w156],[w215,w1,w2,w255,w9,w156],[w69,w0,w1,w255,w9,w156],[w0,w24,w1,w2,w255,w9,w156],[w243,w0,w1,w2,w255,w9,w156],[w254,w0,w1,w2,w9,w156],[w0,w1,w2,w255,w216,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_45 : LevelN true stop_T 6 stop_d_6_45 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 85 [2159691028339313237,3329483080821038927,10037198901514280587,12937870361034961354,10055443561811853800,4681686306210903371,17586291063829428271,10052863147176266560,6164051521445151759,17922840797600751243,206915015740817709,15]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_46 : List (List Nat) := [[w217,w0,w1,w2,w255,w9,w156],[w0,w1,w22,w9,w345,w305,w160],[w0,w1,w2,w22,w161,w9,w156],[w0,w1,w22,w9,w259,w305,w160],[w249,w0,w1,w2,w161,w9,w13],[w171,w246,w0,w1,w9,w259,w13],[w0,w1,w2,w22,w354,w9,w160],[w239,w351,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_46 : LevelN true stop_T 6 stop_d_6_46 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 12 [3312214254830689308,2053738167987056]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_47 : List (List Nat) := [[w248,w246,w0,w1,w2,w22,w9],[w69,w338,w0,w1,w9,w13,w160],[w171,w338,w0,w1,w2,w9,w13],[w239,w212,w1,w2,w9,w160],[w171,w246,w69,w0,w1,w9,w13],[w355,w351,w0,w1,w2,w9,w13],[w351,w0,w1,w2,w356,w9,w13],[w211,w0,w1,w2,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_47 : LevelN true stop_T 6 stop_d_6_47 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 10 [6853901536434979551,8375957000927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_48 : List (List Nat) := [[w157,w0,w1,w2,w22,w161,w9],[w157,w1,w2,w22,w161,w9],[w69,w0,w1,w22,w161,w9,w156],[w0,w1,w22,w161,w9,w259,w156],[w211,w0,w1,w2,w22,w161,w9],[w211,w0,w1,w2,w22,w9,w156],[w0,w1,w2,w22,w9,w357,w160],[w69,w212,w1,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_48 : LevelN true stop_T 6 stop_d_6_48 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 32 [2209896523516296875,16108121616909306763,5401869131072451090,3292935281832189375,1089540831]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_49 : List (List Nat) := [[w212,w1,w2,w161,w9,w156],[w0,w1,w22,w9,w259,w306,w160],[w358,w0,w1,w2,w22,w9,w160],[w171,w0,w1,w2,w22,w155,w156],[w171,w58,w0,w1,w2,w22,w156],[w171,w157,w0,w1,w2,w22,w9],[w171,w157,w1,w2,w22,w9],[w171,w0,w1,w22,w9,w259,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_49 : LevelN true stop_T 6 stop_d_6_49 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 42 [5484878636302746083,17978199010881520412,10082424783544664365,1360082658168725262,17359334493146444982,7044127587053834285,135454549]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_50 : List (List Nat) := [[w171,w250,w0,w1,w2,w22,w9],[w0,w1,w2,w22,w218,w160,w156],[w176,w0,w1,w2,w22,w160,w156],[w69,w157,w0,w1,w22,w9,w160],[w157,w296,w2,w22,w9,w160],[w257,w157,w1,w2,w22,w9,w160],[w257,w157,w2,w22,w9,w160],[w157,w1,w2,w258,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_50 : LevelN true stop_T 6 stop_d_6_50 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 47 [17537639699032583670,3399643971732252376,12888136151568901666,12331522555120856509,17002200058230521791,139]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_51 : List (List Nat) := [[w157,w1,w258,w22,w9,w160],[w295,w157,w1,w22,w9,w160],[w157,w1,w2,w22,w9,w218,w160],[w157,w1,w2,w22,w218,w160],[w176,w157,w1,w2,w22,w9,w160],[w176,w157,w1,w2,w22,w160],[w69,w157,w1,w2,w22,w9,w160],[w69,w157,w1,w22,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_51 : LevelN true stop_T 6 stop_d_6_51 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 84 [17430861143144614758,1359994037770538797,13135699588263621310,12354203582307462589,1359994243928608587,17428663320336657399,12371157222675328504,936396513917215455,4768742397683065382,3314005161702912486,1070592470290258802,15790784534945856946,626584047724471003]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_52 : List (List Nat) := [[w163,w157,w1,w2,w161,w9,w13],[w157,w24,w1,w2,w22,w9,w160],[w243,w157,w1,w2,w22,w9,w160],[w157,w1,w2,w22,w9,w259,w160],[w157,w1,w22,w9,w259,w160],[w157,w1,w2,w22,w9,w25,w160],[w61,w157,w1,w2,w22,w9,w160],[w211,w0,w1,w9,w345,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_52 : LevelN true stop_T 6 stop_d_6_52 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 29 [13671442697154585615,3110821702857702068,3313162867085888331,13412528006287011730,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_53 : List (List Nat) := [[w211,w69,w0,w1,w161,w9,w13],[w163,w211,w0,w1,w2,w9,w13],[w211,w0,w1,w2,w216,w9,w13],[w69,w310,w0,w1,w161,w9,w13],[w351,w312,w1,w2,w9,w13],[w171,w359,w312,w1,w2,w9,w13],[w270,w69,w212,w0,w1,w9,w160],[w69,w184,w212,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_53 : LevelN true stop_T 6 stop_d_6_53 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 18 [13992105579128172017,15145032386414814443,117289691]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_54 : List (List Nat) := [[w153,w212,w1,w2,w9,w13,w160],[w69,w339,w312,w1,w9,w13,w160],[w339,w312,w1,w2,w9,w156],[w197,w212,w1,w2,w9,w13,w160],[w69,w340,w312,w1,w9,w13,w160],[w212,w1,w2,w9,w336,w13],[w212,w1,w2,w360,w9,w160],[w270,w361,w212,w1,w2,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_54 : LevelN true stop_T 6 stop_d_6_54 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 41 [18235029827887443450,3871589027019034096,6573126093686169374,13569590936286329374,13813660683922050879,897583]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_55 : List (List Nat) := [[w270,w212,w1,w2,w362,w9,w160],[w270,w69,w212,w1,w2,w9,w160],[w270,w69,w212,w1,w9,w160],[w270,w212,w24,w1,w2,w9,w160],[w270,w243,w212,w1,w2,w9,w160],[w270,w212,w1,w2,w9,w25,w160],[w270,w61,w212,w1,w2,w9,w160],[w0,w1,w2,w360,w354,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_55 : LevelN true stop_T 6 stop_d_6_55 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 33 [13921434916474773324,13992036274656785604,13025023365081717540,3687870078707957181,844]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_56 : List (List Nat) := [[w171,w257,w157,w0,w2,w9,w13],[w171,w157,w0,w1,w258,w9,w13],[w171,w257,w157,w2,w9,w13],[w171,w157,w1,w258,w9,w13],[w171,w244,w157,w1,w2,w9,w13],[w171,w157,w1,w2,w9,w218,w13],[w171,w343,w157,w1,w2,w9,w13],[w171,w69,w310,w0,w1,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_56 : LevelN true stop_T 6 stop_d_6_56 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 45 [3665852012278329344,16073042939151857396,12984686038788291843,12625856929432401076,17740487123445820923,3238808530421773101,9815464133202655,16076807934028886751,3616]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_57 : List (List Nat) := [[w352,w1,w2,w360,w9,w160],[w363,w364,w2,w9,w13,w350],[w352,w1,w365,w9,w353,w160],[w208,w364,w1,w2,w9,w13,w350],[w341,w69,w0,w1,w9,w13,w160],[w303,w341,w0,w1,w2,w9,w13],[w157,w1,w2,w360,w9,w160],[w0,w1,w2,w360,w216,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_57 : LevelN true stop_T 6 stop_d_6_57 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 78 [17272425433261093883,7998669994171090113,8000193986034077171,3110636248937854467,3655430562681565875,482777667002395567,10040790699438108982,1779804260472671027,3951949]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_58 : List (List Nat) := [[w341,w69,w0,w1,w9,w336,w13],[w341,w366,w0,w1,w2,w9,w13],[w69,w0,w1,w169,w9,w13,w160],[w0,w1,w2,w169,w242,w13,w160],[w52,w0,w1,w2,w169,w13,w160],[w0,w1,w2,w169,w9,w156],[w342,w69,w0,w1,w9,w156],[w342,w0,w24,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_58 : LevelN true stop_T 6 stop_d_6_58 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 44 [12911245640588427487,3665836112580637647,4394034686091155963,13051337457035507103,14757113783840100853,13866829323363094012,118354156]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_59 : List (List Nat) := [[w342,w243,w0,w1,w2,w9,w156],[w69,w170,w0,w1,w9,w13,w160],[w170,w0,w1,w2,w9,w156],[w170,w1,w276,w2,w9,w13,w160],[w279,w170,w1,w2,w9,w13,w160],[w170,w1,w2,w280,w9,w13,w160],[w367,w170,w1,w2,w9,w13,w160],[w170,w59,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_59 : LevelN true stop_T 6 stop_d_6_59 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 48 [15217092060676749964,16105145011661813162,16083695618462371378,17603528886662934594,4818609906249818043,3312414721474571763,8371622411082325844,80527180]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_60 : List (List Nat) := [[w170,w1,w2,w60,w9,w13,w160],[w69,w170,w1,w2,w9,w13,w160],[w69,w170,w1,w9,w13,w160],[w12,w170,w1,w2,w9,w13,w160],[w170,w24,w1,w2,w9,w13,w160],[w170,w1,w2,w9,w242,w13,w160],[w243,w170,w1,w2,w9,w13,w160],[w52,w170,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_60 : LevelN true stop_T 6 stop_d_6_60 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 43 [5547519098629453087,17662999188677307583,16092537887028875837,10876726499406117442,17639076882712950799,16140652563105031213,12939121356832322,11696656464292631263,8863540442022]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_61 : List (List Nat) := [[w170,w1,w97,w2,w9,w13,w160],[w170,w1,w2,w9,w25,w13,w160],[w368,w170,w1,w2,w9,w13,w160],[w61,w170,w1,w2,w9,w13,w160],[w170,w1,w2,w9,w156],[w149,w3,w0,w1,w2,w9,w156],[w149,w28,w0,w1,w2,w9,w156],[w149,w0,w1,w2,w11,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_61 : LevelN true stop_T 6 stop_d_6_61 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 63 [14218672461778890572,17556904171727564276,7218698523216413997,301164258773884748,16090310663175674867,16090491706838937858,1117156946315640130,17637696258782315720,17529351996233778477,12624398872294888749,31564486038239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_62 : List (List Nat) := [[w149,w7,w0,w1,w2,w9,w156],[w149,w0,w1,w2,w9,w155,w156],[w149,w58,w0,w1,w2,w9,w156],[w149,w69,w0,w1,w2,w9,w156],[w149,w69,w0,w1,w9,w156],[w149,w0,w24,w1,w2,w9,w156],[w149,w243,w0,w1,w2,w9,w156],[w149,w0,w1,w2,w9,w25,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_62 : LevelN true stop_T 6 stop_d_6_62 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 39 [14723075631940382195,16076809368898609585,15217083582820580690,13963609789892722319,17420428649158177521,10068075430640753848,1325666233504479]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_63 : List (List Nat) := [[w149,w61,w0,w1,w2,w9,w156],[w0,w1,w2,w9,w218,w290,w156],[w176,w0,w1,w2,w9,w290,w156],[w157,w0,w1,w2,w216,w9,w290],[w257,w157,w2,w9,w290,w156],[w157,w1,w258,w9,w290,w156],[w157,w1,w2,w9,w218,w290,w156],[w176,w157,w1,w2,w9,w290,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_63 : LevelN true stop_T 6 stop_d_6_63 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 78 [16076976755298554591,6488502146641706834,5458471459544091587,3328348374383188736,3675793498993342192,1008170466809170763,13471158926971185960,11793575502373137323,11764112793771]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_64 : List (List Nat) := [[w157,w1,w2,w216,w9,w290],[w220,w0,w2,w216,w9,w290,w156],[w0,w1,w216,w9,w330,w290,w156],[w217,w0,w1,w2,w216,w9,w290],[w293,w69,w0,w1,w9,w290],[w293,w0,w24,w1,w2,w9,w290],[w293,w243,w0,w1,w2,w9,w290],[w182,w0,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_64 : LevelN true stop_T 6 stop_d_6_64 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 74 [4677757642234051248,12374765971367965408,12302227430418623420,16107139458568750244,12391076456257941522,9286402352547987679,4806012463359725050,61658069694733275,6580712191455530715,130379178719]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_65 : List (List Nat) := [[w0,w1,w2,w183,w9,w156],[w293,w0,w1,w2,w9,w155,w156],[w293,w58,w0,w1,w2,w9,w156],[w0,w1,w2,w216,w218,w13,w160],[w176,w0,w1,w2,w216,w13,w160],[w217,w176,w0,w1,w2,w13,w160],[w295,w0,w296,w9,w13,w160],[w176,w0,w296,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_65 : LevelN true stop_T 6 stop_d_6_65 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 42 [14564231515936829235,18044503562499558225,12205563167239009837,12881078523870470879,14066495910824698573,162375037538492898]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_66 : List (List Nat) := [[w157,w296,w2,w9,w155,w13,w160],[w58,w157,w296,w2,w9,w13,w160],[w257,w0,w2,w9,w218,w13,w160],[w257,w176,w0,w2,w9,w13,w160],[w257,w157,w2,w9,w155,w13,w160],[w257,w58,w157,w2,w9,w13,w160],[w295,w0,w1,w9,w218,w13,w160],[w295,w176,w0,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_66 : LevelN true stop_T 6 stop_d_6_66 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 23 [244144613489574694,338829640958411558]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_67 : List (List Nat) := [[w176,w0,w1,w258,w9,w13,w160],[w69,w176,w0,w1,w9,w13,w160],[w295,w157,w296,w9,w13,w160],[w157,w296,w2,w9,w218,w13,w160],[w176,w157,w296,w2,w9,w13,w160],[w257,w157,w2,w9,w218,w13,w160],[w257,w176,w157,w2,w9,w13,w160],[w295,w157,w1,w9,w218,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_67 : LevelN true stop_T 6 stop_d_6_67 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 48 [14063856719144648747,16096395871254859570,226928420693425280,7148904921150219727,78850915]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_68 : List (List Nat) := [[w295,w176,w157,w1,w9,w13,w160],[w244,w1,w2,w9,w218,w13,w160],[w244,w1,w2,w218,w13,w160],[w69,w244,w157,w1,w9,w13,w160],[w157,w1,w258,w9,w218,w13,w160],[w176,w1,w2,w9,w218,w13,w160],[w69,w157,w1,w9,w218,w13,w160],[w262,w157,w1,w2,w9,w218,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_68 : LevelN true stop_T 6 stop_d_6_68 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 51 [17299416712700192207,895085856328704812,4917357630473875307,3314013133173304819,3126452200432054502,3312383090762989235,18010703128981199798,16094792791216023565,49399817032301666]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_69 : List (List Nat) := [[w343,w69,w157,w1,w9,w13,w160],[w176,w157,w1,w258,w9,w13,w160],[w69,w176,w157,w1,w9,w13,w160],[w244,w0,w2,w9,w236,w13,w160],[w220,w244,w0,w2,w9,w13,w160],[w244,w0,w1,w9,w330,w13,w160],[w235,w244,w0,w1,w9,w13,w160],[w234,w0,w2,w9,w236,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_69 : LevelN true stop_T 6 stop_d_6_69 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 27 [17441863954518205151,986414621418262000,10439340428027503327,18215795577048215024,13959447573448]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_70 : List (List Nat) := [[w234,w220,w0,w2,w9,w13,w160],[w234,w0,w1,w9,w330,w13,w160],[w234,w235,w0,w1,w9,w13,w160],[w234,w69,w0,w1,w9,w13,w160],[w235,w0,w216,w9,w236,w13,w160],[w235,w0,w9,w236,w13,w160],[w220,w0,w2,w9,w237,w13,w160],[w220,w369,w0,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_70 : LevelN true stop_T 6 stop_d_6_70 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 25 [10100995275266849167,8133355732169640956,16108232997239270902,17309881976497241026,16070128658567141165,1424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_71 : List (List Nat) := [[w69,w344,w0,w1,w9,w13,w160],[w324,w69,w0,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_71 : LevelN true stop_T 6 stop_d_6_71 := levelStep_fast (nl := 216) (nx := stop_x_5) (decHints stop_P 4 [35248]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := ((((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)) ++ ((stop_d_6_13 ++ stop_d_6_14) ++ (stop_d_6_15 ++ (stop_d_6_16 ++ stop_d_6_17))))) ++ ((((stop_d_6_18 ++ stop_d_6_19) ++ (stop_d_6_20 ++ stop_d_6_21)) ++ ((stop_d_6_22 ++ stop_d_6_23) ++ (stop_d_6_24 ++ (stop_d_6_25 ++ stop_d_6_26)))) ++ (((stop_d_6_27 ++ stop_d_6_28) ++ (stop_d_6_29 ++ stop_d_6_30)) ++ ((stop_d_6_31 ++ stop_d_6_32) ++ (stop_d_6_33 ++ (stop_d_6_34 ++ stop_d_6_35)))))) ++ (((((stop_d_6_36 ++ stop_d_6_37) ++ (stop_d_6_38 ++ stop_d_6_39)) ++ ((stop_d_6_40 ++ stop_d_6_41) ++ (stop_d_6_42 ++ (stop_d_6_43 ++ stop_d_6_44)))) ++ (((stop_d_6_45 ++ stop_d_6_46) ++ (stop_d_6_47 ++ stop_d_6_48)) ++ ((stop_d_6_49 ++ stop_d_6_50) ++ (stop_d_6_51 ++ (stop_d_6_52 ++ stop_d_6_53))))) ++ ((((stop_d_6_54 ++ stop_d_6_55) ++ (stop_d_6_56 ++ stop_d_6_57)) ++ ((stop_d_6_58 ++ stop_d_6_59) ++ (stop_d_6_60 ++ (stop_d_6_61 ++ stop_d_6_62)))) ++ (((stop_d_6_63 ++ stop_d_6_64) ++ (stop_d_6_65 ++ stop_d_6_66)) ++ ((stop_d_6_67 ++ stop_d_6_68) ++ (stop_d_6_69 ++ (stop_d_6_70 ++ stop_d_6_71)))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)) (LevelN_append (LevelN_append stop_l_6_13 stop_l_6_14) (LevelN_append stop_l_6_15 (LevelN_append stop_l_6_16 stop_l_6_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_18 stop_l_6_19) (LevelN_append stop_l_6_20 stop_l_6_21)) (LevelN_append (LevelN_append stop_l_6_22 stop_l_6_23) (LevelN_append stop_l_6_24 (LevelN_append stop_l_6_25 stop_l_6_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_27 stop_l_6_28) (LevelN_append stop_l_6_29 stop_l_6_30)) (LevelN_append (LevelN_append stop_l_6_31 stop_l_6_32) (LevelN_append stop_l_6_33 (LevelN_append stop_l_6_34 stop_l_6_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_36 stop_l_6_37) (LevelN_append stop_l_6_38 stop_l_6_39)) (LevelN_append (LevelN_append stop_l_6_40 stop_l_6_41) (LevelN_append stop_l_6_42 (LevelN_append stop_l_6_43 stop_l_6_44)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_45 stop_l_6_46) (LevelN_append stop_l_6_47 stop_l_6_48)) (LevelN_append (LevelN_append stop_l_6_49 stop_l_6_50) (LevelN_append stop_l_6_51 (LevelN_append stop_l_6_52 stop_l_6_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_54 stop_l_6_55) (LevelN_append stop_l_6_56 stop_l_6_57)) (LevelN_append (LevelN_append stop_l_6_58 stop_l_6_59) (LevelN_append stop_l_6_60 (LevelN_append stop_l_6_61 stop_l_6_62)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_63 stop_l_6_64) (LevelN_append stop_l_6_65 stop_l_6_66)) (LevelN_append (LevelN_append stop_l_6_67 stop_l_6_68) (LevelN_append stop_l_6_69 (LevelN_append stop_l_6_70 stop_l_6_71)))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 570 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w209,w36,w1,w2,w9,w13,w160],[w184,w36,w0,w59,w1,w9,w13,w160],[w69,w184,w36,w0,w1,w9,w13,w160],[w184,w0,w59,w1,w9,w13,w160],[w171,w184,w0,w1,w2,w9,w13,w160],[w184,w0,w1,w2,w9,w160,w156],[w36,w212,w1,w2,w9,w13,w160],[w370,w36,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 154 [13672147385151228349,5186316132917381987,15861057141566468662,14740808593922047263,13443491024052936493,18229542206026221311,2258701510908610645,18311631665551660381,15349305814253530081,1005340981446504752,1948746712137949177,12818307740730339509,10868682745037391354,3157852564632605314,7913384330588651023,15128622729528025707,17344267748824911769,482002858837916989]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w370,w69,w36,w0,w1,w9,w13,w160],[w0,w1,w2,w9,w13,w371],[w300,w0,w1,w2,w9,w160],[w372,w0,w59,w1,w9,w13,w160],[w36,w0,w59,w1,w22,w9,w13,w160],[w171,w36,w0,w59,w1,w9,w13,w160],[w36,w0,w59,w1,w9,w290,w13,w160],[w36,w0,w59,w1,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 180 [500145909319065581,13237537718544937440,13165909230548440230,6099764733840566871,13050114183960221152,815632548871093329,7744850415228564419,13255153371574910075,13166189692751703533,14317999518387320758,13164215996932933555,13296311109011861687,534068307134905,1105275335865135285,17396093328373535738,15267127225811187120,845475022823536372,12700979826800189371,15784095635979743254,12685900212596580447,53145749494]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w270,w36,w0,w59,w1,w9,w13,w160],[w36,w0,w1,w2,w9,w13,w305,w160],[w36,w0,w1,w2,w22,w9,w160,w156],[w171,w36,w312,w1,w2,w9,w13,w160],[w36,w0,w1,w2,w9,w13,w306,w160],[w199,w36,w0,w1,w2,w9,w13,w160],[w171,w36,w0,w1,w2,w9,w13,w156],[w171,w373,w36,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 61 [3626909540934420144,3941365877899723314,2463885717840318518,742875382939187727,18252925470039283302,837914843841343541]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w149,w36,w0,w1,w2,w9,w13,w160],[w36,w0,w1,w2,w9,w290,w156],[w244,w0,w1,w2,w9,w13,w160,w156],[w244,w0,w1,w2,w9,w13,w160],[w302,w0,w1,w2,w9,w13,w160,w156],[w36,w157,w1,w2,w9,w13,w160,w156],[w36,w157,w1,w2,w9,w13,w160],[w36,w0,w1,w2,w216,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 155 [230783081604798874,5984927931170617584,18144861062569802267,11512874444418433828,12882088240147758904,12935239579936514612,13597361799598452969,15037519933755510588,3891990692875820861,12682987723259079595,14478438156563706,3874719326473072671,14407984375431968290,662978246624633231,13537147360153]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w301,w0,w1,w2,w9,w13,w160],[w36,w0,w1,w2,w315,w9,w13,w160],[w94,w1,w2,w9,w186,w13,w160],[w0,w59,w1,w9,w304,w13,w160],[w0,w1,w2,w22,w9,w186,w13,w160],[w171,w0,w1,w2,w9,w304,w13,w160],[w0,w1,w2,w9,w304,w160,w156],[w30,w94,w194,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 186 [15261442170045446195,17508674885001740369,10561842498058040563,5347692384512875343,12333984962439265725,7897390760612193247,18100567509550687199,17706761458143177723,18194970139569676054,13482565191052326744,17396662773756219879,12744433440152963853,15542449332498152944,16093808841102389344,13162723396938302641,18203456334117972794,8578215944980179741,2520702094165520565,13411508307892498354,3703079569846399487,3745863981984587515]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w30,w151,w165,w2,w9,w13,w160],[w30,w195,w165,w1,w9,w13,w160],[w30,w208,w165,w1,w2,w9,w13,w160],[w30,w208,w165,w1,w2,w13,w160],[w30,w188,w1,w2,w9,w13,w160],[w30,w223,w1,w2,w9,w13,w160],[w30,w94,w59,w1,w9,w13,w160],[w171,w30,w165,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 184 [3459717824546667827,16411948010871655436,12102230973469649394,7153672465751683894,14050156873025631411,17524459890316363507,11082865238110761922,880101823143152652,880953127092435395,2017277015251282956,7976120383213453791,17646159953787503667,4331897276804041741,7377690957816102710,18279998078355357919,18101764673940909085,13813155490454024738,13411714888386976255,11509999962058260415,2265873249524989437,13969982365258659511,12891972601]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w171,w30,w165,w1,w2,w9,w13],[w171,w30,w94,w1,w2,w9,w13,w160],[w30,w94,w1,w2,w9,w13,w160,w156],[w30,w94,w1,w2,w9,w160,w156],[w270,w30,w94,w1,w2,w9,w160],[w30,w0,w59,w1,w9,w290,w13,w160],[w30,w0,w59,w1,w9,w13,w160,w156],[w270,w30,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 138 [894927577704743391,5786545819821551372,5412747175254164703,13893237475880107788,17740453950000251081,12837105551108192806,2465214749506977722,16369452925423737906,16083266310800936436,2279367670612162820,8068751302330369530,11067089403178608178,7259631485309657587,1006241349935186995,8417755040142451548,909492309133489530,16093877904705840095,15122940694036476420,13969974940841785096,9]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w30,w0,w1,w2,w9,w13,w305,w160],[w30,w0,w1,w2,w22,w9,w160,w156],[w171,w308,w0,w1,w2,w9,w13,w160],[w171,w30,w312,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w9,w13,w306,w160],[w199,w30,w0,w1,w2,w9,w13,w160],[w171,w30,w0,w1,w2,w9,w13,w156],[w171,w373,w30,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 62 [16110288286322990578,3996858767989601300,16075317892060386150,2157800368979573441,15349639256514963339,9443474494449972125,2159070812835006310,995822695712088013]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w149,w30,w0,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w9,w290,w156],[w0,w1,w2,w9,w190,w13,w160,w156],[w0,w1,w2,w9,w190,w13,w160],[w30,w157,w1,w2,w9,w13,w160,w156],[w30,w157,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w216,w9,w13,w160],[w191,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 196 [10304292292325751180,11863414816958249935,14682857515180563283,17460230619558782203,16086525675542011814,266305964216091105,4155483076148665847,12352761538790268377,13284476163983934687,2418591933968128905,16519797679325554,14408001229775787,3874719326473072671,3674940866920915491,2206061089059684575,17537384143956866431,351274144778669341,9482676664878636827,5807687181245389723,3251025219447453041,28796338260008803]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w30,w310,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w315,w9,w13,w160],[w195,w0,w196,w9,w13,w160],[w208,w0,w196,w2,w9,w13,w160],[w223,w0,w196,w2,w9,w13,w160],[w94,w165,w194,w2,w9,w13,w160],[w171,w165,w0,w196,w2,w9,w13],[w94,w0,w194,w2,w9,w13,w160,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 263 [3508916605628391971,17526206279523184819,4454586928961920285,8952316992584741331,9006870565431817103,4106956224560288655,5833585594176356534,7934765544420995964,14919074315550717494,14938710791603310839,13242769898512011511,16406813700963860320,51293364386930160,13382375970726416652,13898105137237194697,3508603959145181370,18068687164856648460,268121455427234829,14703680804210851874,2656861463961926908,1005341437570638006,18212802351355606748,821356567603891213,3895438832958570498,244052050525943311,2592942220083859248,4494868134516175666,1942659582316924406,13898104111883813723,58792033578331663,1097559947644714752,868099735055900149,15050748673203823071,16073717763869052403,629947172]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w171,w94,w0,w194,w2,w9,w13,w160],[w94,w0,w194,w2,w9,w160,w156],[w151,w0,w2,w9,w203,w13,w160],[w151,w208,w0,w2,w9,w13,w160],[w151,w0,w2,w9,w13,w222,w160],[w151,w223,w0,w2,w9,w13,w160],[w151,w94,w165,w2,w9,w13,w160],[w151,w165,w0,w2,w9,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 252 [14934765754964278256,13371150038857555448,6135274002873201189,3705633402330094427,1004920804400541531,2936165752726872601,18095319326743650133,17524488073978084621,14677781980254433457,4254559582439574712,12949648808276441887,585740677873075120,18095377474279039503,849923364410449693,792646068463793675,10307344706659616755,3927286643378992058,13315848899239753270,4280196121623852684,9241246453838427727,14666195620933272560,6919233320525410806,5617734119055112971,6988120710877416227,16085383424398016172,2158257968655841777,5617711309781349199,16074256087937381187,17346492525292944336,14014663357371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w171,w314,w94,w0,w2,w9,w13,w160],[w171,w151,w165,w0,w2,w9,w13],[w151,w165,w0,w2,w9,w13,w156],[w195,w0,w1,w9,w203,w13,w160],[w195,w208,w0,w1,w9,w13,w160],[w195,w223,w0,w1,w9,w13,w160],[w195,w94,w165,w1,w9,w13,w160],[w195,w165,w0,w1,w9,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 261 [16092360195855044085,2158999975540759092,8970062347484913551,2236031850708712223,16071952837789039355,17581840739513266946,13136784273547673344,14988119382456993779,6919719009404188117,16097566267736231782,7182104746538169346,16099295282247740190,12731679304722545460,17111417785692261872,14173887078169541835,14650487452882447859,17559732543005177103,4254559568072674167,14751484176946921291,1005638481026687223,12726951557447040253,3125692465933144316,15050802032379414059,4272491838279434047,17078758367386369227,5833586257749591222,795888286244009675,16203734904422577724,821356370035356512,3118447256628276275,3724527414386406067,7934768663642196790,3653179292308682255,15849121799651372083,9175536629182553910,206896387391819254,63094157119]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w171,w193,w94,w0,w1,w9,w13,w160],[w171,w195,w165,w0,w1,w9,w13],[w195,w165,w0,w1,w9,w13,w156],[w0,w1,w2,w9,w201,w13,w160,w323],[w223,w0,w1,w2,w9,w203,w13,w160],[w94,w165,w1,w2,w9,w201,w13,w160],[w94,w0,w59,w1,w9,w201,w13,w160],[w69,w94,w0,w1,w9,w201,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 170 [15183104138778267125,11542150459448761852,4317610897267491551,13242780500796325099,5833586394874638512,17658397858525871935,16085582382682316317,18352696234465276384,16959814501993078747,13019737630465835974,7164188979687537504,8064605787848049375,1237911626878273476,3318585873171942379,8102824165116156779,15450521518023243627,3318575494236024306,3478151042680807180,18157357346270273292,13400372712932938594,13991487486354110961,11463824208412457814,14050100166014370555,44184526102310]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w94,w0,w1,w2,w9,w201,w160,w156],[w94,w1,w2,w9,w203,w13,w160],[w0,w1,w2,w22,w203,w13,w160],[w0,w1,w2,w9,w201,w13,w160,w156],[w270,w0,w1,w2,w9,w203,w13,w160],[w208,w165,w312,w1,w2,w9,w13,w160],[w208,w0,w1,w2,w9,w13,w222,w160],[w208,w223,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 139 [3945081967507893491,18096836452594160351,15367653423548937439,18116692046453391286,1079559949738106654,18095726855104195949,10340596771110648610,2189050023905146589,3310452633486014321,13164831909765576353,12852282757594041841,5617989229979164419,2696969209895153765,16117853033722350637,14066715121425446385,7357177299652192825,4912708412782130102,31187990402168757]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w208,w94,w165,w1,w2,w9,w13,w160],[w208,w165,w0,w59,w1,w9,w13,w160],[w208,w165,w0,w1,w2,w9,w13,w156],[w208,w312,w1,w2,w9,w13,w160],[w316,w208,w0,w1,w2,w9,w13,w160],[w208,w0,w1,w2,w9,w13,w317,w160],[w318,w210,w0,w1,w2,w9,w13,w160],[w208,w0,w320,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 117 [1871748426849932511,13240595785112744803,2375982097107050251,10116216988154923787,7255037513403697392,3312094070082779963,18251960095536319522,14988700198060116989,3311028492432051255,13980947794176992834,3022494934213007870,7525493477501440735,16092067552533422815,15127795807277005090,9726406161581138143,7185411890301760806,795359]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w208,w0,w59,w1,w9,w13,w160],[w208,w0,w1,w2,w22,w9,w13,w160],[w208,w0,w1,w2,w22,w13,w160],[w171,w210,w0,w1,w2,w9,w13,w160],[w21,w208,w0,w1,w2,w13,w160],[w208,w0,w1,w2,w9,w13,w160,w156],[w208,w0,w1,w2,w9,w13,w156],[w270,w208,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 182 [14411573980663886016,9371725410929774543,14677648678472167608,13166606804119896270,17343571221997039094,5931844660650570285,17955844077797040108,12949857595403931424,2573518075382128487,7161675761267444514,12963104850046017382,5993715178433197664,526355041242689638,3687593169462210723,17448647254027406182,122167188787290669,3314299266499316828,266758813290281795,11686266426533674319,7310713887976596191,18253041984440593743,18244891271677955900,7022483267323831085,12698809489935971039,958989841129426807,1618]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w270,w210,w0,w1,w2,w9,w160],[w153,w0,w1,w2,w9,w13,w160],[w188,w0,w59,w1,w9,w13,w160],[w188,w0,w1,w2,w9,w156],[w94,w165,w1,w2,w9,w13,w323],[w94,w0,w59,w1,w9,w13,w160,w323],[w0,w1,w2,w22,w9,w222,w160],[w0,w1,w2,w374,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 270 [10012184703432961819,12623784048368952031,4818573622241189688,4910100043852129073,8454887663848765880,1005383481185209169,816633871583076108,5886685486767610635,16840516488041317770,13066407265915209808,1007169843757039856,6215775675637358542,13050054382991000645,1968549903550140849,12931010946179351263,9165475861379138997,2664940988733012941,4818827367843815356,13493593018244920761,13532929564023177957,3311752931052746165,14250449484980093140,18321451713826796597,5062968113533219885,18306556732026238019,4818582242665033803,3417992645822495534,2813354650632939054,2779727376493502322,10140338795420694562,13196129824565611398,35696640]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w1,w2,w22,w9,w160,w323],[w197,w94,w0,w1,w2,w9,w13,w160],[w223,w94,w165,w1,w2,w9,w160],[w223,w165,w0,w59,w1,w9,w13,w160],[w171,w307,w94,w0,w1,w2,w9,w13],[w171,w223,w165,w0,w1,w2,w9,w13],[w197,w0,w1,w2,w9,w13,w160],[w223,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 180 [2200904999026878646,16076596494874647323,6023287791217588868,1526141058143886834,17894172621767132383,7695178733582475250,12686459196969804831,15191557633739014965,3842378847922117362,842215267692048607,284658079998468027,12808328964969525429,8443678594116230645,14434845140172014303,11069618319465114625,9857123640182805727,17343772626522934219,13038695939278057396,13498096933717094203,18194748906472190128,5282150022169344133,12622951743765199701,284658625348054365,778822045173]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w171,w307,w0,w1,w2,w9,w13],[w94,w165,w59,w1,w9,w13,w160],[w94,w165,w1,w2,w22,w9,w160],[w171,w94,w165,w1,w2,w9,w13],[w94,w165,w1,w2,w9,w13,w156],[w94,w165,w1,w2,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 290 [4543555075507614644,12683745634878294795,14208284811478044147,18070147184987034335,4818776538345155680,6988115543174541326,6553344958936120236,14271728398688369595,10727544822980530410,17705303057107602937,2936187967512446509,7353265936911471078,13143216949165460363,18325955080876963551,16117165266075133485,16117055913981272930,7331460930437661936,1895441922706026411,4760550318453273668,1273431838115251,17970171406376865564,16275988076898861101,14194215572728654590,3314458970196668865,5093364604795543478,7333485431766509056,15304995364771991028,4929975692593685973,4920945947709607414,5617591476922112819,3311817942478675834,4593452013395768294,11880280372765414623,15433261677899897657,17548924616706046655,16086652119599472449,4755628443423125538,8277439153691452127,12858585468420093360,4752910340079666613,4752969823434436831,18065098936086281295,772476047543973677]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w270,w94,w165,w1,w2,w9,w160],[w94,w0,w59,w1,w22,w9,w160],[w171,w165,w0,w59,w1,w9,w13],[w94,w0,w59,w1,w161,w9,w13,w160],[w94,w0,w59,w1,w9,w13,w160,w348],[w171,w94,w0,w59,w1,w9,w13,w160],[w21,w165,w0,w59,w1,w9,w13,w160],[w94,w0,w59,w1,w9,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 216 [12979108435394255769,2715687460362931701,15632895198369100635,6175379783920308947,6302149393512078930,3314578663690450315,14212328338863623653,6567773740713035094,2162783356254710533,17578973213282578556,16072234485054698480,15073384126935387986,16073547156739697946,9893843987113641828,17830559419808006479,17831225429735460109,16069507272465656653,6251760640868026994,5971496231165201650,13216743256243908092,8705895668340469952,18280914720459203295,6215775675562123013,17705274729594425099,13487079883802347053,8587786342541542107,365834723163]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w270,w94,w0,w59,w1,w9,w160],[w94,w0,w1,w2,w9,w160,w311],[w94,w0,w1,w2,w22,w161,w9,w160],[w171,w94,w0,w1,w2,w22,w9,w160],[w171,w165,w312,w1,w2,w9,w13],[w94,w0,w1,w2,w9,w160,w187],[w199,w94,w0,w1,w2,w9,w160],[w171,w165,w0,w1,w2,w22,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 192 [6036331737319009205,17502436371567867227,11249414422450733869,14919851301343800667,18234893837113449386,10727393351765581581,4332000590198531518,17389855932224298812,18065641971756894253,16068876455553003277,16095254774296015536,1235500141133037426,17366407288764555147,2792792681110337,2895238068917514475,19153546948381931,2249598579408591650,5827512074305926580,5646274844786695667,13093233911972780843,13970897848430109265,18029280546025299235,13424991870726658093,4255094998707875317,14128837129210121712,5836452940041694718,235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w0,w1,w2,w9,w224,w13,w160],[w209,w94,w1,w2,w9,w13,w160],[w94,w0,w1,w2,w9,w305,w160],[w94,w0,w1,w2,w161,w9,w13,w156],[w94,w0,w1,w2,w161,w9,w156],[w313,w165,w0,w1,w2,w9,w13,w160],[w313,w0,w1,w2,w9,w13,w160],[w94,w325,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 225 [3311941653260308624,9694480452018167639,2821728834358397851,10890291600289385975,12907942775623923968,13536643121417172703,16098542241243509552,7045001332081517764,3653318845205589491,5624416151350109407,16304233714172895891,17438464445308019649,5617207953433767965,16376307828550328294,7268584607889165137,9430289344095473148,17830559801109843451,9430315199226955821,16121745312234180733,13382456810840915586,2669359063057877897,17902616711594604882,16368070212261247021,2792161056740783985,6958870214645225138,100447528866916]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w248,w165,w0,w1,w2,w9,w13],[w94,w200,w0,w1,w2,w9,w13,w160],[w200,w0,w1,w2,w9,w13,w160],[w94,w312,w1,w2,w9,w13,w160],[w171,w94,w0,w1,w2,w9,w156],[w0,w233,w1,w2,w9,w13,w160],[w94,w0,w1,w2,w9,w353,w160],[w94,w0,w1,w2,w216,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 289 [4661291585177716400,2845907258922758624,13808115278829109442,11839385708057021943,3069647513618164009,8591684502530144696,12787285437665742603,17616105519387212016,4120224605392869965,4720580843113059039,4601025154294438724,3526269356591624192,13867954395417714507,10660265796842049230,10583379057432535625,13155823044585088101,17514036173850654021,6565153535365441837,1581923974436160223,18252908669412258527,1079617692291193704,9857123640182795115,10860167966460704203,9884834327446618123,17582579943344804575,2171640689333059613,3114009688496288017,8298853125066195423,18157119147633719223,3626026750142130578,1005757520983033124,10697420966984800078,9661094180334371]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_23 : List (List Nat) := [[w309,w165,w0,w1,w2,w9,w13,w156],[w309,w0,w1,w2,w9,w13,w156],[w94,w157,w1,w2,w9,w160,w156],[w94,w0,w1,w2,w216,w9,w160,w156],[w94,w0,w1,w2,w216,w9,w160],[w217,w94,w0,w1,w2,w9,w160,w156],[w94,w0,w1,w2,w202,w9,w160],[w94,w0,w1,w2,w315,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 200 [3311274782825864192,16144047225558592441,15111138354526025921,7124493192671497218,5242718282098697295,3924006584194310660,10384722628281945947,1106535141321388850,3615016287971161520,9749714657499851611,2158030900845465231,13772612070622187424,12992320406809693688,6115731261137150175,16113841669188607388,8277578582313532093,17780671884309442045,14097075232991619629,6581362299759111667,15939846306264178523,6587547807752221919,10511890947898219332,18424099174906568623,8277610611725012043,6141850428199546366,3126330949071385179,5619387186806225141,154608025094535591]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_24 : List (List Nat) := [[w0,w1,w2,w375,w9,w160],[w376,w0,w1,w2,w9,w13],[w0,w59,w1,w331,w9,w13,w160],[w377,w0,w1,w2,w332,w9,w13,w160],[w0,w1,w2,w22,w332,w9,w13,w160],[w0,w1,w2,w331,w9,w160,w156],[w270,w0,w1,w2,w331,w9,w160],[w0,w1,w2,w378,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 235 [1689226152312553953,16247646649387589110,13957135929764286903,5421361141654835635,8174344866466197873,2162140214772765664,4717264112994005473,8592330929835023388,13074256556118361265,10360581180207378651,10212082758559980540,8915914647663682203,8803959659108696075,18303155570048958626,5916896618089275421,14259043410340520671,11737751866145222840,3689892983055983780,12732206773377147615,2480163658491574944,1308519497022872450,2447659096889088]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_25 : List (List Nat) := [[w0,w1,w2,w22,w9,w160,w379],[w0,w59,w1,w9,w380,w13,w160],[w0,w1,w2,w9,w380,w156],[w334,w0,w59,w1,w22,w9,w13,w160],[w334,w21,w0,w59,w1,w9,w13,w160],[w334,w0,w59,w1,w161,w9,w13],[w334,w373,w0,w59,w1,w9,w13],[w0,w1,w2,w333,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_25 : LevelN true stop_T 7 stop_d_7_25 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 195 [2646085511943645366,13497894428336507058,6412141149070973882,8824130060702260720,13970257167487054304,5389712935045849579,11955857356443024901,3316138759017072060,15073307506215088132,3312269682705186051,7710357013178380490,4323772008409337719,4444208423840760111,49763951247886000,271284409628484831,17297551016961375424,3311346843980607773,10140339014270640042,6271456069826324683,2454883544992665]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_26 : List (List Nat) := [[w334,w246,w0,w1,w2,w9,w13],[w334,w0,w1,w2,w22,w161,w9,w13],[w334,w0,w1,w2,w22,w9,w156],[w335,w0,w1,w2,w9,w13,w160],[w334,w0,w1,w2,w9,w336,w13],[w334,w0,w2,w161,w9,w337,w13],[w334,w163,w0,w2,w161,w9,w13],[w334,w253,w0,w1,w161,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_26 : LevelN true stop_T 7 stop_d_7_26 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 205 [15265396590631390004,3310990749335798723,671281543367548858,17356849951250964397,1970527926259862532,3353831021088006027,835761563625081702,536152144047880632,7740299529764163589,4743448310100828895,8003249140496890794,7744915132887539527,3313983982048396651,50349095167802667,16082601862175510803,13604463875404465074,48885600443642032,16085401955917812195,12889090336617651552,12479988554554978484,12482909180076826541,6980362628361040175,17537331354734891773,156]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_27 : List (List Nat) := [[w334,w239,w0,w1,w2,w161,w9,w13],[w334,w0,w1,w2,w360,w9,w160],[w334,w0,w1,w2,w216,w9,w13],[w334,w0,w1,w2,w315,w9,w13],[w209,w0,w59,w1,w161,w9,w13,w160],[w209,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w255,w9,w13,w160],[w0,w59,w1,w22,w9,w13,w160,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_27 : LevelN true stop_T 7 stop_d_7_27 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 169 [13389002878081945723,14183193968771387568,4340479894247487059,4340377723416099851,5609673199874421643,16085732232851747552,4750382876530558898,3313329589560927291,14106333772495642602,16190576711216139468,12733997713708774384,13477192977226726528,10948738582912848059,1148682546836320189,6121763651087414975,9236604640969285563,9923008351754503676,13066532124965706629,15068469706738305872,514829852283367499]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_28 : List (List Nat) := [[w239,w0,w59,w1,w161,w9,w13,w160],[w239,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w22,w161,w9,w13,w160],[w171,w0,w59,w1,w22,w9,w13,w160],[w0,w59,w1,w22,w9,w160,w156],[w270,w0,w59,w1,w22,w9,w160],[w232,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w9,w381,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_28 : LevelN true stop_T 7 stop_d_7_28 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 203 [4559042775829311746,9173264799638424409,5798112509685161928,2260329777939350901,10326179536438239730,12750587390409618773,2307323080630803153,17644837237519884464,3426382955818979098,430303439868931860,14042095112552707295,12911588899805126433,12889033106139568941,13813348395573513052,6273900161715754872,12772115282120759157,816649458493890136,15784724273774446711,845307544761514888,13165065006183025408,4586278141698340637,1853402252758206490,1040377623]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_29 : List (List Nat) := [[w212,w0,w59,w1,w9,w13,w160],[w212,w59,w1,w9,w13,w160],[w0,w59,w1,w9,w382,w13,w160],[w171,w373,w0,w59,w1,w9,w13],[w383,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w9,w13,w350],[w0,w59,w1,w360,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_29 : LevelN true stop_T 7 stop_d_7_29 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 252 [13081190795012196386,3302321900616635,13627797853792295691,2281736551545360895,17128811021573696957,16139724547373866529,6771902036295167316,17127719480020808224,12253219241739361825,13455439142438691579,2157406023122420987,11923971608886753410,7886994565829088,792636858184977904,923246147447757904,13298619401549333232,815755969605372345,2174969288913042363,5870211293811511671,8579852006989306908,2193567503584337745,13050876565918939361,9101198452562353659,9605418609947448533,6300948393514088603,3193761059375872]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_30 : List (List Nat) := [[w0,w59,w1,w360,w9,w160],[w342,w0,w59,w1,w9,w13,w160],[w149,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w9,w290,w156],[w157,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_30 : LevelN true stop_T 7 stop_d_7_30 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 209 [6198605912310095437,1500046719596566385,16221487670916076757,817602444700753522,13382604415313473905,845463814772587145,17455682824012807090,18072032838754098979,16114138653727058989,12146155178163044290,1666357173854801563,13068830172993532658,15788672320721240240,6614221859312492574,16167573978222052063,16167286822934351284,16116917614750338485,9223421712226341330,1052444321804909612,13491990599655459035,16149586910014847778,16149386843972749297,5616582669139709361,191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_31 : List (List Nat) := [[w157,w59,w1,w9,w13,w160],[w0,w59,w1,w216,w9,w13,w160],[w310,w0,w59,w1,w9,w13,w160],[w0,w59,w1,w315,w9,w13,w160],[w209,w0,w2,w9,w337,w13,w160],[w209,w163,w0,w2,w9,w13,w160],[w209,w253,w0,w1,w9,w13,w160],[w171,w209,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_31 : LevelN true stop_T 7 stop_d_7_31 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 284 [18280920191861578715,16099574776747478317,2223385902952884178,14041984910359396834,15417476080343195170,17498505436332220347,18168365081454213965,11171663605097336248,2377915652827221432,14972254345166324082,6771019513572472975,17346664778948459313,3742685569597169616,3081270613357023010,5745257621552521051,3452622610542605563,17913957817284282406,6269030633287825494,12734123706891242263,14992772605901829104,5016124315515322,12732190116575911217,4576709651457864688,1228559712764606488,4396358974764872477,806657930620845835,12956062227700429627,18208247617964421628,12964512872388439826,1293856063429399218,15212376961775246603,3311122026730294065,265835780370400221]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_32 : List (List Nat) := [[w209,w0,w1,w2,w9,w13,w305,w160],[w209,w0,w1,w2,w161,w9,w13,w156],[w171,w327,w0,w1,w2,w9,w13,w160],[w209,w0,w1,w2,w9,w13,w160,w156],[w209,w0,w1,w2,w9,w13,w156],[w270,w327,w0,w1,w2,w9,w160],[w253,w0,w9,w337,w13,w160],[w239,w0,w2,w9,w337,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_32 : LevelN true stop_T 7 stop_d_7_32 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 196 [4304653773276008914,18145811260379354211,3737193838270205229,9430260242955045056,15029421259949420023,6225382498864281147,7170590384115807771,3312451261982016223,7149769932574744475,10101768251958846307,15119461556841275187,15028757228973776689,15073287315386863102,652457692775791102,15212368664657333229,2103694622784040753,2157421802340694795,3311326460189421379,3593821229124017966,17379173193015865524,795794711694618425,1287802795709905723,12466263871314710479,1215708775538727835,17604365279705673739,12992679312361475629,48246099440]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_33 : List (List Nat) := [[w0,w2,w22,w161,w9,w347,w13,w160],[w171,w0,w2,w22,w9,w347,w13,w160],[w0,w2,w22,w9,w347,w160,w156],[w163,w0,w2,w9,w13,w305,w160],[w163,w239,w0,w2,w9,w13,w160],[w163,w0,w2,w22,w161,w9,w13,w160],[w163,w0,w2,w161,w9,w13,w17,w160],[w171,w16,w0,w2,w22,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_33 : LevelN true stop_T 7 stop_d_7_33 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 166 [5989210465905799471,2157753490073264133,5773729925708075619,16070021314470530898,7545307689635067362,2171213510392819186,16078335232680088091,18283969426541295330,3977205693356826613,14696920944001883955,1756392829004778680,17404512058236341008,9857037216745987731,17368989045655408843,4265818191470566957,17664771052618953439,12950631651074625069,11753826380974071280,794989836474645263,16347941500341838559,15050956347286629882,2697469861415497212,6848273191457152501,2142647496191]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_34 : List (List Nat) := [[w163,w21,w0,w2,w161,w9,w13,w160],[w163,w0,w2,w161,w9,w13,w348],[w163,w0,w2,w161,w9,w13,w156],[w253,w239,w0,w1,w9,w13,w160],[w253,w0,w1,w22,w161,w9,w13,w160],[w253,w0,w1,w161,w9,w13,w17,w160],[w171,w346,w0,w1,w22,w9,w13,w160],[w253,w21,w0,w1,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_34 : LevelN true stop_T 7 stop_d_7_34 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 142 [8572831357697258993,2250411985432506591,14856798687362003259,16311458481782518075,2157789228757480463,16117032027804351264,4254494527385712114,8011327291862747963,1956215827228783327,17518944491047792817,12915264072116158355,12876553007125172988,809323346908995774,16109144943074423611,13587090951770075957,18104252772399370419,13020663764953804333,17500864104493006512,14775734447509999099,12877313886578864863,12726959439208590164,13119512987459071476,8174448799934]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_35 : List (List Nat) := [[w253,w0,w1,w161,w9,w13,w348],[w253,w0,w1,w161,w9,w13,w156],[w212,w1,w2,w22,w9,w13,w160],[w0,w1,w2,w22,w9,w160,w350],[w0,w1,w2,w22,w9,w350],[w238,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w255,w9,w156],[w69,w0,w1,w22,w9,w13,w160,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_35 : LevelN true stop_T 7 stop_d_7_35 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 286 [8643449741640785899,17500771871555795763,16936643876834161594,13741536568596823183,3314283411126743998,12733000730391000047,17500965318991852467,826409142464753151,15451031184155307275,17789485377970920998,11830870657016409056,7749440846234264138,12759132651925665974,5443597730106252817,16651797603886347546,6227166251253964306,7749441117593409393,13055398144189653371,10037141969994822065,1662309347444738955,12445852294750897495,10101777995365176473,1170368223850990421,10127341239071399734,278997894398446667,10029584486392972114,14640627017647623307,1984777595264167307,13187629923579065614,15327186916216623848,4919259796441322686,10056606103344454427,1287980144153321355,15024847349208964877,75966]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_36 : List (List Nat) := [[w0,w1,w2,w22,w161,w9,w13,w311],[w0,w1,w2,w22,w216,w9,w13,w160],[w0,w1,w2,w22,w9,w305,w160],[w0,w1,w2,w22,w315,w9,w13,w160],[w239,w0,w1,w2,w161,w9,w13,w156],[w239,w0,w1,w2,w22,w161,w9,w160],[w171,w246,w0,w1,w2,w22,w9,w13],[w239,w0,w1,w2,w161,w9,w13,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_36 : LevelN true stop_T 7 stop_d_7_36 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 87 [12708794510187060720,2520625013792427856,16079596084865506603,279067449740118452,8120186409730581181,8223620623603016999,18006200211717402891,18226649008754909981,18316667098680845023,10017506819925446445,18375776912509625055,18222372939338587949,55272385437216557]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_37 : List (List Nat) := [[w338,w0,w1,w2,w9,w13,w160],[w171,w246,w0,w1,w2,w9,w13],[w351,w0,w1,w2,w9,w13,w160],[w351,w0,w1,w2,w161,w9,w13],[w351,w0,w1,w2,w9,w13],[w248,w0,w1,w2,w22,w9,w160],[w351,w0,w1,w2,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_37 : LevelN true stop_T 7 stop_d_7_37 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 269 [14666195978918824715,2092935042200360819,3680531452953407667,16083555190568129503,4701181546113056581,4467204552235453303,9857123640183198561,16668425923404566731,1634815150266719761,1507299513546656638,3692956191292850458,7744902161367134327,17437569692137141473,4314217492944346939,13166186734549220112,17001650580854020022,9312868190585296753,12787714645242130913,8592330929835034295,17765417889297616561,1231936472807571773,16107988608068416223,12686925454162489875,304196507057844,16161910855736537105,11867267596921405459,385098]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_38 : List (List Nat) := [[w0,w1,w2,w22,w161,w9,w13,w156],[w0,w1,w2,w22,w161,w9,w156],[w270,w0,w1,w2,w22,w161,w9,w160],[w349,w0,w1,w2,w161,w9,w13,w160],[w349,w0,w1,w2,w9,w13,w160],[w212,w1,w2,w161,w9,w13,w160],[w0,w1,w2,w22,w9,w306,w160],[w171,w0,w1,w2,w22,w9,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_38 : LevelN true stop_T 7 stop_d_7_38 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 203 [6823799918224601259,16097610286662770160,13353418847495567891,7939278880416411130,13754801413202388447,6770376850225887416,4662662724813250421,17922278495594307060,1696603062545670461,1439761599793472479,18315560340790388043,11205968762806073695,22930438352582811,8205918850351462261,2584798102645781575,12885629571192509169,16209215009898881266,18109323695655896234,7224376194097719822,18025058472901168626,12877114201210615565,12787812821945414178,13081702771321692392,17392647436395935921,16096496141253737773,16081944710888339235,16076755880707486194,9584097409571]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_39 : List (List Nat) := [[w0,w1,w2,w22,w9,w353,w160],[w21,w0,w1,w2,w161,w9,w13,w156],[w270,w384,w0,w1,w2,w22,w9,w160],[w157,w1,w2,w22,w9,w13,w160],[w211,w0,w1,w2,w9,w13,w160],[w157,w0,w1,w2,w22,w9,w160,w156],[w157,w0,w1,w2,w22,w9,w160],[w157,w1,w2,w22,w9,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_39 : LevelN true stop_T 7 stop_d_7_39 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 240 [5625601569759901363,8282420225509172703,16336578263176011563,1666737283966398752,13426884141555984913,17522211107821051738,2459369065058517776,3191677883742822432,12836581387204342470,5383541136726057506,13302396913882139428,824462542612773004,1058873966106509429,16077924200547423199,18096553139102740545,4229487763064799805,8008074736828737058,7020942926843147452,18356544037121387631,16078447073768184877,3799554511224044051,3076489246877072051,13124134874775268126,13453003652733091320,174930930360]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_40 : List (List Nat) := [[w157,w1,w2,w22,w9,w160],[w215,w1,w2,w22,w9,w160,w156],[w211,w0,w1,w2,w161,w9,w13,w156],[w211,w0,w1,w2,w161,w9,w13],[w211,w0,w1,w2,w9,w13,w156],[w0,w1,w2,w22,w216,w9,w160,w156],[w217,w0,w1,w2,w22,w9,w160,w156],[w310,w0,w1,w2,w161,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_40 : LevelN true stop_T 7 stop_d_7_40 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 213 [4467328796833603366,13124401845254441731,4464781328116825588,4464813115153047363,14042025640026748531,17465684199262641954,17506158006073523757,10027461121968091965,17635590227244217522,16090221541135385437,13124092639902478403,10055325472792426680,3078976365252846559,10097716515200708463,12333873632941170571,773124573871125131,4877656868613714655,3510293381655835403,17560575376625511923,12951991832119292989,4662363613144413118,4972086441027703775,16162718532053873979,307334730320121523,2644509100925430532,8501949978784054770,4463748567105319563,5148576494190562208,5489312090827911984,56367657599967]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_41 : List (List Nat) := [[w0,w1,w2,w9,w357,w13,w160],[w171,w385,w312,w1,w2,w9,w13,w160],[w171,w208,w312,w1,w2,w9,w13,w160],[w171,w384,w312,w1,w2,w9,w13],[w212,w0,w1,w2,w9,w160,w156],[w270,w212,w0,w1,w2,w9,w160],[w184,w212,w1,w2,w9,w13,w160],[w339,w312,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_41 : LevelN true stop_T 7 stop_d_7_41 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 225 [13302366662851531667,161556771239595193,8070857399349784580,17849102191176809728,867435779030193181,868825293971145695,14168535565143575556,4254554536508653760,17531434914409226420,4954193645481554796,4955158350710064204,2525124707517080652,10012430202917653234,17708962171226196723,3612517127404880957,12902497317479972143,15252064343824478898,10681965208022269878,13826001378071128627,13889956622321515828,17595564037323120112,16088048245870116621,12990147444682389442,18719456757]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_42 : List (List Nat) := [[w340,w312,w1,w2,w9,w13,w160],[w21,w212,w1,w2,w9,w13,w160],[w21,w312,w1,w2,w9,w13,w160],[w212,w1,w2,w9,w160,w156],[w270,w212,w1,w2,w9,w160],[w0,w1,w2,w9,w382,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_42 : LevelN true stop_T 7 stop_d_7_42 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 230 [5475811224761466282,4796126312424063174,11863440671480045568,18105847356753895236,16212872769608022287,11866914318582950907,16315176938656101627,908614701942514353,14173056522828906691,16087068975402074336,2171942481936042629,5616952952471890764,16304240442040251637,2442290979558178927,16304240440863749150,9291529406730519106,16078468742430076492,12624930220146999635,17637305931167620920,2617681228197960749,2886568027835683807,6043633291388830284,5412768527889327304,12257488420601116395,6824289018636656724,16164722815878956458,66]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_43 : List (List Nat) := [[w171,w0,w1,w2,w9,w336,w13],[w171,w0,w1,w2,w360,w9,w160],[w171,w351,w0,w1,w2,w9,w13],[w171,w0,w1,w2,w9,w353],[w171,w157,w0,w1,w2,w9,w13],[w171,w157,w1,w2,w9,w13],[w171,w310,w0,w1,w2,w9,w13],[w383,w0,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_43 : LevelN true stop_T 7 stop_d_7_43 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 247 [1911179033123187524,6300829959211578398,1258486788758639940,4085828861935792138,4345214136080762335,12787708038858751477,8121037662369396663,16103465422669510423,4616448066371589699,1232891216286939968,12047025517126960826,17429389886591604527,2036778707380300658,1689942187721386780,3810170016003901231,9131984889438924800,5470724880230105543,14183239104830174047,18293699905769718209,16954862092091925533,16518639060512494559,2036083355706938335,5470549646331741212,4738288339365665820,13406635580515795790,16117307682814022111,7725479898011283811,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_44 : List (List Nat) := [[w0,w1,w2,w360,w9,w353,w160],[w21,w364,w1,w2,w9,w13,w160],[w21,w364,w1,w2,w9,w13,w350],[w352,w0,w1,w2,w9,w353,w160],[w352,w1,w2,w9,w353,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_44 : LevelN true stop_T 7 stop_d_7_44 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 226 [4882574756582995635,3454814172520887356,1689216256629862903,11606182445042502519,54901230148094731,1012266535222296768,4665729265710407156,12737882229914244575,909974261206212806,864704738234221580,16087105004351987468,7377121133700631093,14191389848529974796,1230012955136663776,2157984477782073123,8896635351245466464,2173864371055276651,5166309516987318195,4774702714051241130,7196518196891742946,3428892964656571060,18098562818078556795,15153104345579531259,3437559333606661670,9246]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_45 : List (List Nat) := [[w386,w1,w2,w9,w353,w160],[w341,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w360,w9,w160,w156],[w341,w0,w1,w2,w9,w336,w13],[w21,w157,w1,w2,w9,w13,w160],[w21,w0,w1,w2,w216,w9,w13,w160],[w21,w0,w1,w2,w315,w9,w13,w160],[w0,w1,w2,w169,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_45 : LevelN true stop_T 7 stop_d_7_45 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 240 [2442836345647182306,1144612798914278011,5378456989430362800,12817925456824844770,916637248682426544,12759710856074252407,7196677635059398320,8877511717440184118,14439630619324855094,1502153574945376435,815754974466392397,10826082529918891291,8570652504018483383,13166193746480722419,3310346621882287190,16085560304492339148,2547930125961999169,17465562655086653952,7073569468902819062,2470983206311453366,176406576783580656,14041998872120081218,7196641745374166525,10784586983014809085,4464265604103736153,17654]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_46 : List (List Nat) := [[w342,w0,w1,w2,w9,w156],[w170,w0,w1,w2,w9,w13,w160],[w170,w1,w2,w9,w13,w160],[w149,w0,w1,w2,w9,w156],[w293,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_46 : LevelN true stop_T 7 stop_d_7_46 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 306 [13593196613350333252,14757252500448126026,14104204121352225610,14042149196909036619,4466656534355115214,18141322568913636375,14144905705380887785,9857123640190586060,13191242806875231691,8015685221439336240,12269118534419574589,4464267295589150196,7439369715512984647,15488872243604700659,16089853259222887923,4466009382327286131,8349628895396618167,1746816679678524926,4463775175730809508,5378520878105747256,4947849210107284132,4946153764687348703,4738290832035312607,2025575413382838858,9817268577315839818,8285079460856592175,4467238639197093503,3312168020530185416,2082982986707311645,3322540786747147231,2971803110793410351,2025569192882849583,5353172608421087812,2173866439258144842,153160123543218374,5919170455314694658,21029]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_47 : List (List Nat) := [[w157,w0,w1,w2,w9,w290,w156],[w157,w1,w2,w9,w290,w156],[w215,w1,w2,w9,w290,w156],[w0,w1,w2,w216,w9,w290,w156],[w217,w0,w1,w2,w9,w290,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_47 : LevelN true stop_T 7 stop_d_7_47 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 227 [16641561197299119328,17526107539509095211,848165786975684925,17520395954550426414,13835133529212535588,4464246715146456843,3119702881689682009,10655290995055760351,309240734627913528,3119634768073720399,279014132970465867,301189855298472611,13557237590262725678,2296876423789722698,341336524635421632,4818927099299361822,6430565124448435248,10356376948655603184,16644340909575241743,1970610568264821692,10393728330879027786,14052595597345573450,847436199380401099,16076542267512628304,195308781299502483,61148190890132447,64]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_48 : List (List Nat) := [[w293,w0,w1,w2,w9,w290],[w293,w0,w1,w2,w9,w156],[w257,w157,w0,w2,w9,w13,w160,w156],[w0,w1,w2,w9,w218,w13,w160,w156],[w176,w0,w1,w2,w9,w13,w160,w156],[w157,w0,w1,w2,w216,w9,w13,w160],[w217,w157,w0,w1,w2,w9,w13,w160],[w157,w0,w296,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_48 : LevelN true stop_T 7 stop_d_7_48 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 230 [5353172789845707338,3653417841387909120,3255524967719682956,17363977943218257616,15185806649585568317,16089748097052551774,5351583377237344675,3110662628637320159,17429457474140802891,13020668141491997245,16070571039286849026,526704209020728385,12889547862806729439,6502623254886366710,10655394078794720711,1870612847709766147,4464868092295379535,9651294531951517546,17700236801676063279,12347803393700227645,159362304829295282,3874717705553941471,8268361887015579746,18170947525606351839,4463370190166606606,4463944831558869658,2773656493805663146,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_49 : List (List Nat) := [[w257,w157,w0,w2,w9,w13,w160],[w295,w157,w0,w1,w9,w13,w160],[w157,w0,w1,w2,w9,w218,w13,w160],[w176,w157,w0,w1,w2,w9,w13,w160],[w176,w0,w1,w2,w9,w13,w160],[w257,w157,w2,w9,w13,w160,w156],[w157,w1,w2,w9,w218,w13,w160,w156],[w176,w157,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_49 : LevelN true stop_T 7 stop_d_7_49 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 234 [61884019624680192,11808223529152316363,35010815910469436,4513696663556860979,16096709725655114719,5441125474063299733,14648885620599638828,4376569941776528067,13898866786120545247,140388682187885363,13020784120994972915,2290711469713700404,6630207189326446079,14249512762073114048,12961318212311703301,11119109723957968370,9857123640179431929,11886002212342150091,4268836108841258483,12324859987594589030,12709777653107458219,12334233715487137546,10655238176855755442,16129974095122014214,770303702735435732,6677442634429887936,11042247851832748800]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_50 : List (List Nat) := [[w157,w1,w2,w216,w9,w13,w160],[w217,w157,w1,w2,w9,w13,w160],[w157,w296,w2,w9,w13,w160],[w257,w157,w2,w9,w13,w160],[w295,w157,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_50 : LevelN true stop_T 7 stop_d_7_50 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 236 [16912639115717687984,12682138726980168480,198917822721209028,2157412367643650736,2441139144088477732,16156042108420570608,12334831633965434033,162656298605803250,3076487048386554795,17501762216500701986,7727600108844567357,135704113252794850,7340587991607144990,18280888026184781320,3674996817233190710,3909651378628206380,3900742572451541983,2477757627257778944,17447001990960775980,4463078663377021277,14822666761547035589,12877113723905553090,16081283227753689780,16084115545266504883,5418361118212962739,14029487029327360843,16080995595832181426,13023677706714395443,47602383666868]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_51 : List (List Nat) := [[w244,w157,w1,w2,w9,w13,w160],[w157,w1,w2,w9,w218,w13,w160],[w343,w157,w1,w2,w9,w13,w160],[w176,w157,w1,w2,w9,w13,w160],[w215,w1,w2,w216,w9,w13,w160],[w234,w0,w1,w2,w9,w13,w160,w156],[w220,w0,w2,w216,w9,w13,w160,w156],[w217,w0,w1,w2,w216,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_51 : LevelN true stop_T 7 stop_d_7_51 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 252 [3796568579105620451,2463925511277186604,12961284127354716214,16099722014573327164,16094525855876724885,16085085318436222899,11527875788481100723,16098974950894550513,8725857627403730,7220360038484487243,16599694940124296159,16203739613774634483,13991547006037725426,2035047028407672309,2234334071509703680,16083115900423386288,234028177211732704,9286226953732305664,16099574780470411197,17321934034512601795,2233787557842254653,17448566962421679280,4464953853040679952,4464099938225348491,4465269414405469179,1006330076325994316,11463734674876921454,15928618418368796977,12952352820878292192,3988187514796722,1954564582804615714,12699538950118273968,296666382863825594,655437512842738,17672651673128637407,61148171609320433]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_52 : List (List Nat) := [[w244,w0,w1,w2,w216,w9,w13,w160],[w234,w0,w1,w2,w216,w9,w13,w160],[w234,w0,w1,w2,w9,w13,w160],[w0,w2,w216,w9,w236,w13,w160],[w220,w0,w2,w216,w9,w13,w160],[w235,w0,w1,w216,w9,w13,w160],[w387,w0,w1,w2,w9,w13,w160,w156],[w310,w0,w1,w2,w9,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_52 : LevelN true stop_T 7 stop_d_7_52 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 192 [15466451366468093424,14114118770574483261,18416027967517638135,16117325309394525517,9924165786497055683,509512629883734219,16108581964784456464,4463507994700545475,5616580469913083804,2521947827700166845,17429208718225884127,2449975794074747013,16106544190885452544,4466097343258556099,15338995683304857373,18210452396883783164,10169885453542196253,3448590733304201389,14114066330235183858,13750860939290080204,18175963788352879806,5408298671336972235,3164705952597158731,3940811328520407851,13092439875078202219,2356987551500325408,632664862]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_53 : List (List Nat) := [[w0,w1,w2,w315,w9,w160,w156],[w310,w0,w1,w2,w9,w388,w13,w160],[w310,w0,w1,w2,w315,w9,w13,w160],[w344,w0,w1,w2,w9,w13,w160],[w270,w310,w0,w1,w2,w9,w160],[w0,w1,w2,w315,w9,w388,w13,w160],[w301,w0,w1,w2,w315,w9,w13,w160],[w324,w0,w1,w2,w202,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_53 : LevelN true stop_T 7 stop_d_7_53 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 113 [12948942441240403251,12948046506324701616,1114977182921400504,15671698995356316125,235241815162175953,14666457861443066252,14091773514402220936,15267094082590203704,5896089468094957762,8081064876869623051,11470456247528174514,406133185541255308]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_54 : List (List Nat) := [[w324,w0,w1,w2,w9,w13,w160],[w270,w0,w1,w2,w315,w9,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_54 : LevelN true stop_T 7 stop_d_7_54 := levelStep_fast (nl := 570) (nx := stop_x_6) (decHints stop_P 52 [3516054341863192627,3688730074205389721,15267111674674823087,12813254627116495715,60319475896]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)))) ++ (((stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15)) ++ ((stop_d_7_16 ++ stop_d_7_17) ++ (stop_d_7_18 ++ stop_d_7_19))) ++ ((stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22)) ++ ((stop_d_7_23 ++ stop_d_7_24) ++ (stop_d_7_25 ++ stop_d_7_26))))) ++ ((((stop_d_7_27 ++ (stop_d_7_28 ++ stop_d_7_29)) ++ ((stop_d_7_30 ++ stop_d_7_31) ++ (stop_d_7_32 ++ stop_d_7_33))) ++ ((stop_d_7_34 ++ (stop_d_7_35 ++ stop_d_7_36)) ++ ((stop_d_7_37 ++ stop_d_7_38) ++ (stop_d_7_39 ++ stop_d_7_40)))) ++ (((stop_d_7_41 ++ (stop_d_7_42 ++ stop_d_7_43)) ++ ((stop_d_7_44 ++ stop_d_7_45) ++ (stop_d_7_46 ++ stop_d_7_47))) ++ ((stop_d_7_48 ++ (stop_d_7_49 ++ stop_d_7_50)) ++ ((stop_d_7_51 ++ stop_d_7_52) ++ (stop_d_7_53 ++ stop_d_7_54))))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15)) (LevelN_append (LevelN_append stop_l_7_16 stop_l_7_17) (LevelN_append stop_l_7_18 stop_l_7_19))) (LevelN_append (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22)) (LevelN_append (LevelN_append stop_l_7_23 stop_l_7_24) (LevelN_append stop_l_7_25 stop_l_7_26))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_27 (LevelN_append stop_l_7_28 stop_l_7_29)) (LevelN_append (LevelN_append stop_l_7_30 stop_l_7_31) (LevelN_append stop_l_7_32 stop_l_7_33))) (LevelN_append (LevelN_append stop_l_7_34 (LevelN_append stop_l_7_35 stop_l_7_36)) (LevelN_append (LevelN_append stop_l_7_37 stop_l_7_38) (LevelN_append stop_l_7_39 stop_l_7_40)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_41 (LevelN_append stop_l_7_42 stop_l_7_43)) (LevelN_append (LevelN_append stop_l_7_44 stop_l_7_45) (LevelN_append stop_l_7_46 stop_l_7_47))) (LevelN_append (LevelN_append stop_l_7_48 (LevelN_append stop_l_7_49 stop_l_7_50)) (LevelN_append (LevelN_append stop_l_7_51 stop_l_7_52) (LevelN_append stop_l_7_53 stop_l_7_54))))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 413 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w184,w36,w0,w1,w2,w9,w13,w160],[w184,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w9,w13,w389,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 232 [1431145491507351795,3525688753513503599,13335036397772209231,8878762064925832886,7399643812796031475,15542153089012642683,1959976860050256086,11194182521648075839,10241152553157401371,1953378936601835608,361162448070990095,2237693014322262963,5825079375129555166,431816755788337933,16103600974839541279,18249112584262999361,2297386797924336669,8878032456900288350,16299008319479427423,2382161102138421937,13432910720335417134,2173464569201610278,2894885344953199403,2967352851193692875,2620574615281412385,139296]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w370,w36,w0,w1,w2,w9,w13,w160],[w372,w0,w1,w2,w9,w13,w160],[w36,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 242 [1287135856657906483,16426795824510256092,8863147578148741987,3939029881873201995,17021863623727448171,10779945241847397023,9780047745208646507,10793813258022419637,13106028749914198379,17561707240031715559,17672020443947996221,13238911009545338784,6320416112825661366,4595348648433721590,1953251305656398309,16437574873366404597,6142746525471556063,13237520025672480063,13072678044934059958,18188787426065587025,13382078565289032924,9155461287082957593,17776520534384379380,17324119878163226565,12798872955366322345,12760648007686146027,15861046613804935958,3764430138950931953,16134131783283361777,1859]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w36,w0,w1,w2,w22,w9,w13,w160],[w171,w36,w0,w1,w2,w9,w13,w160],[w36,w0,w1,w2,w9,w290,w13,w160],[w36,w0,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 301 [11357281874257579793,10531966343154979627,6247191039292804501,4464819204653336187,16129068536182135155,2145644950859923537,14574175525436943814,1398442310179032941,691795794135216486,10347470710711204761,16130787605468805568,17740546575698870609,1243822397414435357,18360829046273913903,13164022171363420693,17999144716706170807,11514282652493537223,3527090704711217977,12805207153857180431,13052091106773841062,1095590630814429184,2145210819589781820,2157573644209631708,3691577250739007787,5433012435646740303,13110457199519018028,6972484765041238578,485438004823014144,17710324934731563056,12817022864251637504,3889140823623409143,15908105711474069983,4466801032793279567,17537325847524716436,438945856285]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w270,w36,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w9,w13,w390,w160],[w0,w1,w2,w9,w304,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 277 [16084050474254950448,15883563794385418067,4058832955031805916,13069165012858179427,13056730080746631412,8499088199775429409,16097925415170159318,2274583967244369475,3251336770404454653,2966815713803512079,1306363652162726178,11175728317688058414,3220885358122832402,1234287884673141544,2441409808220887506,15066266995437741086,941640279252632816,1970698943273492981,6978701316529059341,17892544856391433997,11175712828261851524,11897931482056956693,9822292892462449905,17691538255886727247,1554060425305595524,16220824243635556785,1969112832907352913,116422394335]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w30,w94,w1,w2,w9,w13,w160],[w30,w0,w59,w1,w9,w13,w160],[w30,w0,w1,w2,w22,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 254 [15202960407232605691,11055769127090108118,13174949736049205177,13411622894089721567,17579024864998304511,4464298073783394161,7196747179349601542,17553232898103328241,17807028683533413405,3385498685203807064,18132048590042954271,13813771491411474975,6865164920686014975,7886353113273299444,18119738279218641773,10315200259057123251,18165405100278988646,13511251304059994391,78650201721607950,16983477422001090839,16984591379910580467,8212911056005451537,18023249552843340319,8174439558346076529,4467464234061513183,1108214373222015462,16074496134664515865,15067194508903374513,17748149253677411600,14048221916978865437,16084449281908743670,1772375724224355]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w171,w30,w0,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w9,w290,w13,w160],[w30,w0,w1,w2,w9,w13,w160,w156],[w270,w30,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 304 [11068099446898479583,14047256129134250607,17343187601148999455,5412432718620751447,12760669267942285585,17999141419295359251,3538080854949469213,17526270182964457847,12902585276572827876,1906327854955610354,17513091624583109459,13969940941075386304,18429256561983722390,8210935266511099421,7168272514558327855,17298173281647408691,14173605127417430117,1978472366127297989,8426235405114851807,526665311598141243,15123031602320314480,17469234322125649149,7196635922425770856,18239014243266465642,7052369963868289337,17807165794706104818,4464602008497102786,6338550522438606599,7021224189209867111,11052703613194214902,11669136834088006505,4465168135302902262,17295334835693695752,3255341054212131669,15436932567397450341,6874237678816457426,3923725318306658807,870]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w94,w0,w194,w2,w9,w13,w160],[w151,w165,w0,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 200 [2264327604090094114,9363467547797606344,17415790410882712543,361162432807512125,9364885952741785075,3846601350081113196,13052031576176118447,1510220861317480241,2245078671430527007,17474517873958450472,2258212300462879361,14420363837289132584,2158162671313230678,1970482227039035294,12686613528815585218,14630855138872518592,13597413769776495740,4254720901019578556,16275837189091352379,14101809169248268478,15705008604346003943,3918658768722669695,6808381656101269631,16077602137321667595,12734138014231129987,1038721988031408]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w195,w165,w0,w1,w9,w13,w160],[w94,w0,w1,w2,w9,w201,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 204 [17854454663902400124,17144058002177584066,8064676150773726934,4268228323926814900,4286365865091135439,13110505435738917835,12877545105777734576,17853310919438721712,2158146662092489542,8026374348945518396,8951761789326225204,7478173839851505615,2158925700670389259,16999746138608492447,12733554106811069103,17415720044800225715,6880077126385786809,2971803328861403897,17850315619406297013,4463555135174044560,13335429937350292409,17776191199626900127,1165851773688872733,7794528070452822636,6320053729950919723,17472604910837398299,29940003387792]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w1,w2,w9,w201,w13,w160],[w208,w165,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 191 [8624792937260626401,13238631792917811479,8893213150438406070,8770620737072495467,8682008896000334616,17847648739319841227,12817657610492161941,1663827440676835697,1673959664201996561,4463547729638528769,3312847896226528058,9001424621760511344,11091350234302507900,4260679866520439232,2374445041648007471,7052391772550193631,4254680032988569848,13019690174404852539,9155427633885883891,13388860611687865085,2375756416799342275,4254559582958105103,4106036906908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w208,w0,w1,w2,w9,w13,w160],[w188,w0,w1,w2,w9,w13,w160],[w94,w0,w1,w2,w9,w13,w160,w323]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 312 [15850922381537099932,10590699612435086717,17879568364771348379,206899757856716832,17499367415722406334,13878994238946611501,17049762405401366425,17359633604745806351,11307585304479438365,3396046111686565100,17442321477320777977,1122225405872443282,10588542797702206194,1092670532918243999,17482728509512034802,16103536558200774432,8879756378860139187,3312136800935050140,4558904228818292609,13086223685978552402,11744461524463128057,14684861396736838191,6562552914442826165,16000712995616726811,1126740001607777295,4980413905304003324,13063833507165117939,18163826138054705392,16126842699710930594,16126842665035496928,16000723093862178272,13088298548236791563,4662708102723773168,13101303315679170740,860977644023985,16083686344304299507,5422299727546679264,6655293571475436523,3463051798494124869,17604028743555000924,16072495262795363344,2792496609790655073,4735188027087893100,2962061603596682051,23970846446051163]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w1,w2,w9,w13,w222,w160],[w223,w165,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 170 [14293411204314608098,2965570315270295333,12865907123036629280,3324187253615044649,16079163796583776971,2459283305177948194,2602557537860706113,10377459337858656558,8962717137580317078,796079362979274620,4558937360417450251,4567581781451296608,11238204429777737968,4734703297124289526,17741497467852272651,17424195254162244141,17753741819141701473,13141705073069079613,944]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w223,w0,w1,w2,w9,w13,w160],[w94,w165,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 238 [12920692629634100485,6368649204549524313,1951485468491866616,1966201870692500447,5705220673374367824,3270411708818125523,3250282642702034783,7057936857425081844,3814618284108096223,4562215919211049023,5901438673945048304,4734723989327443487,1969115664991665652,9011970257718628788,1110126380343100541,14275842112887847622,18383116818613309356,8808460749353559007,16082425605222840729,6986353917386473923,18071927018025496492,3313686012780207944,12961152607840555824,18071143489318822955,14613162504213017133,6988120723834036474,12421203521101081772,7693432033576882092,14163603968995542159,17603483386448744266,3311352731636509757,18141589886505075666,15870108956416602669]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w94,w0,w59,w1,w9,w13,w160],[w94,w0,w1,w2,w22,w9,w160],[w94,w0,w1,w2,w9,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 270 [18229588288612315835,13267367387940179909,429399338743716281,4465499209064252127,58477723308178426,11437854691959234309,2512743314003572111,7791909417208900539,14206260637404948165,3311595717484003878,17524314702453088787,2683369076312458029,4895894530552181471,3410057364644147637,5861746718134316885,1968549887265700697,964005732168114911,1986321688873194799,15480794136405692854,17599800578448482144,13169966026897678162,12682663589362188513,1004304778472060855,5977964515730513919,12805393106943810350,12805302941035892977,2862937923557469681,12879117216157602078,8609508286541984433,5378583226475506555,2965920481336818683,13988939291898956066,4911473508759001014,578]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w171,w165,w0,w1,w2,w9,w13,w160],[w171,w165,w0,w1,w2,w9,w13],[w94,w0,w1,w2,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 283 [565149636223285168,16158985879240604718,14788496367587889171,11861374467635407630,703859094334794826,4274179992312671278,65218632794964912,8936214356981030124,12704918920675966976,15266991691673312766,17362484872506236682,5836305301689634333,12948605303853707743,2512760393324133143,14199828308841001975,17054038847615060430,18000546650688511900,512835377400307536,17577817561837401072,5836301245216784048,15296392911636091124,4269321398123360570,13088337921831743987,12905968381503680944,4463931051174212528,17307539920775274251,3716475999310895933,13638233646636810975,16083249216939614003,2793195499285824113,14081678440612688095,16080962247968371382,3613063319362749104,13606464791159976373,3765817649693406279,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w94,w0,w1,w2,w9,w13,w160,w348],[w171,w94,w0,w1,w2,w9,w13,w160],[w21,w165,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 281 [17370839089226506154,5421504867256494141,13156104190452527583,19904148543094452,3332084784527684692,7758132038095224308,16110665144394007364,7801485658028897330,13169770143420458690,12994492085423078215,361585798676751649,6053975081427938804,4818741966233443355,3759217526270207691,5035919327264617819,13767533618287278756,14796328037536187127,1231170125339680526,2512727135598071743,17058542447247941446,11285125861102906538,4684270652699783903,4934612906481239071,16097572297417592667,16082569433076628195,7475983918102777953,16070544854189046908,1254485883415301091,3125754147946466657,3312316649388274143,868245824034973025,17740487764552060774,16106875545213433629,13237340747844155744,1639]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w94,w0,w1,w2,w9,w13,w160,w156],[w94,w0,w1,w2,w9,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 196 [1966777752786829794,17416181388591845164,4982604839576621101,17564283882591768603,2512804478820970240,2965946982357595214,13169126405316946814,17594987824152687137,2459446660972247842,11537644490385924693,18114004457324909535,4250095374252845844,4259056919275781619,16085505150591767263,2467660193770372579,1106818712802700124,13564261600827182896,1106760663742489311,70188600940224304,2157592726262977785,12871320662930485942,17488159198131936037,1510313029136231188,5743811300704771883,17575567706575527729,16132788808185995098,117641164114]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w270,w94,w0,w1,w2,w9,w160],[w270,w165,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 181 [1958311253316803413,7807928622456191321,13070561295449678837,17417027600971944369,1005740170856936989,13132309868695591887,13087792508264192849,14919849085091558833,3270724756397972269,3311039817838883539,14944059976700341507,14919851303644689842,3342782416970375003,17727113005570677595,8948098140646408208,49626723347271344,17747373247556485360,7350683208393297520,3266271579084995983,19143794321946096,1042753284604624,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w0,w1,w2,w9,w391,w13,w160],[w0,w1,w2,w331,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 217 [8609500090949153249,5095744988096475409,8422150676682734955,16256614190972735857,16970068589257234294,8147432495516688196,1950463332331910161,8571439848936198879,294872601446183185,4895644451833397056,15294097413403282445,17354294406521256848,3102206998663209488,12042056345640915679,11180387414318418114,8205345386306171359,3137445296417219627,12042047849449950411,3058471105836294699,13313057842939137058,16324488235716722755,17458118076007315377,3183341786413]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w1,w2,w9,w13,w392,w160],[w0,w1,w2,w9,w380,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 208 [17784981822303313922,3743302802719438544,156798056808981138,11171214198042533922,12889898254024159362,17501621490033567788,16086281802755536173,3526918704677798912,13902612126450749584,13904513064222389871,10746708677902057718,13902620673270522293,8027367363885559677,9583679656520965894,8011351806330841520,12274662740660539878,5339610366244579061,1103382183656727829,16069975025377711107,77595234]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w334,w0,w59,w1,w9,w13,w160],[w334,w0,w1,w2,w22,w9,w13,w160],[w334,w21,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 226 [9259401916340482235,17298343763073763760,1598197326113963837,15005152744761917115,16108817134275855843,16171001596236964706,12750001772985462262,7124523108206762452,14208277468083913735,15048205251505141131,3311285976657639728,15437501711349047094,12958612371279044355,5091958130023983972,7684414396132491332,327457621160846047,4716399156713710615,8370939970349766870,11041154620434044855,11868062353554670547,5504207186341151850,8205354209283996175,5360574443165261309,4474810]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w334,w0,w1,w2,w161,w9,w13,w160],[w334,w0,w1,w2,w161,w9,w13],[w334,w171,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 211 [80786749995942064,3459894872961517491,15230613803079055673,3797608842905988611,11817465144728829419,4268062247596458826,556109968627069664,1005392611628876155,15068970688809419231,4118809709828182523,12615140922367923133,16069928482577129222,15005402618507484514,4472620530957069578,495712438205768415,10821569855801410304,13837592468389919556,665974321809821193,16158916695676399113,14541782093594018996,5439024254644038094,5129342962667]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w334,w384,w0,w1,w2,w9,w13,w160],[w334,w0,w1,w2,w9,w13,w156],[w334,w373,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 212 [346778339724115760,11038327102040928491,4899999120972520963,80786716406069834,17294981467296630448,16088230812138004480,12817403487797117538,68781486506796484,16181443356843625676,14755127962675490879,14757272282532327500,11588873310698336324,954496211031929316,5335855214142373956,278313455840989132,18216286247494868160,8277419046116081619,4598439115520671747,17568810225299869949,16128512934846461136,3539249675460609634,15271930691549470192,345875903555619886]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w0,w59,w1,w22,w9,w13,w160],[w0,w59,w1,w9,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 192 [1949971722190125839,1504126465173991665,941769074149510641,16091929774944103925,1053012414224715987,10020505399914082181,5994029080956473167,5994204187577087266,17652053326077860632,1522022168388541208,1230083147838459666,1503926330115222261,3310447138623802869,14352394020279153063,8587821252047482357,1259802724316290593,2139609661669892027,18165393857508939633,8770623802228940507,1231478385492990744,8941016428137551639,94225]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w171,w0,w59,w1,w9,w13,w160],[w21,w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 183 [1503921603920769504,576478071773810173,38281262984179736,1333873630781637407,1226157281167814417,14602133304138385392,4823580798402879246,634799715115388689,1157442771566465310,135389575927488272,1997270643388899134,9764111361883841759,1701549320523446705,2656861097133207569,1689660331552558579,16114150165087166709,10166719035222324322,8151816011387924830,2434417]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w0,w59,w1,w9,w290,w13,w160],[w0,w59,w1,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 178 [15780854830735298523,17708434942968528479,13499683780213522733,12746047910308434469,15851729894546056701,15783709367672896600,13380340789433574896,12587370606092726413,50984703574073249,9430258352920723632,14078003953815134218,16317436393843138037,829470670132076289,13478059827020989151,589410671924022704,611941657003952128,2174239022915813531,1213770620749303280,2513193507328364544,480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w270,w0,w59,w1,w9,w13,w160],[w209,w0,w1,w2,w161,w9,w13,w160],[w209,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 252 [9273560279034867712,698228401038692288,17297240809036382216,16713386113497038896,5616589959128391469,5901702359686186288,3311674070354756898,12693079234610930391,17518986035535204528,16424927577591713585,797682698258863171,4554177969095159987,3310342792290385726,10583238395280953159,17363416265727902704,10583246983691891502,3690615465045057331,17907424496486552287,17363773471871441779,4377234469943185355,2745849825501354960,17560541669486605859,1134327645605969283,4485511818634017759,4268919578778747615,17686444912611677117,8356498875904630512,17888143754992547903,8892901788868951923,4120221634082845919,16084193949720436531,1588]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w2,w22,w9,w347,w13,w160],[w163,w0,w2,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 209 [7040694066118588703,1592969306153521375,2457656011634374849,10517466886425937119,10518473574342181679,17372952206213701403,10516801307349823282,3673001274885755429,1231895023823483426,1744264262840332725,3310648400249233982,5877744597813252569,12474316903183625714,13464425526130375379,18076111544247890931,4254692162983144883,3724672445367651245,3724672136203370975,3724672412121420573,13307515722254396915,12968128094522784643,15798537006358413229,1725920653724012730,12948059566221507339,11736164278725127667,5345192511351172593,12948043420741590843,16619373438301104]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w253,w0,w1,w161,w9,w13,w160],[w171,w0,w1,w2,w161,w9,w13,w160],[w171,w0,w1,w2,w161,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 223 [16050507189571203539,16366058509686518782,2247842391606091440,5707099430606155955,15212371950330634044,3311046985038110001,17560554451206081526,4254717730654759213,18104252778313022271,859038587394146105,3101620301768363755,3311187722623967035,11736227032200306570,4254510678853680827,265922099705539339,1203672706502097872,1230613059311104001,4746581541975485499,314476184330033,15257303498057940795,13024045895685944508,1153285048105216590,13321791870653957040,5378436168847933108,13740683537298621360,12817326610696811699,74630341856160]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w21,w0,w1,w2,w22,w9,w160],[w0,w1,w2,w255,w9,w13,w160],[w0,w1,w2,w22,w9,w13,w160,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 256 [1256910503166439703,18420530691903556049,13072655276553210669,9085649870579504486,1521683766881751323,2242676062432915831,13616377363198333211,13050872050710543055,14090700357191547185,12610906563561210968,12806472415859049214,14969113819433450745,13095617584975297786,9236824908368948464,17896374443231379503,3389891307369733634,2241485498110116592,12988580630403068082,12805188591859905616,12769076992606843312,8277349212254257585,17301437863396322807,1949790584895693085,2157713580945513231,15185313171982994387,22997746447981897,5417251710718132660,5888656122753162484,383396067709679794]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w1,w2,w9,w13,w305,w160],[w393,w0,w1,w2,w9,w13,w160],[w239,w0,w1,w2,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 226 [17645349596045685218,2468780895236992285,15267001672877018926,12863014085283039910,2894885344730881577,16315184593737384651,16306025798099440882,10511421330119909953,13380203322696272137,612503501657905929,20299115166216200,10116411784677949519,12704619728071252166,11897953494850911924,1273740084944232538,4909472384118038445,16073541358649807106,4254559157083900082,17326156161808623814,17560748343865345837,5695415203571677485,2447604002153439732,17357915349256047428,4952602755528104749,265909983871175483]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w239,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w22,w9,w13,w17,w160],[w0,w1,w2,w22,w9,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 256 [17895427912855282101,2291022228020894532,12777064384696386946,12976281138489728497,17690666256238839041,2171290545504407443,5786549659296884934,2276338654593696869,6075237099862487522,10661233714791707727,5917485772044366927,6509072845066330655,12993364429402030623,8867982080499758001,1967528577417814651,16076490761433764063,12836018361555140193,16073830241722766002,1449621565202910036,3111446469297836570,8172761650356255595,7730067781658849559,8579769680624744417,5616755507016676065,4912045593069689748,5616487148855369503,8147425506808306645,125081780056433]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w0,w1,w2,w22,w13,w17,w160],[w0,w1,w2,w22,w161,w9,w13,w160],[w0,w1,w2,w22,w9,w13,w160,w348]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 241 [5919232277546213650,1518312455542153490,5845992141625563938,1235431421974879019,6115643867666885186,1302144083680320095,3665663331273620435,10821577968998960634,3310617863785181919,4603608983753842633,1121951787668672283,17591586945049964027,2263091742803444253,3601245687297998515,3310913007023791403,17307064373464915850,801646870950895516,5616071396014756930,17673315757838954549,11181859991977071949,3310502042041127349,14042025923354877756,12784447668779109877,3809849643913070519,6891620903927221759,11817082879187067897,16086862778561532203,1447803326503523172,1450564898949663518]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w171,w0,w1,w2,w22,w9,w13,w160],[w21,w0,w1,w2,w161,w9,w13,w160],[w0,w1,w2,w22,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 240 [6218897418767764804,196427566292212495,6053407650139206661,14041982117129175087,3314298989844321321,16138946130957298793,18118789782113831730,3390527581293869085,16126628379204660724,14838140511658497921,17630235675091800490,17921020371816012589,17501324315101735981,7502417610728714545,17742787326851805201,3311519546495530656,10202334114675264842,1480953230948228907,16101520135989711397,3809865083602730178,3310819046833894852,144715813248377580,14173145984307425714,5416751916771504562,1955297991186394914,5616581647060284498,11309730732260385478,5918323145503428897,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w1,w2,w22,w9,w160,w156],[w270,w0,w1,w2,w22,w9,w160],[w270,w0,w1,w2,w161,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 264 [17523307992959697375,3809982592713444146,13819005868874878450,10024517925397841652,3310377584674852747,8008030354974891805,14352396644968810239,3310738515387429618,2157844680811864041,16324186019372855812,5617312005614662834,12911621338920333220,2460287167171705012,13310585180012616475,5616680187406405105,14041949095048044343,17970734343713765556,17920277212944305453,6301907405122116371,13065293612166198667,1953244701587403185,4043653816006062417,5900067016151710479,10117554650906322459,13651218697384671414,1088616947987190776,3353968929844187579,10028975363642495989,5888651904879247243,17922274565694364443,2233804119956577325,17370591767827639043,15433868839639598413,6193493887236124002,13741809639063876784,4758934492704436478,265712677636998069,64]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w232,w0,w1,w2,w9,w13,w160],[w171,w0,w1,w2,w9,w13,w348],[w21,w0,w1,w2,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 239 [3136398362972533009,16255387398001159115,12940726165950142129,13164324606578001587,1222359930605614770,7730064701223514594,2159862080681749371,1346929442825626008,13129192148952070065,16151073832295707159,1157952938834927123,1689249513065881112,8605841740796765876,1489085190853063649,4715674604660003191,8219376182866941719,3128641911813928977,7757085420970714475,1689221654881204449,510897227487595172]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w0,w1,w2,w9,w381,w13,w160],[w0,w1,w2,w9,w13,w160,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 178 [6318856073033265430,4992980938159462939,18032166011253552128,6463099338986021283,6502935782767002017,11814536493965937355,1518040804543315712,16154681372845543841,13165343193352393377,9012230749360166578,8596836334154905553,1689301864664238049,9352701528107778530,78655862393083665,269558046]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w248,w0,w1,w2,w9,w13,w160],[w395,w0,w1,w2,w9,w13,w160],[w171,w396,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 234 [12797849187946369024,1156493270290466825,3526318645673324574,13024049159077953809,4468924346920317207,5408840813648941057,3311304629128260369,2513027288335130908,13230195233227510039,16248056751202203673,13020435559352476657,2163318492733991782,408228289888875745,14114405964221714718,17297956736775096281,14174200492728516835,14541782136811469262,12704620034703084201,4746876078683109300,74631418348714]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w171,w312,w0,w1,w2,w9,w13,w160],[w171,w312,w1,w2,w9,w13,w160],[w212,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 243 [18257040723027205824,77370710178138608,11861374464959565131,5417268570168007754,11287984121483886077,8894050501860641444,4460583814431744,18015172911169695,3311482594091393088,5378667044532100301,15330205510311886064,16161910661794407615,15200249367260638706,14682852795174001448,2250880894930750991,2958461406782542334,12899439885115584802,15203342131540251379,2237973442614000703,10447540958522229757,1121670153557694735,4465617620910939681,1121674617946972046,3399162054123728382,4549811204212469549,17450392891691098364,7072587607183212512,16347872939483608131,32]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w212,w1,w2,w9,w13,w160],[w0,w1,w2,w9,w13,w306,w160],[w199,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 221 [1144191656404331823,16099683611487224830,17820173143966284451,2414738507424915268,16344392985510936079,14122742815737959154,1136030871988731407,16347823561567506254,17456661200104074740,12826289664083389997,10307322894671016418,16089428703801454119,2314887601061890771,12718898756848845344,14640677587033726473,14041981746793984642,18333399256084009,72918658174812164,9042384247873995296,580032518427357312,13033452545962461960,6339466394080555700,4463100414494976591,2500820182219350205,6460136349726]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w0,w1,w2,w9,w382,w13,w160],[w171,w21,w0,w1,w2,w9,w13,w160],[w171,w384,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 247 [16163280652748726751,1971312058486087521,5710569114877381274,16068930353085558256,12227419258285393953,2440846003766926088,13441779590356741640,357197219923712092,6570648090717474560,5764677910378715985,370598101444199183,3310502655228567300,16097167953967924348,5855445706946254306,14784780679641527586,16087156940761797809,8595733504295901666,8893202899261260865,12703812190169068288,1707405319224951054,17586919512915168558,12684308846668262957,16933793993753067030,288301944181692948]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := [[w171,w384,w0,w1,w2,w9,w13],[w171,w384,w0,w1,w2,w13,w160],[w171,w0,w1,w2,w9,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 203 [13164035102272794097,1058379030167780103,12786026381801927147,4690236715861897591,13237970142207206111,8422130729633281814,8210612214495133207,1246937182820302961,12820391423700244192,76565249108560404,89514171937553227,336163654553571344,17861338029750542286,2501248374812701,16999763810703056385,15346246489546207051,16009716425692080372,13741802288856313328,16087385916972514996,1153202997866646210,52480]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := [[w171,w373,w0,w1,w2,w9,w13],[w383,w0,w1,w2,w9,w13,w160],[w397,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 270 [18263467872116540490,4270763801615288397,16087355130694868032,15117688679256149986,301459717534859724,13406646127563719408,4738284586347909599,4823581481324699597,14045830156568773360,3391514105353130433,18209054053505806734,16255387398012336354,8893240538270242481,2175092847011083187,1636704627476128497,3941691371939916574,16352931084334234475,2174990333029155295,7939583888562527791,18315926584480890415,1707734734528825373,1257455317209414523,9339192055672019321,1954025449381698743,3594250863284131967,816395430095401835,1691068087627986027,8174439091854332997,11879793]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := [[w21,w0,w1,w2,w9,w13,w160,w350],[w21,w0,w1,w2,w9,w13,w350],[w0,w1,w2,w9,w13,w353,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 273 [1491186200545531825,4688653034864899089,7400658163644400863,8883930025698471412,15185046455387158497,8174439531501686088,8624700561882957125,17372372878373649169,16076476379632310209,1549765935625212082,5870185636543198750,13165265529809032299,13976102822265441815,1662322994446499668,12831076758012236817,3333472035775427042,2491072175741762350,3319752306490380946,1741117903146717474,2500108095881089691,11854260542601571118,15136917282135863882,5340218983814668569,2316013646962237921,544]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := [[w0,w1,w2,w9,w13,w350],[w21,w0,w1,w2,w9,w336,w13,w160],[w21,w0,w1,w2,w9,w336,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 210 [2288376716209495071,17848963480382060476,5618152585302055245,9205904474352918329,1157456024175586834,2255211717484155519,805565698645436412,1159787813416525633,17432640392157806596,17586863424862753142,7642443706957031501,10172379401284925035,8174580843691505519,13076010363864039697,1691965290777615185,1682127382134200081,2881886905381123825,8581246712320957201,8422107797175823201,8574606811254455831,8149007430166732575,5613980594449]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := [[w0,w1,w2,w360,w9,w13,w160],[w0,w1,w2,w360,w9,w160],[w21,w0,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 249 [1970242188219322701,6318856582613300886,5078750882251125787,9796685334815496116,5900167515515590737,1500064887597764941,1765276686339071157,15386535264777884881,2602546038581810100,6030795234746519825,4700369775773356315,4269893548279864145,13237439231062511949,8868004911247128497,3311508783160589115,16234655121902195064,5586703044236350674,5586703052885268607,10317168087591227675,13957128232541829915,3191679957513139653,4915711918949419820,16078331795694792704,18082760809324329076,10167107226731344544,3310746177798460081,5887426441102881996,348706]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := [[w270,w384,w0,w1,w2,w9,w13,w160],[w342,w0,w1,w2,w9,w13,w160],[w0,w1,w2,w9,w13,w398,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 260 [1225830880789787568,690422345335065856,17632120731180859403,4261571073494421360,16072979696886985141,11742080784435727810,2440840676349435786,14637816614926203532,11099929620069880906,16089842605661551258,4593947742824365089,17564306556768469234,1128789750080750784,17429563361996193612,16123482580382106141,18095990702245542689,3324777072834560541,12268438334890721194,5399585005488089668,8581248135394877770,10454991614881983297,8664388523872986804,12268217899817207707,1489081914974784276,17372379655837938036,1257649893218391971,368]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := [[w149,w0,w1,w2,w9,w13,w160],[w270,w0,w1,w2,w9,w290,w160],[w0,w1,w2,w9,w290,w13,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 245 [18443048909780108362,14959737215642107965,14678067538994969229,11551630384296898372,14770909425772306850,15488637640331427279,5378505926829068767,15920764747380554543,14964015690269129935,12262935634262023420,5378506523086617391,11602362551043926558,17293966669567100068,4090195619274154214,5405724751431841164,1968601192072956907,16335118936987161770,13066255453338897505,2314322452042554913,2449998887893729794,16297213866576884704,6145902440798628689,2305878202634068507,146599567140]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := [[w0,w1,w2,w9,w290,w156],[w157,w0,w1,w2,w9,w13,w160,w156],[w157,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 259 [16644863507458690959,2662681970134343467,2012878085746253595,17460174556255945695,18333884165254762557,288706434369646822,4912273748829088558,4806149060136282907,17295515675729608180,649608513159721021,2158550640723484494,17488799733937810648,4598022366019144477,16141165371996904946,5416753152957941186,71725399808651743,16419849561630236451,194745503544282639,17354143916117324480,4463117824885313597,17311256989153755184,9228965260989340571,3209052357640630968,14552198893992276664,4463933504472880095,683867378392567617,1106792594298985502,3654038752894038704,18239001251369497055,6637779249383083868,3205819793808019727,2237587385389646559,3182688147825762048,3170581606220639275,17539977792632729078,2307036953733817933]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := [[w157,w1,w2,w9,w13,w160,w156],[w157,w1,w2,w9,w13,w160],[w215,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 181 [9358247252696363744,12349219800175915725,17302304557730567135,10367444675956112957,12889335268212130992,135720614134296066,3316922974829765855,3315779481998267359,2236622013443546626,14808362430575492592,4466748257162097330,2382125193198034913,9430305060127838450,2233819558049688588,3182686125634486784,14041990542400430635,3313388044748140030,16068851501969498031,13970201247690391266,1106760663993533109,1080880600812826144,13020668143102622976,17450091770302963234,3315059301879532845,4463102944149054431,8055349328]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := [[w0,w1,w2,w216,w9,w13,w160,w156],[w0,w1,w2,w216,w9,w13,w160],[w217,w0,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 245 [12636012304006427103,16072506901483740965,5620813250851506195,17493305728489956319,194431806722363284,9358243436848751344,216699471619108387,16324754737467744046,162760671368793585,37700055230448607,2584832140226014173,2584892729458543093,15928701908022173143,351036976477979359,17294372186642841055,17354671682280564525,4465794605271043874,12720738065457322882,16149943484076295673,12878206927925719730,3398953485572652540,194269557729456818,17429666805244240624,2162606491149909805,17500739841902023903,326878149204069883,16191071736144809760,16081826523937686705,8421500420804782546,10732150745861316358,278944948364333791,16175529839767576334,3013716476443693074,8368777852634849054,144238599399800848,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := [[w217,w0,w1,w2,w9,w13,w160],[w270,w0,w1,w2,w9,w13,w156],[w270,w399,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 213 [13230195232690639127,1260077191313192985,11317853040145469719,1377838802150625559,8869682697575541534,8175407073270131490,12150849750399201,1231472204719788523,16184896866400339056,9223625963922542074,14306920834914365920,13020029531969428312,2428880581435765938,14988140981976433954,848047884043247106,16184896854118155487,14306920853650076851,7548561102437725496,18019216931429203]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := [[w310,w0,w1,w2,w9,w13,w160],[w270,w0,w1,w2,w9,w400,w13,w160],[w0,w1,w2,w9,w400,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 263 [17075875841628238370,4576571479282103288,2095037882642152627,15055571114073638111,14932591978678464313,17527958017915548206,17707929163325830096,1097538069334134736,3351486486942650189,16351711446565122879,2462963164668685554,5391617127514039103,17636727201468394996,1205924495211238205,5616395421137940481,289499075069210876,16159393570936637632,5886212475244836019,6063008060073333787,7744902160723231712,10454991614898172273,5626878331622550395,7933567414576877943,4735566582762901879,8192577131399524788,9158933440214669073,78586430047195512,4195351]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := [[w270,w0,w1,w2,w202,w9,w13,w160],[w0,w1,w2,w315,w9,w13,w160],[w270,w373,w0,w1,w2,w9,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 413) (nx := stop_x_7) (decHints stop_P 229 [1059156030471076592,14186057359768285419,7122069311472279055,1102042721185205293,2603561187173004471,4746886483559964756,16077396526030280432,15339153882930344755,17507356107489496561,16137240993192607535,4896502668453881682,17883220378075475444,17992590173727056626,3325186106459891798,7132776223455782255,2514749695306982136,11347714204068897522,4624980337852613154,17429628945169625153,2610745573228924717,17456557109873026015,16207414869438242877,4989229672635056194,12826286924970853346,154567526897705442,5900472114638495778,86136098]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ ((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)))) ++ (((stop_d_8_13 ++ (stop_d_8_14 ++ stop_d_8_15)) ++ (stop_d_8_16 ++ (stop_d_8_17 ++ stop_d_8_18))) ++ ((stop_d_8_19 ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ stop_d_8_25))))) ++ ((((stop_d_8_26 ++ (stop_d_8_27 ++ stop_d_8_28)) ++ (stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31))) ++ ((stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34)) ++ ((stop_d_8_35 ++ stop_d_8_36) ++ (stop_d_8_37 ++ stop_d_8_38)))) ++ (((stop_d_8_39 ++ (stop_d_8_40 ++ stop_d_8_41)) ++ ((stop_d_8_42 ++ stop_d_8_43) ++ (stop_d_8_44 ++ stop_d_8_45))) ++ ((stop_d_8_46 ++ (stop_d_8_47 ++ stop_d_8_48)) ++ ((stop_d_8_49 ++ stop_d_8_50) ++ (stop_d_8_51 ++ stop_d_8_52))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_13 (LevelN_append stop_l_8_14 stop_l_8_15)) (LevelN_append stop_l_8_16 (LevelN_append stop_l_8_17 stop_l_8_18))) (LevelN_append (LevelN_append stop_l_8_19 (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 stop_l_8_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_26 (LevelN_append stop_l_8_27 stop_l_8_28)) (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31))) (LevelN_append (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34)) (LevelN_append (LevelN_append stop_l_8_35 stop_l_8_36) (LevelN_append stop_l_8_37 stop_l_8_38)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_39 (LevelN_append stop_l_8_40 stop_l_8_41)) (LevelN_append (LevelN_append stop_l_8_42 stop_l_8_43) (LevelN_append stop_l_8_44 stop_l_8_45))) (LevelN_append (LevelN_append stop_l_8_46 (LevelN_append stop_l_8_47 stop_l_8_48)) (LevelN_append (LevelN_append stop_l_8_49 stop_l_8_50) (LevelN_append stop_l_8_51 stop_l_8_52))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 147 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w36,w0,w1,w2,w9,w13,w160],[w30,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 166 [13184775471898376185,14473667208199855259,13006281347152182157,8867851767586037239,17851744317642502495,1382033029519634989,15903896694181853673,15904178194497003484,18287833705621605231,8925189010220899510,15898865560381939676,6907576377198395871,12912628802125690802,11664243834073360887,11175710203518856692,5729006778748246449,14263884323065797813,9167061467751452913,11039131068112383219,16081963389711253358,6120926210330368562,5899467373864162639,5701084197025865502,3665669922296754453,9943806271215095581,70119567]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w94,w0,w1,w2,w9,w13,w160],[w334,w0,w1,w2,w9,w13,w160],[w0,w59,w1,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 229 [16869912593488744697,2607011105555323803,14447707993393535880,2002917884266061702,4031199618503668863,17418121758098473695,9014979596431515593,16845707714234106591,13972887464123633906,14321607203820956150,9364891037986488822,2264327609579957356,5328240789760526840,17781512516211613548,5971610354535066697,12317558144835595761,15779908425014443423,10941958386505342747,9501663380248309888,15013021864132574592,2159431838008735703,3452497426254385324,16086016120828368848,274786663857455505,4461727935431181264,60251032605965803,17491774695288955103,16139194625970666525,9570676150383952593,13159443232645144414,18140009877793484283,18045798954161453862,17898113666309803786,15123006382241977901,64789769559547385]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w0,w1,w2,w22,w9,w13,w160],[w0,w1,w2,w9,w13,w17,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 201 [2206188743295106895,16138136863338954523,17536810182268530802,17465767787954641731,17766493777483740717,17939229202417950019,17939237813683723153,10520214784148252461,18397083528569421647,11354136852794658705,8277558517613239755,17614386964940315827,4475999353929946925,17717687935655066031,16120403927913699117,14852300442122976370,16275757639587361503,16111907912994921971,17417600224245953410,8868077008953991051,12760864599933156139,1581290665623579639,12989598345519501081,7052608557757952695,1736614299240115742,16073675910428024731,1737460036820713057,16133615650029972427,9430305493366668001,9430427641423970073,5297041479430181905,5328285143408788034,15955251622367]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w171,w0,w1,w2,w9,w13,w160],[w21,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 212 [18140376813761316816,12718228217200304075,16105027146958805769,3599993613225604241,17598642446184769520,1726446421964501037,11298912754061115136,5318082231250045599,14960676607385264028,329290319428291833,107806561077756287,14792387422810398510,16126626233828282847,206959531749541009,3313117730728451572,12611328199247454032,1836122783729185796,11176159121549162425,2069878474635260289,15267729522680527295,18284544315864833817,3310901223797758509,11736198307315375873,8902927735120271574,17849647116406428027,2159713184040827933,10167108025198367117,1985262367915448529,15685911723894222733,10583349109775528376,17373474021258636792,16076514960413376557,2210]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w0,w1,w2,w9,w290,w13,w160],[w0,w1,w2,w9,w13,w160,w156]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 203 [16361547735257972303,5899706665596320241,1972908640256520628,3527361135998419385,11961084651431907807,17994800325938511439,5739272918020782308,11961085234697446910,14641475277863183119,5628920872783807247,16076585329203686900,4878598726861568770,16125751943512325519,16130255567462549393,7348927771924450066,17490098129015410432,12670860026159566775,8443668825319010861,3310162544941355743,58512907814756289,3139047283867221257,17332417597522235871,12719256201211539557,10732844611662448649,14640053399654703659,8931185478325809280,9430327810487148322,8803961879041420788,11465584255945482975,17600680816002677488,17343694207363031341,16102934870194254364,31845334845618]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w270,w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 147) (nx := stop_x_8) (decHints stop_P 104 [16096478565804406736,14629954043632945842,16098100151679223567,2512774329829029922,14916783815277620730,16957723877801795057,8499596379854796559,17601969357606744207,8498301026101327405,473405112010405647,387033998647297375,1088587974235384622,13770724461956763463,356311155971322952,3311303446781819888,263380930]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ (stop_d_9_3 ++ (stop_d_9_4 ++ stop_d_9_5)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append stop_l_9_3 (LevelN_append stop_l_9_4 stop_l_9_5)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 12 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w9,w13,w160]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 12) (nx := stop_x_9) (decHints stop_P 62 [11060782998236019128,6886953381246506111,10511269683251928990,13302377350345373833,10140078366280883081,17334115252342405323,16869915342321713017,43343157632301951]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 12272590807459021043
def wit : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [12, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [11, 14]⟩, ⟨.or, [9, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 13]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127466__k13

theorem PEqualNP.Outside.V_meta_127466__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12272590807459021043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12272590807459021043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127466__k13.upper, PEqualNP.Outside.V_meta_127466__k13.lower⟩
