import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_126978__k12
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 18413248040372076424
def w18 : Nat := 10416984888683040912
def w19 : Nat := 18374966859414961920
def w20 : Nat := 18410996206198128512
def w21 : Nat := 7378697629483820646
def w22 : Nat := 16204198715729174752
def w23 : Nat := 9259542123273814144
def w24 : Nat := 8102099357864587376
def w25 : Nat := 13889313184910721216
def w26 : Nat := 9982943851654580874
def w27 : Nat := 21392424652505164
def w28 : Nat := 18446649520004508160
def w29 : Nat := 3378575894642892
def w30 : Nat := 57421771435671756
def w31 : Nat := 9187107946486508032
def w32 : Nat := 18392606324463479296
def w33 : Nat := 18410620722977155584
def w34 : Nat := 12304021977990998732
def w35 : Nat := 18446462603027742720
def w36 : Nat := 4919131752989213764
def w37 : Nat := 14736002834315136128
def w38 : Nat := 14754016683072998400
def w39 : Nat := 9857404096456984780
def w40 : Nat := 12286007287419546248
def w41 : Nat := 14178673876263027908
def w42 : Nat := 578721382704613384
def w43 : Nat := 18446612136609155072
def w44 : Nat := 18442520853841248000
def w45 : Nat := 18410996240557866888
def w46 : Nat := 18446612720724707464
def w47 : Nat := 18442521437956800392
def w48 : Nat := 66992066674950382
def w49 : Nat := 9836011671804479616
def w50 : Nat := 11574438692158220970
def w51 : Nat := 7380949463657768558
def w52 : Nat := 5497853135693827148
def w53 : Nat := 18420003542893920160
def w54 : Nat := 12249977906276641280
def w55 : Nat := 18082228416801733360
def w56 : Nat := 12307399677712313036
def w57 : Nat := 5832250510525092080
def w58 : Nat := 17361376567555522560
def w59 : Nat := 1085086035472220160
def w60 : Nat := 71776995251257548
def w61 : Nat := 868294004923223244
def w62 : Nat := 13889326430589865164
def w63 : Nat := 868082074056920076
def w64 : Nat := 18442521884633399280
def w65 : Nat := 67555025218437360
def w66 : Nat := 54044020174749888
def w67 : Nat := 3377751260921868
def w68 : Nat := 17361552489416007680
def w69 : Nat := 1085097030588500480
def w70 : Nat := 8608461656990115396
def w71 : Nat := 868153267434835148
def w72 : Nat := 13889317634496840908
def w73 : Nat := 57608688412437196
def w74 : Nat := 6196671613727866880
def w75 : Nat := 12304021926451391168
def w76 : Nat := 18392419407486713856
def w77 : Nat := 12253355657537563148
def w78 : Nat := 18446463479201071308
def w79 : Nat := 12249978782449969868
def w80 : Nat := 12286007253059807872
def w81 : Nat := 9187061766998130688
def w82 : Nat := 18082139425079339520
def w83 : Nat := 54044071714357452
def w84 : Nat := 12614488001201809920
def w85 : Nat := 15402554597436349900
def w86 : Nat := 6124988953138320640
def w87 : Nat := 18429010931129319372
def w88 : Nat := 6144129543616877892
def w89 : Nat := 6867801708908467524
def w90 : Nat := 6146381377790825804
def w91 : Nat := 6866957283978138948
def w92 : Nat := 12252792656044403200
def w93 : Nat := 18446612686364969088
def w94 : Nat := 7378134670940333668
def w95 : Nat := 12295014589755599520
def w96 : Nat := 66429108131463404
def w97 : Nat := 66429116721397998
def w98 : Nat := 16861738692568477184
def w99 : Nat := 2461817710668554794
def w100 : Nat := 14465782733441386688
def w101 : Nat := 18424507211241815984
def w102 : Nat := 14699973487531969536
def w103 : Nat := 14754017507706719424
def w104 : Nat := 18422818335611355050
def w105 : Nat := 6172840429334713770
def w106 : Nat := 18226291996584102912
def w107 : Nat := 18420003585843593130
def w108 : Nat := 18420566501437407138
def w109 : Nat := 17050888365133589664
def w110 : Nat := 18226327180956199936
def w111 : Nat := 9838263652007315626
def w112 : Nat := 14466908650528360644
def w113 : Nat := 14738254668489084040
def w114 : Nat := 14747824963728362666
def w115 : Nat := 47851476196393130
def w116 : Nat := 14755143424793693380
def w117 : Nat := 9855152262283036868
def w118 : Nat := 14745010213960600746
def w119 : Nat := 12288259087233755784
def w120 : Nat := 18446613012782483660
def w121 : Nat := 15980141215421357508
def w122 : Nat := 13835282358875507712
def w123 : Nat := 18446650104120060552
def w124 : Nat := 5714861512335508548
def w125 : Nat := 18430136796676685764
def w126 : Nat := 18377218693588909832
def w127 : Nat := 16638239752757634790
def w128 : Nat := 6703710335842934024
def w129 : Nat := 17853667248146020292
def w130 : Nat := 8613265715350763400
def w131 : Nat := 17361517305043910656
def w132 : Nat := 8574984534393648896
def w133 : Nat := 18374967443530514312
def w134 : Nat := 9259550953726576776
def w135 : Nat := 18379188984066604800
def w136 : Nat := 17361526685252487304
def w137 : Nat := 12297679264776069666
def w138 : Nat := 14757245141270676548
def w139 : Nat := 18374817325833549568
def w140 : Nat := 17795682518166861558
def w141 : Nat := 187647121205930
def w142 : Nat := 3940709804408846
def w143 : Nat := 16204214169021509358
def w144 : Nat := 18377781652132396810
def w145 : Nat := 17207390840222969548
def w146 : Nat := 4957412933946328268
def w147 : Nat := 18446687779573189836
def w148 : Nat := 225176545447116
def w149 : Nat := 18432388630850633676
def w150 : Nat := 18446725162968542924
def w151 : Nat := 75642964034764
def w152 : Nat := 186916976765440
def w153 : Nat := 6182410724573992396
def w154 : Nat := 876173328588
def w155 : Nat := 9838394347862163336
def w156 : Nat := 14757170958595522764
def w157 : Nat := 15963252459116748168
def w158 : Nat := 15982393049595305420
def w159 : Nat := 17721934948970067440
def w160 : Nat := 9838356964466810248
def w161 : Nat := 6125139362893061580
def w162 : Nat := 18374967735588290508
def w163 : Nat := 6849787018337015040
def w164 : Nat := 18446650250148948650
def w165 : Nat := 18446742978492890880
def w166 : Nat := 18374873400926579200
def w167 : Nat := 57421917464559854
def w168 : Nat := 18374779942438196480
def w169 : Nat := 18432201129758315844
def w170 : Nat := 18446556353573901636
def w171 : Nat := 17348147020308742092
def w172 : Nat := 12295577548299086498
def w173 : Nat := 8608480056630015744
def w174 : Nat := 12297828652328593920
def w175 : Nat := 12250052673067347456
def w176 : Nat := 4921383587163161676
def w177 : Nat := 17216398176918761196
def w178 : Nat := 3038278428746457634
def w179 : Nat := 5497844305241064516
def w180 : Nat := 9151445286831290112
def w181 : Nat := 17072282997399285486
def w182 : Nat := 16927604859336322798
def w183 : Nat := 17149969068787297792
def w184 : Nat := 2459566752667935470
def w185 : Nat := 4919318669965979204
def w186 : Nat := 18384537154654240546
def w187 : Nat := 15983518966682279376
def w188 : Nat := 2462943627755528750
def w189 : Nat := 12297642465496268970
def w190 : Nat := 17651002172490708212
def w191 : Nat := 17169109659265855044
def w192 : Nat := 14757319616003606528
def w193 : Nat := 3689329904000901632
def w194 : Nat := 14757394382794312704
def w195 : Nat := 17214146342744813284
def w196 : Nat := 2459002917951119904
def w197 : Nat := 17215835218375274218
def w198 : Nat := 16493570445147434734
def w199 : Nat := 17205139006049021636
def w200 : Nat := 14719114078010526788
def w201 : Nat := 2497847057451721386
def w202 : Nat := 9847833801217706154
def w203 : Nat := 14702225321705917448
def w204 : Nat := 4665804858006193356
def w205 : Nat := 6196765072216249600
def w206 : Nat := 18374967589559402410
def w207 : Nat := 12297791853048793224
def w208 : Nat := 6148895926524396612
def w209 : Nat := 17361563484532288000
def w210 : Nat := 14757395404996529390
def w211 : Nat := 14757394674852088900
def w212 : Nat := 11719107999768421026
def w213 : Nat := 17578571895533707776
def w214 : Nat := 12297829236444146312
def w215 : Nat := 18442427395352865280
def w216 : Nat := 11574427697041940650
def w217 : Nat := 363108260549100810
def w218 : Nat := 17339139675023015850
def w219 : Nat := 16915782764282834636
def w220 : Nat := 9838338272769133704
def w221 : Nat := 3674993371882992384
def w222 : Nat := 13871311740018412680
def w223 : Nat := 48075776568511658
def w224 : Nat := 3686815501296218922
def w225 : Nat := 4551506595592942370
def w226 : Nat := 14766965554206919918
def w227 : Nat := 14938383084919180356
def w228 : Nat := 6127803745855755530
def w229 : Nat := 2814792717434890
def w230 : Nat := 14702788280249404426
def w231 : Nat := 14699974217676410026
def w232 : Nat := 579847299791587340
def w233 : Nat := 18226345803934399728
def w234 : Nat := 45036726428631210
def w235 : Nat := 14920368394347727872
def w236 : Nat := 14721365877824736324
def w237 : Nat := 14703351187253283840
def w238 : Nat := 9277565644298029260
def w239 : Nat := 9854026345196062912
def w240 : Nat := 9838263798036203724
def w241 : Nat := 14757432788391882478
def w242 : Nat := 14757282670694917734
def w243 : Nat := 18374780672582636970
def w244 : Nat := 12150897202622933152
def w245 : Nat := 17197820544983690922
def w246 : Nat := 16186199478450056874
def w247 : Nat := 2350917119574549162
def w248 : Nat := 17050890607106518698
def w249 : Nat := 11565431346872494728
def w250 : Nat := 12299518258103495344
def w251 : Nat := 12316969972951591662
def w252 : Nat := 11592453382729673454
def w253 : Nat := 12623495346487536162
def w254 : Nat := 12259548201515919906
def w255 : Nat := 12261800001330129442
def w256 : Nat := 13522827173100698538
def w257 : Nat := 12727378888731179946
def w258 : Nat := 9268558299012303018
def w259 : Nat := 12943551670895295402
def w260 : Nat := 12297904441321516782
def w261 : Nat := 12297754323624552038
def w262 : Nat := 12297904149263740586
def w263 : Nat := 18374743435216171980
def w264 : Nat := 17005853880677887488
def w265 : Nat := 11529401965729589760
def w266 : Nat := 14736002868674874504
def w267 : Nat := 65866166767845614
def w268 : Nat := 6143003643709773124
def w269 : Nat := 4955161134132118732
def w270 : Nat := 2495595257637511850
def w271 : Nat := 18394107449893519172
def w272 : Nat := 18446537661876225092
def w273 : Nat := 9799982325021313024
def w274 : Nat := 280959580700552
def w275 : Nat := 38281180957114504
def w276 : Nat := 18446463187143295112
def w277 : Nat := 280375465148160
def w278 : Nat := 18446593444911478528
def w279 : Nat := 150117696964744
def w280 : Nat := 262705969688302
def w281 : Nat := 8584554829632927522
def w282 : Nat := 18446556061516125440
def w283 : Nat := 93458488382720
def w284 : Nat := 8608386744170521122
def w285 : Nat := 8594125124872206148
def w286 : Nat := 281251638476748
def w287 : Nat := 8608424273594762308
def w288 : Nat := 9838262921862875136
def w289 : Nat := 6148914326164296960
def w290 : Nat := 9838113972397015176
def w291 : Nat := 4966983229185606894
def w292 : Nat := 18446724286795214336
def w293 : Nat := 18370463191067066096
def w294 : Nat := 18446463625229959406
def w295 : Nat := 17213020425657839328
def w296 : Nat := 17216960113260031488
def w297 : Nat := 17216699451694776558
def w298 : Nat := 280521494036258
def w299 : Nat := 15924971278159633664
def w300 : Nat := 18446705595097537792
def w301 : Nat := 18446500132451983906
def w302 : Nat := 2516987647930278638
def w303 : Nat := 3399973773903864354
def w304 : Nat := 15987177248027172096
def w305 : Nat := 2459808868564401954
def w306 : Nat := 12297922840961417130
def w307 : Nat := 18446537369818448896
def w308 : Nat := 280667522924356
def w309 : Nat := 18446462895085518916
def w310 : Nat := 18446668211702184704
def w311 : Nat := 13474975696904305408
def w312 : Nat := 4919319400110419694
def w313 : Nat := 13524516048731159472
def w314 : Nat := 13527611517561453312
def w315 : Nat := 4919337361663655748
def w316 : Nat := 55169937261723844
def w317 : Nat := 4251462920413657856
def w318 : Nat := 14846905667382070794
def w319 : Nat := 17709549861013353924
def w320 : Nat := 4254277713131092746
def w321 : Nat := 291612525526254604
def w322 : Nat := 18446538245991777484
def w323 : Nat := 730144440490
def w324 : Nat := 14757245725386228940
def w325 : Nat := 281105609588650
def w326 : Nat := 18446686903399861248
def w327 : Nat := 6196747256691901644
def w328 : Nat := 12250053549240676044
def w329 : Nat := 3722844848079385514
def w330 : Nat := 1083695196212432650
def w331 : Nat := 866956156969946120
def w332 : Nat := 18446687487515413640
def w333 : Nat := 224884487670920
def w334 : Nat := 3684563667122271010
def w335 : Nat := 18422762114489437320
def w336 : Nat := 18374742559042843392
def w337 : Nat := 18422593451123684130
def w338 : Nat := 14757394966909865096
def w339 : Nat := 14757170374479970372
def w340 : Nat := 18227471721021373684
def w341 : Nat := 18446687195457637444
def w342 : Nat := 224592429894724
def w343 : Nat := 18446463333172183210
def w344 : Nat := 14757170666537746568
def w345 : Nat := 224300372118528
def w346 : Nat := 18398836449405684804
def w347 : Nat := 18374910784321932288
def w348 : Nat := 48076068626287854
def w349 : Nat := 48131851661541290
def w350 : Nat := 150409754740940
def w351 : Nat := 14757244849212900352
def w352 : Nat := 14757320492176935116
def w353 : Nat := 12321717518132545740
def w354 : Nat := 3746751529407685290
def w355 : Nat := 71776849222369450
def w356 : Nat := 14757320200119158920
def w357 : Nat := 18432294880304474760
def w358 : Nat := 18389228770771053090
def w359 : Nat := 18446518678120772352
def w360 : Nat := 14771675569963632810
def w361 : Nat := 57496538226377932
def w362 : Nat := 14699973779589745732
def w363 : Nat := 14700010870927322624
def w364 : Nat := 37529424241186
def w365 : Nat := 14699974071647521928
def w366 : Nat := 57571305017084108
def w367 : Nat := 14700011601071763114
def w368 : Nat := 38113539793578
def w369 : Nat := 187501092317832
def w370 : Nat := 57608834441325294
def w371 : Nat := 187063005653538
def w372 : Nat := 3675143635608845226
def w373 : Nat := 150263725852842
def w374 : Nat := 12252229740450589192
def w375 : Nat := 262413911912106
def w376 : Nat := 146932179850101258
def w377 : Nat := 18446500716567536298
def w378 : Nat := 12297791268933240832
def w379 : Nat := 12297679848891622058
def w380 : Nat := 3732415143318664140
def w381 : Nat := 3746769490960921344
def w382 : Nat := 722838769837279752
def w383 : Nat := 17723060866057041396
def w384 : Nat := 12297641881380716578
def w385 : Nat := 187939178982126
def w386 : Nat := 18082791375345220338
def w387 : Nat := 18446649666033396258
def w388 : Nat := 12297642319467380872
def w389 : Nat := 12297828798357482018
def w390 : Nat := 57702146900819916
def w391 : Nat := 206338818882474
def w392 : Nat := 579284341248100362
def w393 : Nat := 18446612866753595562
def w394 : Nat := 12297679118747181568
def w395 : Nat := 4543906625191097088
def w396 : Nat := 47888859591746218
def w397 : Nat := 12249978052305529378
def w398 : Nat := 47851768254169326
def w399 : Nat := 75058848482372
def w400 : Nat := 12249978490392193672
def w401 : Nat := 48001009777805482
def w402 : Nat := 4918005835902239808
def w403 : Nat := 2314887738431644194
def w404 : Nat := 6845564893685372160
def w405 : Nat := 4629775476863288388
def w406 : Nat := 4539684500539454208
def w407 : Nat := 4919132337104766156
def w408 : Nat := 15987178124200500684
def w409 : Nat := 2459566460610159274
def w410 : Nat := 4919281286570626116
def w411 : Nat := 9838300889373780616
def w412 : Nat := 4919150444686890308
def w413 : Nat := 2459715410076019234
def w414 : Nat := 4899991162510656512
def w415 : Nat := 19140590478557252
def w416 : Nat := 18446743708637331370
def w417 : Nat := 3689330050029789730
def w418 : Nat := 18378344610675883788
def w419 : Nat := 3689348595698578176
def w420 : Nat := 14757451334060670924
def w421 : Nat := 18446744069414584320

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
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 8391460049216894068
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 4 2 4 85 255 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 15336116641672254676
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,16,128]
def s2_QM : List Nat := [1,8,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9158209585446158104
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (12297829382473034410,3,[2,1,3],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(71777214294589695,5,[0,1,2],false),(14757395258967641292,3,[2,0,3],false),(17361641481138401520,4,[3,0,1],true),(12297829382473034410,3,[2,1,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,1),(0,0,1)]),(2,[]),(3,[]),(0,[(3,0,1),(3,3,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,1,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[0]],[3,4,8,9,10,11,12,13,14],[0,1,2,5,6,7,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16,256,512,1024,2048,4096,8192,16384]
def s3_QM : List Nat := [1,2,4,32,64,128,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 11 11 127 9 7 128 72624976668147841 9223372036854775807 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,3,0,4,6,11,12,17,9,13,14,15,16,21,20,2],[18,8,23,10,5,31,30,7,33,34,36,35,24,19]]
def s3_d_2 : List (List Nat) := [[w16,w14,w17],[w0,w18,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2,w20],[w0,w1,w2,w17],[w14,w4,w2,w17],[w16,w3,w2,w17],[w21,w0,w2,w19],[w0,w22,w2,w19],[w16,w0,w14,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [22101]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 7 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w23,w3,w4,w2,w19],[w24,w3,w4,w2,w19],[w0,w3,w4,w2,w17],[w3,w4,w2,w17],[w0,w1,w2,w19],[w0,w14,w4,w2,w19],[w16,w0,w3,w2,w19],[w3,w4,w22,w2,w19],[w3,w6,w4,w2,w19],[w3,w6,w4,w19],[w13,w3,w25,w2,w19],[w8,w3,w4,w2,w19],[w16,w14,w3,w4,w19],[w26,w3,w4,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 7) (nx := s3_x_3) (decHints s3_P 32 [5431353948314886693,3582508433930911771,1929485107]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 14 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w0,w3,w4,w2,w19],[w3,w4,w1,w2,w19],[w13,w3,w4,w2,w19],[w14,w3,w4,w2,w19],[w16,w3,w4,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 14) (nx := s3_x_4) (decHints s3_P 114 [2469279444306834176,5168800499024005891,78162083400691764,15780913389896911618,12682893220867650283,1956957060419571990,218450633189036300,1706989640446120220,145756432]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 5 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w3,w4,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 5) (nx := s3_x_5) (decHints s3_P 19 [1351610106514880869,4851638449]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 18253367814021774672
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[4,6,8,11,13],[0,2,3,5,7,9])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [16,64,256,2048,8192]
def s4_QM : List Nat := [1,4,8,32,128,512]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 63 5 6 64 17043521 1073741823 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [992]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 8610638690013618756
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,19,23),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (264913582878960,5,[0,3,1],false) := mkSlice (w := 4) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (868082074056920076,4,[4,0,3],true) := mkSlice (w := 2) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_4 : SliceProp true s5_R s5_T (14757395258967641292,5,[4,2,3,0],true) := mkSlice (w := 2) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_5 : SliceProp true s5_R s5_T (17294086455919964160,3,[1,0,4],false) := mkSlice (w := 12) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_6 : SliceProp true s5_R s5_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_7 : SliceProp true s5_R s5_T (1080880403494997760,3,[1,0,4],false) := mkSlice (w := 8) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_8 : SliceProp true s5_R s5_T (16557098929935,5,[0,3,1],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(264913582878960,5,[0,3,1],false),(723401728380766730,3,[1,3,4],false),(67555025218437360,3,[0,1,4],false),(868082074056920076,4,[4,0,3],true),(14757395258967641292,5,[4,2,3,0],true),(17294086455919964160,3,[1,0,4],false),(1085102592571150095,7,[0,3,1,4],false),(1080880403494997760,3,[1,0,4],false),(16557098929935,5,[0,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_8
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,1,3)]),(0,[(0,0,2),(1,3,1)]),(5,[]),(6,[]),(0,[(0,0,2),(3,3,1)]),(0,[(1,0,2),(2,3,1)]),(4,[(1,1,2)]),(0,[(0,0,1)]),(6,[(0,0,1),(1,4,3)]),(0,[(3,0,1),(3,3,2)]),(0,[(1,1,2),(0,3,0)]),(0,[(1,1,2),(2,3,0)]),(6,[(2,0,3),(0,0,2)]),(4,[(3,1,3)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(7,[]),(4,[]),(4,[(2,0,1)]),(8,[(0,0,2),(3,3,1)]),(0,[(2,0,2),(3,0,2)]),(6,[(0,0,2),(3,0,1)]),(6,[(0,0,2),(0,0,1)]),(0,[(3,0,2)]),(6,[(0,0,1),(0,4,2)]),(6,[(2,2,3),(3,4,0)]),(6,[(2,0,3),(3,4,2)]),(6,[(2,0,3),(3,0,2)]),(6,[(1,0,2),(0,4,1)]),(6,[(1,0,2),(2,4,1)]),(0,[(1,0,2),(0,3,1)]),(0,[(1,0,2)]),(6,[(3,0,2),(0,0,1)]),(6,[(0,0,1)]),(0,[(1,1,2)]),(0,[(0,1,2)]),(6,[(2,0,2)]),(8,[(0,0,1)]),(6,[(3,0,1),(1,4,2)]),(6,[(1,0,1),(0,0,1)]),(8,[(0,0,1),(1,0,1)]),(0,[(2,0,1)]),(6,[(1,1,2),(2,4,0)]),(6,[(2,1,2)]),(6,[(0,1,2)]),(0,[(1,0,1)]),(6,[(2,0,1),(3,4,2)]),(8,[(2,0,1),(3,3,2)]),(6,[(3,0,1)]),(0,[(3,0,1),(1,3,2)]),(8,[(3,0,1),(3,3,2)]),(0,[(3,0,1)]),(6,[(0,0,1),(2,4,2)]),(8,[(0,1,2),(3,3,0)]),(6,[(3,1,2),(3,4,0)]),(0,[(3,1,2)]),(6,[(3,0,2),(3,4,1)]),(6,[(0,0,1),(3,1,2)]),(6,[(0,1,2),(2,0,1)]),(6,[(0,1,2),(3,4,0)]),(6,[(0,0,1),(3,4,2)]),(6,[(1,0,1),(0,4,2)]),(6,[(0,0,2),(3,4,1)]),(6,[(3,0,1),(3,4,2)]),(6,[(0,0,2),(1,4,3)]),(6,[(0,0,2),(2,4,3)]),(6,[(1,0,3),(0,0,2)]),(6,[(0,0,2),(3,1,2)]),(6,[(0,0,2),(2,2,3)]),(6,[(3,0,2)]),(6,[(3,0,2),(1,4,3)]),(6,[(1,0,2)]),(6,[(3,0,2),(0,1,2)]),(6,[(1,0,1)]),(0,[(2,1,2)]),(0,[(0,0,1),(1,0,1)]),(6,[(0,0,1),(0,1,2)]),(6,[(1,0,1),(2,4,3)]),(6,[(2,0,1),(1,4,3)]),(6,[(2,0,1),(2,1,3)]),(6,[(3,0,1),(1,4,3)]),(6,[(2,0,3),(3,0,1)]),(6,[(1,0,3),(0,4,2)]),(6,[(1,0,3),(1,1,3)]),(6,[(2,0,3),(3,4,1)]),(0,[(0,1,2),(1,3,0)]),(6,[(0,1,2),(1,4,3)]),(6,[(0,1,2),(2,4,3)]),(6,[(2,2,3),(0,1,2)]),(6,[(0,1,2),(1,1,3)]),(6,[(2,1,3),(0,1,2)]),(6,[(3,1,2),(1,4,3)]),(6,[(3,1,2),(2,1,3)]),(6,[(2,2,3),(3,4,1)]),(6,[(1,1,3),(0,4,2)]),(6,[(2,1,3),(3,4,0)]),(6,[(2,1,3),(3,4,2)]),(6,[(0,0,2)]),(6,[(2,0,1)]),(6,[(1,0,3)]),(6,[(2,0,3)]),(6,[(3,1,2)]),(6,[(2,2,3)]),(6,[(1,1,3)]),(6,[(2,1,3)])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,6,9,13,16,17,19,20,21,22,24,25,26,28,29,30],[0,1,3,4,5,7,8,10,11,12,14,15,23,27,31])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,64,512,8192,65536,131072,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s5_QM : List Nat := [1,2,8,16,32,128,256,1024,2048,4096,16384,32768,8388608,134217728,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 109 109 32767 16 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,6,2,1,7,22,19,21,20,27,18,35,3,11,16,10],[45,17,59,39,31,49,12,55,37,41,32,48,13,46,52,38],[40,29,42,109,78,110,14,47,67,123,33,113,50,115,164,181],[36,114,137,185,25,244,61,62,117,5,170,73,111,112,116,160],[9,187,196,350,143,200,214,225,30,58,125,126,139,140,144,177],[180,188,192,197,198,199,203,209,210,15,26,34,63,64,65,4],[118,121,124,127,128,136,138,141,147,150,154,165,168,184,201,202],[206,412,71,8,122,129,131,132,135,142,146,149,155,159,161,169],[171,172,173,175,176,189,207,208,215,220,229,239,240,249,28,277],[342,372,53,148,151,153,156,157,158,163,166,178,179,182,186,194],[195,204,205,213,223,227,231,234,236,241,245,248,257,258,266,296],[376,473,57,75,77,119,120,133,134,145,152,162,174,183,190,191],[216,217,218,219,221,228,230,232,235,237,238,242,246,247,250,252],[253,255,272,279,280,282,283,285,301,306,308,316,321,324,330,335],[337,343,351,370,371,373,374,381,417,444,460,465,69,585,101,102],[105,130,167,193,211,23,222,224,233,243,251,256,259,261,262,263],[265,268,270,271,274,275,278,281,284,287,290]]
def s5_d_2 : List (List Nat) := [[w27,w0,w28],[w29,w0,w28],[w30,w31,w0],[w30,w0,w32],[w30,w0,w33],[w0,w34,w35],[w36,w37,w28],[w36,w38,w28],[w39,w40,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 9 = s5_d_2.length := rfl
def s5_d_3_0 : List (List Nat) := [[w0,w41,w19,w28],[w30,w42,w0,w28],[w3,w4,w20,w43],[w3,w4,w44,w43],[w3,w4,w45,w46],[w3,w4,w47,w46],[w48,w49,w3,w35],[w48,w0,w50,w35],[w51,w3,w19,w35],[w30,w11,w0,w28],[w52,w0,w19,w28],[w0,w4,w53,w28],[w30,w0,w14,w28],[w27,w0,w54,w35],[w30,w0,w2,w28],[w30,w0,w55,w28],[w0,w56,w55,w35],[w30,w57,w0,w28],[w30,w0,w58,w28],[w30,w59,w0,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_0 : LevelN true s5_T 3 s5_d_3_0 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 3 [11280012]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_1 : List (List Nat) := [[w60,w0,w2,w28],[w61,w0,w19,w28],[w0,w4,w44,w28],[w0,w62,w19,w28],[w0,w4,w20,w28],[w31,w0,w4,w19],[w30,w23,w0,w28],[w30,w0,w25,w28],[w30,w63,w0,w28],[w30,w0,w64,w28],[w30,w65,w0,w28],[w66,w30,w0,w28],[w67,w30,w0,w28],[w30,w0,w68,w28],[w30,w69,w0,w28],[w70,w2,w19,w28],[w71,w0,w19,w28],[w0,w72,w19,w28],[w73,w0,w2,w35],[w74,w0,w56,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_1 : LevelN true s5_T 3 s5_d_3_1 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 9 [1085641018269543596,707266]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_2 : List (List Nat) := [[w0,w56,w64,w35],[w67,w0,w56,w35],[w30,w0,w75,w35],[w30,w0,w54,w76],[w30,w0,w77,w35],[w59,w0,w54,w78],[w0,w79,w2,w35],[w30,w0,w80,w35],[w30,w81,w0,w54],[w29,w0,w54,w35],[w30,w0,w82,w35],[w83,w0,w54,w35],[w30,w0,w84,w35],[w0,w85,w19,w35],[w86,w0,w87,w35],[w88,w49,w19,w35],[w89,w0,w19,w35],[w90,w0,w19,w35],[w91,w0,w19,w35],[w0,w50,w19,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_2 : LevelN true s5_T 3 s5_d_3_2 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 5 [7519862837775]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_3 : List (List Nat) := [[w30,w0,w92,w35],[w3,w4,w20,w93],[w94,w95,w19,w35],[w96,w0,w95,w35],[w97,w0,w50,w35],[w0,w62,w98,w35],[w48,w99,w3,w35],[w36,w4,w53,w28],[w36,w100,w19,w28],[w36,w4,w44,w28],[w36,w4,w101,w28],[w36,w25,w102,w28],[w36,w103,w19,w28],[w80,w41,w102,w35],[w95,w4,w104,w28],[w30,w3,w100,w28],[w105,w95,w4,w35],[w3,w4,w106,w28],[w29,w3,w4,w28],[w3,w4,w107,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_3 : LevelN true s5_T 3 s5_d_3_3 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 4 [46218284845]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_4 : List (List Nat) := [[w3,w4,w108,w28],[w3,w4,w109,w28],[w3,w4,w110,w28],[w30,w3,w103,w28],[w30,w3,w4,w32],[w27,w3,w4,w28],[w30,w111,w2,w28],[w105,w3,w112,w35],[w52,w54,w113,w35],[w50,w54,w4,w78],[w3,w34,w4,w35],[w95,w114,w4,w35],[w115,w39,w95,w35],[w3,w114,w116,w35],[w105,w3,w116,w35],[w115,w117,w3,w35],[w3,w118,w4,w35],[w39,w119,w64,w35],[w39,w3,w87,w35],[w39,w50,w19,w120]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_4 : LevelN true s5_T 3 s5_d_3_4 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 4 [59439104527]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3_5 : List (List Nat) := [[w86,w40,w4,w35],[w40,w102,w4,w35],[w40,w62,w102,w35],[w88,w121,w19,w35],[w40,w122,w4,w35],[w40,w4,w19,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3_5 : LevelN true s5_T 3 s5_d_3_5 := levelStep_fast (nl := 9) (nx := s5_x_2) (decHints s5_P 1 [221]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
def s5_d_3 : List (List Nat) := ((s5_d_3_0 ++ (s5_d_3_1 ++ s5_d_3_2)) ++ (s5_d_3_3 ++ (s5_d_3_4 ++ s5_d_3_5)))
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := (LevelN_append (LevelN_append s5_l_3_0 (LevelN_append s5_l_3_1 s5_l_3_2)) (LevelN_append s5_l_3_3 (LevelN_append s5_l_3_4 s5_l_3_5)))
def s5_x_3 := toC16 s5_d_3
set_option maxHeartbeats 0 in
theorem s5_n_3 : 106 = s5_d_3.length := by decide +kernel
def s5_d_4_0 : List (List Nat) := [[w36,w0,w2,w19,w28],[w36,w49,w3,w19,w35],[w36,w0,w95,w19,w35],[w124,w0,w3,w19,w35],[w36,w0,w50,w19,w35],[w0,w54,w41,w19,w35],[w0,w3,w19,w125,w35],[w0,w54,w4,w126,w35],[w30,w0,w3,w126,w35],[w0,w3,w127,w19,w35],[w42,w21,w3,w19,w35],[w48,w42,w0,w3,w35],[w42,w0,w4,w19,w28],[w30,w42,w0,w54,w35],[w128,w0,w4,w19,w35],[w0,w3,w129,w19,w35],[w42,w88,w0,w19,w35],[w23,w3,w4,w19,w43],[w130,w3,w4,w2,w35],[w3,w4,w58,w19,w43]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 17 [12433386277124061376,148338477786382771]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_1 : List (List Nat) := [[w14,w3,w4,w19,w43],[w3,w25,w4,w19,w43],[w3,w4,w131,w19,w43],[w49,w3,w4,w17,w35],[w0,w95,w4,w17,w35],[w95,w3,w4,w17,w35],[w95,w4,w17,w35],[w3,w103,w4,w17,w35],[w0,w39,w54,w2,w35],[w132,w49,w3,w4,w35],[w132,w0,w95,w4,w35],[w132,w95,w3,w4,w35],[w132,w3,w103,w4,w35],[w3,w4,w2,w133,w46],[w134,w3,w4,w19,w46],[w0,w50,w4,w19,w46],[w0,w3,w62,w19,w46],[w50,w3,w4,w19,w46],[w3,w62,w4,w19,w46],[w3,w4,w19,w135,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 13 [1747201840298926607,1037]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_2 : List (List Nat) := [[w3,w4,w136,w19,w46],[w137,w4,w2,w133,w35],[w3,w138,w2,w139,w35],[w21,w3,w140,w19,w35],[w21,w3,w19,w64,w35],[w59,w21,w3,w19,w35],[w141,w48,w0,w2,w35],[w48,w0,w3,w64,w35],[w142,w48,w0,w3,w35],[w48,w59,w0,w3,w35],[w49,w3,w1,w19,w35],[w0,w50,w1,w19,w35],[w0,w3,w143,w19,w35],[w0,w54,w4,w144,w35],[w11,w0,w4,w19,w28],[w30,w11,w0,w54,w35],[w0,w14,w4,w19,w28],[w30,w0,w3,w2,w28],[w30,w0,w14,w54,w35],[w119,w4,w2,w19,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_2 : LevelN true s5_T 4 s5_d_4_2 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 19 [3527125356746976621,13257048447364823235,445737569404253743]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_3 : List (List Nat) := [[w0,w145,w2,w19,w28],[w30,w0,w54,w2,w35],[w146,w0,w2,w19,w28],[w0,w4,w55,w19,w28],[w30,w0,w54,w55,w35],[w57,w0,w4,w19,w28],[w30,w0,w54,w2,w28],[w30,w0,w2,w35,w28],[w0,w2,w19,w28,w147],[w148,w0,w2,w19,w28],[w0,w4,w58,w19,w28],[w59,w0,w4,w19,w28],[w36,w4,w2,w19,w28],[w23,w0,w4,w19,w28],[w0,w25,w4,w19,w28],[w63,w0,w4,w19,w28],[w0,w102,w4,w2,w28],[w0,w2,w19,w149,w28],[w30,w0,w4,w2,w28],[w30,w0,w2,w19,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_3 : LevelN true s5_T 4 s5_d_4_3 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 28 [141634625271172844,18032293027652957999,9192687139949129579,14400875346008197114,5061255993949902]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_4 : List (List Nat) := [[w30,w0,w2,w28],[w0,w2,w19,w28,w150],[w151,w0,w2,w19,w28],[w0,w4,w19,w64,w28],[w65,w0,w4,w19,w28],[w0,w4,w68,w19,w28],[w69,w0,w4,w19,w28],[w0,w4,w2,w19,w28],[w152,w30,w0,w2,w35],[w30,w74,w0,w54,w2],[w30,w63,w0,w54,w35],[w153,w0,w2,w19,w35],[w30,w0,w54,w25,w35],[w0,w56,w2,w19,w35],[w30,w0,w54,w64,w35],[w30,w65,w0,w54,w35],[w30,w0,w56,w2,w35],[w0,w54,w56,w2,w35],[w66,w30,w0,w54,w35],[w67,w30,w0,w54,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_4 : LevelN true s5_T 4 s5_d_4_4 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 35 [1145034489727218207,16713174545711706617,3453294440246148671,358651338214997709,18379158129569099855,3433416510058094469,49918]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_5 : List (List Nat) := [[w0,w54,w2,w35,w78],[w154,w0,w54,w2,w35],[w30,w23,w0,w54,w35],[w30,w57,w0,w54,w35],[w30,w0,w54,w58,w35],[w30,w59,w0,w54,w35],[w60,w0,w54,w2,w35],[w134,w54,w4,w19,w35],[w0,w84,w4,w19,w35],[w0,w54,w62,w19,w35],[w0,w54,w4,w135,w35],[w155,w54,w4,w2,w35],[w0,w54,w156,w2,w35],[w39,w157,w2,w19,w35],[w0,w158,w159,w19,w35],[w160,w4,w2,w19,w35],[w86,w0,w149,w64,w35],[w161,w0,w2,w19,w35],[w86,w0,w2,w162,w35],[w163,w0,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_5 : LevelN true s5_T 4 s5_d_4_5 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 22 [18185453902455177007,1117722082246926291,5699938178770662132,1508793015560291315]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_6 : List (List Nat) := [[w86,w134,w4,w19,w35],[w86,w0,w62,w19,w35],[w30,w0,w2,w164,w165],[w30,w0,w2,w166,w35],[w141,w167,w0,w2,w35],[w0,w2,w168,w149,w35],[w0,w2,w19,w169,w35],[w141,w0,w2,w19,w78],[w0,w2,w19,w35,w170],[w88,w0,w19,w64,w35],[w59,w88,w0,w19,w35],[w49,w3,w19,w149,w35],[w0,w95,w19,w149,w35],[w0,w50,w19,w149,w35],[w0,w3,w171,w19,w35],[w30,w49,w3,w19,w35],[w30,w0,w172,w19,w35],[w59,w0,w3,w19,w78],[w30,w0,w95,w19,w35],[w83,w0,w3,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_6 : LevelN true s5_T 4 s5_d_4_6 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 14 [4454903145601894641,3392327348177326143,16639]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_7 : List (List Nat) := [[w30,w0,w50,w19,w35],[w30,w0,w3,w135,w35],[w30,w173,w3,w2,w35],[w30,w0,w174,w2,w35],[w0,w175,w4,w2,w35],[w148,w0,w175,w2,w35],[w99,w0,w4,w19,w35],[w176,w0,w3,w19,w35],[w99,w49,w4,w19,w35],[w176,w49,w3,w19,w35],[w49,w3,w4,w19,w93],[w0,w95,w177,w19,w35],[w176,w0,w95,w19,w35],[w178,w0,w4,w19,w35],[w179,w0,w3,w19,w35],[w0,w3,w4,w45,w35],[w178,w134,w4,w19,w35],[w179,w134,w3,w19,w35],[w134,w3,w4,w45,w35],[w3,w4,w45,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_7 : LevelN true s5_T 4 s5_d_4_7 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 14 [17676364511903159282,19709838560612]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_8 : List (List Nat) := [[w180,w134,w3,w4,w35],[w0,w50,w181,w19,w35],[w179,w0,w50,w19,w35],[w0,w62,w182,w19,w35],[w178,w0,w62,w19,w35],[w0,w3,w19,w87,w35],[w0,w92,w4,w19,w35],[w48,w3,w4,w2,w28],[w95,w3,w4,w183,w35],[w50,w3,w4,w183,w35],[w48,w95,w3,w4,w35],[w48,w3,w103,w35],[w48,w50,w3,w4,w35],[w99,w3,w1,w19,w35],[w184,w3,w2,w19,w35],[w185,w4,w2,w19,w35],[w3,w4,w2,w186,w28],[w36,w3,w187,w19,w35],[w13,w36,w95,w19,w35],[w13,w124,w3,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_8 : LevelN true s5_T 4 s5_d_4_8 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 15 [5757273887705367537,220541085193138900,2127]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_9 : List (List Nat) := [[w13,w3,w19,w125,w35],[w30,w13,w3,w2,w28],[w30,w188,w3,w19,w35],[w59,w13,w3,w19,w78],[w30,w3,w187,w19,w35],[w83,w13,w3,w19,w35],[w30,w13,w3,w135,w35],[w30,w13,w189,w2,w35],[w13,w176,w3,w19,w35],[w13,w179,w3,w19,w35],[w13,w3,w19,w87,w35],[w36,w4,w190,w19,w28],[w11,w36,w4,w19,w28],[w36,w14,w4,w19,w28],[w74,w4,w191,w2,w19],[w36,w4,w55,w19,w28],[w36,w54,w100,w19,w35],[w36,w57,w4,w19,w28],[w36,w4,w58,w19,w28],[w59,w36,w4,w19,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_9 : LevelN true s5_T 4 s5_d_4_9 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 8 [17590851208563515074,6]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_10 : List (List Nat) := [[w36,w6,w4,w19,w28],[w36,w25,w4,w19,w28],[w63,w36,w4,w19,w28],[w36,w102,w4,w2,w28],[w30,w36,w4,w2,w28],[w36,w192,w2,w19,w28],[w193,w36,w2,w19,w28],[w36,w4,w19,w64,w28],[w65,w36,w4,w19,w28],[w36,w4,w68,w19,w28],[w69,w36,w4,w19,w28],[w36,w54,w25,w102,w35],[w36,w54,w103,w19,w35],[w124,w54,w4,w19,w35],[w36,w84,w4,w19,w35],[w36,w54,w4,w135,w35],[w36,w54,w194,w2,w35],[w36,w86,w103,w19,w35],[w124,w86,w4,w19,w35],[w36,w163,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_10 : LevelN true s5_T 4 s5_d_4_10 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 10 [5562507137366749551,5592182895]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_11 : List (List Nat) := [[w36,w4,w195,w19,w35],[w36,w49,w95,w19,w35],[w196,w36,w95,w19,w35],[w99,w36,w4,w19,w35],[w36,w103,w197,w19,w35],[w99,w36,w3,w19,w35],[w99,w36,w103,w19,w35],[w36,w4,w198,w19,w35],[w178,w36,w4,w19,w35],[w36,w92,w4,w19,w35],[w3,w4,w199,w19,w35],[w3,w41,w4,w19,w28],[w3,w41,w200,w19,w35],[w115,w3,w41,w102,w35],[w3,w41,w102,w125,w35],[w3,w102,w4,w125,w35],[w201,w3,w41,w19,w35],[w202,w3,w41,w19,w35],[w115,w3,w203,w4,w35],[w30,w11,w3,w4,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_11 : LevelN true s5_T 4 s5_d_4_11 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 10 [2805787376663352560,1327]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_12 : List (List Nat) := [[w3,w100,w145,w19,w35],[w30,w3,w4,w2,w28],[w146,w3,w100,w19,w35],[w146,w3,w103,w19,w35],[w204,w3,w4,w19,w35],[w146,w50,w4,w19,w35],[w146,w3,w4,w135,w35],[w3,w4,w55,w104,w28],[w3,w100,w4,w19,w28],[w30,w3,w4,w55,w28],[w105,w3,w4,w55,w35],[w30,w54,w3,w100,w35],[w3,w56,w4,w55,w35],[w205,w3,w4,w2,w28],[w105,w3,w4,w2,w28],[w14,w54,w4,w104,w28],[w30,w57,w3,w4,w28],[w3,w4,w2,w206,w28],[w3,w102,w4,w58,w28],[w30,w3,w4,w58,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_12 : LevelN true s5_T 4 s5_d_4_12 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 15 [4571982925237751788,140219614337693906,35154621295]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_13 : List (List Nat) := [[w30,w59,w3,w4,w28],[w207,w4,w2,w19,w28],[w208,w4,w2,w19,w28],[w60,w3,w4,w2,w28],[w50,w3,w4,w19,w28],[w3,w62,w4,w19,w28],[w3,w4,w209,w19,w28],[w3,w4,w104,w64,w28],[w3,w210,w2,w19,w28],[w3,w211,w2,w19,w28],[w212,w3,w4,w19,w28],[w3,w4,w213,w19,w28],[w30,w63,w3,w4,w28],[w14,w3,w102,w4,w28],[w3,w25,w102,w4,w28],[w3,w102,w4,w68,w28],[w88,w4,w2,w19,w28],[w30,w3,w4,w64,w28],[w30,w65,w3,w4,w28],[w66,w30,w3,w4,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_13 : LevelN true s5_T 4 s5_d_4_13 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 21 [17488255764893268271,2249820498312543016,17442989403142047989,139147]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_14 : List (List Nat) := [[w67,w30,w3,w4,w28],[w30,w14,w3,w4,w28],[w30,w3,w25,w4,w28],[w30,w3,w192,w2,w28],[w30,w193,w3,w2,w28],[w30,w3,w4,w68,w28],[w30,w69,w3,w4,w28],[w214,w4,w2,w19,w28],[w111,w4,w2,w19,w28],[w3,w103,w4,w19,w28],[w3,w4,w19,w215,w28],[w216,w3,w4,w19,w28],[w3,w72,w4,w19,w28],[w73,w3,w4,w2,w35],[w105,w74,w3,w4,w2],[w74,w3,w56,w4,w2],[w105,w3,w4,w64,w35],[w105,w14,w54,w4,w35],[w217,w105,w3,w4,w35],[w63,w105,w3,w4,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_14 : LevelN true s5_T 4 s5_d_4_14 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 21 [18027736635373975327,5572915435561946966,18243852564773910303,30317383045]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_15 : List (List Nat) := [[w59,w105,w3,w4,w35],[w212,w54,w4,w104,w35],[w14,w54,w113,w4,w35],[w50,w54,w4,w104,w35],[w54,w3,w4,w218,w35],[w65,w54,w113,w4,w35],[w54,w3,w4,w108,w35],[w3,w56,w4,w64,w35],[w30,w54,w3,w103,w35],[w67,w3,w56,w4,w35],[w30,w77,w3,w4,w35],[w59,w54,w3,w4,w78],[w79,w3,w4,w2,w35],[w83,w54,w3,w4,w35],[w30,w3,w84,w4,w35],[w30,w50,w54,w4,w35],[w54,w3,w4,w107,w35],[w179,w54,w4,w19,w35],[w50,w54,w4,w107,w35],[w3,w4,w219,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_15 : LevelN true s5_T 4 s5_d_4_15 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 16 [18315983486481397791,1126446707500457893,1520303027444]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_16 : List (List Nat) := [[w220,w54,w4,w2,w35],[w3,w114,w4,w64,w35],[w221,w95,w4,w104,w35],[w95,w113,w4,w19,w35],[w3,w222,w4,w19,w35],[w3,w62,w113,w19,w35],[w223,w3,w4,w2,w35],[w224,w3,w4,w19,w35],[w225,w3,w4,w19,w35],[w3,w116,w226,w19,w35],[w95,w200,w4,w19,w35],[w3,w200,w103,w19,w35],[w3,w4,w227,w19,w35],[w3,w62,w200,w19,w35],[w3,w200,w4,w135,w35],[w115,w86,w95,w4,w35],[w115,w95,w102,w4,w35],[w115,w3,w102,w116,w35],[w115,w86,w3,w116,w35],[w115,w228,w3,w4,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_16 : LevelN true s5_T 4 s5_d_4_16 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 15 [4579316465120901647,7419240246237176051]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_17 : List (List Nat) := [[w229,w105,w3,w4,w35],[w229,w115,w39,w3,w35],[w115,w3,w230,w4,w35],[w229,w3,w114,w4,w35],[w3,w231,w4,w2,w35],[w115,w39,w3,w64,w35],[w115,w63,w39,w3,w35],[w115,w232,w39,w3,w35],[w115,w59,w39,w3,w35],[w115,w163,w3,w4,w35],[w3,w114,w4,w233,w35],[w234,w3,w102,w4,w35],[w115,w3,w4,w235,w35],[w115,w3,w62,w102,w35],[w3,w236,w4,w19,w35],[w115,w3,w237,w4,w35],[w95,w3,w158,w19,w35],[w50,w3,w158,w19,w35],[w59,w3,w4,w19,w120],[w39,w212,w3,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_17 : LevelN true s5_T 4 s5_d_4_17 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 8 [4584931874299387789,124728308]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_18 : List (List Nat) := [[w39,w119,w2,w19,w35],[w39,w3,w149,w64,w35],[w39,w3,w2,w162,w35],[w39,w3,w103,w19,w35],[w238,w3,w4,w19,w35],[w39,w50,w4,w19,w35],[w39,w3,w62,w19,w35],[w59,w39,w3,w19,w120],[w239,w39,w3,w19,w35],[w39,w95,w3,w19,w35],[w238,w39,w3,w19,w35],[w39,w50,w3,w19,w35],[w39,w50,w19,w35],[w86,w119,w4,w64,w35],[w179,w86,w4,w19,w35],[w3,w4,w85,w19,w35],[w86,w3,w4,w87,w35],[w240,w2,w19,w164,w165],[w3,w241,w2,w139,w35],[w3,w242,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_18 : LevelN true s5_T 4 s5_d_4_18 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 23 [14194025530047853887,14722022863988322755,16571592640853660657,117791]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_19 : List (List Nat) := [[w3,w4,w2,w243,w35],[w3,w210,w2,w168,w35],[w119,w4,w2,w168,w35],[w244,w4,w245,w19,w35],[w95,w4,w245,w19,w35],[w3,w4,w246,w19,w35],[w201,w244,w4,w19,w35],[w201,w3,w116,w19,w35],[w201,w95,w4,w19,w35],[w247,w3,w4,w19,w35],[w201,w3,w62,w19,w35],[w201,w3,w4,w135,w35],[w3,w4,w248,w19,w35],[w3,w102,w4,w87,w35],[w3,w62,w102,w87,w35],[w59,w3,w4,w19,w123],[w119,w95,w4,w19,w35],[w249,w3,w4,w19,w35],[w50,w119,w4,w19,w35],[w59,w119,w4,w19,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_19 : LevelN true s5_T 4 s5_d_4_19 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 8 [22063679001072]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_20 : List (List Nat) := [[w80,w119,w4,w19,w35],[w249,w119,w4,w19,w35],[w88,w95,w4,w19,w35],[w88,w3,w103,w19,w35],[w89,w3,w4,w19,w35],[w88,w50,w4,w19,w35],[w88,w250,w4,w19,w35],[w88,w103,w19,w35],[w88,w89,w4,w19,w35],[w90,w3,w4,w19,w35],[w99,w3,w19,w149,w35],[w91,w3,w4,w19,w35],[w3,w251,w103,w19,w35],[w50,w251,w4,w19,w35],[w252,w3,w4,w19,w35],[w3,w253,w4,w19,w35],[w50,w254,w4,w19,w35],[w254,w3,w4,w135,w35],[w30,w99,w3,w19,w35],[w50,w3,w4,w19,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_20 : LevelN true s5_T 4 s5_d_4_20 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 23 [15005779707641797569,17311803918867303923,657265992694231797]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_21 : List (List Nat) := [[w3,w62,w4,w19,w78],[w255,w3,w4,w19,w35],[w30,w92,w3,w4,w35],[w95,w256,w4,w19,w35],[w50,w256,w4,w19,w35],[w3,w257,w4,w19,w35],[w202,w95,w4,w19,w35],[w258,w3,w4,w19,w35],[w202,w50,w4,w19,w35],[w202,w3,w62,w19,w35],[w3,w259,w4,w19,w35],[w221,w3,w4,w107,w35],[w260,w4,w2,w133,w35],[w261,w4,w2,w19,w35],[w262,w4,w2,w162,w35],[w3,w4,w2,w263,w35],[w95,w3,w4,w19,w93],[w49,w3,w177,w19,w35],[w3,w103,w4,w19,w93],[w50,w3,w4,w45,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_21 : LevelN true s5_T 4 s5_d_4_21 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 3 [124732657]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4_22 : List (List Nat) := [[w180,w50,w3,w4,w35],[w50,w3,w4,w264,w35],[w97,w50,w3,w4,w35],[w265,w3,w4,w107,w35],[w3,w266,w4,w19,w35],[w3,w62,w4,w45,w35],[w180,w3,w62,w4,w35],[w3,w62,w4,w98,w35],[w267,w3,w62,w4,w35],[w3,w122,w4,w87,w35],[w40,w62,w4,w19,w35],[w268,w62,w4,w19,w35],[w40,w3,w4,w19,w35],[w40,w4,w19,w35],[w269,w3,w4,w19,w35],[w270,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_22 : LevelN true s5_T 4 s5_d_4_22 := levelStep_fast (nl := 106) (nx := s5_x_3) (decHints s5_P 20 [9725645548226213711,1135454396348472305,807752825803]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_d_4 : List (List Nat) := ((((s5_d_4_0 ++ s5_d_4_1) ++ (s5_d_4_2 ++ (s5_d_4_3 ++ s5_d_4_4))) ++ ((s5_d_4_5 ++ (s5_d_4_6 ++ s5_d_4_7)) ++ (s5_d_4_8 ++ (s5_d_4_9 ++ s5_d_4_10)))) ++ (((s5_d_4_11 ++ (s5_d_4_12 ++ s5_d_4_13)) ++ (s5_d_4_14 ++ (s5_d_4_15 ++ s5_d_4_16))) ++ ((s5_d_4_17 ++ (s5_d_4_18 ++ s5_d_4_19)) ++ (s5_d_4_20 ++ (s5_d_4_21 ++ s5_d_4_22)))))
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s5_l_4_0 s5_l_4_1) (LevelN_append s5_l_4_2 (LevelN_append s5_l_4_3 s5_l_4_4))) (LevelN_append (LevelN_append s5_l_4_5 (LevelN_append s5_l_4_6 s5_l_4_7)) (LevelN_append s5_l_4_8 (LevelN_append s5_l_4_9 s5_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s5_l_4_11 (LevelN_append s5_l_4_12 s5_l_4_13)) (LevelN_append s5_l_4_14 (LevelN_append s5_l_4_15 s5_l_4_16))) (LevelN_append (LevelN_append s5_l_4_17 (LevelN_append s5_l_4_18 s5_l_4_19)) (LevelN_append s5_l_4_20 (LevelN_append s5_l_4_21 s5_l_4_22)))))
def s5_x_4 := toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4 : 456 = s5_d_4.length := by decide +kernel
def s5_d_5_0 : List (List Nat) := [[w63,w36,w0,w3,w19,w35],[w0,w3,w2,w19,w271,w35],[w0,w3,w2,w19,w35,w272],[w42,w36,w0,w3,w19,w35],[w36,w0,w54,w2,w19,w35],[w141,w36,w0,w2,w19,w35],[w36,w0,w3,w19,w64,w35],[w59,w36,w0,w3,w19,w35],[w0,w3,w41,w4,w19,w35],[w0,w3,w41,w19,w35],[w0,w3,w4,w19,w126,w35],[w42,w0,w3,w1,w19,w35],[w42,w0,w54,w4,w19,w35],[w42,w86,w0,w4,w19,w35],[w42,w0,w3,w19,w149,w35],[w30,w42,w0,w3,w19,w35],[w201,w0,w4,w2,w19,w35],[w146,w0,w3,w2,w19,w35],[w0,w3,w4,w2,w19,w43],[w273,w3,w4,w2,w17,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_0 : LevelN true s5_T 5 s5_d_5_0 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 71 [10101603905268095803,4252595219084671684,7164442720885935723,15932381932274463446,15112813333921612531,7727835284694446326,18289595545640170543,66853541618074771]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_1 : List (List Nat) := [[w3,w4,w2,w19,w35,w43],[w3,w4,w2,w19,w43],[w273,w3,w4,w2,w35,w165],[w0,w54,w4,w2,w17,w35],[w30,w0,w3,w2,w17,w35],[w0,w3,w4,w17,w64,w35],[w54,w3,w4,w2,w17,w35],[w3,w102,w4,w2,w17,w35],[w3,w4,w17,w64,w35],[w274,w3,w4,w2,w19,w35],[w0,w254,w4,w2,w19,w35],[w0,w3,w200,w2,w19,w35],[w275,w132,w3,w4,w2,w35],[w3,w4,w2,w19,w35,w276],[w277,w275,w3,w4,w2,w35],[w0,w39,w3,w2,w19,w35],[w132,w0,w54,w4,w2,w35],[w30,w132,w0,w3,w2,w35],[w132,w0,w3,w4,w64,w35],[w3,w4,w2,w19,w35,w278]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_1 : LevelN true s5_T 5 s5_d_5_1 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 73 [2460864434571323695,14119474810769648447,9156123220560824305,4702903302409240349,3423948277339315921,1548531436411175208,567914685999919]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_2 : List (List Nat) := [[w115,w132,w3,w4,w2,w35],[w30,w132,w3,w4,w2,w35],[w132,w3,w4,w64,w35],[w279,w3,w4,w2,w19,w46],[w141,w0,w4,w2,w19,w46],[w148,w0,w3,w2,w19,w46],[w59,w0,w3,w4,w19,w46],[w141,w3,w4,w2,w19,w46],[w148,w3,w4,w2,w19,w46],[w59,w3,w4,w19,w46],[w3,w4,w2,w19,w46,w165],[w0,w137,w4,w2,w19,w35],[w0,w3,w138,w2,w19,w35],[w0,w3,w4,w2,w133,w35],[w0,w3,w4,w2,w139,w35],[w279,w137,w4,w2,w19,w35],[w279,w3,w138,w2,w19,w35],[w279,w3,w4,w2,w133,w35],[w3,w4,w2,w133,w35],[w279,w3,w4,w2,w139,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_2 : LevelN true s5_T 5 s5_d_5_2 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 66 [14047327513201533490,2274588627753403378,3418020342610847731,1748564750417430013,17875032398479941183,9359317163255586786,10804677638713041906,109554]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_3 : List (List Nat) := [[w3,w4,w2,w139,w35],[w21,w0,w3,w2,w19,w35],[w21,w3,w2,w19,w35],[w141,w0,w1,w2,w19,w35],[w48,w0,w3,w2,w19,w35],[w48,w0,w3,w2,w35],[w280,w0,w3,w2,w19,w35],[w0,w3,w1,w19,w64,w35],[w59,w0,w3,w1,w19,w35],[w0,w3,w4,w19,w144,w35],[w11,w0,w54,w4,w19,w35],[w11,w86,w0,w4,w19,w35],[w11,w0,w3,w19,w149,w35],[w30,w11,w0,w3,w19,w35],[w0,w3,w4,w2,w19,w28],[w0,w54,w4,w2,w104,w35],[w86,w0,w54,w4,w2,w35],[w30,w0,w54,w3,w2,w35],[w54,w119,w4,w2,w19,w35],[w0,w54,w145,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_3 : LevelN true s5_T 5 s5_d_5_3 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 79 [17521323766263524031,17506400357075353511,9166334180541722959,18041206111327957819,6913855899685314340,10334981813076706237,4405421396023205648,4104466319460057787,4576006299159835261,4249156545]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_4 : List (List Nat) := [[w146,w0,w54,w2,w19,w35],[w0,w54,w4,w55,w19,w35],[w0,w54,w4,w2,w19,w28],[w0,w4,w2,w19,w35,w28],[w0,w4,w2,w19,w28],[w152,w0,w4,w2,w19,w35],[w74,w0,w54,w4,w2,w19],[w63,w0,w54,w4,w19,w35],[w0,w54,w102,w4,w2,w35],[w0,w54,w2,w19,w149,w35],[w30,w0,w54,w4,w2,w35],[w30,w0,w54,w2,w19,w35],[w30,w0,w54,w2,w35],[w0,w54,w2,w19,w35,w147],[w148,w0,w54,w2,w19,w35],[w0,w54,w4,w19,w64,w35],[w59,w0,w54,w4,w19,w35],[w0,w54,w4,w2,w35,w165],[w277,w0,w54,w4,w2,w35],[w281,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_4 : LevelN true s5_T 5 s5_d_5_4 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 102 [17383741687910977533,5729970224098529092,15619925065987998201,17929462511676892916,10320273764972367670,1104911634201014772,17373640498074321399,18018899417596829475,18023181365672017206,8014109837144497987,15131003778948355063,5552365836774784855,17951209551799056463,8057499725193744262,7563109143756643600,15130704217700366223,17223450191]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_5 : List (List Nat) := [[w115,w30,w0,w3,w2,w35],[w3,w4,w157,w2,w19,w35],[w86,w4,w157,w2,w19,w35],[w0,w4,w157,w2,w19,w35],[w86,w0,w158,w2,w19,w35],[w86,w0,w39,w2,w19,w35],[w86,w0,w4,w159,w19,w35],[w0,w4,w2,w19,w35,w282],[w283,w0,w4,w2,w19,w35],[w63,w86,w0,w4,w19,w35],[w86,w0,w2,w19,w149,w35],[w30,w86,w0,w2,w19,w35],[w86,w0,w2,w19,w35,w147],[w148,w86,w0,w2,w19,w35],[w86,w0,w4,w19,w64,w35],[w59,w86,w0,w4,w19,w35],[w141,w0,w4,w2,w19,w164],[w284,w0,w4,w2,w19,w35],[w0,w2,w19,w149,w35,w164],[w30,w0,w2,w19,w35,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_5 : LevelN true s5_T 5 s5_d_5_5 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 39 [13361999495397851091,13099833969889098737,16095823354442039121,18162770041482179296,10355731805247590312,12]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_6 : List (List Nat) := [[w0,w4,w2,w19,w164,w165],[w0,w4,w2,w166,w19,w35],[w141,w0,w241,w2,w19,w35],[w141,w0,w138,w2,w19,w35],[w0,w4,w2,w168,w19,w35],[w141,w0,w2,w19,w149,w35],[w141,w30,w0,w2,w19,w35],[w30,w63,w0,w3,w19,w35],[w0,w4,w245,w2,w19,w35],[w285,w0,w3,w2,w19,w35],[w88,w0,w2,w19,w35],[w0,w3,w19,w149,w64,w35],[w59,w0,w3,w19,w149,w35],[w286,w0,w3,w2,w19,w35],[w0,w251,w4,w2,w19,w35],[w30,w39,w3,w2,w19,w35],[w30,w0,w251,w2,w19,w35],[w30,w0,w254,w2,w19,w35],[w67,w30,w0,w3,w19,w35],[w0,w3,w2,w19,w35,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_6 : LevelN true s5_T 5 s5_d_5_6 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 52 [15850154769366608751,15490165935149401845,3698892586118918578,428756276985675407,720136105597277682,18077413523180617407,11517670310425009142,1]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_7 : List (List Nat) := [[w154,w0,w3,w2,w19,w35],[w30,w0,w3,w19,w64,w35],[w30,w59,w0,w3,w19,w35],[w30,w0,w3,w2,w35,w165],[w277,w30,w0,w3,w2,w35],[w287,w0,w3,w2,w19,w35],[w60,w0,w3,w2,w19,w35],[w0,w260,w4,w2,w19,w35],[w148,w0,w260,w2,w19,w35],[w148,w0,w137,w2,w19,w35],[w0,w3,w2,w19,w162,w35],[w49,w0,w3,w4,w19,w35],[w49,w3,w4,w19,w35],[w0,w95,w3,w4,w19,w35],[w0,w95,w4,w19,w35],[w0,w3,w103,w4,w19,w35],[w134,w0,w3,w4,w19,w35],[w134,w3,w4,w19,w35],[w0,w50,w3,w4,w19,w35],[w0,w50,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_7 : LevelN true s5_T 5 s5_d_5_7 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 126 [9163131030329958172,13812807922007252768,11517100085596894975,14945740972182408693,11637216758618416048,14919070160829518463,12472145681459380321,1220703243911234278,2242017581132222208,11522163668621850209,477314465320152674,10444894278983152591,135056258077842678,7570354169066213147,14920213389613829956,17303563198448615668,6848278278431573553,1634]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_8 : List (List Nat) := [[w0,w3,w62,w4,w19,w35],[w0,w3,w62,w19,w35],[w0,w3,w4,w19,w135,w35],[w288,w3,w4,w2,w19,w35],[w173,w3,w4,w2,w19,w35],[w0,w174,w4,w2,w19,w35],[w289,w0,w4,w2,w19,w35],[w155,w3,w4,w2,w19,w35],[w290,w3,w4,w2,w19,w35],[w0,w3,w156,w2,w19,w35],[w11,w3,w4,w183,w35],[w48,w11,w3,w4,w35],[w291,w3,w4,w2,w19,w35],[w3,w4,w1,w2,w19,w28],[w48,w54,w3,w4,w2,w35],[w3,w4,w191,w2,w19,w35],[w115,w3,w4,w183,w2,w35],[w141,w3,w4,w183,w2,w35],[w141,w48,w3,w4,w2,w35],[w3,w4,w2,w19,w35,w292]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_8 : LevelN true s5_T 5 s5_d_5_8 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 104 [2308751577425194758,17370910952562523906,2387048114632232824,9167634285751993841,1747392189729349696,17142089983080396559,3612567703708561924,12912219390775225195,1446182295626911814,3436880182073483260,145244323434995634]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_9 : List (List Nat) := [[w3,w4,w183,w64,w35],[w3,w4,w183,w2,w35,w165],[w3,w4,w183,w293,w35],[w3,w4,w183,w2,w35,w292],[w59,w3,w4,w183,w35],[w3,w4,w2,w19,w35,w294],[w48,w3,w4,w64,w35],[w277,w48,w3,w4,w2,w35],[w142,w48,w3,w4,w35],[w48,w3,w4,w2,w35,w294],[w48,w59,w3,w4,w35],[w95,w3,w4,w1,w19,w35],[w3,w103,w1,w19,w35],[w3,w4,w295,w19,w35],[w50,w3,w4,w1,w19,w35],[w3,w4,w143,w19,w35],[w3,w4,w1,w19,w135,w35],[w3,w194,w1,w2,w19,w35],[w3,w4,w296,w2,w19,w35],[w189,w4,w1,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_9 : LevelN true s5_T 5 s5_d_5_9 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 147 [212269838567951179,5040852563742819058,3395765934313579698,6895611718210301872,17388666528299503861,1268310074919439285,1263806226035184911,6851399248439276721,5894351965224236220,17608961452064243649,5425611293425029001,339091450704630961,17945449236153039646,6148345658107468608,4736081607801246176,12296662816]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_10 : List (List Nat) := [[w3,w4,w297,w2,w19,w35],[w54,w3,w4,w2,w186,w35],[w277,w3,w4,w2,w186,w35],[w298,w3,w4,w2,w19,w35],[w115,w3,w4,w299,w2,w35],[w3,w4,w2,w19,w35,w300],[w3,w4,w299,w2,w35,w165],[w141,w3,w4,w2,w19,w301],[w3,w4,w2,w19,w301,w165],[w13,w3,w2,w19,w271,w35],[w13,w3,w2,w19,w35,w272],[w13,w36,w3,w19,w64,w35],[w59,w13,w36,w3,w19,w35],[w13,w3,w41,w19,w35],[w13,w3,w4,w19,w144,w35],[w30,w11,w13,w3,w19,w35],[w13,w146,w3,w2,w19,w35],[w13,w3,w4,w2,w19,w28],[w30,w13,w54,w3,w2,w35],[w13,w3,w200,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_10 : LevelN true s5_T 5 s5_d_5_10 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 41 [4612882341290897668,16135550917681739050,17447145851044687905,18136682839193883165,158123482215113]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_11 : List (List Nat) := [[w115,w30,w13,w3,w2,w35],[w13,w39,w3,w2,w19,w35],[w13,w3,w138,w2,w19,w35],[w30,w302,w3,w2,w19,w35],[w67,w30,w13,w3,w19,w35],[w13,w3,w2,w19,w35,w78],[w154,w13,w3,w2,w19,w35],[w30,w13,w3,w19,w64,w35],[w30,w59,w13,w3,w19,w35],[w30,w13,w3,w2,w35,w165],[w277,w30,w13,w3,w2,w35],[w13,w3,w2,w19,w162,w35],[w3,w4,w187,w19,w35],[w13,w95,w3,w4,w19,w35],[w303,w3,w4,w19,w35],[w13,w50,w3,w4,w19,w35],[w13,w3,w62,w19,w35],[w13,w3,w4,w19,w135,w35],[w3,w4,w304,w2,w19,w35],[w305,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_11 : LevelN true s5_T 5 s5_d_5_11 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 73 [2158098548505293605,17735702351345065794,13021172434842108445,16089954807948844532,16097565600465462561,6071151392455457057,2356901726959941125,1303266386820067330,4612906621816937970]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_12 : List (List Nat) := [[w13,w306,w4,w2,w19,w35],[w13,w189,w4,w2,w19,w35],[w13,w3,w156,w2,w19,w35],[w36,w54,w4,w190,w19,w35],[w3,w4,w2,w19,w35,w307],[w3,w102,w4,w2,w271,w35],[w277,w3,w4,w2,w271,w35],[w308,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w35,w309],[w3,w4,w2,w19,w309],[w3,w4,w2,w19,w35,w310],[w30,w3,w311,w4,w2,w35],[w3,w311,w4,w2,w35,w165],[w148,w3,w4,w2,w19,w272],[w277,w3,w4,w2,w19,w272],[w11,w36,w54,w4,w19,w35],[w36,w3,w4,w2,w19,w28],[w36,w4,w191,w2,w19,w35],[w54,w4,w191,w2,w19,w35],[w36,w54,w4,w55,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_12 : LevelN true s5_T 5 s5_d_5_12 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 44 [19072257351429311,1231755492741879872,12887599658179757080,2440772464332896459,1313706548735]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_13 : List (List Nat) := [[w36,w54,w4,w2,w19,w28],[w36,w4,w2,w19,w35,w28],[w36,w4,w2,w19,w28],[w152,w36,w4,w2,w19,w35],[w36,w74,w54,w4,w2,w19],[w63,w36,w54,w4,w19,w35],[w36,w54,w102,w4,w2,w35],[w30,w36,w54,w4,w2,w35],[w36,w54,w4,w19,w64,w35],[w59,w36,w54,w4,w19,w35],[w36,w54,w4,w2,w35,w165],[w277,w36,w54,w4,w2,w35],[w36,w4,w2,w19,w35,w282],[w63,w36,w86,w4,w19,w35],[w36,w86,w4,w19,w64,w35],[w59,w36,w86,w4,w19,w35],[w36,w4,w2,w19,w164,w165],[w36,w4,w2,w166,w19,w35],[w36,w312,w4,w2,w19,w35],[w36,w4,w2,w168,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_13 : LevelN true s5_T 5 s5_d_5_13 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 50 [11471545617871811039,5989220301885470927,17884321280781857247,12660495937884361501,17518437615703105008,16076528997109128655,18231730143328425777,4746542153306026463,4746787352988622322,2158985498965646133,1359928786804596]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_14 : List (List Nat) := [[w201,w36,w4,w2,w19,w35],[w36,w254,w4,w2,w19,w35],[w36,w137,w4,w2,w19,w35],[w36,w3,w313,w4,w19,w35],[w3,w313,w4,w19,w35],[w36,w95,w3,w4,w19,w35],[w36,w95,w4,w19,w35],[w36,w3,w103,w4,w19,w35],[w36,w3,w103,w19,w35],[w36,w124,w3,w4,w19,w35],[w124,w3,w4,w19,w35],[w36,w50,w3,w4,w19,w35],[w36,w50,w4,w19,w35],[w36,w3,w62,w4,w19,w35],[w36,w3,w4,w19,w135,w35],[w3,w314,w4,w2,w19,w35],[w36,w174,w4,w2,w19,w35],[w36,w3,w194,w2,w19,w35],[w315,w3,w4,w2,w19,w35],[w54,w3,w41,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_14 : LevelN true s5_T 5 s5_d_5_14 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 106 [11024887301405715600,13349196979252472843,4746577375827202288,796657489779493275,4746702305698250761,4746542170497097213,7858500541057343126,4746514859910186001,12705181270908607986,1562579745942778064,1499771595318293010,3004835395685138911,2434445680114]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_15 : List (List Nat) := [[w115,w3,w41,w4,w19,w35],[w3,w41,w4,w19,w125,w35],[w3,w4,w19,w125,w35],[w316,w3,w4,w19,w35],[w317,w3,w41,w4,w19,w35],[w3,w41,w102,w4,w19,w35],[w3,w41,w102,w19,w35],[w30,w3,w41,w4,w19,w35],[w221,w3,w41,w19,w35],[w54,w3,w4,w144,w35],[w115,w3,w4,w144,w35],[w3,w203,w4,w19,w35],[w11,w146,w3,w4,w19,w35],[w11,w3,w4,w19,w28],[w30,w11,w54,w3,w4,w35],[w11,w3,w113,w4,w19,w35],[w11,w3,w200,w4,w19,w35],[w115,w11,w3,w102,w4,w35],[w11,w3,w158,w19,w35],[w11,w39,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_15 : LevelN true s5_T 5 s5_d_5_15 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 151 [13102483236076874516,1234513157786628406,1157733319124786611,77146408808997120,17366478426637271057,387073524589823261,1336199239955316994,2166830767645073696,1153505487334470114,5899475559308926449,17490619414001615131,3287599135076795677,3676023965060190687,2864946816554496251,14214947683836523]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_16 : List (List Nat) := [[w11,w39,w3,w19,w35],[w3,w4,w318,w19,w35],[w11,w201,w3,w4,w19,w35],[w3,w4,w319,w19,w35],[w11,w119,w3,w4,w19,w35],[w11,w119,w4,w19,w35],[w11,w88,w4,w19,w35],[w11,w254,w3,w4,w19,w35],[w320,w3,w4,w19,w35],[w11,w202,w3,w4,w19,w35],[w115,w3,w4,w2,w19,w28],[w54,w200,w4,w2,w19,w35],[w3,w4,w145,w55,w19,w35],[w3,w4,w145,w2,w19,w28],[w74,w3,w4,w145,w2,w19],[w146,w3,w4,w55,w19,w35],[w146,w3,w4,w2,w19,w28],[w146,w74,w3,w4,w2,w19],[w321,w146,w3,w4,w19,w35],[w3,w4,w2,w19,w35,w322]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_16 : LevelN true s5_T 5 s5_d_5_16 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 100 [2532222702759064114,4703644313869102593,1748549218485538817,1635230074351456619,16088230351607345937,15840600185675430481,1090639999498735392,13496578830618246088,5165418676304707826,0]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_17 : List (List Nat) := [[w151,w3,w4,w2,w19,w35],[w63,w146,w3,w4,w19,w35],[w146,w3,w4,w19,w64,w35],[w59,w146,w3,w4,w19,w35],[w146,w3,w4,w2,w35,w165],[w277,w146,w3,w4,w2,w35],[w3,w4,w55,w19,w28],[w54,w3,w4,w55,w104,w35],[w54,w3,w100,w4,w19,w35],[w30,w54,w3,w4,w55,w35],[w39,w54,w3,w4,w2,w35],[w39,w54,w3,w2,w35],[w54,w3,w4,w2,w35,w282],[w54,w3,w4,w2,w28,w165],[w54,w3,w4,w2,w104,w28],[w30,w54,w3,w4,w2,w28],[w3,w4,w2,w19,w28,w164],[w141,w3,w4,w2,w19,w28],[w3,w102,w4,w2,w35,w28],[w30,w3,w4,w2,w35,w28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_17 : LevelN true s5_T 5 s5_d_5_17 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 82 [7052355961838846016,7273317117093879281,16079084180758082015,12878925381380482401,2368689023538552610,7052490769904389563,7052503004644237061,9044949849646439929,3616920680722321971,16088579680048710322,16097586846625561441,7052561299334823265,8205375242724564814,1514992]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_18 : List (List Nat) := [[w3,w4,w2,w19,w28,w147],[w148,w3,w4,w2,w19,w28],[w3,w192,w4,w2,w19,w35],[w59,w3,w4,w19,w28],[w3,w4,w2,w19,w28,w165],[w3,w4,w2,w19,w104,w28],[w174,w3,w4,w2,w19,w28],[w323,w3,w4,w2,w19,w28],[w63,w3,w4,w19,w28],[w3,w102,w4,w2,w28],[w3,w4,w2,w19,w149,w28],[w30,w3,w4,w2,w19,w28],[w30,w3,w4,w2,w28],[w3,w192,w4,w2,w19,w28],[w3,w4,w2,w19,w28,w150],[w151,w3,w4,w2,w19,w28],[w193,w3,w4,w2,w19,w28],[w3,w4,w19,w64,w28],[w69,w3,w4,w19,w28],[w3,w324,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_18 : LevelN true s5_T 5 s5_d_5_18 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 145 [7345982018708763679,3075714471209122594,11480228993591028655,13078219889388412719,3058471462096780075,13486998712460894139,8295052444423811618,16653739890173659890,2158058879452712738,13481558406518469128,2890733038339850482,9358277844152844767,2161674653570954741,9358415283179610003,16111660620085971703,3150885726235523713,11167943971705487839,17488761286951903931,18100493717649676317,13485324344303261725,12836077103279628066,17440503957985287970,3593686666690304285,1266802479]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_19 : List (List Nat) := [[w152,w30,w3,w4,w2,w35],[w74,w54,w3,w4,w2,w104],[w30,w74,w54,w3,w4,w2],[w105,w3,w4,w2,w19,w35],[w54,w3,w4,w104,w64,w35],[w105,w54,w3,w4,w2,w35],[w105,w3,w4,w2,w35],[w63,w54,w3,w4,w104,w35],[w54,w3,w113,w4,w2,w35],[w59,w54,w3,w4,w104,w35],[w325,w54,w3,w4,w2,w35],[w105,w4,w2,w19,w35],[w54,w113,w4,w2,w19,w35],[w54,w3,w4,w2,w164,w165],[w54,w3,w4,w2,w206,w35],[w212,w54,w3,w4,w19,w35],[w30,w63,w54,w3,w4,w35],[w54,w3,w4,w2,w35,w326],[w153,w3,w4,w2,w19,w35],[w88,w54,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_19 : LevelN true s5_T 5 s5_d_5_19 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 74 [4115718448677556703,2245061220954284255,6421556207780200521,3990716879505061247,3932169386080297439,16084766456976740831,16084766458954774929,11033253465087540113,17372654357773946354,641232976754043165,10511132639022882289,11596841720449003962,15526711390913]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_20 : List (List Nat) := [[w3,w56,w4,w2,w19,w35],[w30,w54,w3,w4,w64,w35],[w30,w3,w56,w4,w2,w35],[w54,w3,w56,w4,w2,w35],[w67,w30,w54,w3,w4,w35],[w54,w3,w4,w2,w35,w78],[w154,w54,w3,w4,w2,w35],[w30,w59,w54,w3,w4,w35],[w327,w3,w4,w2,w19,w35],[w54,w207,w4,w2,w19,w35],[w208,w54,w4,w2,w19,w35],[w60,w54,w3,w4,w2,w35],[w328,w3,w4,w2,w19,w35],[w54,w3,w103,w4,w19,w35],[w3,w84,w4,w19,w35],[w50,w54,w3,w4,w19,w35],[w50,w54,w4,w19,w35],[w54,w3,w62,w4,w19,w35],[w54,w3,w4,w135,w35],[w205,w54,w3,w4,w2,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_20 : LevelN true s5_T 5 s5_d_5_20 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 125 [11664052683614077937,11664282332007243248,17623112652718305042,3034860652953727571,11664107667058950623,16098712790979190260,2159654002522715297,17991751804065091351,16090024119462874981,3291879474619871329,99606009300871409,2157514088301994560,17298361517368586138,2454947909815361368,11664076890349658591,2456183617661903544,2783751755300539311,17294420850365035025,2159091051075383176,166]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_21 : List (List Nat) := [[w54,w3,w194,w4,w2,w35],[w54,w306,w4,w2,w35],[w54,w3,w156,w4,w2,w35],[w115,w3,w113,w4,w2,w35],[w325,w115,w3,w4,w2,w35],[w86,w113,w4,w2,w19,w35],[w212,w3,w4,w19,w104,w35],[w63,w3,w113,w4,w19,w35],[w329,w3,w4,w2,w19,w35],[w3,w114,w4,w2,w19,w35],[w221,w3,w4,w104,w64,w35],[w330,w3,w113,w4,w19,w35],[w331,w3,w113,w4,w19,w35],[w3,w4,w2,w19,w35,w332],[w333,w3,w4,w2,w19,w35],[w3,w113,w2,w19,w35,w147],[w148,w3,w113,w2,w19,w35],[w3,w113,w4,w19,w64,w35],[w59,w3,w113,w4,w19,w35],[w330,w334,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_21 : LevelN true s5_T 5 s5_d_5_21 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 49 [4441076028095676895,12186162905462547235,16869919750384518208,145386790668181983,2157225050625667092,551948508955]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_22 : List (List Nat) := [[w325,w3,w4,w2,w19,w147],[w3,w4,w2,w19,w335,w35],[w137,w4,w2,w19,w104,w35],[w3,w4,w2,w336,w104,w35],[w3,w4,w2,w19,w337,w35],[w95,w3,w4,w19,w104,w35],[w95,w4,w19,w104,w35],[w3,w103,w4,w19,w104,w35],[w50,w3,w4,w19,w104,w35],[w3,w62,w4,w19,w104,w35],[w3,w4,w218,w19,w35],[w3,w338,w4,w2,w19,w35],[w3,w339,w4,w2,w19,w35],[w229,w3,w4,w226,w19,w35],[w229,w3,w200,w4,w19,w35],[w86,w200,w4,w2,w19,w35],[w3,w200,w4,w340,w19,w35],[w3,w4,w2,w19,w35,w341],[w342,w3,w4,w2,w19,w35],[w63,w3,w200,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_22 : LevelN true s5_T 5 s5_d_5_22 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 69 [12830177013434019905,18420249215594794481,17348335370749676317,12816983284992002845,16068934394367909361,4904720924832505233,2157538042388218884,4620764811701853051,2052]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_23 : List (List Nat) := [[w3,w200,w4,w19,w64,w35],[w59,w3,w200,w4,w19,w35],[w3,w200,w4,w2,w35,w165],[w277,w3,w200,w4,w2,w35],[w115,w95,w3,w4,w19,w35],[w115,w95,w4,w19,w35],[w115,w3,w116,w4,w19,w35],[w115,w3,w116,w19,w35],[w229,w115,w86,w3,w4,w35],[w229,w115,w3,w102,w4,w35],[w141,w3,w4,w2,w19,w343],[w3,w102,w4,w2,w35,w343],[w30,w3,w4,w2,w35,w343],[w3,w344,w4,w2,w19,w35],[w3,w211,w4,w2,w19,w35],[w3,w211,w2,w19,w35],[w323,w3,w4,w2,w19,w164],[w323,w3,w102,w4,w2,w35],[w115,w3,w158,w2,w19,w35],[w115,w39,w3,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_23 : LevelN true s5_T 5 s5_d_5_23 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 95 [2159671596083032543,579752551253930139,1157054641900555760,16134973690475950559,1635333404988874161,12816982932688072989,2157523381821447446,13969984701643747835,16076757753843935984,2158281813638640321,1736142072731262955,2865798021576659224,14698803747]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_24 : List (List Nat) := [[w115,w86,w3,w4,w64,w35],[w115,w105,w3,w4,w2,w35],[w115,w39,w3,w4,w2,w35],[w115,w39,w3,w2,w35],[w115,w3,w4,w2,w35,w282],[w115,w63,w86,w3,w4,w35],[w115,w59,w86,w3,w4,w35],[w115,w3,w4,w2,w164,w165],[w115,w3,w4,w2,w168,w35],[w115,w212,w3,w4,w19,w35],[w115,w63,w3,w102,w4,w35],[w115,w3,w102,w4,w64,w35],[w115,w3,w114,w4,w2,w35],[w3,w102,w114,w4,w2,w35],[w115,w3,w102,w4,w233,w35],[w115,w3,w4,w2,w35,w326],[w345,w115,w3,w4,w2,w35],[w115,w59,w3,w102,w4,w35],[w115,w3,w4,w2,w35,w78],[w3,w4,w2,w19,w346,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_24 : LevelN true s5_T 5 s5_d_5_24 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 41 [16086487797907952095,13969939715464311233,17996910997037768498,16111942091841440029,1950079188394179265,17636623747953631711,17526635341969079325,288771464683970554]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_25 : List (List Nat) := [[w115,w3,w4,w2,w347,w35],[w348,w3,w4,w2,w19,w35],[w115,w260,w4,w2,w19,w35],[w115,w137,w4,w2,w19,w35],[w115,w3,w103,w4,w19,w35],[w234,w3,w4,w19,w35],[w115,w50,w3,w4,w19,w35],[w115,w3,w62,w4,w19,w35],[w115,w3,w4,w135,w35],[w115,w3,w194,w4,w2,w35],[w115,w349,w3,w4,w2,w35],[w115,w3,w156,w4,w2,w35],[w39,w3,w158,w2,w19,w35],[w3,w4,w158,w159,w19,w35],[w3,w158,w159,w19,w35],[w3,w158,w2,w19,w35,w282],[w141,w3,w158,w2,w19,w35],[w3,w158,w19,w64,w35],[w59,w3,w158,w19,w35],[w3,w158,w2,w19,w35,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_25 : LevelN true s5_T 5 s5_d_5_25 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 94 [1264137057190682884,18082256248807481106,16076357392548306961,1233436206525718209,8008300071929041375,8946334237837763353,17632920485580911138,2837029579814908427,17678812314929536498,162933]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_26 : List (List Nat) := [[w39,w3,w4,w159,w19,w35],[w39,w3,w159,w19,w35],[w39,w3,w2,w19,w35,w282],[w232,w39,w3,w4,w19,w35],[w3,w4,w2,w19,w35,w120],[w350,w3,w4,w2,w19,w35],[w63,w39,w3,w4,w19,w35],[w63,w39,w3,w19,w35],[w39,w3,w2,w19,w149,w35],[w39,w3,w2,w19,w35,w147],[w148,w39,w3,w2,w19,w35],[w39,w3,w4,w19,w64,w35],[w59,w39,w3,w4,w19,w35],[w232,w39,w3,w19,w35],[w39,w3,w2,w19,w35,w120],[w350,w39,w3,w2,w19,w35],[w141,w39,w3,w2,w19,w35],[w39,w3,w19,w64,w35],[w59,w39,w3,w19,w35],[w39,w3,w2,w19,w35,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_26 : LevelN true s5_T 5 s5_d_5_26 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 118 [3610798599977509636,4621819408872842050,2027223266080539683,15122865249247305202,17449146037817193014,183836086842028085,16122075169179956863,13988828183578936273,3612956854692470561,2158966806548042207,17780738144667038317,16078444550982659357,2170155448364314577,2157818838760145442,2301084]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_27 : List (List Nat) := [[w3,w351,w4,w2,w19,w35],[w3,w352,w4,w2,w19,w35],[w3,w352,w2,w19,w35],[w86,w212,w3,w4,w19,w35],[w86,w119,w4,w2,w19,w35],[w86,w3,w4,w149,w64,w35],[w3,w353,w4,w2,w19,w35],[w86,w207,w4,w2,w19,w35],[w161,w3,w4,w2,w19,w35],[w86,w3,w4,w2,w162,w35],[w86,w95,w3,w4,w19,w35],[w86,w3,w103,w4,w19,w35],[w163,w3,w4,w19,w35],[w86,w50,w3,w4,w19,w35],[w86,w50,w4,w19,w35],[w86,w3,w62,w4,w19,w35],[w3,w4,w2,w19,w206,w164],[w3,w4,w2,w19,w164,w326],[w354,w3,w4,w2,w19,w35],[w3,w102,w4,w2,w164,w165]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_27 : LevelN true s5_T 5 s5_d_5_27 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 94 [2027221480514978820,6709788731415736082,11664161535309242241,2667296199230341360,11664179127495221056,12676821445952972533,2159706778293892286,10323376692281752676,2157694941109951994,2157824628425350957,16137787256724381613,16093190291941561313,4782292820603239377,512]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_28 : List (List Nat) := [[w355,w3,w102,w4,w2,w35],[w119,w4,w2,w19,w35,w164],[w3,w356,w2,w19,w149,w35],[w3,w4,w2,w19,w357,w35],[w3,w4,w2,w19,w358,w35],[w30,w3,w356,w2,w19,w35],[w30,w3,w4,w2,w164,w165],[w30,w3,w4,w2,w166,w35],[w202,w4,w2,w19,w35,w164],[w3,w4,w2,w19,w359,w164],[w3,w4,w360,w2,w19,w35],[w174,w3,w4,w2,w19,w164],[w174,w4,w2,w19,w164,w165],[w289,w4,w2,w19,w164,w165],[w3,w4,w2,w166,w164,w165],[w355,w3,w4,w2,w164,w165],[w361,w3,w4,w2,w19,w35],[w3,w362,w4,w2,w19,w35],[w141,w3,w4,w2,w133,w35],[w141,w3,w4,w2,w139,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_28 : LevelN true s5_T 5 s5_d_5_28 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 34 [9294144311463777048,2157986940098509967,2159502684548287342,46156832638]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_29 : List (List Nat) := [[w279,w3,w241,w2,w19,w35],[w141,w3,w363,w4,w2,w35],[w141,w167,w3,w4,w2,w35],[w364,w3,w138,w2,w19,w35],[w3,w102,w138,w2,w19,w35],[w221,w3,w138,w2,w19,w35],[w152,w3,w4,w2,w206,w35],[w221,w3,w4,w2,w206,w35],[w3,w365,w4,w2,w19,w35],[w141,w3,w210,w2,w19,w35],[w141,w3,w211,w2,w19,w35],[w323,w3,w4,w2,w168,w35],[w366,w3,w4,w2,w19,w35],[w3,w4,w2,w168,w149,w35],[w3,w367,w4,w2,w19,w35],[w368,w3,w4,w2,w19,w35],[w369,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w169,w35],[w141,w119,w4,w2,w19,w35],[w141,w88,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_29 : LevelN true s5_T 5 s5_d_5_29 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 49 [17875264650748682719,2160005844612276187,2157647619483099110,332736385840546222,4623259460136060658,9295502030908964882,11840396785]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_30 : List (List Nat) := [[w370,w3,w4,w2,w19,w35],[w371,w3,w4,w2,w19,w35],[w141,w3,w4,w2,w19,w78],[w372,w3,w4,w2,w19,w35],[w373,w3,w4,w2,w19,w35],[w141,w256,w4,w2,w19,w35],[w141,w202,w4,w2,w19,w35],[w3,w4,w19,w108,w35],[w374,w3,w4,w19,w35],[w63,w3,w4,w245,w19,w35],[w63,w201,w3,w4,w19,w35],[w63,w3,w251,w4,w19,w35],[w63,w254,w3,w4,w19,w35],[w3,w4,w245,w233,w19,w35],[w375,w3,w4,w2,w19,w35],[w3,w4,w245,w19,w64,w35],[w59,w3,w4,w245,w19,w35],[w30,w201,w3,w2,w19,w35],[w201,w3,w4,w233,w19,w35],[w376,w201,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_30 : LevelN true s5_T 5 s5_d_5_30 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 71 [2594426152253915396,16216366113820843504,1954009955699788465,13860956347328237851,2450183467771605285,16275728657146830656,18311061032219460142,61919]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_31 : List (List Nat) := [[w3,w4,w2,w19,w35,w377],[w201,w3,w2,w19,w149,w35],[w201,w3,w4,w19,w64,w35],[w59,w201,w3,w4,w19,w35],[w201,w3,w4,w2,w35,w165],[w277,w201,w3,w4,w2,w35],[w244,w3,w102,w4,w19,w35],[w378,w3,w4,w2,w19,w35],[w148,w3,w4,w2,w19,w326],[w262,w4,w2,w19,w35],[w379,w3,w4,w2,w19,w35],[w379,w4,w2,w19,w35],[w380,w3,w2,w19,w35],[w3,w102,w4,w2,w162,w35],[w95,w3,w102,w4,w19,w35],[w50,w3,w102,w4,w19,w35],[w3,w4,w235,w19,w35],[w3,w62,w102,w4,w19,w35],[w3,w62,w102,w19,w35],[w3,w102,w4,w135,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_31 : LevelN true s5_T 5 s5_d_5_31 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 106 [17302581212208820290,17316092025835040541,18311069707001708663,298119534896955908,9160928019101984639,3521809514411595815,15789041889776115192,2175149761944220127,4612017804099645919,4548057441306013956,9159741169203944946,5700978959886459409,18692269275890]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_32 : List (List Nat) := [[w174,w3,w102,w4,w2,w35],[w381,w3,w102,w4,w2,w35],[w189,w3,w102,w4,w2,w35],[w382,w119,w3,w4,w19,w35],[w3,w4,w2,w19,w35,w123],[w119,w3,w4,w19,w64,w35],[w59,w119,w3,w4,w19,w35],[w382,w119,w4,w19,w35],[w119,w4,w2,w19,w35,w123],[w369,w119,w4,w2,w19,w35],[w119,w4,w19,w64,w35],[w59,w119,w4,w19,w35],[w277,w119,w4,w2,w19,w35],[w3,w4,w2,w19,w35,w170],[w88,w3,w4,w19,w64,w35],[w59,w88,w3,w4,w19,w35],[w88,w4,w383,w19,w35],[w88,w4,w2,w19,w35,w170],[w88,w4,w19,w64,w35],[w59,w88,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_32 : LevelN true s5_T 5 s5_d_5_32 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 117 [986574806100050962,2157252748132621809,9297947373992800687,14924350185194722993,3323077898917740824,13555294680133792223,13551635976385663420,16788232012833812959,2301867145064095809,206901769558557407,1231366351586615074,16077726747336806163,2246755266669622018,1230909109221581310,390444]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_33 : List (List Nat) := [[w277,w88,w4,w2,w19,w35],[w95,w3,w4,w19,w149,w35],[w3,w103,w19,w149,w35],[w50,w3,w4,w19,w149,w35],[w3,w4,w171,w19,w35],[w384,w3,w4,w2,w19,w35],[w67,w3,w251,w4,w19,w35],[w385,w3,w4,w2,w19,w35],[w3,w251,w4,w19,w64,w35],[w59,w3,w251,w4,w19,w35],[w67,w254,w3,w4,w19,w35],[w254,w3,w4,w386,w19,w35],[w3,w4,w2,w19,w35,w387],[w254,w3,w4,w19,w64,w35],[w59,w254,w3,w4,w19,w35],[w254,w3,w4,w2,w35,w165],[w277,w254,w3,w4,w2,w35],[w30,w172,w3,w4,w19,w35],[w30,w3,w103,w4,w19,w35],[w30,w3,w103,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_33 : LevelN true s5_T 5 s5_d_5_33 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 101 [207124975551902401,18442767823554078454,17365930676637064981,16074685502658330669,13771427803409808113,121348657024991967,207131430424338768,17943149115296973097,307109747485614125,16127440777653384128,17794193891579137538,1153361506636730433,1286621031375378353,504139]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_34 : List (List Nat) := [[w388,w3,w4,w2,w19,w35],[w148,w3,w4,w2,w19,w78],[w59,w3,w4,w19,w78],[w389,w3,w4,w2,w19,w35],[w30,w202,w3,w2,w19,w35],[w30,w3,w4,w2,w336,w35],[w30,w95,w3,w4,w19,w35],[w83,w3,w4,w19,w35],[w30,w50,w3,w4,w19,w35],[w30,w3,w62,w4,w19,w35],[w30,w3,w4,w135,w35],[w30,w174,w3,w4,w2,w35],[w30,w390,w3,w4,w2,w35],[w30,w189,w3,w4,w2,w35],[w391,w3,w4,w2,w19,w35],[w3,w256,w4,w19,w64,w35],[w59,w3,w256,w4,w19,w35],[w392,w202,w3,w4,w19,w35],[w3,w4,w2,w19,w35,w393],[w202,w3,w4,w19,w64,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_34 : LevelN true s5_T 5 s5_d_5_34 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 93 [1359823285727269124,2158387363514421521,1341981502843404618,17600370882543431153,17501386303854468871,1153253544281743405,1237911561022861919,76561339160326416,1230347874103849887,1359876290280128757,3310234983872007668,6854560348356408417,118677251]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_35 : List (List Nat) := [[w59,w202,w3,w4,w19,w35],[w394,w3,w4,w2,w19,w35],[w221,w95,w3,w4,w19,w35],[w395,w3,w4,w19,w35],[w221,w50,w3,w4,w19,w35],[w221,w3,w62,w19,w35],[w396,w3,w4,w2,w19,w35],[w397,w3,w4,w2,w19,w35],[w148,w3,w4,w2,w133,w35],[w148,w3,w4,w2,w139,w35],[w279,w260,w4,w2,w19,w35],[w148,w175,w3,w4,w2,w35],[w148,w398,w3,w4,w2,w35],[w175,w3,w4,w2,w35],[w398,w3,w4,w2,w35],[w399,w137,w4,w2,w19,w35],[w148,w262,w4,w2,w19,w35],[w148,w379,w4,w2,w19,w35],[w345,w3,w4,w2,w162,w35],[w400,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_35 : LevelN true s5_T 5 s5_d_5_35 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 88 [11614212873512889840,4696677579037209092,3310983682772636383,16118715072234250369,3312699751256684562,1225016557758706369,2890800586283827204,17522682477933361855,3617333829720731405,3310569594345820722,16102605276680499937,2253174239788818]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_36 : List (List Nat) := [[w154,w3,w4,w2,w336,w35],[w401,w3,w4,w2,w19,w35],[w49,w95,w3,w4,w19,w35],[w95,w3,w4,w177,w19,w35],[w196,w95,w3,w4,w19,w35],[w176,w95,w3,w4,w19,w35],[w176,w3,w4,w19,w35],[w49,w3,w103,w4,w19,w35],[w3,w103,w4,w197,w19,w35],[w99,w3,w103,w4,w19,w35],[w99,w3,w4,w19,w35],[w402,w3,w103,w4,w19,w35],[w134,w50,w3,w4,w19,w35],[w50,w3,w4,w181,w19,w35],[w403,w50,w3,w4,w19,w35],[w179,w50,w3,w4,w19,w35],[w179,w3,w4,w19,w35],[w265,w50,w3,w4,w19,w35],[w50,w3,w4,w19,w107,w35],[w3,w4,w19,w107,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_36 : LevelN true s5_T 5 s5_d_5_36 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 131 [16078411120536199903,17559297393061462306,15303108663883407917,3238791341506688619,2157451820709084928,225988959677901202,14792918203451175295,11458872641567846411,16116683904283377834,3312119211045551681,3311309969988643568,562898222671937362,12710972540028379035,78311547605039097,16116727176646053104,16105485729113641953,11105298387939825698,16123218654341955857,2870876450]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_37 : List (List Nat) := [[w234,w50,w3,w4,w19,w35],[w404,w50,w3,w4,w19,w35],[w134,w3,w62,w4,w19,w35],[w3,w62,w4,w182,w19,w35],[w178,w3,w62,w4,w19,w35],[w178,w3,w4,w19,w35],[w405,w3,w62,w4,w19,w35],[w3,w122,w62,w4,w19,w35],[w3,w62,w4,w19,w87,w35],[w3,w4,w19,w87,w35],[w83,w3,w62,w4,w19,w35],[w406,w3,w62,w4,w19,w35],[w92,w3,w4,w19,w35],[w3,w237,w4,w19,w35],[w407,w3,w4,w2,w19,w35],[w3,w408,w2,w19,w35,w165],[w240,w3,w2,w19,w35,w165],[w240,w3,w4,w2,w19,w35],[w240,w3,w2,w19,w35],[w409,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_37 : LevelN true s5_T 5 s5_d_5_37 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 127 [2512905435433009426,18016306846615261947,16095014102641918509,4391010805024092433,2512975804042208687,17428682218066357759,16275757410639737351,16073667225287077365,342802437042673393,2383002410236960544,16117521195271926495,3665687185662743121,4616504082957459236,14059233211727165279,2031998856926605377,275175817998]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5_38 : List (List Nat) := [[w3,w306,w4,w2,w19,w165],[w220,w3,w4,w2,w19,w35],[w410,w3,w4,w2,w19,w35],[w277,w411,w4,w2,w19,w35],[w277,w412,w4,w2,w19,w35],[w413,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5_38 : LevelN true s5_T 5 s5_d_5_38 := levelStep_fast (nl := 456) (nx := s5_x_4) (decHints s5_P 17 [13564892250894510768,1141427255884827]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_d_5 : List (List Nat) := (((((s5_d_5_0 ++ s5_d_5_1) ++ (s5_d_5_2 ++ s5_d_5_3)) ++ ((s5_d_5_4 ++ s5_d_5_5) ++ (s5_d_5_6 ++ (s5_d_5_7 ++ s5_d_5_8)))) ++ (((s5_d_5_9 ++ s5_d_5_10) ++ (s5_d_5_11 ++ (s5_d_5_12 ++ s5_d_5_13))) ++ ((s5_d_5_14 ++ s5_d_5_15) ++ (s5_d_5_16 ++ (s5_d_5_17 ++ s5_d_5_18))))) ++ ((((s5_d_5_19 ++ s5_d_5_20) ++ (s5_d_5_21 ++ (s5_d_5_22 ++ s5_d_5_23))) ++ ((s5_d_5_24 ++ s5_d_5_25) ++ (s5_d_5_26 ++ (s5_d_5_27 ++ s5_d_5_28)))) ++ (((s5_d_5_29 ++ s5_d_5_30) ++ (s5_d_5_31 ++ (s5_d_5_32 ++ s5_d_5_33))) ++ ((s5_d_5_34 ++ s5_d_5_35) ++ (s5_d_5_36 ++ (s5_d_5_37 ++ s5_d_5_38))))))
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s5_l_5_0 s5_l_5_1) (LevelN_append s5_l_5_2 s5_l_5_3)) (LevelN_append (LevelN_append s5_l_5_4 s5_l_5_5) (LevelN_append s5_l_5_6 (LevelN_append s5_l_5_7 s5_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s5_l_5_9 s5_l_5_10) (LevelN_append s5_l_5_11 (LevelN_append s5_l_5_12 s5_l_5_13))) (LevelN_append (LevelN_append s5_l_5_14 s5_l_5_15) (LevelN_append s5_l_5_16 (LevelN_append s5_l_5_17 s5_l_5_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s5_l_5_19 s5_l_5_20) (LevelN_append s5_l_5_21 (LevelN_append s5_l_5_22 s5_l_5_23))) (LevelN_append (LevelN_append s5_l_5_24 s5_l_5_25) (LevelN_append s5_l_5_26 (LevelN_append s5_l_5_27 s5_l_5_28)))) (LevelN_append (LevelN_append (LevelN_append s5_l_5_29 s5_l_5_30) (LevelN_append s5_l_5_31 (LevelN_append s5_l_5_32 s5_l_5_33))) (LevelN_append (LevelN_append s5_l_5_34 s5_l_5_35) (LevelN_append s5_l_5_36 (LevelN_append s5_l_5_37 s5_l_5_38))))))
def s5_x_5 := toC16 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5 : 766 = s5_d_5.length := by decide +kernel
def s5_d_6_0 : List (List Nat) := [[w36,w0,w3,w4,w2,w19,w35],[w36,w0,w3,w2,w19,w35],[w42,w0,w3,w4,w19,w35],[w273,w0,w3,w4,w2,w19,w35],[w273,w3,w4,w2,w19,w35],[w0,w3,w4,w2,w19,w17,w35],[w3,w4,w2,w19,w17,w35],[w275,w0,w3,w4,w2,w19,w35],[w275,w3,w4,w2,w19,w35],[w132,w0,w3,w4,w2,w19,w35],[w132,w3,w4,w2,w19,w35],[w0,w3,w4,w2,w19,w35,w46],[w3,w4,w2,w19,w35,w46],[w279,w0,w3,w4,w2,w19,w35],[w279,w3,w4,w2,w19,w35],[w0,w3,w1,w2,w19,w35],[w11,w0,w3,w4,w19,w35],[w0,w54,w3,w4,w2,w19,w35],[w0,w54,w4,w2,w19,w35],[w0,w3,w4,w2,w19,w104,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_0 : LevelN true s5_T 6 s5_d_6_0 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 492 [13382661193998875493,17525530416415630147,1095269081412350752,3449020305530663859,1338149247981627381,2375286769890779169,1614311683815372335,3888439311523249935,162744356109980402,2792130553806340608,3887418149698924546,8952911499236652018,17403663608708890525,3393482185350648275,1446074467885461274,17366422295790289924,1262761762489311410,73255087258934319,1734193727912546624,3600519400755632145,16716287740572726198,13988499790926905151,6846074249443167693,1004389724955996200,2492164200469766692,7224019560098316511,17541291122829096950,7737015127323851540,10406797731779440800,16090621627800280928,2388637267192202304,17561282019807166305,14111739118815698696,4737505360079684598,5701907974451060516,13791741652713797620,4287203984769635937,17517022670107332398,4629806253306630020,17667583295026869307,6926838127238997510,7372939524943819526,4552490610839416653,17354103241314531117,1113356184874741745,4567493482277327222,10350667593855529244,13795076031273366003,9364971482019481336,17599843017884301599,4573122984309845937,3719168433843647733,1595]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_1 : List (List Nat) := [[w115,w0,w3,w4,w2,w19,w35],[w86,w0,w3,w4,w2,w19,w35],[w86,w0,w4,w2,w19,w35],[w0,w3,w4,w2,w19,w35,w164],[w0,w4,w2,w19,w35,w164],[w141,w0,w3,w4,w2,w19,w35],[w141,w0,w4,w2,w19,w35],[w63,w0,w3,w4,w19,w35],[w0,w3,w102,w4,w2,w19,w35],[w0,w3,w2,w19,w149,w35],[w30,w0,w3,w4,w2,w19,w35],[w30,w0,w3,w2,w19,w35],[w0,w3,w2,w19,w35,w147],[w148,w0,w3,w4,w2,w19,w35],[w148,w0,w3,w2,w19,w35],[w0,w3,w4,w19,w64,w35],[w59,w0,w3,w4,w19,w35],[w0,w3,w4,w2,w19,w35,w165],[w277,w0,w3,w4,w2,w19,w35],[w11,w3,w4,w1,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_1 : LevelN true s5_T 6 s5_d_6_1 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 527 [1757444127951102321,13128546870011823345,17996258019219022787,15346877023015357709,15219509603145321885,5731102722016515065,13807365304382101758,4327790195734978620,16068955899272848307,12176167027515302624,16097663929212417382,4280948039282026048,4268114264706804751,13904366240583955952,4281954944026693728,4295146980517868655,15635494480275726086,4269483229480990310,7357539541283726948,6270805226322184790,7885651659709282501,10316109714187038502,13065987553132278014,10517261617902792385,14337894435100260495,8592840539885384031,12763179294105078263,17816136736937416803,17794352985953630166,574053506683608883,18194304104362635871,18018681049012499187,11518231542929039155,6481981668226724851,7041922335511026597,7040873699760206911,932403896643450486,17829968561158448143,3681675310966146061,8241337695677145727,17325117996549405302,16097672389151065101,2125462825155848256,7206286713886536061,13352898431174443727,17743330888796787892,9231802675772909132,6944656309043312230,14965494505866261967,7552392526223599206,17303131666166135611,17677788523921798676,18158073234903756592,1702081722952124518,18000875569785413105,16079604813267247020,14949293548013298705,11508096791210572651,1110994287467367269,13432989634083556144,187446301789464246,2827]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_2 : List (List Nat) := [[w54,w3,w4,w1,w2,w19,w35],[w115,w3,w4,w1,w2,w19,w35],[w141,w3,w4,w1,w2,w19,w35],[w3,w4,w183,w2,w19,w35],[w3,w4,w183,w2,w35],[w48,w3,w4,w2,w19,w35],[w48,w3,w4,w2,w35],[w280,w3,w4,w2,w19,w35],[w3,w4,w1,w19,w64,w35],[w59,w3,w4,w1,w19,w35],[w3,w4,w1,w2,w19,w35,w165],[w277,w3,w4,w1,w2,w19,w35],[w3,w4,w2,w19,w186,w35],[w3,w4,w299,w2,w19,w35],[w3,w4,w2,w19,w35,w301],[w13,w36,w3,w2,w19,w35],[w11,w13,w3,w4,w19,w35],[w13,w54,w3,w4,w2,w19,w35],[w13,w3,w4,w2,w19,w104,w35],[w115,w13,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_2 : LevelN true s5_T 6 s5_d_6_2 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 574 [15806803091907460303,11463926027843772194,17310600450817440028,3436830525989314845,8440584772176879410,2440671877807473218,3436845894998302752,3843664154951885563,9940059827944944423,2833395362049306619,2474534684518972411,2603607455541961183,5917152646086504495,4611972171182448945,18192096087146098705,1247803996942481905,1089802923215560177,8165512044961103637,2440688842323337153,14970938579469274906,4525894493309366559,18183095544905334012,651626811190395388,2612562773086871728,800364717394317841,12732151894551261363,13987605093328590064,795969387008145931,2440692273803817547,3111763382586151,16086308091690266635,5814159216521297697,2237738241584280031,1522743500550526292,11457351722714914581,5842067976010795102,2157878404941871883,9274177312037473107,1261590503437311473,9241738348896522533,590498287906058721,3593628527581139575,4765462005852939561,3040456423743029250,1979098054449541664,12728763566157508522,11547301688781810176,17543105087316106736,4481608515776362324,16084624619977257439,721819763360346177,16079009515150400676,1234187192506164033,12640314661882866178,18280939859638954658,16094920870653485853,3878153532915820097,14430060224640391772,667060042783097253]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_3 : List (List Nat) := [[w13,w86,w3,w4,w2,w19,w35],[w13,w3,w4,w2,w19,w35,w164],[w141,w13,w3,w4,w2,w19,w35],[w30,w13,w3,w2,w19,w35],[w148,w13,w3,w2,w19,w35],[w13,w3,w4,w19,w64,w35],[w59,w13,w3,w4,w19,w35],[w13,w3,w4,w2,w19,w35,w165],[w277,w13,w3,w4,w2,w19,w35],[w36,w3,w4,w190,w19,w35],[w414,w3,w4,w2,w19,w35],[w36,w3,w4,w2,w19,w271,w35],[w3,w4,w2,w19,w271,w35],[w415,w3,w4,w2,w19,w35],[w36,w3,w311,w4,w2,w19,w35],[w3,w311,w4,w2,w19,w35],[w36,w3,w4,w2,w19,w35,w272],[w3,w4,w2,w19,w35,w272],[w399,w3,w4,w2,w19,w35],[w11,w36,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_3 : LevelN true s5_T 6 s5_d_6_3 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 487 [7334739768077048911,2158638239194502704,16069036138458106548,17680360138616306753,5933342148508247069,10672958554227012018,5899534030993379807,16076622751635676658,1945689624597427281,1234184992946002858,11553173379926198946,6193769184506891018,11946548200738780346,2160215582127267886,11897939920617646725,765648298036320938,17402096267799146325,2157528842902680349,3052495720357683125,6345524724632408543,17470340359218046895,5312477555800552733,11199105040974356754,10635533066925645305,4908923752158077737,2536128032030978082,10618698555770807074,2391712179530214555,1324585060335272209,9241738348896325917,315778709613048289,1244136989586026801,4897353460997904,2384674797756028979,3646670320110940383,2518095083928084257,8511222900762607652,2487708770129469186,10452618760482992351,17986140317679239391,664742800036847376,11969997825529319435,17625298996610600207,13122918706344928269,2610449769632274,11040912282221618243,70258361504078227,10385602432295737747,11041807998609961737]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_4 : List (List Nat) := [[w36,w54,w3,w4,w2,w19,w35],[w36,w54,w4,w2,w19,w35],[w115,w36,w3,w4,w2,w19,w35],[w36,w86,w4,w2,w19,w35],[w36,w4,w2,w19,w35,w164],[w141,w36,w3,w4,w2,w19,w35],[w141,w36,w4,w2,w19,w35],[w63,w36,w3,w4,w19,w35],[w36,w3,w102,w4,w2,w19,w35],[w30,w36,w3,w4,w2,w19,w35],[w148,w36,w3,w4,w2,w19,w35],[w36,w3,w4,w19,w64,w35],[w59,w36,w3,w4,w19,w35],[w36,w3,w4,w2,w19,w35,w165],[w277,w36,w3,w4,w2,w19,w35],[w3,w41,w4,w19,w35],[w3,w4,w19,w144,w35],[w11,w54,w3,w4,w19,w35],[w11,w3,w4,w19,w104,w35],[w115,w11,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_4 : LevelN true s5_T 6 s5_d_6_4 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 505 [15428762472258678223,7052412467484676313,440788847395479038,3877724483184956253,17753078648997879283,17689988831994928554,2160164175435634461,1845171607328382903,1383622361806483768,17527076664292758321,584890980447020829,4120803898400192867,10484907232519091029,12725924273142792671,6140691011562223315,13175619917252524473,692318051764312979,1953323724480708852,2777607549629471643,18135810263144268305,16072258630121547549,10912748941648011873,16082937212840239003,7052382029615838849,13364464823837480952,15038839283210698857,9808259448842556002,16090003612815072761,18406738992175558721,2157762673473333277,16833219117285505480,652883269663979777,16109817729197666793,817889012522807953,5985012944433472271,11027096649106149807,5268632205518565760,3860111650308452831,8727398394969362911,7052613968480067378,11212962375028301603,13055896840933799604,9880317105341855414,12186163683127795187,16202014077902098911,2159123704618491379,16082476719087250186,11664060432501584705,2454780518455132707,71497272354185695,9880320180536607780,12831084238965169954,2157982893754933030,1424859254895944298,1375869664103363105,2157542054370032670,4691685127426442,11105297698332361748,1842499017013309457,17379696287241870833,1527884317]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_5 : List (List Nat) := [[w11,w86,w3,w4,w19,w35],[w11,w3,w102,w4,w19,w35],[w11,w3,w4,w19,w149,w35],[w30,w11,w3,w4,w19,w35],[w11,w221,w3,w4,w19,w35],[w115,w54,w3,w4,w2,w19,w35],[w115,w54,w4,w2,w19,w35],[w54,w3,w4,w145,w2,w19,w35],[w146,w54,w3,w4,w2,w19,w35],[w146,w3,w4,w2,w19,w35],[w54,w3,w4,w55,w19,w35],[w86,w54,w3,w4,w2,w35],[w54,w3,w4,w2,w19,w35,w28],[w54,w3,w4,w2,w19,w28],[w3,w4,w2,w19,w35,w28],[w3,w4,w2,w19,w28],[w152,w3,w4,w2,w19,w35],[w74,w54,w3,w4,w2,w19],[w54,w3,w4,w2,w19,w104,w35],[w54,w3,w4,w2,w104,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_5 : LevelN true s5_T 6 s5_d_6_5 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 608 [2067752778069540642,11664079742674842145,5904268246493306364,16869905998656123171,17950783592235671584,16078688626206618146,1255099717212248737,1157444255808039090,17777067554718478608,16074210371899038493,5480899515803677617,16074209516447662096,17402192062946874545,17487238723372386845,2452123233144633885,12836046334394216927,12817001726777416438,12784331769637904662,1262617245129380653,1306854829509919250,3396313456240105506,2160234543076548082,15144957236045291451,16929642130949132635,11889135641316684335,4909752823431498514,16069425266744303088,4746514663047295169,13969923007504655093,16078679904352072226,2384306217806591169,2315485926696530399,16084869961201344299,16078159365641449585,12838393285381859777,18141026111736521250,15123705670771090170,3108252486786556728,2500320356516703152,2157975316574445042,3148617005959095003,3148422818324032290,15122844260861198815,17807002861853979168,3251019209885072266,4403942898564868907,15122908456940786143,13050338760416162486,17488087769714703282,17438694497326501149,13774525680104682087,12670347545157806584,17490690254673001401,18145529735233383709,17450247557523562251,15123066786615647517,16275764832333864447,6781845864840044018,3151308881156759330,2500175034339685051,2305883202020069979,13141300284539150916,2500106793232034606,17463589548720894507,2305881402428799773,16081996581627375282,3162053754457565921,9996533082068219922,16073678795610911249,18438263810601990337,17884678105656720413,17527799601850200589,17428682282807267101,66182962]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_6 : List (List Nat) := [[w54,w4,w2,w19,w104,w35],[w54,w3,w4,w2,w19,w35,w164],[w141,w54,w3,w4,w2,w19,w35],[w63,w54,w3,w4,w19,w35],[w54,w3,w102,w4,w2,w35],[w54,w3,w4,w2,w19,w149,w35],[w30,w54,w3,w4,w2,w19,w35],[w30,w54,w3,w4,w2,w35],[w54,w3,w4,w2,w19,w35,w147],[w148,w54,w3,w4,w2,w19,w35],[w54,w3,w4,w19,w64,w35],[w59,w54,w3,w4,w19,w35],[w54,w3,w4,w2,w19,w35,w165],[w54,w3,w4,w2,w35,w165],[w277,w54,w3,w4,w2,w35],[w115,w3,w4,w2,w104,w35],[w86,w4,w2,w19,w104,w35],[w141,w3,w4,w2,w19,w104,w35],[w63,w3,w4,w19,w104,w35],[w3,w102,w4,w2,w19,w104,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_6 : LevelN true s5_T 6 s5_d_6_6 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 461 [2414532971472228897,1275096981313625585,16959149642938978584,12826535564939227867,203188902746332669,17428686474960838891,16079294408777980712,2512197095348380353,2382670146095746816,18096251799372504562,15122873272571679266,17830278148942606894,3094499759275246861,13916721330241163487,10517259530125909490,2160552287768802831,1017241847633482207,13686190718376873851,2463804347989881311,206919489571446717,16122231485723123987,2157754045674942673,3745340361126567838,15537946193722556895,16934663658802191867,4562196941307761119,17450805354095980020,2432471084095930413,15122924833922297266,4331884821092179718,2480953372933603810,2153247936995553024,11542161734804626209,206921500591305250,207095411446514187,2517562709877382957,154461451382231730,17829469598179521202,3310745041321830173,3106551803567811392,6637737674102987755,197808597419163691,13194972137603018224,13741382649360886763,12876551109519420914,1359860596694196926,12838392696785543714,153157572352925477,3111621118287280975,3310569250763969298,1307472016101675329,3320862524626247970,8155439498591215128,12326828337636839809,1734694075179790815,1359947589798072657,13443273]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_7 : List (List Nat) := [[w221,w3,w4,w2,w19,w104,w35],[w3,w113,w4,w2,w19,w104,w35],[w3,w113,w4,w2,w19,w35],[w334,w3,w4,w2,w19,w104,w35],[w3,w4,w2,w19,w104,w35,w147],[w148,w3,w4,w2,w19,w104,w35],[w3,w4,w19,w104,w64,w35],[w330,w3,w4,w19,w104,w35],[w59,w3,w4,w19,w104,w35],[w277,w3,w4,w2,w19,w104,w35],[w3,w4,w2,w19,w35,w416],[w325,w3,w4,w2,w19,w104,w35],[w325,w3,w4,w2,w19,w35],[w115,w3,w4,w226,w2,w19,w35],[w115,w3,w200,w4,w2,w19,w35],[w3,w200,w4,w2,w19,w35],[w229,w115,w3,w4,w19,w35],[w115,w3,w4,w2,w19,w35,w343],[w3,w4,w2,w19,w35,w343],[w323,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_7 : LevelN true s5_T 6 s5_d_6_7 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 439 [17495553463454719873,1359861623511605549,3671333797892271612,17722191333419426271,4914255220522828077,16069425266741554672,1359861622909042194,3310465542303641880,17875669687991480098,157049992636993842,2512817474351140533,3310569528491185430,16109989330689384322,2382929898024759586,17370861148141923825,3311466317476770093,288248260843528642,1449622621714582193,17373782211778646955,2512745443991044653,1225261677933682461,1230311591176512223,12326371220024123154,1375949804981827600,12760123824577544651,1273130015722312730,1247829126498279176,3665743116049066672,1172084952628505409,4548066838187020545,18064308501940081375,13452622483520442925,9332077311679077914,16077025317421522129,1364786503726142258,11664074013188169627,16087161552675479033,17303131327087772978,17426710674865611565,3521589568599524141,18028717574460747251,3310498790462436141,18389005493121245139,2403536412085388333,12686977897691557361,2607004828289798165,1729687587492158225,3311752878466489105,16094498435132054324,16093123845412484162,5023117019816089394,1157712833761399007,4818589320806604304,1244136989591350775,4818596906168059313,22745370]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_8 : List (List Nat) := [[w115,w86,w3,w4,w2,w19,w35],[w115,w86,w3,w4,w2,w35],[w115,w86,w4,w2,w19,w35],[w115,w3,w4,w2,w19,w35,w164],[w141,w115,w3,w4,w2,w19,w35],[w115,w63,w3,w4,w19,w35],[w115,w3,w102,w4,w2,w19,w35],[w115,w3,w102,w4,w2,w35],[w115,w30,w3,w4,w2,w35],[w115,w221,w3,w4,w2,w19,w35],[w115,w3,w4,w2,w19,w35,w147],[w148,w115,w3,w4,w2,w19,w35],[w115,w3,w4,w19,w64,w35],[w115,w59,w3,w4,w19,w35],[w115,w3,w4,w2,w35,w165],[w277,w115,w3,w4,w2,w19,w35],[w277,w115,w3,w4,w2,w35],[w86,w3,w4,w158,w2,w19,w35],[w86,w3,w158,w2,w19,w35],[w3,w158,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_8 : LevelN true s5_T 6 s5_d_6_8 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 447 [3313315477006901727,16086086969886015940,4818625307544075842,373235006819217681,3626205970756198195,3310514191128023775,9300356688829866307,4984905906215911473,4275373936532914481,121897356885241328,1562768325806739745,1250612116676861712,17703957254867407583,9596591917920723245,6171389413241594573,4818645090438406093,5971511053261787962,18220810788450204891,2288143426971858221,1248673513579068689,2242602257483632915,1359832104259821052,17388695793073990857,3310446317441386029,3311098861353885478,1301659165510304070,73255037684281675,17425603371583516736,5971511298342638381,1250693506291392280,1518294055420760320,3310428691466171103,1829269665024438646,5971512877567269649,122492128702345502,16075598942914543617,11974492521424598098,1060627061285131697,13127424127861126578,16094675594164494131,18172833260023911248,12921072650963399949,7124450580578504181,11328927444878884301,14799636667484088259,2484898681319268909,8951026811761274354,6301235314782515746,8987528932257941301,8277395522017484594,6856539491889085489,14014114017235326807,3310769346552014791,7729735]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_9 : List (List Nat) := [[w86,w39,w3,w4,w2,w19,w35],[w86,w39,w3,w2,w19,w35],[w39,w3,w4,w2,w19,w35],[w39,w3,w2,w19,w35],[w86,w3,w4,w159,w19,w35],[w86,w3,w4,w2,w19,w35,w282],[w3,w4,w2,w19,w35,w282],[w283,w3,w4,w2,w19,w35],[w141,w86,w3,w4,w2,w19,w35],[w63,w86,w3,w4,w19,w35],[w86,w3,w4,w2,w19,w149,w35],[w30,w86,w3,w4,w2,w19,w35],[w86,w3,w4,w2,w19,w35,w147],[w148,w86,w3,w4,w2,w19,w35],[w86,w3,w4,w19,w64,w35],[w59,w86,w3,w4,w19,w35],[w86,w3,w4,w2,w19,w35,w165],[w141,w3,w4,w2,w19,w164],[w3,w102,w4,w2,w19,w35,w164],[w3,w4,w2,w19,w149,w35,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_9 : LevelN true s5_T 6 s5_d_6_9 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 492 [18286148164872494885,2538639461200018461,3310746276308856306,3310984594127463015,3612505048697913975,4961878965207839266,16069425266736705008,4247793783207229810,3313455117773962691,16081073197327572212,17420677448322923634,589392999543203629,12624489093802220764,3310764213741476915,9430317914717859287,17455285710492545476,2026710953339253754,2775025658011069939,8659843861344010972,3310745036232601074,16093382311632101350,15343813065451906674,17495114711489979331,4975911028150699821,12635115094136439263,3314018067746721276,12993130987952845589,18209644484178226684,307667494587024653,12331454052077456132,13271539116926989602,7565117334317170724,12331467873283416627,4252949317799506882,17446980257340281055,2454966619382925357,2506022275642237557,17378953216689974448,16081260748643312941,9430323777042447857,15502446668105589710,12747207804427425818,10583345872523699502,12046550191397026864,17811163829185231906,8277417249828763328,2172567764679389730,3418759431518466267,3310771545564261873,14640272349001020136,17429495730839429634,2923644469177706797,2465489851870428194,3220111633132126943,3831983979882335216,195915941975371249,10583230426502705842,3458821417640930297,2531209005397717760,16081389856458773215,10583246449882365330,85861060332749663]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_10 : List (List Nat) := [[w30,w3,w4,w2,w19,w35,w164],[w221,w3,w4,w2,w19,w35,w164],[w3,w356,w4,w2,w19,w35,w164],[w3,w356,w4,w2,w19,w35],[w417,w3,w4,w2,w19,w35,w164],[w3,w4,w2,w19,w164,w165],[w3,w4,w2,w166,w19,w35,w164],[w3,w4,w2,w166,w19,w35],[w355,w3,w4,w2,w19,w35,w164],[w355,w3,w4,w2,w19,w35],[w279,w141,w3,w4,w2,w19,w35],[w141,w3,w4,w241,w2,w19,w35],[w364,w141,w3,w4,w2,w19,w35],[w141,w3,w138,w4,w2,w19,w35],[w3,w138,w4,w2,w19,w35],[w152,w141,w3,w4,w2,w19,w35],[w141,w3,w4,w2,w19,w206,w35],[w3,w4,w2,w19,w206,w35],[w323,w141,w3,w4,w2,w19,w35],[w141,w3,w4,w2,w168,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_10 : LevelN true s5_T 6 s5_d_6_10 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 367 [3313117818487124227,1486996267957585706,3604747631229283827,4180238080025439730,16083209705331428851,433548777296717392,7372637808481079872,1006103898110268127,18022056840709301861,2157352924257312756,16107737526131941231,8434673254570654114,16068847468532018672,527166378916906832,13763222759938862578,17504137302509316080,16120901204122210315,2516143304055108225,2325162386876149237,3107521275298333248,3166033983328756411,5845673629683937666,1242994614951620081,15649429825418958256,16085462200840728849,1958497798604062626,15056970813326450751,3310211263215115019,5813930542587109163,3310215043058283231,16827998364825931,15058702205965676555,2594232010603365369,6570182107188494865,1860264889547141855,3314282282637045851,10583214462279881339,2310372936438528777,17920631133695480543,4701775882687191853,3107671830964345520,3311184469024223967,16078624499036160308,1038811625822288]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_11 : List (List Nat) := [[w3,w4,w2,w168,w19,w35],[w141,w3,w102,w4,w2,w19,w35],[w141,w3,w4,w2,w19,w149,w35],[w141,w30,w3,w4,w2,w19,w35],[w141,w221,w3,w4,w2,w19,w35],[w212,w3,w4,w19,w35],[w3,w4,w19,w418,w35],[w63,w3,w102,w4,w19,w35],[w30,w63,w3,w4,w19,w35],[w3,w102,w4,w245,w2,w19,w35],[w3,w4,w245,w2,w19,w35],[w201,w3,w102,w4,w2,w19,w35],[w201,w3,w4,w2,w19,w35],[w30,w3,w102,w4,w2,w19,w35],[w30,w3,w102,w2,w19,w35],[w3,w102,w4,w233,w19,w35],[w3,w102,w4,w2,w19,w35,w326],[w3,w4,w2,w19,w35,w326],[w345,w3,w4,w2,w19,w35],[w3,w102,w2,w19,w149,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_11 : LevelN true s5_T 6 s5_d_6_11 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 491 [1164269423593127359,5920070630315520544,145292433766068959,201256956808266788,8217993996285190859,12728348964464997087,1279831445307730963,16085782531280743921,14042043515551331522,3310210708467056918,14042096292140216444,10028949857175991593,16619955230092786,1953231579097548224,1953223036903408351,16109127316033356847,2165249416845195026,16264152207445995291,2427754396933820705,4689410611645981152,2594640888012664322,14041986908705989132,2384465646034103806,5219523783461634,15194882165642904596,1734361951431102993,17428787000706666929,17379147040916050201,2587595965347343661,3671442008367575858,217373363682910475,15194916586901939008,14077458532816576259,3312066431770481184,1365111903153631101,148939847467135044,16136661399970108127,8643023007156204929,12478911354944812927,1364924651636445919,14903220257974702815,2167393746698114336,1230082009828503026,2869601297725792536,2454942480835007199,2383725867437851172,3049182736506063650,10062464277796752386,13444053875627323871,1005160533324606968,74504981822802853,5827456401077755787,16285581547723046986,16086345437004619569,2469133680690013410,18253897579845515442,12478896399114745101,16239467820010839576,70017]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_12 : List (List Nat) := [[w148,w3,w102,w4,w2,w19,w35],[w3,w102,w4,w19,w64,w35],[w59,w3,w102,w4,w19,w35],[w3,w102,w4,w2,w19,w35,w165],[w3,w102,w4,w2,w35,w165],[w277,w3,w102,w4,w2,w35],[w119,w3,w4,w2,w19,w35],[w119,w4,w2,w19,w35],[w88,w3,w4,w2,w19,w35],[w88,w4,w2,w19,w35],[w3,w4,w19,w149,w64,w35],[w59,w3,w4,w19,w149,w35],[w277,w3,w4,w2,w19,w149,w35],[w286,w3,w4,w2,w19,w35],[w30,w3,w251,w4,w2,w19,w35],[w3,w251,w4,w2,w19,w35],[w30,w254,w3,w4,w2,w19,w35],[w254,w3,w4,w2,w19,w35],[w67,w30,w3,w4,w19,w35],[w30,w3,w4,w2,w19,w35,w78]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_12 : LevelN true s5_T 6 s5_d_6_12 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 626 [7782904249641468162,15194912393621791455,3312488644245007860,12693589940469043838,2489127964592840980,146897910842843871,17450290631504949730,17713465650281893421,153437203587058989,1857737642869064331,16119493713986641803,13588168817398119890,626310697707253240,11308026223412698880,1006757605734699231,2315129681757768661,16135603559678747936,153157572368674384,2682756869526982128,2594090075344346011,8078382348780896785,17373512908897630037,14808643790481926941,2196564485020921339,6286794120924164831,6987421880601917557,16095634152753389329,8149111179336992498,1952296003370965957,13587129117065722817,2865760170558828017,2383042108601877427,6003403250872561136,17493020949292835523,5489311672605724445,3310922857279615683,3310475605230179279,4391536376622006751,8147788866409919199,3310450797140316533,16074122415500870143,1581062802420920323,16074177063525675339,18387618657035425778,1491009309793977311,73255289927959519,4629121063434588224,5782042547904844113,3310496667725657281,5765697263391150479,12880581636249428241,1059684034719722999,433435399766798715,1226177222726664229,8596374164091826448,16208984251693747285,15098226626308095475,14056599632078901531,4612535129874677197,577550575286169891,4463974344444161523,1669432346957386656,3431938702436146136,2616044926424833858,17324272431302378001,1491219108937719569,1143982414186406129,16069193110925598974,4463385255625167123,17400521037519773489,12686958666116591677,1165866337917595671,8932060793438253329,528567767057]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_13 : List (List Nat) := [[w3,w4,w2,w19,w35,w78],[w154,w3,w4,w2,w19,w35],[w30,w221,w3,w2,w19,w35],[w148,w30,w3,w4,w2,w19,w35],[w30,w3,w4,w19,w64,w35],[w30,w59,w3,w4,w19,w35],[w30,w3,w4,w2,w35,w165],[w277,w30,w3,w4,w2,w19,w35],[w277,w30,w3,w4,w2,w35],[w3,w256,w4,w2,w19,w35],[w202,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w35,w359],[w221,w3,w4,w19,w64,w35],[w59,w221,w3,w4,w19,w35],[w221,w3,w4,w2,w19,w35,w165],[w207,w3,w4,w2,w19,w35],[w208,w3,w4,w2,w19,w35],[w3,w4,w2,w347,w19,w35],[w60,w3,w4,w2,w19,w35],[w279,w148,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_13 : LevelN true s5_T 6 s5_d_6_13 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 606 [17852076370455031935,8948080435756212269,5827436653437064159,12691279407511746495,1431998521551425015,1227143213736845127,10022782819532410896,2735849986365325332,12759121263246541999,4463663260027003159,1303810861534683537,17324399154004296193,278969206338249021,8864210036433424926,2229808503595441921,3548257386149647327,78733497413484017,11546650053823107344,16103482558363221489,16077028093549680403,17848066526069988883,1247797539104993275,4530748136485243,5899515332037443856,1163018849141780866,13941755865009033496,13908819856675747860,2467402919374372340,16109640919751293781,2163891686025077011,17847871835054405023,2464407025861985805,307259972787121651,226269804104925187,2473107260140937075,7079078364607878459,3312155491673646080,16078531396019507356,10465788186187396514,1986718493901857759,17555662440432328604,5769205094875896877,13853144697769040796,4773237407959097865,11241197846617275890,1309179558088597250,2317597459102347595,15149530941346692594,17495396233993212450,13844647524292514365,14540074497401233449,6936699678595196204,7040621991515202560,13143586227115918047,4878242862628296289,3501832457903341577,10635592480492582197,2518143256112109881,2324508387904152287,2931880915600687680,2306128048764823728,17300490081701790785,1518136936927168361,3737825004196272049,4409936614263045617,7158]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_14 : List (List Nat) := [[w148,w3,w260,w4,w2,w19,w35],[w3,w260,w4,w2,w19,w35],[w399,w148,w3,w4,w2,w19,w35],[w148,w137,w3,w4,w2,w19,w35],[w137,w3,w4,w2,w19,w35],[w345,w148,w3,w4,w2,w19,w35],[w148,w3,w4,w2,w19,w162,w35],[w3,w4,w2,w19,w162,w35],[w154,w148,w3,w4,w2,w19,w35],[w148,w3,w4,w2,w336,w19,w35],[w3,w4,w2,w336,w19,w35],[w95,w3,w4,w19,w35],[w3,w103,w4,w19,w35],[w50,w3,w4,w19,w35],[w3,w62,w4,w19,w35],[w3,w4,w19,w135,w35],[w174,w3,w4,w2,w19,w35,w165],[w174,w3,w4,w2,w19,w35],[w289,w3,w4,w2,w19,w35,w165],[w289,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_14 : LevelN true s5_T 6 s5_d_6_14 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 518 [11535956200918299615,3716934101463068780,807883705047789775,49614571585601550,3737727201821270848,806338616156532775,4464094303278360075,7829564986078476675,723679024855936160,12250372782728168556,2512910492903620848,7812806837270883831,13869858963986833178,3737905287242067446,14946323579193491755,16080434458020617713,1159363401905937459,16234355240726696224,16099252328619640001,6980347648257037843,1589197551569859089,17474580025368769314,5337855320502965773,13844674118231932960,14984388486195953705,2611508632751455730,3311512752965764063,13987605188600651833,18283349909838886239,16128285247189000749,9092191367088438834,802731110943556575,17673214746901602174,16106066299588666429,18195069486425749505,16123500167753095197,4665945681535300962,279024217872446476,14845188269161922035,4465956606487118815,4890861083038048180,1530643691406114302,4611756547124912863,2161483589650940383,206911724263169925,8515740796653153788,3311236962114245343,2585014775151058830,6043610743178223117,8448179316106542580,17965385946819789279,16132507384187660573,9601099225835108450,18110064427389244383,17582057396247707965,6779007449864056365,1377530631102014431,17306755270184686047,1285001378969870097,2081471314386117343,17374416630271000049,12719291267968844093,1268376761574784770,4464570946307222315,2306476339458534389,14916681432766946800,11736118034280553977,16131381435892294328,449782387324399651,17378018956329182175,5994604137538497069,14646660223209435991,12691988229390610432,14633061377723133996,224073757799371]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6_15 : List (List Nat) := [[w3,w194,w4,w2,w19,w35,w165],[w3,w194,w4,w2,w19,w35],[w419,w3,w4,w2,w19,w35,w165],[w277,w3,w4,w2,w19,w165],[w277,w3,w306,w4,w2,w19,w35],[w3,w306,w4,w2,w19,w35],[w277,w189,w3,w4,w2,w19,w35],[w189,w3,w4,w2,w19,w35],[w277,w3,w4,w420,w2,w19,w35],[w277,w3,w156,w4,w2,w19,w35],[w3,w156,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6_15 : LevelN true s5_T 6 s5_d_6_15 := levelStep_fast (nl := 766) (nx := s5_x_5) (decHints s5_P 249 [2742121187521891080,18347441010482061195,1237918917609875741,12701318690413109983,1004347453819994120,12853518590071114534,13384998858552510648,9520048871367899585,282574507245856,1059003686466575138,12339108573126243760,4466087254998310691,12339874731169895782,12370034312769253632,2498278805202451123,6567849208775237467,6980427955928588066,6557259766334948419,2716621513292750593,16347885460098758066,13092915054119108095,16106629225666556453,12836750404069566819,17848463517100150263,17847691602944717637,14280337255846069773,288365634408996642,2861018174205919249,34756962947229618]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
def s5_d_6 : List (List Nat) := ((((s5_d_6_0 ++ s5_d_6_1) ++ (s5_d_6_2 ++ s5_d_6_3)) ++ ((s5_d_6_4 ++ s5_d_6_5) ++ (s5_d_6_6 ++ s5_d_6_7))) ++ (((s5_d_6_8 ++ s5_d_6_9) ++ (s5_d_6_10 ++ s5_d_6_11)) ++ ((s5_d_6_12 ++ s5_d_6_13) ++ (s5_d_6_14 ++ s5_d_6_15))))
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s5_l_6_0 s5_l_6_1) (LevelN_append s5_l_6_2 s5_l_6_3)) (LevelN_append (LevelN_append s5_l_6_4 s5_l_6_5) (LevelN_append s5_l_6_6 s5_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s5_l_6_8 s5_l_6_9) (LevelN_append s5_l_6_10 s5_l_6_11)) (LevelN_append (LevelN_append s5_l_6_12 s5_l_6_13) (LevelN_append s5_l_6_14 s5_l_6_15))))
def s5_x_6 := toC16 s5_d_6
set_option maxHeartbeats 0 in
theorem s5_n_6 : 311 = s5_d_6.length := by decide +kernel
def s5_d_7_0 : List (List Nat) := [[w0,w3,w4,w2,w19,w35],[w3,w4,w1,w2,w19,w35],[w13,w3,w4,w2,w19,w35],[w36,w3,w4,w2,w19,w35],[w11,w3,w4,w19,w35],[w54,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w104,w35],[w115,w3,w4,w2,w19,w35],[w86,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w35,w164],[w141,w3,w4,w2,w19,w35],[w63,w3,w4,w19,w35],[w3,w102,w4,w2,w19,w35],[w3,w4,w2,w19,w149,w35],[w30,w3,w4,w2,w19,w35],[w221,w3,w4,w2,w19,w35],[w3,w4,w2,w19,w35,w147],[w148,w3,w4,w2,w19,w35],[w3,w4,w19,w64,w35],[w59,w3,w4,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_0 : LevelN true s5_T 7 s5_d_7_0 := levelStep_fast (nl := 311) (nx := s5_x_6) (decHints s5_P 1426 [4319990048944315511,2374587775001691716,9174674473841683725,498936344303104106,4320001839081157367,10590266209192578918,14410462637536836159,3415483285337537919,8223311215132660666,17742890673926582134,4279474332729555761,8284210092295251958,13294621083731179351,4480853274337341616,9222094151134606091,13209257223163785400,31718759832485808,3420331797827778373,13501641393553347839,830913840786701056,5695881384279179019,9797391596168888562,8449980351228443205,16570724387560699127,6655321718572649077,1438829669079072682,12275788549386511439,5726144777971783511,6677250948155989159,8332819935260900010,8040221916676016255,1653740259154890752,10538186674783180063,12433322983265073360,7059832287586932595,8210986755096727451,1124656837123686201,8727826680014502288,1124669525876940665,17956970585788488592,463639882508214083,286084064876721904,873633436379903519,9724627154213084958,17353015865547748832,10314412543480112984,4387898314513719304,17495351435741204226,3387252289912646592,13669427232821413112,5740113083411722797,13326923494614610175,15837174367918406511,3111265895321689074,15789724893932224143,16641387702938088114,8931644057285763231,10351234249580445571,8015351183773398266,17373057271220615871,13779311025038293033,6483696141781112607,10948648653371142367,932267182163227665,13767925288473721520,14920613661408672468,5742353488474545649,17640443007656074685,6697135513720160285,17545744425518448896,3432851616446918685,14191146713616421886,18231098701186576632,12759224934223892348,16117530519395417989,9941058251396289553,12775570630486899103,11463273618967972853,2990380201615023355,2440808954358264175,3611323741048272672,2307287626365018591,16069648196774935584,17351041095997191713,14107278667289411435,17794818281723523619,16085935170355266015,11681759243891685665,14640113733324370492,2440707782125419935,2157853295769697327,9206479905030533635,16174130438539050300,1053593838107736305,17524032945141112638,17429039538242707449,17730450972475355933,6775490675799986973,16086299317135347188,17513086292596886065,16365515011575509788,18360949039661227776,16079009516766037021,17602425655780442945,17744709559189770026,4746657796501500957,17969314123943419657,16178634037277257556,2440688343363598065,603727670254960649,18177055535733649182,18293769080896803869,17789300922837689373,11309277299767998370,12641694172752519647,2157877189904031861,1653477600339812149,15128190110654232445,1287938167388500492,6884661271554132772,599505571762105077,16069631211551334432,10066985470046107985,8578237016408375488,8698463739793134047,2360590932249498079,7052399174741003403,17837392659188424176,14537356930583057842,7052490926892107506,7052486482495397747,4746787361967431541,5899565252717233355,1249560638722103068,1158678620958843359,2157589335417843732,1828988204026163590,15929260889672716364,16079805352781767135,894797268217888097,69275765216402417,8205284871255847233,8584407480320700177,15050767566405498447,2158454651643334532,8918286101041347522,7707171365086911480,1708658076454713201,12780080708717751025,6338660203537084183,8261604990042862047,2307853085947928055,2159196798827416608,3228174202693251783,11253315855809545970,14757342513835946463,6469895267300824866,3228169215096595031,14048730491702342348,17428960276771516281,17806684955535056872,8077238880353716253,1976525111984222688,16102022608220276192,8071437753957962369,9358295436550767071,16107157009949269494,5359529082740410753,13267036406366608884,2159669364075037151,10447857485103620072,16187641237790478199,2440838843300051185,5899467066802384398,1005675388459179901,1087896795800461478,1090398656204310010,8511231615685399007,5035051999784794799,2158033638665412676,17601193263297921081,9157492871467458535,17847516834478139889,423592480935478813]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7_1 : List (List Nat) := [[w3,w4,w2,w19,w35,w165],[w277,w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7_1 : LevelN true s5_T 7 s5_d_7_1 := levelStep_fast (nl := 311) (nx := s5_x_6) (decHints s5_P 127 [1004377454957363007,13398508645364392118,17294001918078693855,14920934736298727709,6980307370060094966,1231204466403778059,2157753048451477983,2159668535089029017,17613027703382738873,450181859033527821,16129956508827270990,11664315466964217489,2159238367820242720,6980383726595333930,4682950891410424908,2441168761209877535,3315434367637520063,16079572445296353503,17861321691206515041,429377242637]) s5_cfg s5_l_6 s5_n_6 rfl (by decide +kernel)
def s5_d_7 : List (List Nat) := (s5_d_7_0 ++ s5_d_7_1)
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := (LevelN_append s5_l_7_0 s5_l_7_1)
def s5_x_7 := toC16 s5_d_7
theorem s5_n_7 : 22 = s5_d_7.length := rfl
def s5_d_8 : List (List Nat) := [[w3,w4,w2,w19,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_8 : LevelN true s5_T 8 s5_d_8 := levelStep_fast (nl := 22) (nx := s5_x_7) (decHints s5_P 38 [4670765118694337676,12102631310050143597,17047239697517977152,9436237496566351663,1899560697001444]) s5_cfg s5_l_7 s5_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 9 := lowSearch s5_B s5_l_8 (by decide +kernel)

def stop_T : Nat := 4034999515126643374
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16),(5,11,43)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914689804861440,7,[2,3,1,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (281470681808895,9,[3,1,5,2,0],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914689804861440,7,[2,3,1,4],false),(281470681808895,9,[3,1,5,2,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,2,7,11,12,13,16,22,26,27,28,35,41,58],[0,4,6,8,10,15,30,42,43,59,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,128,2048,4096,8192,65536,4194304,67108864,134217728,268435456,34359738368,2199023255552,288230376151711744]
def stop_QM : List Nat := [1,16,64,256,1024,32768,1073741824,4398046511104,8796093022208,576460752303423488,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 2047 14 11 2048 (ofL [36046397799139329,1126449931223104,8392706]) (ofL [1152921504606846975,1152921504606846975,17179869183]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1]]
def stop_d_9 : List (List Nat) := [[w3,w4,w2,w19,w35,w421]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 18 [6778445276145283040,6459902268128]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 14411744558582908241
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [1, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [12, 16]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_126978__k12

theorem PEqualNP.Outside.V_meta_126978__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411744558582908241 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411744558582908241 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126978__k12.upper, PEqualNP.Outside.V_meta_126978__k12.lower⟩
