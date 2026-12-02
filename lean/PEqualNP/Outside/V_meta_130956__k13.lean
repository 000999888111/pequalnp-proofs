import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130956__k13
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
    | c :: rest => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb c then some hs else
      match rest with
      | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some ((bif Nat.blt h n0 then h else c) :: hs') else none
      | [] => none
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
    | cons c rest =>
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb c
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hbr
        cases rest with
        | nil => simp at hbr
        | cons h hs'' =>
          cases hi2 : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · simp [hi2] at hbr
          · exact hint_sound ht hn ho4 nk sub hi2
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
-- Generic checker text adapted from derroeder's V_meta_127832__k14 and foudress's V_meta_128115__k14 (Apache-2.0); every row-specific word, state, hint, cut and gate is regenerated.
def Ja : Nat := 0xf0f0f0f0f0f0f0f0
def Jb : Nat := 0xaaaaaaaaaaaaaaaa
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xffff0000ffff0000
def Je : Nat := 0xff00ff00ff00ff00
def Jf : Nat := 0xffffffffff00ff00
def Jg : Nat := 0xffffffff00000000
def Jh : Nat := 0xffffff00ffffff00
def Ji : Nat := 0xfffff0f0fffff0f0
def Jj : Nat := 0xeeeeeeeeeeeeeeee
def Jk : Nat := 0x0f0f0f0f0f000f00
def Jl : Nat := 0x0f0f00000f0f0000
def Jm : Nat := 0xffccffccffccffcc
def Jn : Nat := 0xffff0000ff000000
def Jo : Nat := 0x0000ffff0000ff00
def Jp : Nat := 0x5555555555005500
def Jq : Nat := 0x00f000f000f000f0
def Jr : Nat := 0xfff0fff0fff0fff0
def Js : Nat := 0x0f0f0f000f0f0f00
def Jt : Nat := 0x00ff00f000ff00f0
def Ju : Nat := 0x3333333333003300
def Jv : Nat := 0x5555550055555500
def Jw : Nat := 0xcccccccccc00cc00
def Jx : Nat := 0xf0f0fffff0f0fff0
def Jy : Nat := 0xf0f0f000f0f0f000
def Jz : Nat := 0x00ff000000ff0000
def JA : Nat := 0xf0f0f0f0f000f000
def JB : Nat := 0x0000f0f00000f0f0
def JC : Nat := 0xcccccc00cccccc00
def JD : Nat := 0xf0f0fffff000ff00
def JE : Nat := 0x3333330033333300
def JF : Nat := 0xfffffff0fffffff0
def JG : Nat := 0xffffffffffffff00
def JH : Nat := 0xfffffffff0f0f0f0
def JI : Nat := 4294901760
def JJ : Nat := 0xffff00f0ffff00f0
def JK : Nat := 0x5555505055555050
def JL : Nat := 0xf0f00000f0f00000
def JM : Nat := 0xffffff00ff00ff00
def JN : Nat := 0x0000ffcc0000ffcc
def JO : Nat := 0x0f0f0f0f0f0f0f00
def JP : Nat := 0xf0f0f000f0fff000
def JQ : Nat := 0xff0fff00ff0fff00
def JR : Nat := 0x3333303033333030
def JS : Nat := 0xccccc0c0ccccc0c0
def JT : Nat := 0xf0c0f0c0f0c0f0c0
def JU : Nat := 0xffff0000fffff0f0
def JV : Nat := 0xfffffffffff0fff0
def JW : Nat := 16711680
def JX : Nat := 0xf0f0f0f0f0fff0f0
def JY : Nat := 0xffffffffffff0000
def JZ : Nat := 0x0f0c0f0c0f0c0f0c
def J0 : Nat := 0xfcfcfcfcfcfcfcfc
def J1 : Nat := 0xffff00000f0f0000
def J2 : Nat := 4042322160
def J3 : Nat := 4294967040
def J4 : Nat := 0x0f0ff0f00f0ff0f0
def J5 : Nat := 0xf0f00000f0ff0000
def J6 : Nat := 0xffff0f0fffff0f00
def J7 : Nat := 1030792151280
def J8 : Nat := 0x00000f0f00000f00
def J9 : Nat := 0xffaaffaaffaaffaa
def Ka : Nat := 0x00ff00ff00000000
def Kb : Nat := 0xf0fff0f0f0fff0f0
def Kc : Nat := 0xff00ff00ffffff00
def Kd : Nat := 0xffffffff0000f0f0
def Ke : Nat := 0x0f0f00000f000000
def Kf : Nat := 0xff0fff0fff00ff00
def Kg : Nat := 0xfffff0f0ff00f000
def Kh : Nat := 0x0000fff00000fff0
def Ki : Nat := 0xfffcfffcfffcfffc
def Kj : Nat := 0xffffccccffffcccc
def Kk : Nat := 0x0000ffff0000fff0
def Kl : Nat := 4294963440
def Km : Nat := 0x00f000f000ff00f0
def Kn : Nat := 0xffff0f0fff000f00
def Ko : Nat := 0xffffff0fff00ff00
def Kp : Nat := 0xfffffffffffff0f0
def Kq : Nat := 0x0f0fffff0f00ff00
def Kr : Nat := 0x3030303030303030
def Ks : Nat := 0xffff0000ffff00f0
def Kt : Nat := 0x0000fffc0000fffc
def Ku : Nat := 0xf0f0f0f0fffff0f0
def Kv : Nat := 0xff000000ff000000
def Kw : Nat := 0xff00fff0ff00fff0
def Kx : Nat := 0xfff0ff00fff0ff00
def Ky : Nat := 0xffff0000ff0f0000
def Kz : Nat := 0xfffff0f0fff0f0f0
def KA : Nat := 0xffffff00ff0fff00
def KB : Nat := 0xffffff00fffffff0
def KC : Nat := 0xffffffff000000f0
def KD : Nat := 0x0030003000300030
def KE : Nat := 0x0f0fffff0f0fff00
def KF : Nat := 0x0fff0fff0ff00ff0
def KG : Nat := 0x3333303033ff30f0
def KH : Nat := 0x5555000055550000
def KI : Nat := 0xf0f0f0fff000f000
def KJ : Nat := 0xff0fff0fff0fff00
def KK : Nat := 0xff30ff30ff30ff30
def KL : Nat := 0xffccf0c0ffccf0c0
def KM : Nat := 0xffff0030ffff0030
def KN : Nat := 0xffffffccffffffcc
def KO : Nat := 15728880
def KP : Nat := 0x00000f0c00000f0c
def KQ : Nat := 0x0000ffff0000f0f0
def KR : Nat := 0x0000ffff00ffff00
def KS : Nat := 0x00cc00cc00cc00cc
def KT : Nat := 0x00fc00fc00fc00fc
def KU : Nat := 0x00ff003000ff0030
def KV : Nat := 0x00ff00ff00f000f0
def KW : Nat := 0x0f000f000f000f00
def KX : Nat := 0x0f0a0f0a0f0a0f0a
def KY : Nat := 0x0f0f00000fff0000
def KZ : Nat := 0x0f0f0f0c0f0f0f0c
def K0 : Nat := 0x0f0f0f0f0f0f0000
def K1 : Nat := 0x0f0f0fff0f000f00
def K2 : Nat := 0x0f0fffff0f00fff0
def K3 : Nat := 0x3300330033003300
def K4 : Nat := 0x3330333033303330
def K5 : Nat := 0x5500550055005500
def K6 : Nat := 0xf0f00000f0f000f0
def K7 : Nat := 0xf0f0f0f0f000f0f0
def K8 : Nat := 0xf0f0fffcf0f0fffc
def K9 : Nat := 0xf0f0fffff0f0ff00
def Qa : Nat := 0xfafafafafafafafa
def Qb : Nat := 0xff0f0000ff0f0000
def Qc : Nat := 0xffff0f0cffff0f0c
def Qd : Nat := 0xfffff0f0fffff000
def Qe : Nat := 0xffffffffff00fff0
def Qf : Nat := 0x0000ff000000ff00
def Qg : Nat := 0x000f0000000f0000
def Qh : Nat := 0x00f000f0ffff00f0
def Qi : Nat := 0x00ff000000ff00f0
def Qj : Nat := 0x00ff00ff00ff0000
def Qk : Nat := 0x00ff00ff00ff00f0
def Ql : Nat := 0x0c0c0c0c0c0c0c0c
def Qm : Nat := 0x0f000f000f0f0f00
def Qn : Nat := 0x0f0f0f0f0fff0f00
def Qo : Nat := 0x0f0f0ff00f0f0ff0
def Qp : Nat := 0x0f0f0fff0f000ff0
def Qq : Nat := 0x0fff00f00fff00f0
def Qr : Nat := 0x1111101011551050
def Qs : Nat := 0x2222222222222222
def Qt : Nat := 0x3300ff003300ff00
def Qu : Nat := 0x3333000033330000
def Qv : Nat := 0x333330f0333330f0
def Qw : Nat := 0x33ff000033ff0000
def Qx : Nat := 0x5555555055555550
def Qy : Nat := 0x8888888888888888
def Qz : Nat := 0xa0a0a0a0a0a0a0a0
def QA : Nat := 0xaaaaaa00aaffaa00
def QB : Nat := 0xbbaabbaabbaabbaa
def QC : Nat := 0xc0c0c0c0c0c0c0c0
def QD : Nat := 0xcccccc00ccffcc00
def QE : Nat := 0xccccccc0ccccccc0
def QF : Nat := 0xddccddccddccddcc
def QG : Nat := 0xf000f0f0f000f0f0
def QH : Nat := 0xf0f00f0ff0ff0f00
def QI : Nat := 0xf0f0f000f000f000
def QJ : Nat := 0xf0f0f0f00000f0f0
def QK : Nat := 0xf0f0f0f0fffffff0
def QL : Nat := 0xf0f0fff0f0f0fff0
def QN : Nat := 0xf0f0fffff0fffff0
def QO : Nat := 0xf3f3f0f0f3f3f0f0
def QP : Nat := 0xff00ff00fff0fff0
def QQ : Nat := 0xff00ff00fffffff0
def QR : Nat := 0xffc0ffc0ffc0ffc0
def QS : Nat := 0xffcc0f0cffcc0f0c
def QT : Nat := 0xfff0fff0fffffff0
def QU : Nat := 0xffff0000f0f00000
def QV : Nat := 0xffff0000fff00000
def QW : Nat := 0xffff00f0fff000f0
def QX : Nat := 0xffff00ffffff00f0
def QY : Nat := 0xffff3030ffff3030
def QZ : Nat := 0xfffff0c0fffff0c0
def Q0 : Nat := 0xfffffcfcfffffcfc
def Q1 : Nat := 0xffffff00fff0ff00
def Q2 : Nat := 0xfffffffff000f0f0
def Q3 : Nat := 0xffffffffff0fff00

def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[Jb,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 0x035e035e035e035e
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_1 : SliceProp true s1_R s1_T (1285,3,[1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_s_2 : SliceProp true s1_R s1_T (4369,3,[2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(51,3,[0,2],false),(1285,3,[1,3],false),(4369,3,[2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  unfold s1_Z
  simp only [List.forall_mem_cons]
  exact ⟨s1_s_0,s1_s_1,s1_s_2,by simp⟩
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,64,256,512]
def s1_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 3 3 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[1,0,2,3,6,7,4,5,8,9,10]]
def s1_d_3 : List (List Nat) := [[KT,Jb,J0,Jr],[KT,Ja,J0,J9],[KX,Jc,J9,Jr],[KX,J0,Je,J9],[J0,J9,Jr]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [35]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 5 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[KT,Jb,Ja,J0,Je],[KX,Jc,Ja,Je,J9],[Jb,Ja,J0,Je,Ki],[Jb,J0,Je,Jr],[Jc,Ja,Je,J9,0xfffafffafffafffa],[Jc,Ja,J9,Jr],[Ja,J0,Je,J9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 5) (nx := s1_x_3) (decHints s1_P 31 [0x1031051017403618,0x0061405102170150]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
def s1_x_4 := toC16 s1_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_4 : 7 = s1_d_4.length := rfl
def s1_d_5 : List (List Nat) := [[0x00aa00aa00aa00aa,Jc,Ja,Je],[Ql,Jb,Ja,Je],[Jb,Jc,Ja,J0,Je],[Jb,Jc,Ja,Je,J9],[Jb,Jc,Ja,Je,Jr],[Jb,Ja,J0,Je],[Jc,Ja,Je,J9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 7) (nx := s1_x_4) (decHints s1_P 39 [0x101010101201010a,0x1402901014010810,105941303]) s1_cfg s1_l_4 s1_n_4 rfl (by decide +kernel)
def s1_x_5 := toC16 s1_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_5 : 7 = s1_d_5.length := rfl
def s1_d_6 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_6 : LevelN true s1_T 6 s1_d_6 := levelStep_fast (nl := 7) (nx := s1_x_5) (decHints s1_P 15 [0x010510687139402a]) s1_cfg s1_l_5 s1_n_5 rfl (by decide +kernel)
def s1_x_6 := toC16 s1_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_6 : 1 = s1_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 7 := lowSearch s1_B s1_l_6 (by decide +kernel)

def s2_T : Nat := 0x7e7e7e7e7e7e7e7e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 (ofL [1365]) (ofL [4095]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14,15]]
def s2_d_2 : List (List Nat) := [[Qy,Jj,Ja],[0x8a8a8a8a8a8a8a8a,Jc,Ja],[0x8c8c8c8c8c8c8c8c,Jb,Ja],[Qz,Jc,Qa],[0xa2a2a2a2a2a2a2a2,Jc,Ja],[Jb,0xb0b0b0b0b0b0b0b0,Jc],[Jb,QC,J0],[Jb,0xc4c4c4c4c4c4c4c4,Ja],[Jb,Jc,0xd0d0d0d0d0d0d0d0],[Jb,Jc,0xf2f2f2f2f2f2f2f2],[Jb,Jc,0xf4f4f4f4f4f4f4f4],[Jb,0xcececececececece,Ja],[Jb,0xdcdcdcdcdcdcdcdc,Ja],[0xaeaeaeaeaeaeaeae,Jc,Ja],[0xbabababababababa,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[0x0a0a0a0a0a0a0a0a,Jb,Jc,Ja],[Ql,Jb,Jc,Ja],[Qs,Jb,Jc,Ja],[Kr,Jb,Jc,Ja],[0x4444444444444444,Jb,Jc,Ja],[0x5050505050505050,Jb,Jc,Ja],[Qy,Jb,Jc,Ja],[Qz,Jb,Jc,Ja],[Jb,QC,Jc,Ja],[Jb,Jc,Jj,Ja],[Jb,Jc,Ja,Qa],[Jb,Jc,Ja,J0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 19 [0xb6a33b8952b70b4b,553783361]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[Jb,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 13 [0x0130b860a754921b]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 0x07fe07fe07fe07fe
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3855,5,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (4369,3,[2,3],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(3855,5,[0,1,3],false),(4369,3,[2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(3,0,2)]),(0,[(1,0,2)]),(0,[(3,1,2),(1,3,0)]),(0,[(3,0,2),(1,3,1)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10],[0,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024]
def s3_QM : List Nat := [1,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 8 8 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,8,11,1,3,4,5,2,9,10,12,6,7,13,14]]
def s3_d_4 : List (List Nat) := [[K3,Jb,Ja,Je,Jm],[K3,QB,Jc,Ja,Je],[K5,Jb,QF,Ja,Je],[K5,Jc,Ja,Je,J9],[Jb,QF,Ja,Je],[QB,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 4 [727809]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 6 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[K3,Jb,Jc,Ja,Je],[K5,Jb,Jc,Ja,Je],[Jb,Jc,Ja,Je,J9],[Jb,Jc,Ja,Je,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 6) (nx := s3_x_4) (decHints s3_P 36 [0x5a921070712b803b,0x0406062206052050,266500]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 4 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 4) (nx := s3_x_5) (decHints s3_P 11 [0x000003120389030a]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x2ffc2ffc2ffc2ffc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (43690,5,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(43690,5,[1,2,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,13],[0,1,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,8192]
def s4_QM : List Nat := [1,2,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1]]
def s4_d_5 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [1]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 0x0bfc0bfc0bfc0bfc
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1285,3,[1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (8738,3,[2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(1285,3,[1,3],false),(8738,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨s5_s_0,s5_s_1,by simp⟩
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s5_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 127 9 7 128 (ofL [72624976668147841]) (ofL [1152921504606846975,7]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2]]
def s5_d_5 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 7 [1052690]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 0xa8eca8eca8eca8ec
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s6_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 0x003fafbc003fafbc
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1431655765,7,[1,4,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (16711935,6,[0,4,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (858993459,6,[0,2,4,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (11141290,5,[1,2,4],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (3435973836,4,[4,2,3,0],true) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (85,3,[1,2],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (4369,3,[2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_8 : SliceProp true s7_R s7_T (16843009,3,[3,4],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_9 : SliceProp true s7_R s7_T (33686018,3,[3,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1431655765,7,[1,4,2,3],false),(2863311530,7,[1,2,3,4],false),(16711935,6,[0,4,1,2],false),(858993459,6,[0,2,4,3],false),(11141290,5,[1,2,4],false),(3435973836,4,[4,2,3,0],true),(85,3,[1,2],false),(4369,3,[2,3],false),(16843009,3,[3,4],false),(33686018,3,[3,4],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨s7_s_0,s7_s_1,s7_s_2,s7_s_3,s7_s_4,s7_s_5,s7_s_6,s7_s_7,s7_s_8,s7_s_9,by simp⟩
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(9,[]),(5,[]),(4,[]),(7,[]),(8,[]),(0,[(1,1,2)]),(3,[]),(2,[(2,2,3)]),(1,[(1,0,2),(2,4,3)]),(0,[(1,0,3)]),(2,[(3,2,3)]),(1,[(1,1,2),(1,4,3)]),(1,[(1,0,2),(1,1,2),(2,4,1)]),(0,[(1,0,3),(1,2,3),(2,4,2)]),(1,[(1,1,2),(2,4,3)]),(1,[(1,0,2),(2,4,1)]),(1,[(1,0,2),(1,1,2),(1,1,3)]),(0,[(1,0,3),(1,2,3)]),(0,[(1,0,3),(2,4,2)]),(1,[(1,1,2),(1,1,3)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(1,[(3,2,3),(1,0,2),(2,5,3)]),(1,[(1,0,2),(3,2,3),(1,5,1)]),(1,[(1,0,2),(1,1,3),(2,5,2)]),(1,[(1,0,2),(1,1,3)]),(2,[(3,2,3),(1,4,1)]),(2,[(1,2,3)]),(1,[(3,2,3),(1,4,1)]),(1,[(1,1,3),(2,4,2)]),(1,[(1,1,2),(1,1,3),(2,5,2)]),(1,[(3,0,3),(1,4,1)]),(1,[(1,0,2),(2,4,3),(1,5,1)]),(1,[(1,0,2),(1,4,3)]),(1,[(1,0,2),(1,4,1)]),(0,[(1,0,3),(1,4,2)]),(2,[(0,2,3)]),(0,[(2,0,3)]),(1,[]),(0,[]),(1,[(3,1,3),(1,4,0)]),(1,[(3,1,3)]),(0,[(2,1,2)]),(0,[(1,1,2),(2,4,3)]),(0,[(1,1,2),(1,4,3)]),(0,[(1,2,3),(1,1,2),(2,5,3)]),(0,[(1,2,3),(1,1,2)]),(1,[(1,1,2),(2,4,0)]),(1,[(3,0,3)]),(1,[(1,1,2),(1,0,3)]),(1,[(1,0,3)]),(1,[(1,0,2),(1,1,2),(2,5,0)]),(1,[(1,0,2),(1,1,2),(1,0,3)]),(1,[(1,0,2),(1,0,3)]),(0,[(1,0,3),(1,1,2),(2,5,3)]),(0,[(1,0,3),(1,1,2)]),(0,[(1,0,3),(1,1,2),(2,4,2)]),(2,[(2,2,3),(1,4,1)]),(2,[(1,2,3),(0,2,3)]),(1,[(1,0,2),(1,1,2),(2,5,3)]),(1,[(1,0,2),(1,1,2),(1,5,3)]),(1,[(1,0,2),(1,1,2),(2,4,3)]),(1,[(1,0,2),(2,4,3),(1,1,2),(3,5,6)]),(1,[(1,0,2),(1,1,2),(1,4,3)]),(1,[(1,0,2),(1,1,2),(0,4,5)]),(0,[(1,0,3),(1,2,3),(1,1,2)]),(1,[(1,0,2),(1,1,2),(1,5,0)]),(1,[(1,1,2),(1,4,0)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,8,9,10,11,13,15,16,17,18,19,20,21],[0,1,6,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,256,512,1024,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s7_QM : List Nat := [1,2,64,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 69 69 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[1,0,2,4,5,3,7,69,70,6,8,83,71,72,77,78],[11,75,79,81,84,96,9,10,12,28,76,82,85,86,95,98],[13,14,18,19,73,74,80,87,89,90,91,92,97,99,103,108],[134,15,17,26,27,34,88,93,94,100,101,109,110,114,115,116],[118,119,121,16,20,21,23,24,25,36,37,102,104,105,111,113],[117,132,135,136,139,22,29,30,31,32,33,35,38,40,43,106],[107,112,120,122,123,128,131,137,138,39,41,42,44,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[64,65,66,67,68,124,125,126,127,129,130,133,140]]
def s7_d_3 : List (List Nat) := [[JN,Jt,Jb,JT],[JN,Jb,JT,Kb],[Kt,Jz,Jb,JT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 3 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[KP,Jb,Jm,Jr,Jd],[JN,KD,Jz,Jb,Ja],[JN,Jz,Jb,JT,Ja],[JN,Jt,Jb,Jc,Ja],[JN,Jt,Jb,Ja,Jm],[JN,0x00ffffcc00ffffcc,Jb,Ja,Jm],[JN,Jb,JT,Je,Ji],[JN,Jb,Ja,Kb,Jm],[JN,Jb,Jm,Jr,Ji],[Kh,Jb,Jm,Jr,Ji],[Kt,Jz,Jb,Ja,Jm],[Kt,Jb,JT,Je,Jd],[Jz,Jb,JT,Ki,Jd],[Jz,Jb,Ja,Jm,KM],[KU,Jb,Ja,Jm,Jd],[KU,Jb,Ja,Jm,KM],[Jt,JZ,Jb,Jm,Jd],[Jt,Jb,JT,Jm,Jd],[JZ,Jb,Kb,Jm,Jd],[JZ,Jb,Kw,Jm,Jd],[JZ,Jb,QR,Jr,Jd],[KZ,Jb,Jm,Jr,Jd],[Jb,Jc,KL,Jr,Jd],[Jb,JT,K8,Je,Jd],[Jb,JT,Kb,Jm,Jd],[Jb,Ja,0xf0fff0c0f0fff0c0,Jm,Jd],[Jb,Ja,Jm,0xfff00030fff00030,Jd],[Jb,QS,Jm,Jr,Jd],[Jb,KL,Jm,Jr,Jd],[Jb,Jm,Jr,Jd,Qc],[Jb,Jm,Jr,Jd,QZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 19 [0x70e1b4318778302b,67208271]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 31 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[KP,Jb,Jc,Ja,Je,Jd],[KP,Jb,Ja,Je,Jm,Jd],[JB,JZ,Jb,Je,Jm,Jd],[JB,Jb,Jm,Jr,Jd],[0x0000ff300000ff30,Jb,Jc,Ja,Je,Jd],[JN,KD,Jb,Ja,Je,Jd],[JN,Jz,Jb,Ja,Jm],[JN,Kr,Jb,Ja,Je,Jd],[JN,Jb,Jc,Ja,Je,Ji],[JN,Jb,JT,Ja,Je,Jd],[JN,Jb,Ja,Je,Jm,Ji],[JN,Jb,Ja,0xff00ffccff00ffcc,Jm,Jd],[JN,Jb,Ja,Jm,Jr,Jd],[Kh,Jb,Jc,Ja,Je,Kj],[Kh,Jb,Jc,Ja,Je,Ji],[Kh,Jb,Jc,Ja,Je,JF],[Kh,Jb,Jc,Je,Jr,Ji],[Kh,Jb,Ja,Jm,Jr,Jd],[Kt,Jb,Jc,Ja,Je,Jd],[Kt,Jb,Ja,Je,Jm,Jd],[KD,Jz,Jb,Ja,Jm,Jd],[Jz,JZ,Jb,Ja,Jm,Jd],[Jz,Jb,JT,Ja,Jm,Jd],[Jz,Jb,Ja,Jm,Ki,Jd],[KU,Jb,Jc,Ja,Je,Jd],[Jt,Jb,Jc,Ja,Jm,Jd],[Jt,Jb,Jc,Ja,Jr,Jd],[Jt,Jb,Jc,Ja,Jd,JF],[Jt,Jb,Jc,Jr,Jd,Ji],[Jt,Jb,Ja,Jm,Jd],[Jt,Jb,Ja,Jm,Jd,Ji],[0x00ff00fc00ff00fc,Jb,Jc,Ja,Je,Jd],[JZ,Jb,Jc,Je,Jd,Ji],[JZ,Jb,Jc,Jm,Jr,Jd],[JZ,Jb,Ja,Jm,Jr,Jd],[JZ,Jb,Je,Jm,Jd,Ji],[JZ,Jb,Jm,Jr,Jd],[KZ,Jb,Jc,Ja,Je,Jd],[KZ,Jb,Ja,Je,Jm,Jd],[K4,Jb,Ja,Jm,Jr,Jd],[Jb,Jc,Ja,K8,Je,Jd],[Jb,Jc,Ja,Je,0xff33ff30ff33ff30,Jd],[Jb,Jc,Ja,Je,KL,Jd],[Jb,Jc,Ja,Je,Jd,Qc],[Jb,Jc,Ja,Je,Jd,0xffff3330ffff3330],[Jb,Jc,Ja,Je,Jd,0xffffff30ffffff30],[Jb,Jc,Jm,Jr,Jd,Ji],[Jb,JT,Ja,Je,Jd,KN],[Jb,JT,Je,Jm,Jd,Ji],[Jb,JT,Je,Ki,Jd],[Jb,JT,Jm,Jr,Jd],[Jb,Ja,K8,Je,Jm,Jd],[Jb,Ja,Kb,Jm,Jd],[Jb,Ja,Je,KK,Ki,Jd],[Jb,Ja,Je,KK,Jd,Kj],[Jb,Ja,Je,QS,Jm,Jd],[Jb,Ja,Je,KL,Jm,Jd],[Jb,Ja,Je,Jm,Jd,KM],[Jb,Ja,Je,Jm,Jd,Qc],[Jb,Ja,Je,Jm,Jd,QY],[Jb,Ja,Je,Jm,Jd,QZ],[Jb,Ja,Je,Jm,KM],[Jb,Ja,Kw,Jm,Jd],[Jb,Ja,KK,Jm,Jd],[Jb,Ja,QR,Jm,Jr,Jd],[Jb,Ja,Jm,Jr,Ki,Jd],[Jb,Ja,Jm,Jr,Jd,Kj],[Jb,Ja,Jm,Jr,Jd,Ji],[Jb,Ja,Jm,Jr,Jd,KN],[Jb,Ja,Jm,Jr,Jd,JF],[Jb,Jm,Jr,Jd,Ji]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 31) (nx := s7_x_4) (decHints s7_P 277 [0x1ab050bd713010ed,0x1b0fac8101401010,0xb30381bb0f1b0ffb,0x9c6b3b41b6b300d2,0x54b133b34f3c7010,0xb7bbc101014b14f1,0x0cddd15cc800c150,0x407b18b5101b8b51,0xf13d1f33fd1f2b0b,0xc3f9c1c2c1d0f1d0,0x3f105c6c40421d0f,0xc74c6c9d06c5c1ce,0xec31010dc6c5c6c5,0x354fc51201f1f93f,0xf0240426b2c342fc,0x0a4040450bc28b04,0xc0f10d01f1f02d5b,0xb10cccd1c0f1c0f1,0x10401d51ab01010f,0x143f3f4c100b0c9d,0x9b9d0240432d540b,0x64f124041bd40104,0xf05c184f0dc10301,0xec0154f1047d13a3,0xd74f7d17d10124f3,324032246071]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 71 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[JB,Jb,Jc,Je,Jr,Jd],[JB,Jb,Ja,Je,Jm,Jd],[JN,Jb,Jc,Ja,Je,Jm,Jd],[JN,Jb,Jc,Ja,Je,Jd],[JN,Jb,Ja,Je,Jm,Jd],[Kh,Jb,Jc,Ja,Je,Jr,Jd],[Kh,Jb,Jc,Ja,Je,Jd],[KD,Jb,Ja,Je,Jm,Jd],[KS,Jb,Ja,Je,Jd,Ji],[Jq,Jb,Jc,Je,Jd,Ji],[Jz,Jb,Ja,Jm,Jd],[Jt,Jb,Jc,Ja,Je,Jd],[Jt,Jb,Jc,Ja,Je,Jd,Ji],[JZ,Jb,Jc,Ja,Je,Jm,Jd],[JZ,Jb,Jc,Ja,Je,Jd],[JZ,Jb,Ja,Je,Jm,Jd],[Kr,Jb,Jc,Ja,Je,Jd,Jh],[Kr,Jb,Ja,Je,Jm,Jd],[Kr,Jb,Ja,Je,Jd,Kj],[K4,Jb,Jc,Ja,Je,Jr,Jd],[K4,Jb,Jc,Ja,Je,Jd],[JR,Jb,Jc,Ja,Je,Jd],[JR,Jb,Jc,Ja,Je,Jd,Ji],[Jb,0xc0c0f0f0c0c0f0f0,Jc,Je,Jd],[Jb,Jc,Ja,Kb,Je,Jd],[Jb,Jc,Ja,QO,Je,Jd],[Jb,Jc,Ja,J0,Je,Jd,Jh],[Jb,Jc,Ja,Je,Kw,Jd],[Jb,Jc,Ja,Je,KK,Jd],[Jb,Jc,Ja,Je,Jm,Jd,Ji],[Jb,Jc,Ja,Je,Jr,Ki,Jd],[Jb,Jc,Ja,Je,Jr,Jd,Kj],[Jb,Jc,Ja,Je,Jr,Jd,Ji],[Jb,Jc,Ja,Je,Jr,Jd,JF],[Jb,Jc,Ja,Je,Ki,Jd],[Jb,Jc,Ja,Je,Jd,JJ],[Jb,Jc,Ja,Je,Jd,QY],[Jb,Jc,Ja,Je,Jd,Ji,Q0],[Jb,Jc,Ja,Je,Jd,Ji,JF],[Jb,Jc,Ja,Je,Jd,Q0],[Jb,Jc,Ja,Je,Jd,KN],[Jb,Jc,Ja,Je,Jd,JF],[Jb,Jc,Ja,Jm,Jr,Jd],[Jb,Jc,QO,Je,Jd],[Jb,Jc,Je,Jr,Jd,Ji],[Jb,0xcfcfcccccfcfcccc,Ja,Je,Jd],[Jb,JT,Ja,Je,Jm,Jd],[Jb,Ja,J0,Je,Jm,Jd],[Jb,Ja,Je,Jm,Ki,Jd],[Jb,Ja,Je,Jm,Jd,Kj],[Jb,Ja,Je,Jm,Jd,Ji],[Jb,Ja,Je,Jm,Jd,KN],[Jb,Ja,Jm,Jr,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 71) (nx := s7_x_5) (decHints s7_P 603 [0x102b140101db015f,0x48d0a4f20b2f1050,0x23bb32031b02b140,0xbb123700f01bb123,0x5872f0bb3b121fb3,0x4b8b1bb1bb1216bc,0xd16d15126b137bac,0x9b16206d19b1c2c6,0x1f5b012520b0c16d,0x5b024041f4fc4f26,0x41010104010ac2dc,0xdfc15151670f1010,0xc1fab13206becdc0,0xd2dc1f13f3c4cdd1,0x0201f02041301ab1,0xfda40762f1020a8c,0x8c8d4f10a28c80f0,0x21fa3d8c80f8c80f,0x0f0eca01b11f2020,0x1a2f05261f5b0212,0x010192f0fb232404,0x202024d0453f0324,0x10f232025b40141f,0x1b1f134230432405,0x51301e1f70f13b1f,0xb4010b2f14042021,0xc20f192f82f061f5,0xd1fd030f20230409,0xd010494f7231f3bd,0x0c3271f0173f0a25,0x3c181f040190f132,0xb3c1d2f01db1db0b,0x40cc210202eb4049,0x4cd20f9da2f40101,0xb101db23f0323010,0x10ed2132020340ba,0x12342f20123ad1ad,0xc9bab120201db1db,0x71f4d5d014040457,0x13e1f1030f101f01,0x91f130f90f43f90f,0x01013f2f101c1d10,0x01e4f0a0f0f64045,0xf51f050f2060ff0f,0x40450104b40ffcf0,0x2fe0f30210eb0eb2,0x0eb5de0f02fe0f20,0xbd2100deb02a50f2,0x123232071f12b3f1,0x181f8dd3f8d18d10,0x4c2d13011f51f91f,0xfad12ad1082b4f7b,0x121352f20240f1c2,0x60f07c57c57c57c2,0xb91f81f0521f3d5d,0xf8bc2f105d605f12,11474]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 53 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[JB,Jb,Jc,Ja,Je,Jd],[KS,Jb,Ja,Je,Jd],[Jq,Jb,Jc,Ja,Je,Jd],[Jz,Jb,Jc,Ja,Je,Jd],[Jl,Jb,Jc,Ja,Je,Jd],[Kr,Jb,Jc,Ja,Je,Jd],[Qu,Jb,Jc,Ja,Je,Jd],[Jb,Jc,JL,Ja,Je,Jd],[Jb,Jc,Ja,J0,Je,Jd],[Jb,Jc,Ja,Je,Jm,Jd],[Jb,Jc,Ja,Je,Jr,Jd],[Jb,Jc,Ja,Je,Jd,Kj],[Jb,Jc,Ja,Je,Jd,Ji],[Jb,Jc,Ja,Je,Jd,Jh],[Jb,Ja,Je,Jm,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 53) (nx := s7_x_6) (decHints s7_P 253 [0x840901ab0509082f,0x3b0512f512f65617,0xb0505450311f0501,0xf57b13510cd39154,0x32f03f191620f332,0xc40121f011d01010,0x2fdd391531c5bcc2,0x4915101363f10d06,0xd40f405090101013,0xcb5cb33ceb14d013,0x5150f652c40f6cb5,0x134c0b0c03d2031f,0x0f5a0f32b1b00f23,0x2d070f31f50a0f5a,0xffd05051eddcbd3d,0x6bac10f01f101741,0xd31ed050fcc383f3,0xa1f9a1f93100f304,0x42f313b60f4c0303,0x014b41ffd0ecfc4d,0x510bc8b10f52f101,0x010f1000f11c3c31,0x30f70f5cb5cb5cb1,0x7b56860f19bfb51f,10253041]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 15 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 15) (nx := s7_x_7) (decHints s7_P 23 [0xac3b622fe2f22f9b,0x1b7b56bbc6580b4b,0x000002b0c9c78bfb]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
def s7_x_8 := toC16 s7_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_8 : 1 = s7_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

def s8_T : Nat := 0x2e2e2e2e2e2e2e2e
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[Jb,Jc,Ja]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 0x0afbffcc0afbffcc
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (327685,3,[1,4],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (538976288,3,[3,4],false) := mkSlice (w := 5) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(1431655765,6,[2,1,3,4],false),(3435921408,3,[0,2,3],false),(327685,3,[1,4],false),(538976288,3,[3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(3,0,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,25,27],[0,1,4,5,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s9_QM : List Nat := [1,2,16,32,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 5 5 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,5,6,7,10,12,13,3,8,9,11,14,15,4],[16]]
def s9_d_5 : List (List Nat) := [[Jz,Jl,Jb,Jc,Je,Jd],[Jz,KH,Jc,Ja,Je,Jd],[Jz,Jb,Ja,Jm,Jd],[0x00ff00cc00ff00cc,Jb,Jc,Ja,Je,Jd],[JZ,Jb,Je,Jm,Jd],[Jl,Jb,Je,Jm,Jd],[0x5544554455445544,Ja,Je,Jm,Jd],[KH,Jc,JL,Je,Jd],[KH,Ja,Je,Jm,Jd],[Jb,Jc,Ja,Je,0xff33ff00ff33ff00,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 33 [0x1212101210102013,0x1010102010121210,0]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 10 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[KS,Jb,Ja,Je,Jd],[Jz,Jb,Jc,Ja,Je,Jd],[Jl,Jb,Jc,Je,Jd],[Qu,Jb,Jc,Ja,Je,Jd],[KH,Jc,Ja,Je,Jd],[Jb,Jc,JL,Je,Jd],[Jb,Jc,Ja,Je,Jm,Jd],[Jb,Jc,Ja,Je,Jd,Kj],[Jb,Jc,Ja,Je,Jd,Jh],[Jb,Ja,Je,Jm,Jd],[Jc,Ja,Qa,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 10) (nx := s9_x_5) (decHints s9_P 109 [0x010212020202023b,0x310624b020135014,0x78292121202b1212,0x1201202020170410,0x0201012120101210,0x10102101021010a1,0x02020150260b81b0,2]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 11 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 11) (nx := s9_x_6) (decHints s9_P 21 [0x72032b1b20b3b95b,309323638282]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 1 = s9_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 8 := lowSearch s9_B s9_l_7 (by decide +kernel)

def s10_T : Nat := 0x7efe7efe7efe7efe
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s10_B s2_B s2_L (by decide +kernel)
def s10_Z : List SliceD := [(65280,5,[0,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def s10_QM : List Nat := [1,256,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 13 3 8 (ofL [78536544841]) (ofL [549755813887]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_5 : List (List Nat) := [[Jb,Jc,Ja,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 1 = s10_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 0x2efffff02efffff0
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,24,25),(1,24,26),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (2863311530,6,[2,3,4,1],false) := mkSlice (w := 1) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (2290649224,5,[2,3,4],false) := mkSlice (w := 3) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_4 : SliceProp true s11_R s11_T (4278190080,3,[0,1,2],false) := mkSlice (w := 24) s11_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_5 : SliceProp true s11_R s11_T (16843009,3,[3,4],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(1431655765,6,[1,2,3,4],false),(2863311530,6,[2,3,4,1],false),(1145324612,5,[2,3,4],false),(2290649224,5,[2,3,4],false),(4278190080,3,[0,1,2],false),(16843009,3,[3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,s11_s_1,s11_s_2,s11_s_3,s11_s_4,s11_s_5,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(5,[]),(3,[]),(2,[(3,1,2)]),(2,[(2,1,2)]),(1,[(3,0,2)]),(2,[(3,0,2)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(2,[]),(1,[(3,1,2),(1,4,0)]),(1,[(2,1,2),(1,4,0)]),(0,[(1,2,3)]),(1,[(1,1,2)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,1,2),(1,1,2)]),(0,[(0,2,3)]),(1,[(0,1,2)]),(0,[(2,2,3),(1,4,1)]),(2,[(3,0,2),(3,3,1)]),(1,[(3,0,2),(3,4,1)]),(0,[(3,2,3),(1,4,1)]),(2,[(3,0,1),(3,3,2)]),(1,[(3,0,1),(3,4,2)]),(1,[(0,2,3),(3,4,1)]),(1,[(0,1,3),(3,4,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,26,27,29],[0,1,2,3,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912]
def s11_QM : List Nat := [1,2,4,8,16777216,268435456,1073741824,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 26 26 255 24 8 256 (ofL [72340172838076673,4521260802379792,72340172838076673,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,26,28,27,29,30,3,4,5,6,7,8,9,12],[13,17,31,32,33,34,35,36,38,10,11,14,15,16,18,19],[20,21,22,23,24,25,37,39,40,41]]
def s11_d_4 : List (List Nat) := [[Js,Jb,Jc,Ja,Kv],[Qt,Jb,0xf3f0fff0f3f0fff0,Je,Jd],[Qw,Jb,0xf3fff0f0f3fff0f0,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [19]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_4 : 3 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[Qf,Jl,Jb,Jc,Ja,Je],[Jz,KW,Jb,Jc,Ja,Jd],[0x0f0000000f000000,Jb,Jc,Ja,Je,Jd],[KW,Jb,Jc,Ja,Kv,Jd],[Jl,Jb,Jc,Ja,Kv,Je],[Js,Jb,Jc,Ja,Je,Jd],[Qt,Jb,Ja,Je,Jd],[Qw,Jb,Ja,Je,Jd],[Jb,Jc,0xf000ff00f000ff00,Ja,Je,Jd],[Jb,Jc,Ja,QL,Je,Jd],[Jb,Jc,Ja,0xf0ff0000f0ff0000,Je,Jd],[Jb,Jc,Ja,Kb,Je,Jd],[Jb,Jc,Ja,Kv,Jh],[Jb,Jc,QL,Je,Jd],[Jb,Jc,Kb,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 3) (nx := s11_x_4) (decHints s11_P 36 [0x4ac1010159c13016,0x07c8c04c5c010101,0x06ceb03cfb300c1c]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 15 = s11_d_5.length := rfl
def s11_d_6 : List (List Nat) := [[Qf,Jb,Jc,Ja,Je,Jd],[Jz,Jb,Jc,Ja,Je,Jd],[KW,Jb,Jc,Ja,Je,Jd],[Jl,Jb,Jc,Ja,Je,Jd],[Jb,0xcc00cc00cc00cc00,Ja,Je,Jd],[Jb,0xcccc0000cccc0000,Ja,Je,Jd],[Jb,Jc,Ja,Kv,Je,Jd],[Jb,Jc,Ja,Je,Jr,Jd],[Jb,Jc,Ja,Je,Jd,Ji],[Jb,Jc,Ja,Je,Jd,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 15) (nx := s11_x_5) (decHints s11_P 147 [0x0901ccbb010920ec,0x150801dcbc010823,0x12b11b11b1cb0410,0x1a1ab4015601012b,0x2123710100b10b1a,0x0128b1212109b121,0x10202010106b2c6b,0x0101020101db7640,0x2010120101010102,0x105b4b04b5b01010,0x0000db7b01202010]) s11_cfg s11_l_5 s11_n_5 rfl (by decide +kernel)
def s11_x_6 := toC16 s11_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_6 : 10 = s11_d_6.length := rfl
def s11_d_7 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_7 : LevelN true s11_T 7 s11_d_7 := levelStep_fast (nl := 10) (nx := s11_x_6) (decHints s11_P 16 [0xb49b17b723b23bcb,1404799850]) s11_cfg s11_l_6 s11_n_6 rfl (by decide +kernel)
def s11_x_7 := toC16 s11_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_7 : 1 = s11_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 8 := lowSearch s11_B s11_l_7 (by decide +kernel)

def s12_T : Nat := 0xaaafbbfcaaafbbfc
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12,13,15,16,17,18,19,21,23,25,27,29,31],[0,1,10,14,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096,8192,32768,65536,131072,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s12_QM : List Nat := [1,2,1024,16384,1048576,4194304,16777216,67108864,268435456,1073741824]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_7 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1]) s12_cfg (LevelN_nil true s12_T 6) rfl rfl (by decide +kernel)
def s12_x_7 := toC16 s12_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_7 : 1 = s12_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 0x07fefffe07fefffe
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨s13_s_0,by simp⟩
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26],[0,16,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864]
def s13_QM : List Nat := [1,65536,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1]]
def s13_d_7 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [1]) s13_cfg (LevelN_nil true s13_T 6) rfl rfl (by decide +kernel)
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 1 = s13_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 0x8880bab08880bab0
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (15728880,3,[4,1,0],true) := mkSlice (w := 4) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (4026593280,3,[4,1,0],true) := mkSlice (w := 12) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(65535,4,[0,2,3,1],false),(15728880,3,[4,1,0],true),(4026593280,3,[4,1,0],true)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,9,11,12,13,15,23,27,31],[0,1,2,3,6,8,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [16,32,128,512,2048,4096,8192,32768,8388608,134217728,2147483648]
def s14_QM : List Nat := [1,2,4,8,64,256,1024,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3,4]]
def s14_d_4 : List (List Nat) := [[Jb,Jc,Ja,Je,Kj]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 6 [143380]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 1 = s14_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def stop_T : Nat := 0x2e2e2fff2eff2ff0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,12,13),(1,13,15),(2,0,4),(3,0,8),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,9,[1,5,4,3,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,8,[0,4,1,2,3],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[0,1,2,4,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,8,[0,2,5,3,4],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,8,[4,5,3,2,1],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1229782938247303441,7,[2,5,3,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4919131752989213764,7,[4,5,3,2],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (9838263505978427528,7,[4,5,3,2],false) := mkSlice (w := 3) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,6,[2,1,4,3,0],true) := mkSlice (w := 32) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (19140590478557252,5,[2,4,5],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (38281180957114504,5,[2,4,5],false) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148914689804861440,4,[2,4,3,1],true) := mkSlice (w := 32) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4278190080,3,[0,1,2],false) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (71776119061217280,3,[0,1,2],false) := mkSlice (w := 48) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (18374686479671623680,3,[0,1,2],false) := mkSlice (w := 56) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4369,3,[2,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17476,3,[2,3],false) := mkSlice (w := 2) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (34952,3,[2,3],false) := mkSlice (w := 3) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16843009,3,[3,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (281479271743489,3,[4,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(6148914691236517205,9,[1,5,4,3,2],false),(4294967295,8,[0,4,1,2,3],false),(71777214294589695,8,[0,1,2,4,5],false),(3689348814741910323,8,[0,2,5,3,4],false),(12297829382473034410,8,[4,5,3,2,1],false),(1229782938247303441,7,[2,5,3,4],false),(4919131752989213764,7,[4,5,3,2],false),(9838263505978427528,7,[4,5,3,2],false),(18446744069414584320,6,[2,1,4,3,0],true),(19140590478557252,5,[2,4,5],false),(38281180957114504,5,[2,4,5],false),(6148914689804861440,4,[2,4,3,1],true),(4278190080,3,[0,1,2],false),(71776119061217280,3,[0,1,2],false),(18374686479671623680,3,[0,1,2],false),(4369,3,[2,3],false),(17476,3,[2,3],false),(34952,3,[2,3],false),(16843009,3,[3,4],false),(281479271743489,3,[4,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(19,[]),(14,[]),(17,[]),(10,[]),(18,[]),(8,[]),(15,[]),(13,[]),(5,[(1,0,3)]),(1,[(1,1,3)]),(8,[(1,1,4)]),(2,[(3,2,3)]),(2,[(1,2,3)]),(9,[]),(12,[]),(2,[]),(5,[(1,2,3),(1,1,2)]),(7,[(1,0,2),(2,4,3)]),(1,[]),(5,[(1,1,2)]),(1,[(1,1,4)]),(5,[(1,2,3),(1,1,2),(2,5,3)]),(7,[(1,0,3)]),(2,[(3,2,4)]),(5,[(1,1,2),(2,4,3)]),(6,[(1,1,2),(2,4,3)]),(7,[(1,0,2),(1,4,3)]),(7,[(1,0,3),(1,1,2)]),(2,[(3,3,4),(1,5,2)]),(6,[(1,0,3),(1,0,2),(1,1,2)]),(7,[(1,0,3),(1,0,2)]),(7,[]),(5,[(1,2,3)]),(7,[(1,1,2),(1,0,3),(2,5,2)]),(1,[(1,1,4),(2,5,3)]),(2,[(3,2,3),(3,5,4)]),(4,[(1,1,2),(2,5,3)]),(2,[(3,3,4),(3,2,3)]),(6,[(1,0,2),(1,1,2),(2,5,0)]),(5,[]),(7,[(1,1,2),(1,0,2),(0,5,3)]),(2,[(3,3,4)]),(1,[(1,0,2)]),(1,[(3,3,4)]),(2,[(0,3,4)]),(2,[(1,2,4)]),(0,[(1,1,3),(1,5,2)]),(2,[(2,3,4)]),(1,[(2,1,3)]),(6,[(1,1,2),(2,4,0)]),(1,[(0,2,4)]),(7,[(1,1,2),(3,2,3),(1,5,0)]),(2,[(2,3,4),(1,5,2)]),(5,[(1,0,3),(1,2,3),(1,1,2)]),(0,[(1,1,3),(2,5,4),(1,2,3),(3,6,7)]),(0,[(1,2,3),(1,1,3),(2,6,2)]),(6,[(3,2,3),(1,1,2),(2,5,3)]),(2,[(3,2,4),(0,3,4)]),(1,[(3,2,4)]),(1,[(3,0,4)]),(1,[(3,1,4)]),(2,[(1,3,4)]),(0,[(1,1,3),(2,5,2)]),(6,[(1,0,3),(2,4,2)]),(0,[(1,2,4),(1,2,3),(1,1,3)]),(6,[(1,0,2),(1,0,3),(2,5,2)]),(16,[]),(2,[(3,3,4),(1,0,1)]),(0,[(3,2,4),(1,5,1)]),(1,[(3,3,4),(3,2,4)]),(1,[(3,3,4),(3,0,4)]),(7,[(1,0,2),(0,4,3)]),(4,[(3,1,3),(1,5,0)]),(1,[(1,3,4)]),(1,[(3,1,4),(1,5,3)]),(6,[(3,1,3),(1,4,0)]),(0,[(1,2,3),(1,5,4)]),(7,[(1,1,2),(0,4,3)]),(2,[(2,3,4),(3,2,4)]),(6,[(3,0,3)]),(3,[(2,2,3)]),(0,[(3,3,4),(1,1,3),(2,6,4)]),(2,[(2,3,4),(1,0,1)]),(0,[(1,2,3),(1,1,3)]),(4,[(3,0,3)]),(0,[(1,2,3),(1,1,3),(2,6,4)]),(0,[(1,2,3),(1,1,3),(2,5,4)]),(7,[(1,0,2),(3,4,3)]),(4,[(1,1,3)]),(2,[(3,2,4),(3,5,3)]),(2,[(0,1,4)]),(7,[(1,1,2),(1,0,2),(3,5,3)]),(2,[(1,3,4),(2,5,2)]),(6,[(1,1,3)]),(5,[(1,0,3),(2,4,2)]),(0,[(1,1,3),(1,2,4),(2,6,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(1,2,4),(2,5,3)]),(0,[(1,1,3),(2,5,2),(1,6,4)]),(0,[(1,1,3),(2,5,4),(1,6,2)]),(0,[(1,2,3),(2,5,1)]),(2,[(0,3,4),(1,3,4),(2,6,2)]),(11,[]),(6,[(1,0,2),(1,1,2),(2,5,3)]),(6,[(1,1,2),(2,4,3),(1,0,2),(3,5,6)]),(1,[(3,3,4),(1,1,3)]),(0,[(1,2,4),(1,2,3),(2,5,3)]),(6,[(3,1,3)]),(2,[(0,3,4),(2,5,2)]),(1,[(1,1,3),(2,5,2)]),(1,[(1,1,3),(2,5,0)]),(1,[(3,0,4),(0,2,4)]),(5,[(1,1,2),(1,4,3)]),(6,[(1,1,2),(1,4,0)]),(0,[(1,1,3)]),(4,[(3,1,3)]),(6,[(3,0,3),(1,4,1)]),(5,[(1,0,3),(1,1,2)]),(0,[(1,2,4),(1,1,3)]),(5,[(1,0,3),(1,2,3)]),(0,[(1,2,4),(1,2,3)]),(0,[(1,2,4)]),(0,[(1,1,3),(1,5,4)]),(0,[(1,2,3),(2,5,4)]),(0,[(1,1,3),(1,5,2),(3,4,6)]),(2,[(3,2,4),(3,1,4)]),(2,[(3,2,4),(3,0,4)]),(0,[(1,2,3),(1,1,3),(0,5,6)]),(0,[(1,2,3),(1,1,3),(2,6,2),(1,7,4)]),(2,[(3,2,3),(3,1,3)]),(2,[(3,2,3),(3,0,3)]),(0,[(1,2,3),(1,1,3),(2,2,4),(3,7,6)]),(6,[(3,0,3),(1,1,2)]),(0,[(1,2,4),(1,5,1)]),(6,[(1,0,2),(1,1,2),(2,4,3)]),(2,[(0,1,3)]),(0,[(1,2,4),(2,5,1)]),(2,[(0,3,4),(1,3,4)]),(2,[(1,0,1),(1,3,4)]),(0,[(1,2,3),(1,1,3),(0,6,2)]),(3,[(2,1,4)]),(3,[(1,1,4),(1,2,3),(2,6,4)]),(2,[(1,0,1),(2,3,4),(1,6,2)]),(5,[(1,1,2),(1,0,3),(2,5,2)]),(3,[(1,1,4),(1,5,3)]),(0,[(2,2,4),(1,2,3),(1,1,3)]),(3,[(1,1,4),(1,3,4),(2,5,3)]),(0,[(3,2,4)]),(0,[(0,2,4)]),(0,[(2,2,4)]),(0,[(3,3,4),(1,5,2)]),(0,[(1,1,3),(3,5,2),(1,6,4),(2,7,3)]),(6,[(1,1,2),(2,4,3),(1,5,0)]),(0,[(1,1,3),(2,5,4),(1,6,3)]),(0,[(1,1,3),(2,5,4),(0,5,2)]),(0,[(1,2,3),(1,5,1)]),(0,[(1,2,3),(1,1,3),(2,5,1)]),(0,[(1,2,3),(1,1,3),(1,6,2)]),(0,[(1,2,3),(1,1,3),(1,6,4)]),(0,[(1,2,3),(1,5,4),(1,1,3)]),(0,[(1,2,3),(1,1,4),(1,1,3)]),(0,[(1,2,3),(1,1,4)]),(2,[(3,1,4),(3,2,3)]),(2,[(3,0,4),(3,2,3)]),(2,[(3,1,4),(3,2,3),(3,6,4)]),(2,[(3,0,4),(3,2,3),(3,6,4)]),(0,[(1,1,3),(2,2,4),(3,6,5)]),(6,[(3,0,3),(1,1,2),(3,4,5)]),(0,[(1,1,3),(1,2,4),(3,6,5)]),(0,[(1,1,3),(1,2,4),(0,6,5)]),(0,[(1,2,4),(1,1,3),(2,6,2)]),(0,[(1,2,4),(1,1,3),(2,6,4)]),(0,[(1,2,3),(1,1,3),(1,2,4),(0,7,6)]),(4,[(1,0,2),(1,1,2),(2,6,3)]),(4,[(1,1,2),(2,5,3),(1,0,2),(3,6,7)]),(0,[(1,2,4),(1,2,3),(2,6,4)]),(4,[(3,0,3),(1,5,1)]),(7,[(3,0,3),(1,0,3)]),(3,[(1,3,4),(1,1,4),(2,6,3),(2,6,0)]),(0,[(2,2,4),(1,1,3),(2,6,2)]),(0,[(2,2,4),(1,1,3)]),(0,[(1,1,3),(1,5,4),(3,2,6)]),(0,[(1,1,3),(3,5,2),(1,6,4)]),(2,[(1,0,1),(0,3,4)]),(0,[(1,1,3),(0,5,2)]),(0,[(1,2,3)]),(0,[(1,1,4),(1,1,3)]),(0,[(1,1,3),(2,2,4),(1,6,3)]),(0,[(3,1,4),(1,5,2)]),(0,[(2,1,3),(1,2,4)]),(0,[(3,3,4),(1,1,3)]),(0,[(2,2,3),(1,2,4)]),(0,[(2,2,4),(1,2,3)]),(0,[(1,1,3),(3,3,4),(1,6,2)]),(6,[(3,2,3),(1,4,0)]),(6,[(1,1,2),(1,4,3)]),(0,[(3,1,2),(1,5,3),(1,6,1)]),(0,[(3,1,2),(1,5,3),(3,4,6)]),(0,[(3,1,2),(1,5,4),(2,6,3)]),(0,[(3,1,2)]),(0,[(1,1,3),(3,1,2),(1,6,4)]),(0,[(3,1,2),(1,1,3)]),(0,[(3,1,2),(1,1,3),(2,6,4)]),(0,[(1,1,3),(0,5,2),(1,4,6)]),(0,[(1,1,3),(3,5,2),(2,5,4)]),(0,[(1,1,3),(0,5,2),(2,5,4),(1,7,2)]),(0,[(1,1,3),(0,5,2),(1,5,4)]),(0,[(1,2,3),(2,5,1),(1,6,4)]),(6,[(1,0,2),(1,4,1)]),(6,[(1,0,2),(1,1,2),(2,4,1)]),(6,[(1,0,2),(1,1,2),(0,4,5)]),(0,[(1,2,3),(1,1,3),(2,6,2),(0,5,6)]),(6,[(1,0,2),(1,1,2),(1,5,0)]),(0,[(1,2,3),(1,1,3),(0,6,2),(1,4,7)]),(0,[(1,2,3),(1,1,3),(1,6,4),(3,2,7)]),(6,[(1,0,2),(1,1,2),(1,5,3)]),(6,[(1,0,2),(1,4,3),(1,1,2)]),(0,[(1,2,3),(2,5,4),(2,5,0)]),(6,[(1,0,2),(3,4,3),(1,5,1)]),(0,[(1,1,4),(3,1,2),(1,6,3)]),(6,[(1,0,2),(1,1,3),(1,1,2)]),(0,[(1,1,4),(1,2,3),(2,6,4)]),(6,[(1,0,2),(1,1,3)]),(2,[(3,2,3),(0,3,4)]),(0,[(1,1,3),(2,5,2),(2,2,4),(1,7,3)]),(1,[(3,2,4),(1,1,3)]),(1,[(3,0,4),(1,1,3)]),(0,[(2,2,3)]),(0,[(1,2,4),(2,5,1),(1,6,3)]),(0,[(1,1,2),(1,5,4),(3,3,6)]),(0,[(1,2,4),(1,1,3),(0,6,2)]),(0,[(1,2,4),(1,1,3),(2,6,4),(0,6,2)]),(0,[(1,1,3),(2,5,0),(1,2,4),(3,6,7)]),(0,[(1,1,3),(2,5,2),(1,2,4),(2,7,3)]),(0,[(1,1,3),(1,2,4),(2,6,3),(0,5,2)]),(0,[(1,1,3),(1,2,4),(2,6,3),(2,5,4)]),(0,[(1,2,4),(1,5,3)]),(0,[(1,2,3),(1,1,3),(1,2,4),(3,7,6)]),(0,[(1,2,4),(1,2,3),(1,1,3),(2,7,4)]),(4,[(1,0,2),(1,1,2),(2,5,3)]),(0,[(1,2,4),(1,2,3),(1,1,3),(2,6,4)]),(7,[(1,0,3),(1,0,2),(0,5,3)]),(7,[(1,0,3),(1,1,2),(1,0,2),(0,6,3)]),(0,[(1,2,4),(2,5,0)]),(0,[(3,3,4),(1,1,3),(2,6,2)]),(0,[(3,3,4),(1,1,3),(3,6,2)]),(0,[(3,3,4),(1,1,3),(3,6,2),(1,7,4)]),(0,[(3,3,4),(1,1,3),(1,6,2),(3,4,7)]),(0,[(3,3,4),(1,1,3),(1,6,2)]),(0,[(3,3,4),(1,1,3),(0,6,2),(1,6,2)]),(0,[(3,3,4),(1,1,3),(0,6,2)]),(0,[(1,1,3),(3,3,4),(0,5,2),(1,6,7)]),(0,[(3,3,4),(1,1,3),(2,6,4),(1,5,7)]),(6,[(3,2,3),(1,1,2),(0,5,3)]),(0,[(1,1,3),(2,5,2),(3,3,4),(1,7,2)]),(0,[(1,1,3),(0,5,2),(3,3,4),(1,7,2)]),(0,[(1,1,3),(2,5,4),(3,3,4),(1,7,2)]),(0,[(3,1,2),(1,3,4),(1,5,6)]),(0,[(3,1,2),(1,3,4)]),(0,[(1,3,4),(1,1,2)]),(0,[(1,2,4),(2,5,3),(1,5,3)]),(0,[(1,2,3),(2,5,4),(1,5,4)]),(0,[(1,1,3),(3,5,2)]),(0,[(1,1,2)]),(0,[(1,1,3),(1,1,2)]),(2,[(1,0,1),(3,3,4),(1,6,2)]),(0,[(1,1,3),(3,1,2),(1,6,3)]),(2,[(1,0,1),(0,3,4),(1,3,4)]),(0,[(1,1,3),(0,5,2),(1,5,2)]),(6,[(1,0,2),(2,4,1)]),(0,[(3,1,2),(1,5,3)]),(0,[(3,1,4),(3,5,2)]),(0,[(3,1,2),(1,1,4)]),(6,[(1,1,3),(1,1,2)]),(0,[(1,1,4)]),(0,[(2,2,4),(1,5,3)]),(0,[(3,1,2),(1,5,4)]),(0,[(3,1,4)]),(0,[(2,1,3)]),(0,[(2,2,3),(1,5,4)]),(0,[(3,3,4)]),(0,[(1,3,4)]),(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,8,9,10,11,13,16,17,18,19,20,21,22,23,25,26,27,29,32,33,34,35,36,37,38,39,40,41,42,43,45,49,50,51,53,57,58,59,61],[0,1,2,3,12,14,15,24,28,30,31,44,46,47,48,52,54,55,56,60,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,562949953421312,1125899906842624,2251799813685248,9007199254740992,144115188075855872,288230376151711744,576460752303423488,2305843009213693952]
def stop_QM : List Nat := [1,2,4,8,4096,16384,32768,16777216,268435456,1073741824,2147483648,17592186044416,70368744177664,140737488355328,281474976710656,4503599627370496,18014398509481984,36028797018963968,72057594037927936,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 283 283 4194303 42 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,1099511889920,70368760954884,4503600701112576,288230444871204864,4398047559680,281475043819536,18014402804450304,274877972480,17592190238721,1125900175278144,72057611217801216,1099511889920,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0,2,4,5,3,6,7,14,9,10,11,12,8,16,19],[20,17,13,23,18,22,25,26,47,61,52,32,27,29,21,30],[48,28,34,15,40,66,24,37,327,35,38,41,43,283,287,44],[45,285,288,289,291,33,42,60,286,290,298,31,284,312,359,296],[297,300,305,319,334,371,399,444,49,58,73,294,295,299,323,332],[333,343,348,350,362,377,395,400,39,53,59,293,303,304,313,315],[317,320,325,335,336,342,358,360,361,368,372,394,396,411,443,447],[462,50,56,74,108,292,301,302,306,311,324,326,328,330,331,338],[341,346,349,355,363,365,366,367,370,373,375,376,384,385,387,392],[393,402,403,405,446,452,461,469,694,712,51,57,63,78,79,89],[92,93,96,307,308,309,310,314,316,329,340,347,351,352,357,369],[374,378,380,382,401,404,406,407,410,422,439,440,442,445,450,468],[671,54,68,75,90,318,322,337,344,345,356,364,379,381,383,386],[388,391,398,408,420,423,429,436,451,454,456,458,459,460,463,464],[466,467,482,672,703,710,714,716,62,67,71,80,82,112,113,195],[321,339,353,354,389,390,397,409,412,413,414,415,421,430,431,433],[434,435,437,441,448,453,455,465,470,621,624]]
def stop_d_4 : List (List Nat) := [[Js,Jb,Jc,Jx,JM],[Qr,KG,Ja,Jh,Jf],[Ju,Jb,JA,Jx,Jh],[Jp,JC,Ja,JD,Jh],[Jp,Jw,Ja,JD,Jh],[Jp,Jw,Ja,Jx,Jh],[Jp,Jc,JA,Jx,Jh],[Jb,Jc,JP,Jx,Jf],[Jb,Jc,Ja,QN,JM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[JW,Jb,Jc,Ja,Jx,Jh],[J8,Jb,Jc,JP,Ja,Jf],[J8,Jc,Jj,Ja,Jh,Jf],[Jo,Jt,Jc,Jj,Ja,Jf],[Jo,Jl,Jp,Jw,Ja,Je],[Jo,Js,Jb,Jc,Ja,JM],[Jo,Ju,Jb,JA,Ja,Jh],[Jo,Jp,Jw,Ja,Jh],[Jo,Jp,Jc,JA,Ja,Jh],[Jo,Jb,Jc,JP,Ja,Jf],[Jo,Jc,Jj,Ja,JQ,Jf],[Jo,Jc,Jj,Ja,JJ,Jf],[Jo,Jc,Jj,Ja,JM,Jh],[Kk,Jc,Jj,Ja,Jh,Jf],[KR,Jb,Jc,Ja,JM],[Jq,Jk,Jb,Jc,JD,Jd],[Jq,JO,Jb,Jc,Ja,Jn],[Jq,JO,Jc,Jj,Jd,Jf],[Jq,Ju,Jb,Ja,JD,Jd],[Jq,Jp,Jc,Ja,JD,Jd],[Jq,Jc,Jj,Ja,Jn,JG],[Jq,Jc,Jj,JX,Jd,Jf],[Km,Jc,Jj,Ja,Jd,Jf],[Km,Jc,Jj,JX,Jd,Jf],[Jt,Jk,Jb,Jc,Ja,Jn],[Jt,Jk,Jc,Jj,Jd,Jf],[Jt,Jc,Jj,Ja,Jn,Jf],[Ke,Jb,Jc,JP,Ja,Jf],[Jl,Jv,JC,Ja,Jh,Jf],[Jl,Jv,JC,Ja,Jf],[Jl,Jv,Jw,Ja,Jh,Jf],[Jl,Jp,JC,Ja,Jh,Jf],[Jl,Jp,Jw,Ja,Jh,Jf],[Jl,Jb,Jc,JP,Ja,Jf],[Js,Jv,JC,Ja,Jd,Jf],[Js,Jb,Jc,Jx,Jh,Jf],[Js,Jc,Jj,Ji,Jh,Jf],[Jk,Qp,Jb,Jc,Jd,Jf],[Jk,K2,Jb,Jc,Jd,Ko],[Jk,KF,Jc,Jj,Jd,Jf],[Jk,JE,Jb,Ja,Jd,JM],[Jk,Jv,JC,Ja,Jd,Jf],[Jk,Jv,Jc,Ja,Jd,JM],[Jk,Jp,Jw,Ja,Kf,Jd],[Jk,Jp,Jw,Ja,Jd,Jh],[Jk,Jb,Jc,J5,JJ,Jf],[Jk,Jb,Jc,0xf0f000f0f0ff00f0,Jd,Jf],[Jk,Jb,Jc,JP,Ji,Jf],[Jk,Jb,Jc,Ja,JD,Jh],[Jk,Jb,Jc,Ja,JQ,Jn],[Jk,Jb,Jc,Ja,Jn,JJ],[Jk,Jb,Jc,Ja,Kg,Jh],[Jk,Jb,Jc,Jx,Jh,Jf],[Jk,Jc,Jj,Je,Jn,Ji],[Jk,Jc,Jj,Jd,JJ,Jf],[Jk,Jc,Jj,Ji,Jh,Jf],[JO,Qs,Jc,Ja,Je,Jn],[JO,Jb,Jc,Ja,KJ,Jn],[JO,Jb,Jc,Ja,Jn,JM],[JO,Jc,Jj,Ja,Je,Jn],[Qn,Jb,Jc,Ja,Kf,Jd],[K1,JE,Jb,Ja,Jd,Jf],[K1,Jv,Jc,Ja,Jd,Jf],[Qp,Jb,Jc,Jd,Jf],[Qr,KG,Ja,Je,Jd,Jf],[KG,Jb,Ja,Jh,Jf],[Qv,Jb,Ja,Jh,Jf],[JE,Jb,Jy,Ji,Jf],[JE,Jb,JP,Ja,Jd,Jf],[JE,Jb,Ja,JD,Jh,Jf],[JE,Jb,Ja,Jx,Jh,Jf],[Ju,Jb,JP,Ja,Jd,Jf],[Ju,Jb,JA,Jx,Je,Jd],[Ju,Jb,Ja,KI,Jd,Jh],[Ju,Jb,Ja,JD,Jh],[Ju,Jb,Ja,JD,Jh,Jf],[Ju,Jb,Ja,Jx,Jh,Jf],[JK,JS,Ja,Jh,Jf],[Jv,JC,Ja,Ji,Jf],[Jv,Jc,Jy,Ji,Jf],[Jv,Jc,JP,Ja,Jd,Jf],[Jv,Jc,Ja,JD,Jh,Jf],[Jv,Jc,Ja,Jx,Jh,Jf],[Jp,Jw,Ja,JD,Je,Jd],[Jp,Jw,Ja,Jx,Je,Jd],[Jp,Jc,JP,Ja,Jd,Jf],[Jp,Jc,JA,Jx,Je,Jd],[Jp,Jc,Ja,KI,Jd,Jh],[Jp,Jc,Ja,JD,Jh],[Jp,Jc,Ja,JD,Jh,Jf],[Jp,Jc,Ja,Jx,Jh,Jf],[QA,Jc,Jy,Ja,Jd,Jf],[Jb,JC,JP,Ja,Jd,Jf],[Jb,JC,Ja,JD,Jh,Jf],[Jb,JC,Ja,Jx,Jh,Jf],[Jb,QD,Jy,Ja,Jd,Jf],[Jb,Jw,JP,Ja,Jd,Jf],[Jb,Jw,Ja,JD,Jh,Jf],[Jb,Jw,Ja,Jx,Jh,Jf],[Jb,Jc,J5,Ja,JJ,Jf],[Jb,Jc,QH,Ja,Je,Jg],[Jb,Jc,QH,Ja,Je,Jf],[Jb,Jc,QI,Ja,Jn,JG],[Jb,Jc,Jy,JX,Jd,Jf],[Jb,Jc,Jy,Jx,Jd,Jf],[Jb,Jc,Jy,Jx,Jh,Jf],[Jb,Jc,JP,Ja,Jn,Jf],[Jb,Jc,JP,Ja,Ji,Jf],[Jb,Jc,JP,JX,Jd,Jf],[Jb,Jc,JA,Jx,Jh,Jf],[Jb,Jc,Ja,KI,Jn,Jh],[Jb,Jc,Ja,JD,JM,Jh],[Jb,Jc,Ja,JD,Jh,JV],[Jb,Jc,Ja,K9,Jh,Jf],[Jb,Jc,Ja,Jx,JM,Jh],[Jb,Jc,Ja,QN,Je,Jn],[Jc,Jj,JP,Ja,Jd,Jf],[Jc,Jj,Ja,JD,Jh,Jf],[Jc,Jj,Ja,Jx,Jh,Jf],[Jc,Jj,Ja,Je,Jn,J6],[Jc,Jj,Ja,Jn,JJ,Jf],[Jc,Jj,Ja,Jd,QW,Jf],[Jc,Jj,Ja,Kg,Jh,Jg],[Jc,Jj,Ja,Kg,Jh,Jf],[Jc,Jj,Ja,Kz,Jh,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 118 [0xed2860dfea0dfa3f,0xd203c07d56d22d01,0xdd2316727209ded8,0x2313ed01012d013d,0x3010fe1f10f01020,0x102f0df06b50df10,0xf6d2ac2ac626d020,0x2f0df01010e1f0e1,0xd628d7d73d201060,0x23d02dd08d7d3d2d,0x8d0860dfea0df07d,0x000026219d72d26d]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 125 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[JW,Jo,Jb,Jc,Ja,Jh],[JW,Jq,Jk,Jb,Jc,Ja,Jd],[JW,Jq,Jc,Jj,Ja,Jd,Jf],[JW,Jk,Jb,Jc,Ja,Kf,Jd],[JW,Jk,Jb,Jc,Ja,Jd,Jh],[JW,Jk,Jc,Jj,Ja,Je,Jd],[JW,Jb,Jc,Jy,Ja,Jd,Jf],[JW,Jb,Jc,Ja,Jx,Je,Jd],[JI,Jk,Jc,Jj,Ja,Je,Jd],[JI,Jb,Jc,Ja,Jx,Je,Jd],[J3,Jl,Jb,Jc,Ja,Jh,Jf],[J3,Jb,Jc,Jy,Ja,Jd,Jf],[J3,Jc,Jj,Ja,Jd,Jh,Jf],[J7,Jk,Jb,Jc,Jd,Jf],[J7,JE,Jb,Ja,Jd,Jf],[J7,Ju,Jb,Ja,Jd,Jf],[J7,Jv,Jc,Ja,Jd,Jf],[J7,Jp,Jc,Ja,Jd,Jf],[J8,Jk,Jb,Jc,Ja,Jh,Jf],[J8,Jb,Jc,J5,Ja,Je,Jg],[J8,Jb,Jc,J5,Ja,Je,Jf],[J8,Jb,Jc,Ja,Jh,Jf],[J8,Jc,Jj,Ja,Je,Jd,Jg],[J8,Jc,Jj,Ja,Je,Jd,Jf],[JB,Jk,Jb,Jc,Jd,Ko],[JB,0x3333330333003300,Jb,Ja,Jd,Ko],[JB,0x5555550555005500,Jc,Ja,Jd,Ko],[0x0000ff0000ffff00,Jb,Jc,Ja,Jn,Jf],[0x0000ff0f0000ff00,Jk,Jb,Jc,Ja,Jd,Jf],[Jo,Jq,Jl,Jb,Jc,Ja,Jf],[Jo,Jq,Jc,Jj,Ja,Jd,Jf],[Jo,Jt,Jb,Jc,Ja,Jf],[Jo,Jl,Ju,Jb,Ja,Je,Jf],[Jo,Jl,Jp,Jc,Ja,Je,Jf],[Jo,Jl,Jb,Jw,Ja,Je,Jf],[Jo,Jl,Jb,Jc,Ja,JQ,Jf],[Jo,Jl,Jb,Jc,Ja,Jh,Jf],[Jo,Jl,Jc,Jj,Ja,Je,Jf],[Jo,KY,Jb,Jc,Ja,Je,Jf],[Jo,Js,Jb,Jc,Ja,Jh,Jf],[Jo,Jk,Jb,Jc,Ja,Jh,Jf],[Jo,KE,Jb,Jc,Ja,Je,Jg],[Jo,KE,Jb,Jc,Ja,Je,Jf],[Jo,JE,Jb,Ja,Jh,Jf],[Jo,Ju,Jb,JA,Ja,Je,Jd],[Jo,Ju,Jb,Ja,Jh,Jf],[Jo,Jv,Jc,Ja,Jh,Jf],[Jo,Jp,Jw,Ja,Je,Jd],[Jo,Jp,Jc,JA,Ja,Je,Jd],[Jo,Jp,Jc,Ja,Jh,Jf],[Jo,Jb,JC,Ja,Jh,Jf],[Jo,Jb,Jw,Ja,Jh,Jf],[Jo,Jb,Jc,JL,Ja,Jh,Jf],[Jo,Jb,Jc,K6,Ja,Jh,Jf],[Jo,Jb,Jc,J5,Ja,Je,Jf],[Jo,Jb,Jc,Jy,Ja,Jd,Jf],[Jo,Jb,Jc,Jy,Ja,Jh,Jf],[Jo,Jb,Jc,JA,Ja,Jh,Jf],[Jo,Jb,Jc,Ja,Jx,Jh,Jf],[Jo,Jb,Jc,Ja,JQ,Jf],[Jo,Jb,Jc,Ja,Jn,Jh],[Jo,Jb,Jc,Ja,JJ,Jf],[Jo,Jb,Jc,Ja,JM,Jh],[Jo,Jc,Jj,Ja,Je,Ji,Jg],[Jo,Jc,Jj,Ja,Je,Ji,Jf],[Jo,Jc,Jj,Ja,Jd,Jh,Jf],[Jo,Jc,Jj,Ja,Jh,Jg,Jf],[Jo,Jc,Jj,Ja,Jh,Jf],[Kk,Jl,Jb,Jc,Ja,Je,Jg],[Kk,Jl,Jb,Jc,Ja,Je,Jf],[Kk,Jb,Jc,Ja,Jh,Jf],[Kk,Jc,Jj,Ja,Je,Jd,Jg],[Kk,Jc,Jj,Ja,Je,Jd,Jf],[KR,Jb,Jc,Ja,Je,Jn],[KR,Jb,Jc,Ja,Je,Jd],[Jq,Ke,Jk,Jb,Jc,Jd,Jf],[Jq,Ke,Jb,Jc,Ja,Jd,Jf],[Jq,Jl,Jk,Jb,Jc,Jd,Jf],[Jq,Jl,Ju,Jb,Ja,Jd,Jf],[Jq,Jl,Jp,Jc,Ja,Jd,Jf],[Jq,Jl,Jb,Jc,Ja,Jn,Jf],[Jq,Jk,KF,Jb,Jc,Jd,Jf],[Jq,Jk,Ju,Jb,Ja,Jd,Jf],[Jq,Jk,Ju,Jb,Jd,Jf],[Jq,Jk,Jp,Jc,Ja,Jd,Jf],[Jq,Jk,Jp,Jc,Jd,Jf],[Jq,Jk,Jb,Jw,Jd,Jf],[Jq,Jk,Jb,Jc,J5,Jd,Jf],[Jq,Jk,Jb,Jc,Ja,Jn,Jd],[Jq,Jk,Jc,Jj,Jd,Jf],[Jq,JO,Jb,Jc,Ja,Jd,Jf],[Jq,JO,Jb,Jc,Jd,Jf],[Jq,Ju,Jb,JA,Jd,Jf],[Jq,Jp,Jw,Ja,Jd,Jf],[Jq,Jp,Jc,JA,Jd,Jf],[Jq,Jb,Jc,J5,Ja,Jd,Jf],[Jq,Jb,Jc,Ja,JX,Jd,Jf],[Jq,Jb,Jc,Ja,JD,Jd,Jf],[Jq,Jb,Jc,Ja,Jx,Jd,Jf],[Jq,Jb,Jc,Ja,Jn,JG],[Jq,Jb,Jc,JX,Jd,Jf],[Jq,Jc,Jj,Ja,Jn,Jd,Jf],[Jq,Jc,Jj,Ja,Jd,Jf,JG],[Km,Jb,Jc,Ja,JX,Jd,Jf],[Km,Jb,Jc,Ja,Jd,Jf],[Km,Jb,Jc,JX,Jd,Jf],[Km,Jc,Jj,Ja,Je,Jd,Jg],[Qh,Jb,Jc,Ja,Jd,Jf],[0x00f000ff00f000f0,Jb,Jc,Ja,Jx,Jd,Jf],[Jz,JK,JS,Ja,Je,Jg],[Jt,Jl,Jb,Jc,Ja,Jd,Jf],[Jt,Jl,Jb,Jc,Ja,Jh,Jg],[Jt,Js,Jb,Jc,Ja,Jd,Jg],[Jt,Jk,Jb,Jc,Ja,Jd,Jg],[Jt,Jk,Jb,Jc,Ja,Jd,Jf],[Jt,Jk,Jb,Jc,Jd,Jf],[Jt,JR,Jb,Ja,Jd,Jf],[Jt,JR,Jb,Ja,Jh,Jg],[Jt,Ju,Jb,Ja,Jd,Jf],[Jt,JK,Jc,Ja,Jd,Jf],[Jt,JK,Jc,Ja,Jh,Jg],[Jt,Jp,Jc,Ja,Jd,Jf],[Jt,Jb,JS,Ja,Jd,Jf],[Jt,Jb,Jw,Ja,Jd,Jf],[Jt,Jb,Jc,JA,Jd,Jf],[Jt,Jb,Jc,Ja,Jn,Jf],[Jt,Jc,Jj,Ja,Jd,Ji,Jf],[Jt,Jc,Jj,Ja,Jd,Jh,Jg],[Jt,Jc,Jj,Ja,Jd,JF,Jg],[Jt,Jc,Jj,Ja,Jd,Jg,Jf],[Jt,Jc,Jj,Ja,Jd,Jf],[Jt,Jc,Jj,Ja,Ji,Jh,Jg],[Ka,JK,JS,Ja,Je,Jd],[Qk,Jc,Jj,Ja,Je,Jd,Jg],[Qm,Jc,Jj,Ja,Je,Jd,Jg],[Ke,Jk,Jb,Jc,Ja,Jh,Jf],[Ke,Jb,Jc,Ja,Je,J6,Jg],[Ke,Jb,Jc,Ja,Je,J6,Jf],[Ke,Jb,Jc,Ja,Jh,Jf],[Jl,Jk,Jb,Jc,Ja,Je,Jn],[Jl,Jk,Jb,Jc,Ja,Jh,Jf],[Jl,KE,Jb,Jc,Ja,Je,Jf],[Jl,Qq,Jb,Jc,Ja,Jd,Jf],[Jl,JE,Jb,Ja,Jh,Jf],[Jl,Ju,Jb,Ja,Jh,Jf],[Jl,Jv,JC,Ja,Je,Jh,Jg],[Jl,Jv,JC,Ja,Je,Jg],[Jl,Jv,Jc,Ja,Jh,Jf],[Jl,Jp,Jw,Ja,Je,Jd,Jf],[Jl,Jp,Jc,Ja,Jh,Jf],[Jl,Jb,JC,Ja,Jh,Jf],[Jl,Jb,Jw,Ja,Jh,Jf],[Jl,Jb,Jc,Ja,JD,Jh,Jf],[Jl,Jb,Jc,Ja,Je,Jn,JV],[Jl,Jb,Jc,Ja,Je,J6,Jg],[Jl,Jb,Jc,Ja,Je,J6,Jf],[Jl,Jb,Jc,Ja,Jd,JJ,Jf],[Jl,Jb,Jc,Ja,Ji,Jh,Jf],[Jl,Jb,Jc,Ja,JM,Jh,Jf],[Jl,Jb,Jc,Ja,Jh,JF,Jf],[Jl,Jb,Jc,Ja,Jh,JH,Jf],[Jl,Jb,Jc,Ja,Jh,Jf,Q3],[Jl,Jb,Jc,Ja,Jh,Jf,JV],[Jl,Jb,Jc,Ja,Jh,Jf,JG],[Jl,Jb,Jc,Ji,Jh,Jf],[Jl,Jc,Jj,Ja,Jh,Jf],[KY,Jb,Jc,Ja,Jh,Jf],[0x0f0f0f000f000f00,Jb,Jc,Ja,Jd,Jh,Jf],[Js,Qo,Jb,Jc,Je,Jd,Jg],[Js,0x0f0ffff00f0ffff0,Jb,Jc,Je,Jd,Jg],[Js,JE,Jb,Ja,Jd,Jh,Jf],[Js,Ju,Jb,Ja,Jd,Jh,Jf],[Js,Jv,JC,Ja,Je,Jd,Jg],[Js,Jv,Jc,Ja,Jd,Jh,Jf],[Js,Jp,Jc,Ja,Jd,Jh,Jf],[Js,Jb,JC,Ja,Jd,Jh,Jf],[Js,Jb,Jw,Ja,Jd,Jh,Jf],[Js,Jb,Jc,Ja,Jn,Jh,Jf],[Js,Jb,Jc,Ja,Jd,JM,Jf],[Js,Jb,Jc,Ja,Ji,Jh,Jf],[Js,Jb,Jc,Je,Jd,KC],[Js,Jb,Jc,Je,Jd,Kd],[Js,Jb,Jc,Je,JU,Jg],[Js,Jb,Jc,Ji,Jh,Jf],[Js,Jc,Jj,Ja,Jd,Jh,Jf],[Js,Jc,Jj,Je,Jd,Ji,Jg],[Js,Jc,Jj,Je,Jd,JF,Jg],[Js,Jc,Jj,Je,Jd,Jg,JH],[Js,Jc,Jj,Je,Ji,Jh,Jg],[0x0f0f0f000fff0f00,Jb,Jc,Ja,Jd,Jh,Jf],[Jk,Qn,Jb,Jc,Ja,Je,Jd],[Jk,0x0f0f0f0fffff0f00,Jb,Jc,Ja,Je,Jd],[Jk,K2,Jb,Jc,Je,Jd,Jg],[Jk,K2,Jb,Jc,Je,Jd,Jf],[Jk,KF,Jb,Jc,Ja,Jd,Jf],[Jk,KF,Jb,Jc,Jd,Jf],[Jk,JE,Jb,Ja,Jd,Jh,Jf],[Jk,Ju,Jb,Ja,Je,Jn,Jd],[Jk,Ju,Jb,Ja,Kf,Jd,Jf],[Jk,Ju,Jb,Ja,Jd,Jh,Jf],[Jk,Jv,Jc,Ja,Jd,Jh,Jf],[Jk,Jp,Jw,Ja,Je,Jd],[Jk,Jp,Jc,Ja,Je,Jn,Jd],[Jk,Jp,Jc,Ja,Kf,Jd,Jf],[Jk,Jp,Jc,Ja,Jd,Jh,Jf],[Jk,Jb,JC,Ja,Jd,Jh,Jf],[Jk,Jb,Jw,Ja,Je,Jn,Jd],[Jk,Jb,Jw,Ja,Kf,Jd,Jf],[Jk,Jb,Jw,Ja,Jd,Jh,Jf],[Jk,Jb,Jc,J5,Ja,Je,Jn],[Jk,Jb,Jc,J5,Je,Ji,Jg],[Jk,Jb,Jc,J5,Je,Ji,Jf],[Jk,Jb,Jc,JP,Ja,Jd,Jf],[Jk,Jb,Jc,Ja,JD,Je,Jd],[Jk,Jb,Jc,Ja,Je,Jn,J6],[Jk,Jb,Jc,Ja,Je,Jn,Ji],[Jk,Jb,Jc,Ja,Je,Jd,Kg],[Jk,Jb,Jc,Ja,JQ,Jd,Jg],[Jk,Jb,Jc,Ja,JQ,Jd,Jf],[Jk,Jb,Jc,Ja,Kf,Jn,Jd],[Jk,Jb,Jc,Ja,0xfff0ff00ffffff00,Jd,Jf],[Jk,Jb,Jc,Ja,Jn,Jd,JM],[Jk,Jb,Jc,Ja,Jn,Jd,Jh],[Jk,Jb,Jc,Ja,Jn,Jh,Jf],[Jk,Jb,Jc,Ja,Jd,JJ,Jf],[Jk,Jb,Jc,Ja,Jd,JM,Jh],[Jk,Jb,Jc,Ja,Jd,0xffffff0fffffff00,Jf],[Jk,Jb,Jc,Ja,Ji,Jh,Jf],[Jk,Jb,Jc,Jx,Je,Jd,Jg],[Jk,Jb,Jc,Jx,Je,Jd,Jf],[Jk,Jb,Jc,Je,Jn,Ji],[Jk,Jb,Jc,Jd,JJ,Jf],[Jk,Jb,Jc,Ji,Jh,Jf],[Jk,Jc,Jj,Ja,Je,Jn,Jd],[Jk,Jc,Jj,Ja,Kf,Jd,Jf],[Jk,Jc,Jj,Ja,Jd,Jh,Jf],[Jk,Jc,Jj,Je,Jd,Ji,Jg],[Jk,Jc,Jj,Je,Jd,Ji,Jf],[JO,JE,Jb,Ja,Je,Jd,Jg],[JO,Jv,Jc,Ja,Je,Jd,Jg],[JO,Jb,JC,Ja,Je,Jd,Jg],[JO,Jb,Jc,Ja,Je,Kc,Jd],[JO,Jb,Jc,Ja,Je,Jn],[JO,Jb,Jc,Ja,Je,Jn,Jd],[JO,Jb,Jc,Ja,KJ,Jd,Jf],[JO,Jb,Jc,Ja,Jd,Jh,Jf],[JO,Jc,Jj,Ja,Je,Jd,Jg],[JO,Jc,Jj,Ja,Je,Jd,Jf],[Qo,Jb,Jc,Je,Jd,Jg],[K1,Jb,Jc,Ja,Jd,Jh,Jf],[J4,JR,Jb,Ja,Je,Ji,Jg],[J4,JR,Jb,Ja,Je,Jg],[J4,JK,Jc,Ja,Je,Ji,Jg],[J4,JK,Jc,Ja,Je,Jg],[J4,Jb,Jc,Je,Jd,Kd],[J4,Jb,Jc,Je,Jd,Jf],[Kq,Ju,Jb,Ja,Je,Jd,Jf],[Kq,Jp,Jc,Ja,Je,Jd,Jf],[Kq,Jb,Jc,Ja,Jd,Jh,Jf],[KE,Jb,Jc,Ja,Je,Jd,Jf],[JR,Jb,Ja,Ji,Jh,Jf],[KG,Jb,Ja,Je,Jd,Jf],[Qv,Jb,Ja,Je,Jh,Jg],[JE,Jb,Jy,Ja,Jd,Jh,Jf],[JE,Jb,Jy,Ja,Jd,Jg,Jf],[JE,Jb,Jy,Ja,Jd,Jf],[JE,Jb,Jy,Je,Ji,Jg],[JE,Jb,JA,Ja,Jd,Jh,Jf],[JE,Jb,Ja,Je,Jd,KC],[JE,Jb,Ja,Jn,Jh,Jf],[JE,Jb,Ja,Jd,JM,Jf],[JE,Jb,Ja,Ji,Jh,Jf],[0x3333330033ff3300,Jb,Ja,Jd,Jh,Jf],[Ju,Jb,Jy,Ja,Jd,Jh,Jf],[Ju,Jb,Jy,Ja,Jd,Jf],[Ju,Jb,JA,Ja,Jd,Jh,Jg],[Ju,Jb,JA,Ja,Jd,Jh,Jf],[Ju,Jb,Ja,JD,Je,Jd],[Ju,Jb,Ja,JD,Je,Jd,Jf],[Ju,Jb,Ja,Jx,Je,Jd,Jg],[Ju,Jb,Ja,Jx,Je,Jd,Jf],[Ju,Jb,Ja,Je,Jd,Kn],[Ju,Jb,Ja,JQ,Jd,Jf],[Ju,Jb,Ja,Kx,Jd,Jf],[Ju,Jb,Ja,Jn,Jh,Jf],[Ju,Jb,Ja,Jd,JJ,Jf],[Ju,Jb,Ja,Ji,Jh,Jf],[0x333333f0333333f0,Jb,Ja,Je,Jd,Jg],[0x333333ff33003300,Jb,Ja,Jd,Jh,Jf],[JK,JS,Ja,Je,Jd,Jf],[JK,JS,Ja,Je,Jh,Jg],[JK,Jc,Ja,Ji,Jh,Jf],[Jv,JC,Ja,Je,Ji,Jg],[Jv,JC,Ja,Jd,Jh,Jf],[Jv,JC,Ja,Jd,Jg,Jf],[Jv,JC,Ja,Jd,Jf],[Jv,Jw,Ja,Jd,Jh,Jf],[Jv,Jc,Jy,Ja,Jd,Jh,Jf],[Jv,Jc,Jy,Ja,Jd,Jg,Jf],[Jv,Jc,Jy,Ja,Jd,Jf],[Jv,Jc,Jy,Je,Ji,Jg],[Jv,Jc,JA,Ja,Jd,Jh,Jf],[Jv,Jc,Ja,Je,Jd,KC],[Jv,Jc,Ja,Jn,Jh,Jf],[Jv,Jc,Ja,Jd,JM,Jf],[Jv,Jc,Ja,Ji,Jh,Jf],[Qx,QE,Ja,Je,Jd,Jg],[Jp,JC,Ja,Jd,Jh,Jf],[Jp,Jw,Ja,Jd,Jh,Jg],[Jp,Jw,Ja,Jd,Jh,Jf],[Jp,Jc,Jy,Ja,Jd,Jh,Jf],[Jp,Jc,Jy,Ja,Jd,Jf],[Jp,Jc,JA,Ja,Jd,Jh,Jg],[Jp,Jc,JA,Ja,Jd,Jh,Jf],[Jp,Jc,Ja,JD,Je,Jd],[Jp,Jc,Ja,JD,Je,Jd,Jf],[Jp,Jc,Ja,Jx,Je,Jd,Jg],[Jp,Jc,Ja,Jx,Je,Jd,Jf],[Jp,Jc,Ja,Je,Jd,Kn],[Jp,Jc,Ja,JQ,Jd,Jf],[Jp,Jc,Ja,Kx,Jd,Jf],[Jp,Jc,Ja,Jn,Jh,Jf],[Jp,Jc,Ja,Jd,JJ,Jf],[Jp,Jc,Ja,Ji,Jh,Jf],[0xaaaaa0a0aaffa0f0,Jc,Ja,Je,Jd,Jf],[QA,Jc,Ja,Jd,Jh,Jf],[Jb,JS,Ja,Ji,Jh,Jf],[Jb,0xccccc0c0ccffc0f0,Ja,Je,Jd,Jf],[Jb,JC,Ja,Jn,Jh,Jf],[Jb,JC,Ja,Jd,JM,Jf],[Jb,JC,Ja,Ji,Jh,Jf],[Jb,QD,Ja,Jd,Jh,Jf],[Jb,Jw,Ja,JD,Je,Jd,Jf],[Jb,Jw,Ja,Jx,Je,Jd,Jg],[Jb,Jw,Ja,Jx,Je,Jd,Jf],[Jb,Jw,Ja,JQ,Jd,Jf],[Jb,Jw,Ja,Jn,Jh,Jf],[Jb,Jw,Ja,Jd,JJ,Jf],[Jb,Jw,Ja,Ji,Jh,Jf],[Jb,Jc,J5,Ja,Je,Ji,Jf],[Jb,Jc,QI,Ja,Jn,Jd,Jf],[Jb,Jc,Jy,Ja,Jn,Jd,Jf],[Jb,Jc,Jy,Ja,Jn,Jh,Jf],[Jb,Jc,Jy,Ja,Jd,Jf,JG],[Jb,Jc,Jy,Jd,Ji,Jf],[Jb,Jc,Jy,Jd,JF,Jf],[Jb,Jc,Jy,Jd,Jf,JV],[Jb,Jc,Jy,Ji,Jh,Jf],[Jb,Jc,JP,Ja,Jd,Jh,Jf],[Jb,Jc,JP,Ja,Jd,Jg,Jf],[Jb,Jc,JP,Ja,Jd,Jf],[Jb,Jc,JA,Ja,Jn,Jh,Jg],[Jb,Jc,JA,Ja,Jn,Jh,Jf],[Jb,Jc,JA,Jx,Je,Jd,Jg],[Jb,Jc,JA,Jx,Je,Jd,Jf],[Jb,Jc,JA,Jd,JJ,Jf],[Jb,Jc,JA,Ji,Jh,Jf],[Jb,Jc,K7,Jd,Jh,Jf],[Jb,Jc,Ja,JX,Jd,Jh,Jf],[Jb,Jc,Ja,KI,Jd,Jh,Jf],[Jb,Jc,Ja,JD,Je,Jd,JH],[Jb,Jc,Ja,JD,Je,Jd,JV],[Jb,Jc,Ja,JD,JQ,Jd,Jf],[Jb,Jc,Ja,JD,Jd,Jh,Jf],[Jb,Jc,Ja,JD,Jh,Jg,Jf],[Jb,Jc,Ja,JD,Jh,Jf],[Jb,Jc,Ja,K9,Je,Jd,Jf],[Jb,Jc,Ja,K9,Je,Jh,Jg],[Jb,Jc,Ja,Jx,Je,Jn,Jd],[Jb,Jc,Ja,Jx,Jd,Jh,Jf],[Jb,Jc,Ja,Jx,Jh,Jg,Jf],[Jb,Jc,Ja,Jx,Jh,Jf],[Jb,Jc,Ja,Je,Jn,J6],[Jb,Jc,Ja,JQ,Jn,Jf],[Jb,Jc,Ja,KJ,Jd,Jf],[Jb,Jc,Ja,J1,KA,Jf],[Jb,Jc,Ja,J1,Jh,Jf],[Jb,Jc,Ja,Jn,JJ,Jf],[Jb,Jc,Ja,Jn,JM,JG],[Jb,Jc,Ja,Ky,KA,Jf],[Jb,Jc,Ja,Ky,Jh,Jf],[Jb,Jc,Ja,QV,Jh,Jf],[Jb,Jc,Ja,Jd,QW,Jf],[Jb,Jc,Ja,Jd,QX,Jf],[Jb,Jc,Ja,Jd,Kn,Jh],[Jb,Jc,Ja,Jd,Kn,Ko],[Jb,Jc,Ja,Jd,KA,Jf],[Jb,Jc,Ja,Jd,Q1,Jf],[Jb,Jc,Ja,Jd,Jh,Qe],[Jb,Jc,Ja,Jd,KB,Jf],[Jb,Jc,Ja,Jd,Ko,Qe],[Jb,Jc,Ja,Ks,Jh,Jf],[Jb,Jc,Ja,Ks,KB,Jf],[Jb,Jc,Ja,JU,Jh,Jf],[Jb,Jc,Ja,JU,KB,Jf],[Jb,Jc,Ja,Kg,Jh,Jg],[Jb,Jc,Ja,Kg,Jh,Jf],[Jb,Jc,Ja,Kz,Jh,Jf],[Jb,Jc,Ja,Qd,Jh,Jf],[Jb,Jc,JX,Jd,Jh,Jf],[Jb,0xccccccffcc00cc00,Ja,Jd,Jh,Jf],[0xaaaaaaffaa00aa00,Jc,Ja,Jd,Jh,Jf],[Jc,Jj,Ja,JX,Je,Jd,Jf],[Jc,Jj,Ja,Ku,Je,Jd,Jf],[Jc,Jj,Ja,QK,Je,Jd,Jg],[Jc,Jj,Ja,JD,Je,Jd,Jf],[Jc,Jj,Ja,Jx,Je,Jd,Jg],[Jc,Jj,Ja,Jx,Je,Jd,Jf],[Jc,Jj,Ja,Je,Kc,Jd,JH],[Jc,Jj,Ja,Je,Kc,Jd,JG],[Jc,Jj,Ja,Je,QQ,Jd,Jg],[Jc,Jj,Ja,Je,QT,Jd,Jg],[Jc,Jj,Ja,Je,Jn,Jd,JV],[Jc,Jj,Ja,Je,Jn,Ji,Jf],[Jc,Jj,Ja,Je,Jn,JG],[Jc,Jj,Ja,Je,Jd,J6,Jg],[Jc,Jj,Ja,Je,Jd,J6,Jf],[Jc,Jj,Ja,Je,Jd,Kg,Jg],[Jc,Jj,Ja,Je,Jd,Kg,Jf],[Jc,Jj,Ja,Je,Jd,Kz,Jf],[Jc,Jj,Ja,Kc,Jd,Jf],[Jc,Jj,Ja,JQ,Jd,Jf],[Jc,Jj,Ja,Jn,Jh,Jf],[Jc,Jj,Ja,Jd,JJ,Jf],[Jc,Jj,Ja,Jd,Ji,Jh,Jf],[Jc,Jj,Ja,Jd,JM,Jh,Jf],[Jc,Jj,Ja,Jd,Jh,JF,Jf],[Jc,Jj,Ja,Jd,Jh,JH,Jf],[Jc,Jj,Ja,Jd,Jh,Jf,JV],[Jc,Jj,Ja,Jd,Jh,Jf,JG],[Jc,Jj,Ja,Ji,Jh,Jg,Jf],[Jc,Jj,Ja,Ji,Jh,Jf],[Jc,Jj,JX,Je,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 125) (nx := stop_x_5) (decHints stop_P 1960 [0x15170f71022d089f,0x9c2103161f222f15,0x832d749f168f19c1,0x201b50df0164f62f,0x50df209c010b50df,0x12013b0f90df010b,0x201b50df1209c010,0x0f182f760dfda0df,0x505015f39f210f09,0xde0df6d010080df0,0xf5bf6d1321532120,0x01e0df120160960d,0x012102e0df120102,0x0dfdd001f2720102,0x2f23d023d020209e,0x3f082f207da8f100,0x8d084f20fc07bf2a,0x4f28d0fc0fc030f2,0x0dfbc0c4f7b0fc0a,0xd047f2ed3d07bc66,0xd03c03c0fc0e4f29,0x503c03c0a1f3c9de,0xf03ced03c03c029f,0xf0135f0cc06ccc13,0xd9d45f0ec0159f13,0x1f010200e0df02f8,0x0df11fbbf0ef0df0,0x2ddd80df1617d03d,0xcfc3c2e80df6d97f,0xffc3cfc3cfc3cfc3,0xd0df40f06c203211,0x0f072079f40f3106,0xb3f017fd0fd70725,0xf171710217c3f017,0x3f017073f1717073,0x8f1051f114fe6f77,0x773f173f173fc8fb,0x0df07f0df60f121f,0x0151f60df17010df,0x2787f0fb010df0df,0xf12f207fd1b3fc3f,0x0df22f0721f09f0d,0x5112f275f1a7f06f,0xf70f1fb12f60f151,0x790dfd3f0fb0790d,0x6f1fb71703170f20,0xad70be0df96f1078,0xad70ad70140df010,0xb0df0140df010ad0,0x01010137137ad702,0xf186f0ae0dfa6f01,0xad1ad13ad1adf80d,0xdf290dfdda6f96f1,0xb6f234f012a12140,0x26ec246f2015f39f,0x0232141f04262626,0x7f2105123d6f234f,0xf210212ac2ac6212,0x3f212ac2ac637fb2,0xc2109f21020f216e,0xf702132f20fe3f2a,0x0ff2f21053d42fb4,0x5f6162142f2c6f6a,0x161212c6f20fe3f0,0x70203242f32f77f6,0x123203f121212123,0x1212ec2312121232,0x113f3121216cb1f2,0x1c1f212520201212,0x121ec21212121212,0x12012046f2121212,0x2052f1252f01f8f0,0x5f0201052f1d4f01,0xdffe0df17d030135,0x00f0df80f0121680,0x8161f080f1280f12,0x27cf0dfb8f017137,0x0201540df31f17f0,0xf3f94f02540df8bf,0x101f60df04f4172f,0x640df01dc01660df,0x40dfdce2f02004f1,0x604f303f3ff4f066,0xb6f0184203dc19f0,0x27034ffd224f110f,0x2041f1790f086f37,0xf0226f010268f010,0x72f3051f1fb87f9b,0xabf021068f02031f,0x7390f1760dfda0df,0x07e0df92f41782f0,0xc8f1e6f14f0960df,0xf44f124f010001df,0x65f320960df0ee0d,0x344fb0f6d621292f,0xf6f492f96f44f632,0x0df6bfa2f0560df2,0xc0560df54f021f56,0x7c0101f6f0560df7,0x68f02a2f60f16212,0x012120230d8fe8f1,0x20502c02c2021202,0xf03007f570df0501,0x9c174f06750df171,0x1519c139c08180df,0x101f0df0181f0d8f,0x2021ad0df01281f0,0x12c31f0120602020,0x2020581f01205020,0x02a0df9c67f30120,0x101540df1519c19c,0x3f4a0df28d012020,0xb2f237fac4a0df2b,0x7a0df30f2084f727,0x2026210207021201,0x0502c102c010f5f0,0x3b021750df105012,0x70dfc2f071201202,0x2c2f0e1f02cc2f07,0xbd2f010105012050,0x0652f01e3f03b053,0xd2f023b353b80206,0x23b053bf3f0120f2,0x08280df9c10132f0,0x91f0e8f1519c139c,0x210120191f010101,0xf01203b060202020,0x5020e1f015022c72,0x3b10591f012d2f01,0x28060603c6f03b05,0x0142f023b09c3b80,0x03a0df9c57f3eddc,0x101640df1519c19c,0x3f5a0df29d012020,0x2fb4fa0f25a0df2c,0x1e4f2047f7c4f27f,0x0202621020702120,0x0e1f05022c010f5f,0x57b5072050120502,0x602c6c2f01057f60,0x606078e0df1c0303,0x1501032030503060,0x050360174f01d2f0,0xf62b4f067f606056,0x60720129f07c4f77,0x50101f5f01060260,0xf02050362c71f010,0x0107c09c19c10225,0x010101010102f0df,0x0691f010164f0101,0xf94f68f010181f01,0xf68fb0f082017ff4,0x9f18bf19f860dfe2,0xd6f0abf1b6f46f06,0xf384f47f72a3f9bf,0x2010301060101045,0xf068f2049f201020,0xc0b1f255f32f8fd4,0xf09f380dfc1f202e,0xf77f27f05f2a0ff2,0x2134fb1f06c37fb2,0x5f083f713f13f03f,0x080df97f83f2d013,0x29f7bfa1f2e4fa4f,0x82f45fa8f59f030f,0xc0df65f2dbbf2ec1,0x20210241f020407d,0xdf75f01020201020,0x5f2020251f010ff0,0x0201020250f54f02,0xfa7f093f02020102,0x103010103010bf0d,0x1030201020201010,0x2010101010101010,0x0101020101012010,0x0101010102010101,0x0dfb7f80ca0df85f,0x7f90f020502050ca,0xf0502060505d0dfc,0x2020105010501093,0x6036026506069f20,0xfe80df2126036062,0xf216b70f12670f22,0x297f3901df2121c1,0x26aa6f392f6a321a,0x2a2a2fa12fb01dfa,0x7f512185f21265f1,0x21a1a263c7f5126b,0x26262626202f6321,0x5f1f5f13c21bfc7f,0x1212601f75fc8f1f,0x1212611f12321232,0xc121340f21212132,0x2c12c1e1f285f56f,0x0f122c12c12c12c1,0x0dfa2636db7f44f8,170737640]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 433 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[KO,Jb,Jc,Ja,Jd,Jh,Jf],[JW,Jo,Jb,Jc,Ja,Je,Jd],[JW,Jq,Jb,Jc,Ja,Jd,Jf],[JW,Jk,Jb,Jc,Ja,Je,Jd],[JW,Jb,Jc,Ja,Jd,Jh,Jf],[JW,Jc,Jj,Ja,Je,Jd,Jf],[252645120,Js,Jb,Jc,Ja,Je,Jd,Jg],[J2,Js,Jb,Jc,Je,Jd,Jg],[J2,Jb,Jc,Ja,Jd,Jh,Jf],[JI,KQ,Jb,Jc,Ja,Je,Jd],[JI,Jo,Jb,Jc,Ja,Je,Jd],[JI,Jq,Jb,Jc,Ja,Jd,Jf],[JI,KV,Jb,Jc,Ja,Je,Jd],[JI,Js,Jb,Jc,Ja,Je,Jd,Jg],[JI,Jk,Jb,Jc,Ja,Je,Jd],[JI,Jb,Jc,Ja,Jd,Jh,Jf],[JI,Jc,Jj,Ja,Je,Jr,Jd,Jg],[JI,Jc,Jj,Ja,Je,Jd,JH],[JI,Jc,Jj,Ja,Je,Jd,Jf],[Kl,JR,Jb,Ja,Je,Jd,Jg],[Kl,JK,Jc,Ja,Je,Jd,Jg],[Kl,Jb,JS,Ja,Je,Jd,Jg],[Kl,Jc,Jj,Ja,Je,Jd,Ji,Jg],[Kl,Jc,Jj,Ja,Je,Jd,Jg],[J3,Jl,Jb,Jc,Ja,Je,Jh,Jg],[J3,Js,Jb,Jc,Ja,Je,Jd,Jg],[J3,JE,Jb,Ja,Je,Jd,Jg],[J3,Jv,Jc,Ja,Je,Jd,Jg],[J3,Jb,JC,Ja,Je,Jd,Jg],[J3,Jb,Jc,Jy,Ja,Je,Jd,Jg],[J3,Jb,Jc,Ja,Jd,Jh,Jf],[J3,Jc,Jj,Ja,Je,Jd,Jh,Jg],[J3,Jc,Jj,Ja,Je,Jd,Jg],[J7,Js,Jb,Jc,Je,Jd,Jg],[J7,JE,Jb,Ja,Je,Jd,Jg],[J7,Jv,Jc,Ja,Je,Jd,Jg],[J7,Jb,Jc,Ja,Jd,Jh,Jf],[J7,Jb,Jc,Ja,Jd,Jf],[J8,Jk,Jb,Jc,Ja,Je,Jd,Jg],[J8,Jk,Jb,Jc,Ja,Je,Jd,Jf],[J8,Jb,Jc,Ja,Je,Jd,Jg],[J8,Jb,Jc,Ja,Je,Jd,Jf],[JB,Jl,Jb,Jc,Je,Jd,Kd],[JB,Jl,Jb,Jc,Je,Jd,Jf],[JB,Jl,Jb,Jc,Je,Ji,Jg],[JB,Js,Jb,Jc,Je,Jd,Jg],[JB,Jk,Jb,Jc,Je,Jd,Jg],[JB,Jk,Jb,Jc,Je,Jd,Jf],[JB,J4,Jb,Jc,Je,Jd,Jg],[JB,JR,Jb,Ja,Je,Ji,Jg],[JB,Ju,Jb,Ja,Je,Jd,Jf],[JB,JK,Jc,Ja,Je,Ji,Jg],[JB,Jp,Jc,Ja,Je,Jd,Jf],[JB,Jb,Jc,Ja,Jd,Jh,Jf],[JB,Jb,Jc,Ja,Jd,Ko],[KQ,Jb,Jc,Ja,Je,Jd,Jf],[Jo,Jq,Jb,Jc,Ja,Jd,Jf],[Jo,Jl,Jb,Jc,Ja,Je,Jd,Jf],[Jo,Jl,Jb,Jc,Ja,Je,Jg],[Jo,Jl,Jb,Jc,Ja,Je,Jg,Jf],[Jo,Jl,Jb,Jc,Ja,Je,Jf],[Jo,Jk,Jb,Jc,Ja,Je,Jd,Jg],[Jo,Jk,Jb,Jc,Ja,Je,Jd,Jf],[Jo,Ju,Jb,Ja,Je,Jd,Jg],[Jo,Ju,Jb,Ja,Je,Jd,Jf],[Jo,Jp,Jc,Ja,Je,Jd,Jg],[Jo,Jp,Jc,Ja,Je,Jd,Jf],[Jo,Jb,Jw,Ja,Je,Jd,Jg],[Jo,Jb,Jw,Ja,Je,Jd,Jf],[Jo,Jb,Jc,JL,Ja,Je,Jd,Jf],[Jo,Jb,Jc,K6,Ja,Je,Jd,Jg],[Jo,Jb,Jc,K6,Ja,Je,Jd,Jf],[Jo,Jb,Jc,JA,Ja,Je,Jd,Jg],[Jo,Jb,Jc,JA,Ja,Je,Jd,Jf],[Jo,Jb,Jc,Ja,Jx,Je,Jd,Jg],[Jo,Jb,Jc,Ja,Jx,Je,Jd,Jf],[Jo,Jb,Jc,Ja,Je,Jn,Jd],[Jo,Jb,Jc,Ja,Je,Ji,Jg],[Jo,Jb,Jc,Ja,Je,Ji,Jf],[Jo,Jb,Jc,Ja,Jd,Jh,Jf],[Jo,Jb,Jc,Ja,Jh,Jg,Jf],[Jo,Jb,Jc,Ja,Jh,Jf],[Jo,Jc,Jj,Ja,Je,Jd,Jg],[Jo,Jc,Jj,Ja,Je,Jd,Jg,Jf],[Jo,Jc,Jj,Ja,Je,Jd,Jf],[Kk,Jb,Jc,Ja,Je,Jd,Jg],[Kk,Jb,Jc,Ja,Je,Jd,Jf],[Jq,Jl,Jb,Jc,Ja,Jd,Jf],[Jq,Jk,Jb,Jc,Ja,Jd,Jf],[Jq,Jk,Jb,Jc,Jd,Jg,Jf],[Jq,Jk,Jb,Jc,Jd,Jf],[Jq,Ju,Jb,Ja,Jd,Jg,Jf],[Jq,Ju,Jb,Ja,Jd,Jf],[Jq,Jp,Jc,Ja,Jd,Jg,Jf],[Jq,Jp,Jc,Ja,Jd,Jf],[Jq,Jb,Jw,Ja,Jd,Jf],[Jq,Jb,Jc,JA,Jd,Jf],[Jq,Jb,Jc,Ja,Qb,Jd,Jf],[Jq,Jb,Jc,Ja,Kf,Jd,Jf],[Jq,Jb,Jc,Ja,Jn,Jd,Jf],[Jq,Jb,Jc,Ja,Jd,JJ,Jf],[Jq,Jb,Jc,Ja,Jd,Ji,Jf],[Jq,Jb,Jc,Ja,Jd,Jf,JV],[Jq,Jb,Jc,Ja,Jd,Jf,JY],[Jq,Jb,Jc,Ja,Jd,Jf,JG],[Jq,Jc,Jj,Ja,Jd,Jf],[Km,Jb,Jc,Ja,Je,Jd,Jg],[Qh,Jb,Jc,Ja,Je,Jd,Jg],[Jz,Js,Jb,Jc,Ja,Jd,Jh,Jg],[Jz,JR,Jb,Ja,Je,Ji,Jg],[Jz,JK,Jc,Ja,Je,Ji,Jg],[Jz,Jb,JS,Ja,Je,Ji,Jg],[Jz,Jb,Jc,Jy,Ja,Jd,Jh,Jg],[Jz,Jb,Jc,Ja,Je,Jd,Kd],[Jz,Jb,Jc,Ja,Je,Jd,Q2],[Jz,Jb,Jc,Ja,Je,JU,Jg],[Jz,Jb,Jc,Ja,Ji,Jh,Jg],[Jz,Jc,Jj,Ja,Je,Ji,Jg],[Qi,Jb,Jc,Ja,Je,Jd,Jg],[Qi,Jb,Jc,Ja,Je,JU,Jg],[0x00ff0000f0fff0f0,Jb,Jc,Ja,Je,Jd,Jg],[Jt,Jl,Jb,Jc,Ja,Je,Jd,Jg],[Jt,JR,Jb,Ja,Je,Jd,Jg],[Jt,JK,Jc,Ja,Je,Jd,Jg],[Jt,Jb,JS,Ja,Je,Jd,Jg],[Jt,Jb,Jc,Ja,Jr,Jd,Jg],[Jt,Jb,Jc,Ja,Jd,Ji,Jf],[Jt,Jb,Jc,Ja,Jd,Jh,Jg],[Jt,Jb,Jc,Ja,Jd,JF,Jg],[Jt,Jb,Jc,Ja,Jd,Jg,Jf],[Jt,Jb,Jc,Ja,Jd,Jf],[Jt,Jb,Jc,Ja,Ji,Jh,Jg],[Jt,Jc,Jj,Ja,Je,Jd,Ji,Jg],[Jt,Jc,Jj,Ja,Je,Jd,Jg],[Ka,JR,Jb,Ja,Je,Jd,Ji],[Ka,JK,Jc,Ja,Je,Jd,Ji],[Ka,Jb,JS,Ja,Je,Jd,Ji],[Ka,Jc,Jj,Ja,Je,Jd,Ji],[0x00ff00ff000000f0,Jb,Jc,Ja,Je,Jd],[KV,Jb,Jc,Ja,Jd,Jf],[Qj,Jb,Jc,Ja,Jd,Jf],[Qk,Jb,Jc,Ja,Je,Jd,Jg],[0x00fff0ff0000f0f0,Jb,Jc,Ja,Je,Jd],[Qm,Jb,Jc,Ja,Je,Jd,Jg],[Ke,Jk,Jb,Jc,Ja,Je,Jd,Jg],[Ke,Jk,Jb,Jc,Ja,Je,Jd,Jf],[Ke,Jb,Jc,Ja,Je,Jd,Jf],[Jl,Jk,Jb,Jc,Ja,Je,Jd,Jg],[Jl,Jk,Jb,Jc,Ja,Je,Jd,Jf],[Jl,J4,Jb,Jc,Ja,Je,Jg],[Jl,Qq,Jb,Jc,Ja,Je,Jd,Jg],[Jl,JE,Jb,Ja,Je,Jh,Jg],[Jl,Ju,Jb,Ja,Je,Jd,Jf],[Jl,Jv,Jc,Ja,Je,Jh,Jg],[Jl,Jp,Jc,Ja,Je,Jd,Jf],[Jl,Jb,JC,Ja,Je,Jh,Jg],[Jl,Jb,Jw,Ja,Je,Jd,Jf],[Jl,Jb,Jc,Ja,JD,Je,Jd,Jf],[Jl,Jb,Jc,Ja,Je,Jn,Jf],[Jl,Jb,Jc,Ja,Je,Jd,JJ,Jg],[Jl,Jb,Jc,Ja,Je,Jd,Ji,Jf],[Jl,Jb,Jc,Ja,Je,Jd,JF,Jg],[Jl,Jb,Jc,Ja,Je,Jd,Jg,JV],[Jl,Jb,Jc,Ja,Je,Jd,Kd],[Jl,Jb,Jc,Ja,Je,Jd,JH,Jf],[Jl,Jb,Jc,Ja,Je,Jd,Jf,Q3],[Jl,Jb,Jc,Ja,Je,Jd,Jf,JV],[Jl,Jb,Jc,Ja,Je,Jd,Jf,JG],[Jl,Jb,Jc,Ja,Je,JU,Jg],[Jl,Jb,Jc,Ja,Je,Ji,Jh,Jg],[Jl,Jb,Jc,Ja,Je,Jh,JF,Jg],[Jl,Jb,Jc,Ja,Je,Jh,Jg,JH],[Jl,Jb,Jc,Ja,Je,Jh,Jg,JG],[Jl,Jb,Jc,Ja,JQ,Jr,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 433) (nx := stop_x_6) (decHints stop_P 1868 [0xf013b0507b050caf,0x92df8af792df2a2d,0x72ed37f01010101d,0x505f0df50135f2d0,0xd20db0139f19f010,0x9d1df410f05f0df6,0x26f2dd406f426f41,0xd010f26fcc0df7d0,0xf03b0507b05026f3,0x0082df1aa2df182d,0xd3d08d202020904d,0xda2df23ba5a1a5a2,0x6a29af1bf21bc2df,0x7c08a27da6d1bfa2,0x92df4a2df01ccf08,0x0302090101018af3,0x23703abf02a3f05b,0xdf40208130710303,0xf9d031d0326f1ad1,0x0cd80828326fac0d,0x2a231d5f20320202,0x2df23a3a323b2df1,0xa261a39af1bf23ea,0x2802088f02a29da3,0x0301038020840df0,0x315b2dfa2a323261,0x81202081002f2a3a,0x8168028081280280,0x01f020187c180680,0x0c90df11f8081212,0x262601f02f01d0df,0x26a21fa2dfa2a11f,0x3af312dfd9f02a2a,0x017b0a32df750df1,0x50f01750df2722df,0xf010c0750dfc40df,0x507b0521f012942d,0x1f015b58f01b13b0,0x0f1911b10150f012,0x3bb420df2040ffd6,0x20df2c3f031ff1df,0xf1df11d002df1bb4,0x8a0df2b3f012f703,0x70f0102083f01020,0x10508a0df508a0df,0xdfd3f01090260df0,0x10912df222f078a0,0x0120202020a12df2,0x0340bd1df14afa5f,0x01701440fcd1df03,0x60df12b12912df02,0x51480df0101b0dfd,0x0480df432df04fd0,0xf0101e60df12b101,0x2df0460f0512660d,0x8f011b31b1010195,0x9101010101b92df5,0x6fa6fc92df1a2df1,0x303010303086f129,0x01029f15151cd017,0x0f04f0df32fd8f07,0xf2cc80f702e12df2,0x6023b0df282cc1f3,0x72cc18a1df72f262,0xb0df62f0a2fcca8f,0x220fcc42f52fd6f3,0xf2102031ff1df210,0xc8f06c006f31002d,0x072503232df0231f,0xf0501332df0d0f02,0x14fdc42f07d0f0e0,0xf02072503752df02,0x01852df03b218b0d,0xbc660dfd0f0f1f05,0x0641f34fd6f024f7,0xf0bc0606103862df,0x24f4bc030101962d,0x2982df90f52f07bc,0x6c020106c82f0cc0,0xdf10292f7cc70310,0x3d72df10ec020c72,0x6c1f6f5bf07dc34f,0x82df83f6c102083f,0x240b82df54fcc07b,0x4f014361f0cd0207,0x43010cc060aa0df6,0xd80df0aa0df07f01,0x2df06212c6f0cc07,0x0730df71f2eb01c8,0xf44f80f82f0fc03c,0x74f0d82df2cd2d61,0x30df8080808730df,0xfe82df54f03cfc07,0xdf4d61f050192f22,0xfc3c41fe6f81f730,0xc04ffc051f3cfc3c,0x8f06bf14ffc090f3,0xdf322de8f31ff6fb,0x64f26eafa270f1b2,0x1bca74f262612eaf,0xbc2a2eafd3f2b2df,0xeafd0fbcd0fbcd0f,0x281f71f62f07f32f,0x0306c1215b0dfa2a,0x1217f05b0df8bf01,0x84f0103010106c12,0xf1b7bf27f075b0df,0x030f1012f7f19a1d,0xfc2f10d2f91f177f,0x1df15ddd1df20f94,0xc4f167f30f018bbf,0x10fa0f101c2f0a4f,0xd1df5d09f0303037,0x150df40f202df01e,0xf2f1d4f0b2f173f1,0x7f173f01e2f150df,0x35232170b4f73f04,0x0f02fd832df05030,0x4f1d2f0157b98f5e,0x03523217b4fa4f0f,0x1f0260fd52df0503,0x1f191f0105f57b5f,0x3fc62df1e2fc4f0a,0x72df1047f1505f16,0x01b00b08bf4fa1fe,0x101f0f0101010101,0xf01992df07018b10,0x010af0df15f2492d,0x87fa0f94f30f0105,0x100b017101010101,0x0190101010501050,0x0308b01015010501,0xf010eb0303030301,0x0df08f0df25f192d,0x101050501010508f,0x2c2df187f57fe4f0,0x25f15ff2f15151bd,0x9bf07fb621232f6d,0x3fb335f8fb06c0df,0xc702ac02700babf0,0x2145f0170245f02a,0x61012101210170b1,0x2121612100b02602,0x7301017101710301,0x272116f55f03f101,0x17b0fc1f017016f0,0xe50df7016f027212,0x5f710165f75f7170,0x50dfcbf011b011b8,0xad85f0f80df65f0f,0xdfd7f0155f01b0f0,0xb1f03f0140df0a60,0x2027b1f023f401df,0x13f80808f50dfdbf,0xf902011b071ad1ad,0xf1ad01a7febff50d,0xf55f11b197fad0b7,0xfc6f89f79fbbf0c7,0x290df75f0a60dffb,0xdf103fc1f0140df0,0x23ffbf16f116fe50,0xbfd7f12a223fcbf1,0x2ac0212ac120ebfd,0x1210cf0102120cf0,0x3734121212161212,0x12124343435a92df,0x1721215e0df42642,0x174705e0df0a1df0,0xf1a1df1701212123,0x3f3a1df231375c0d,0x9f93f20f1df11d09,0x93f9202a1dfb2f29,0x3f030f93f2626ec2,0xd414f1df07c1cf29,0xf1df056f2317cf21,0x26b1df120f1df415,0x5c12121e7fa9fc2f,0x2ac121059a1df101,0xf20aa1df2180df21,0x32df242532df2a0d,0xf2a0df2ac1032df1,0xba1df22a0df012d2,0xb9fca1df2ac1042f,0x0df202cf2280df21,0xf652df242a52df3a,0x1f3a0df23cf1552d,0xf0b1df23a0df0129,0x1232b9fca1df16d6,0xdf06a62df1604cf6,0xf5cf610123cf1762,0x6cfcc2ec582df052,0x6264212092df0202,0xfc9f01294ffd0df2,0x1f7f01cc25c25ce7,0x1255f08f10721210,0xf2321216c0237012,0xf05c910313013117,0x2ec2701233f3382d,0x482df70ccc0f2121,0x9f328f1721216c02,0x2121982df7027f2c,0x21212127212cc95f,0x8f03f121208f03f1,0x5f2121a82df333f1,4281]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Jl,Jb,Jc,Ja,JQ,Jd,Jf],[Jl,Jb,Jc,Ja,Jd,Jh,Jf],[Jl,Jb,Jc,Ja,Jh,Jg,Jf],[Jl,Jb,Jc,Ja,Jh,Jf],[Jl,Jb,Jc,Je,Jd,Ji,Jf],[Jl,Jb,Jc,Je,Ji,Jh,Jg],[Jl,Jc,Jj,Ja,Je,Jd,Jf],[Jl,Jc,Jj,Ja,Je,Jh,Jg],[KY,Jb,Jc,Ja,Je,Jd,Jf],[Js,JE,Jb,Ja,Je,Jd,Jh,Jg],[Js,JE,Jb,Ja,Je,Jd,Jg],[Js,Jv,Jc,Ja,Je,Jd,Jh,Jg],[Js,Jv,Jc,Ja,Je,Jd,Jg],[Js,Jb,JC,Ja,Je,Jd,Jh,Jg],[Js,Jb,JC,Ja,Je,Jd,Jg],[Js,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Js,Jb,Jc,Ja,Je,Jd,JF,Jg],[Js,Jb,Jc,Ja,Je,Jd,Jg,0xffffffff0f0f0f00],[Js,Jb,Jc,Ja,Je,Jd,Jg,JH],[Js,Jb,Jc,Ja,Je,Jd,Jg,JY],[Js,Jb,Jc,Ja,Je,Jd,Jg,JG],[Js,Jb,Jc,Ja,Je,Ji,Jh,Jg],[Js,Jb,Jc,Ja,Jd,Jh,Jg,Jf],[Js,Jb,Jc,Ja,Jd,Jh,Jf],[Js,Jb,Jc,Je,Jd,Ji,Jg],[Js,Jb,Jc,Je,Jd,JF,Jg],[Js,Jb,Jc,Je,Jd,Jg,JH],[Js,Jb,Jc,Je,Ji,Jh,Jg],[Js,Jc,Jj,Ja,Je,Jd,Jh,Jg],[Js,Jc,Jj,Ja,Je,Jd,Jg],[Jk,Ju,Jb,Ja,Je,Jd,Jg],[Jk,Ju,Jb,Ja,Je,Jd,Jf],[Jk,Jp,Jc,Ja,Je,Jd,Jg],[Jk,Jp,Jc,Ja,Je,Jd,Jf],[Jk,Jb,Jw,Ja,Je,Jd,Jg],[Jk,Jb,Jw,Ja,Je,Jd,Jf],[Jk,Jb,Jc,J5,Ja,Je,Jd,Jg],[Jk,Jb,Jc,J5,Ja,Je,Jd,Jf],[Jk,Jb,Jc,Ja,Je,Jn,Jd],[Jk,Jb,Jc,Ja,Je,Jn,Jd,Jg],[Jk,Jb,Jc,Ja,Je,Jn,Jd,Jf],[Jk,Jb,Jc,Ja,Je,Jd,J6,Jg],[Jk,Jb,Jc,Ja,Je,Jd,J6,Jf],[Jk,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Jk,Jb,Jc,Ja,Je,Jd,Ji,Jf],[Jk,Jb,Jc,Ja,Kf,Jd,Jf],[Jk,Jb,Jc,Ja,Jd,Jh,Jg,Jf],[Jk,Jb,Jc,Ja,Jd,Jh,Jf],[Jk,Jb,Jc,Je,Jd,Ji,Jg],[Jk,Jb,Jc,Je,Jd,Ji,Jf],[Jk,Jc,Jj,Ja,Je,Jd,Jg],[Jk,Jc,Jj,Ja,Je,Jd,Jg,Jf],[Jk,Jc,Jj,Ja,Je,Jd,Jf],[K0,Jb,Jc,Ja,Je,Jr,Jd,Jg],[K0,Jb,Jc,Ja,Je,Jd,Jf],[JO,Jb,Jc,Ja,Je,Jd,Jh,Jg],[JO,Jb,Jc,Ja,Je,Jd,Jg],[JO,Jb,Jc,Ja,Je,Jd,Jf],[J4,Jb,Jc,Ja,Je,Jd,Ji,Jg],[J4,Jb,Jc,Ja,Je,Jd,Jg],[J4,Jb,Jc,Ja,Je,Ji,Jg],[J4,Jb,Jc,Ja,Je,Jg],[J4,Jb,Jc,Je,Jd,Ji,Jg],[J4,Jb,Jc,Je,Jd,Jg],[Kq,Jb,Jc,Ja,Je,Jd,Jg],[Kq,Jb,Jc,Ja,Je,Jd,Jg,Jf],[Kq,Jb,Jc,Ja,Je,Jd,Jf],[JR,Jb,JL,Ja,Je,Ji,Jg],[JR,Jb,Ja,Je,Jd,Ji,Jf],[JR,Jb,Ja,Je,Jd,JF,Jg],[JR,Jb,Ja,Je,Jd,Jg,Kp],[JR,Jb,Ja,Je,Ji,Jh,Jg],[JE,Jb,Jy,Ja,Je,Jd,Jh,Jg],[JE,Jb,Jy,Ja,Je,Jd,Jg],[JE,Jb,Ja,Je,Jd,JF,Jg],[JE,Jb,Ja,Je,Jd,Jg,JG],[JE,Jb,Ja,Je,Ji,Jh,Jg],[JE,Jb,Ja,Jd,Jh,Jg,Jf],[JE,Jb,Ja,Jd,Jh,Jf],[0x3333333033333330,Jb,Ja,Je,Jd,JF,Jg],[Ju,Jb,JL,Ja,Je,Jd,Jf],[Ju,Jb,JA,Ja,Je,Jd,Jg],[Ju,Jb,JA,Ja,Je,Jd,Jf],[Ju,Jb,Ja,Je,Jn,Jd,Jf],[Ju,Jb,Ja,Je,Jd,Ji,Jf],[Ju,Jb,Ja,Jd,Jh,Jg,Jf],[Ju,Jb,Ja,Jd,Jh,Jf],[JK,JS,Ja,Je,Jd,Ji,Jg],[JK,JS,Ja,Je,Jd,Jg],[JK,Jc,JL,Ja,Je,Ji,Jg],[JK,Jc,Ja,Je,Jd,Ji,Jf],[JK,Jc,Ja,Je,Jd,JF,Jg],[JK,Jc,Ja,Je,Jd,Jg,Kp],[JK,Jc,Ja,Je,Ji,Jh,Jg],[Jv,JC,Ja,Je,Jd,Jh,Jg],[Jv,JC,Ja,Je,Jd,Jg],[Jv,Jc,Jy,Ja,Je,Jd,Jh,Jg],[Jv,Jc,Jy,Ja,Je,Jd,Jg],[Jv,Jc,Ja,Je,Jd,JF,Jg],[Jv,Jc,Ja,Je,Jd,Jg,JG],[Jv,Jc,Ja,Je,Ji,Jh,Jg],[Jv,Jc,Ja,Jd,Jh,Jg,Jf],[Jv,Jc,Ja,Jd,Jh,Jf],[Qx,Jc,Ja,Je,Jd,JF,Jg],[Jp,Jw,Ja,Je,Jd,Jg],[Jp,Jw,Ja,Je,Jd,Jf],[Jp,Jc,JL,Ja,Je,Jd,Jf],[Jp,Jc,JA,Ja,Je,Jd,Jg],[Jp,Jc,JA,Ja,Je,Jd,Jf],[Jp,Jc,Ja,Je,Jn,Jd,Jf],[Jp,Jc,Ja,Je,Jd,Ji,Jf],[Jp,Jc,Ja,Jd,Jh,Jg,Jf],[Jp,Jc,Ja,Jd,Jh,Jf],[Jb,JS,Ja,Je,Jd,Ji,Jf],[Jb,JS,Ja,Je,Jd,JF,Jg],[Jb,JS,Ja,Je,Jd,Jg,Kp],[Jb,JS,Ja,Je,Ji,Jh,Jg],[Jb,JC,Ja,Je,Jd,JF,Jg],[Jb,JC,Ja,Je,Jd,Jg,JG],[Jb,JC,Ja,Je,Ji,Jh,Jg],[Jb,JC,Ja,Jd,Jh,Jg,Jf],[Jb,JC,Ja,Jd,Jh,Jf],[Jb,QE,Ja,Je,Jd,JF,Jg],[Jb,Jw,Ja,Je,Jn,Jd,Jf],[Jb,Jw,Ja,Je,Jd,Ji,Jf],[Jb,Jw,Ja,Jd,Jh,Jg,Jf],[Jb,Jw,Ja,Jd,Jh,Jf],[Jb,Jc,JL,Ja,Je,Jd,Jf,JG],[Jb,Jc,JL,Ja,Jd,Jh,Jf],[Jb,Jc,JL,Je,Jd,Ji,Jf],[Jb,Jc,J5,Ja,Je,Jd,Jf],[Jb,Jc,Jy,Ja,Je,Jd,Jg,JG],[Jb,Jc,Jy,Ja,Jd,Jh,Jg,Jf],[Jb,Jc,Jy,Ja,Jd,Jh,Jf],[Jb,Jc,Jy,Ja,Jd,Jf],[Jb,Jc,Jy,Je,Jd,Ji,Jg],[Jb,Jc,Jy,Je,Jd,JF,Jg],[Jb,Jc,Jy,Je,Ji,Jh,Jg],[Jb,Jc,JA,Ja,Je,Jn,Jd,Jg],[Jb,Jc,JA,Ja,Je,Jn,Jd,Jf],[Jb,Jc,JA,Ja,Jd,Jh,Jg,Jf],[Jb,Jc,JA,Ja,Jd,Jh,Jf],[Jb,Jc,JA,Je,Jd,Ji,Jg],[Jb,Jc,JA,Je,Jd,Ji,Jf],[Jb,Jc,K7,Je,Jd,Jg],[Jb,Jc,K7,Je,Jd,Jf],[Jb,Jc,Ja,JX,Je,Jd,Jg],[Jb,Jc,Ja,JX,Je,Jd,Jf],[Jb,Jc,Ja,Ku,Je,Jd,Jf],[Jb,Jc,Ja,QK,Je,Jd,Jg],[Jb,Jc,Ja,JD,Je,Jd,Jg],[Jb,Jc,Ja,JD,Je,Jd,Jg,Jf],[Jb,Jc,Ja,JD,Je,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 433) (nx := stop_x_6) (decHints stop_P 1957 [0x26582df020b02caf,0x0210a8f20b010126,0x08f26262626682df,0x61080f95f210143f,0x33f12626262782df,0x52190df0b02f95f2,0x1cf211b43f08f152,0xdf9cf882df6cfc0f,0x24cf10b1df2cf190,0xdf2125cf1aa1df21,0xa9f28f10b18f1ba1,0x43f0201295f5c8cf,0xdf121c215243f021,0x2121210b2dfa20c2,0x2321212562f9cf21,0x21ec0215b219cf21,0xf15bf1c1df210121,0x0df06bacf06b9d0d,0xf12180df06b20218,0x280df06bf9f06bbc,0xbbcf1280df06b202,0x6b1012021010af06,0x1b1f6b16bb1f16b1,0x02012020cc10207c,0x3f16b1cc06b16b13,0x21650df7c0202125,0xaf282df038f10b01,0xdf9c1dff9f650df6,0xfe9f1afacf0af680,0x2af101010b5af053,0xa0df01017cb5fb8f,0x7c0c5f501df048ff,0xdf160dd0dfdcf7c0,0x6b125af0fa0df7d1,0xb6af1c5f7d1df6b1,0xbdcf48f12a2c5f16,0xfbb142023540df0b,0xbb4540df4103d70d,0x02d70dfe0f1e1df7,0xb4fa4fd70df4bb12,0xe1df4d70df7af410,0x023640df012176f0,0xe70df1420dfbb142,0x12176f4640df4103,0x02e70dff1f6e1df7,0x4e1df41660dfbb12,0xdf410e2fc4fe70df,0x015e1df4e70df7e1,0xe1df714341012023,0x14e1df41606163fa,0xf4be1df101047f14,0xf41446fc3f209e1d,0xf1412f246f20de1d,0x1dfee1dfd4f47f1d,0x1010106f26f1dfce,0xce1dff82df01f1df,0xa0f06fa90df402df,0x7f102df2f1df0101,0x9f1df06f8f1df1de,0x01093f0430201024,0x9e1df5e1dfa90df2,0x04af1df11d00e1df,0x0299f7041023a1df,0x202041f1df1df1df,0x4313f17bb1420df1,0x420df1402e62df70,0xdfbbfef1df107bb1,0x21990df43f1df2f1,0x90df502df1202101,0x1e1dfae1df6e1df9,0x3fdf1df010108b01,0x872df82dd6f1df1e,0x1df0121550df3010,0x8f222fb3f01cf22a,0x2dffe1df5bdf1df3,0x0df602df1972df77,0x60df7e1df3e1df55,0xbe1dffd1df8e1df7,0x9f302df0ef1df7af,0x1df1010140f0101a,0xf1df31f3daf1df9f,0x024de1df7013d1dc,0x60df0ba0df702df1,0xdf1404ee1df70109,0x9f302df0ba0df802,0xb2df23a1bb102df7,0x9d3bb3702df170fa,0x5a1bb3a3bb1bb162,0x3fbb2df21bd502df,0x802dff2f1bb1bb1d,0x07d402df3602df1a,0x192df56f20256f41,0x70df17c014234242,0x902dfb02dfa02dfc,0x21c70df47c012df0,0x112df4490df01071,0x1c70df47c48c70df,0x192dff02df56f012,0xf4c70df212df4201,0x6f012df057fe4f56,0x1212d02dfe02df45,0x3023121012121212,0xf512df812df712df,0x262602131312612d,0x10121a12df210120,0x12df146f02121212,0x212d12df10b12dfc,0x1c21612df512df20,0xdf0201071c7b0101,0xcb2b01cbb0f05f12,0x60df0202ac3206b1,0x501204c7b0104c0d,0xffaf105f12dfc1f0,0x151faf222df0180d,0x2df101522df01202,0xbcb7b01cb422df32,0x4c902df012ac6206,0x2df522df01204c01,0x2df2027b620215a2,0xba2df7b3b5280832,0xa1df2a22df0257b5,0xf50f0422df222dfa,0xdf05fd1df622dfac,0x01cb2922df04f822,0x632df121206bcb7b,0x1d40df21b12df025,0xdf34e22df1403420,0xf141201215341d40,0x202dc4f22df140f4,0xe0f0e1df02020107,0x2df01c04732df050,0xa0df01071c7b0126,0x620297f05932df02,0x52e22df80232027b,0x0257b57b98f662df,0xc22dfba1df2932df,0xf22dfe9ffd0d22df,0xe0f14f732df057af,0x12bab2b020122b20,0x32df45fd32df0320,0x2df712df20210cfc,0xc32df01c011c2181,0xf05e32df0201071c,0x06b1cb2b0cb1cb65,0x0e60df02022b02ac,0x1204cd32df04c04c,0x10c05e32df75f050,0x42dfbcf01ca1df05,0x9f2f32df010c50c0,0x10242df142df520b,0xaf442df0280dffaf,0x01742df01202151f,0xc01cb642df542df1,0xf0120c01ac06bcb0,0x2df04c04c14ca02d,0x5c42df742df012f3,0xf202142df0262021,0xa2df57b52808542d,0x342df242df042dfc,0x442df2cf2c42df02,0x42dff9f21f0642df,0xe6fa42df053e1df8,0xbd42df01cb2b42df,0x0df42014b54b06bc,0x4bf60df4f42df5f6,0x1df43cf0105f54b5,0x121224f4052df54e,0xf21c12df025b52df,0x52df14034201d40d,0x01215341d40df343,0x4452df140a1f1412,0xdf0202010720234f,0x04c52df050f1f5e1,0x4b0570dff52df01c,0x52df03a0df01071c,0x07b350df02a7f05e,0x52df80232f42df02,0xe42df57b062df523,0x1df2e52df02052df,0x60f0252df152df0b,0x57e1df452df9c1df,0x0120f1f41fc52df0,0x62df06101c6c32df,0x301501ab0185f011,0x04c6d32df0102ab0,0xf0150103162df036,0x2df012650601a32d,0xdf01f32df01501b0,0x061562df0364c122,0x06801606506142df,0x42df242df042df3b,0x562df01b32df3b5e,0x8e1df00af1014cf6,0x3462df51f362df01,0x0760601cbd42df01,0x1063f9e1df060601,0xdf01050104b62df0,0xb7f05ecf0611c022,0x0160606f42df0606,0xf052df342df3b068,0x015cf6ecf015b22d,0x62df01be1df01af1,0xdf702123063f90fb,0xb10b121212126e12,0x082f2101d12df010,0x0fb2626a12df0272,0xf67f46f10246f5b2,0xfaf1faf1c8f2e62d,0xf542df1272df07c0,0x272df302010b322d,0xdf642df442df101f,0x2df422df222df152,0x412df010b10b15c2,0x01472df01672df01,0xd272df36bf172df1,0x11d15d22df252df8,0x2dffcf572df372df,0xdf010101044f8d27,0xdf312df010101372,0x0106742df0101472,0x01672df0101522df,0x274a72df3006f202,0x4b72df13006f2020,0x08b120e22df352df,0x52df842df13a72df,0xa2df0f22df622df4,0x8d1df1011c1df219,0xdf10101f72df018b,0x1801010603f6fb72,0x7ff72df010103060,0xb24082df1414101c,0xb0dfda2dffb2fb2f,0x19ffb42121262646,0x235f49ffb420239f,0xea2df4fb182df421,0x5f8183428648c0df,0xb7281fc0dffa2df3,0x2ec2382df06c128f,0x2df782df212626ec,0x52df652df6a0df0b,0xf132df762df21215,0xdf077fec06c1032d,0xfec202ec0f1df482,173994371117]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[Jb,Jc,Ja,Jx,Je,Jd,Jg],[Jb,Jc,Ja,Jx,Je,Jd,Jg,Jf],[Jb,Jc,Ja,Jx,Je,Jd,Jf],[Jb,Jc,Ja,0xf0fff0fff0fff0f0,Je,Jd,Jg],[Jb,Jc,Ja,Je,0xff00ff00ff0fff00,Jd,Jg],[Jb,Jc,Ja,Je,Kc,Jd,JH],[Jb,Jc,Ja,Je,Kc,Jd,JY],[Jb,Jc,Ja,Je,Kc,Jd,JG],[Jb,Jc,Ja,Je,QQ,Jd,Jg],[Jb,Jc,Ja,Je,0xff00ffffff00fff0,Jd,Jg],[Jb,Jc,Ja,Je,KJ,Jd,Jg],[Jb,Jc,Ja,Je,QT,Jd,Jg],[Jb,Jc,Ja,Je,J1,Jd,JH],[Jb,Jc,Ja,Je,J1,Jd,Jf],[Jb,Jc,Ja,Je,J1,JU,Jg],[Jb,Jc,Ja,Je,J1,Ji,Jg],[Jb,Jc,Ja,Je,J1,KA,Jg],[Jb,Jc,Ja,Je,J1,Jh,Jg],[Jb,Jc,Ja,Je,J1,JH],[Jb,Jc,Ja,Je,J1,Jf],[Jb,Jc,Ja,Je,QU,Jd,Jf],[Jb,Jc,Ja,Je,Jn,Jd,JH],[Jb,Jc,Ja,Je,Jn,Jd,JV],[Jb,Jc,Ja,Je,Jn,Jd,JG],[Jb,Jc,Ja,Je,Jn,Ji,Jg],[Jb,Jc,Ja,Je,Jn,Ji,Jf],[Jb,Jc,Ja,Je,Jn,JY],[Jb,Jc,Ja,Je,Jn,JG],[Jb,Jc,Ja,Je,Ky,Jd,Jf],[Jb,Jc,Ja,Je,Ky,Jg],[Jb,Jc,Ja,Je,Ky,Jf],[Jb,Jc,Ja,Je,QV,Jd,Jf],[Jb,Jc,Ja,Je,Jd,Ks,Jg],[Jb,Jc,Ja,Je,Jd,Ks,Jf],[Jb,Jc,Ja,Je,Jd,JU,Jf],[Jb,Jc,Ja,Je,Jd,0xffff0000fffffff0,Jg],[Jb,Jc,Ja,Je,Jd,QX,Jg],[Jb,Jc,Ja,Je,Jd,Kn],[Jb,Jc,Ja,Je,Jd,Kn,Jg],[Jb,Jc,Ja,Je,Jd,Kn,Jf],[Jb,Jc,Ja,Je,Jd,J6,Jg],[Jb,Jc,Ja,Je,Jd,J6,Jf],[Jb,Jc,Ja,Je,Jd,Kg,Jg],[Jb,Jc,Ja,Je,Jd,Kg,Jf],[Jb,Jc,Ja,Je,Jd,Kz,Jg],[Jb,Jc,Ja,Je,Jd,Kz,Jf],[Jb,Jc,Ja,Je,Jd,Qd,Jg],[Jb,Jc,Ja,Je,Jd,Qd,Jf],[Jb,Jc,Ja,Je,Jd,Ji,Kd],[Jb,Jc,Ja,Je,Jd,0xffffff000f0f0f00,Jg],[Jb,Jc,Ja,Je,Jd,KA,Jg],[Jb,Jc,Ja,Je,Jd,Q1,Jg],[Jb,Jc,Ja,Je,Jd,Jh,KC],[Jb,Jc,Ja,Je,Jd,Jh,Kd],[Jb,Jc,Ja,Je,Jd,KB,Jg],[Jb,Jc,Ja,Je,Jd,KC],[Jb,Jc,Ja,Je,Jd,0xffffffff0000fff0],[Jb,Jc,Ja,Je,Jd,Q2],[Jb,Jc,Ja,Je,Jd,Qe],[Jb,Jc,Ja,Je,Ks,Jg],[Jb,Jc,Ja,Je,Ks,Jf],[Jb,Jc,Ja,Je,JU,Jh,Jg],[Jb,Jc,Ja,Je,JU,KB,Jg],[Jb,Jc,Ja,Je,JU,Jf],[Jb,Jc,Ja,QP,Jd,Jf],[Jb,Jc,Ja,Kc,Jd,Jf],[Jb,Jc,Ja,Kw,Jd,Jh,Jg],[Jb,Jc,Ja,JQ,Jr,Jd,Jg],[Jb,Jc,Ja,JQ,Jd,Jg,Jf],[Jb,Jc,Ja,JQ,Jd,Jf],[Jb,Jc,Ja,Kx,Jd,Jg,Jf],[Jb,Jc,Ja,Kx,Jd,Jf],[Jb,Jc,Ja,Jn,Jd,JM,Jf],[Jb,Jc,Ja,Jn,Jd,Jh,Jf],[Jb,Jc,Ja,Jn,Jh,Jg,Jf],[Jb,Jc,Ja,Jn,Jh,Jf],[Jb,Jc,Ja,Jd,JJ,Jg,Jf],[Jb,Jc,Ja,Jd,JJ,Jf],[Jb,Jc,Ja,Jd,Ji,Jh,Jf],[Jb,Jc,Ja,Jd,JM,Jh,Jf],[Jb,Jc,Ja,Jd,Jh,JF,Jf],[Jb,Jc,Ja,Jd,Jh,JH,Jf],[Jb,Jc,Ja,Jd,Jh,Jf,JV],[Jb,Jc,Ja,Jd,Jh,Jf,JY],[Jb,Jc,Ja,Jd,Jh,Jf,JG],[Jb,Jc,Ja,Ji,Jh,Jg,Jf],[Jb,Jc,Ja,Ji,Jh,Jf],[Jb,Jc,JX,Je,Jd,Jg],[Jb,Jc,JX,Je,Jd,Jf],[Jc,Jj,Ja,Ku,Je,Jd,Jg],[Jc,Jj,Ja,Kb,Je,Jd,Jg],[Jc,Jj,Ja,Je,Kc,Jd,Jg],[Jc,Jj,Ja,Je,JQ,Jd,Jg],[Jc,Jj,Ja,Je,Jr,Jd,Jg,JY],[Jc,Jj,Ja,Je,J1,Jg],[Jc,Jj,Ja,Je,Jn,Jd,Jf],[Jc,Jj,Ja,Je,Jd,JU,Jg],[Jc,Jj,Ja,Je,Jd,JJ,Jg],[Jc,Jj,Ja,Je,Jd,Ji,Jh,Jg],[Jc,Jj,Ja,Je,Jd,Ji,JF,Jg],[Jc,Jj,Ja,Je,Jd,Ji,Jg,Jf],[Jc,Jj,Ja,Je,Jd,Ji,Jg,Kp],[Jc,Jj,Ja,Je,Jd,Ji,Jf],[Jc,Jj,Ja,Je,Jd,Jh,JF,Jg],[Jc,Jj,Ja,Je,Jd,Jh,Jg,JH],[Jc,Jj,Ja,Je,Jd,Jh,Jg,JG],[Jc,Jj,Ja,Je,Jd,JF,Jg],[Jc,Jj,Ja,Je,Jd,Jg,JV],[Jc,Jj,Ja,Je,Jd,Jg,Kp],[Jc,Jj,Ja,Je,Jd,Jg,JG],[Jc,Jj,Ja,Je,Jd,Kd],[Jc,Jj,Ja,Je,Jd,JH,Jf],[Jc,Jj,Ja,Je,Jd,Jf,JV],[Jc,Jj,Ja,Je,Jd,Jf,JY],[Jc,Jj,Ja,Je,Jd,Jf,JG],[Jc,Jj,Ja,Je,JU,Jg],[Jc,Jj,Ja,Je,Ji,Jh,Jg],[Jc,Jj,Ja,Jd,Jh,Jg,Jf],[Jc,Jj,Ja,Jd,Jh,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 433) (nx := stop_x_6) (decHints stop_P 1453 [0x121260df1b2dfcaf,0x3f83f6c83f101072,0x862df752df260dfa,0xff1dfc72df7232df,0x2df83fd82df21213,0x2121852df260df2b,0x29f6c0332df962df,0x69f6c002dfd72df0,0xdfc82df6c21ec013,0x172edb82df83fe82,0xdf3b2df104707027,0xb2420201026f1bd0,0x02df44c0df4b2df5,0x2014e0df5b2df02c,0x56f0201030104870,0x101dfd5f192df040,0x92df010210107201,0x21212101392df05d,0x121292df01212101,0x14141013392df012,0xe92df030234292df,0xf7b2df0403020201,0xf006fc9f0107ec0d,0x2df02020726040f0,0x2637f0980df05be0,0xdf040380fd0df010,0xdf0107606e0df8b2,0x09102df2f1df0fd0,0xdf242980df20489f,0x64c01df9b2df2c01,0xf980df42980df262,0x980dfd02df420287,0xdf21021f8f4592df,0x410101792df21d92,0x20107264692df141,0x3892df01e92df020,0xaf012a2df0101010,0x014a2df010101058,0x0103a92df03018af,0x01019c92dfb92df1,0x432df01952df0102,0xf360dfab2df01901,0x104017cf0201890d,0x90df0360dfbb2df0,0xb04016b1df072018,0xcb2df01f82df0105,0x0df020101209a0df,0x2df016a2df8020d4,0x0201010509a0dfdb,0xa2df3f1df0201075,0xfeb2df0262602017,0x075020106050bc0d,0x20103018a2df093f,0xf010501050103201,0x10b0df0102059a2d,0x1210201021470df0,0xf0323261d92df012,0x2df01942df01e92d,0xb0df0158f3af0172,0x58f4af01470df010,0x301018af01201201,0x101458f141414101,0xdf0143a2df141414,0x2dfccf0188f01840,0x88f01840df01054a,0x4141415a2dfccf01,0xaf141414145a2df1,0x6262649afa01df48,0x42db420271017420,0x600b158f02010101,0x0df024f1df801202,0x1201a52df0c2dfbb,0x0b01532df20a62df,0x30900b5f1df01201,0x1201021a2f092df0,0x020315632dfb52df,0x1df0f62df2020202,0x02592df04dcd218f,0x9f1df0fcf2020102,0xf80202602661f0db,0xdf1c2dfb80dfa72d,0x65252626c52dfa42,0x2df6822df20362df,0x28a2df0732df20b6,0x72df2af0172df1cf,0xd61f0dbb6faf1dfb,0xc0df020303030300,0xf5f01d52df2c2df1,0xff5f0c62df1f5f01,0xf7f10f7f11b1832d,0x202dfbf1df0e72df,0xdfcd02d8f492df01,0xc0e1f050040df3c2,0xf08f01050203b012,0xdf011b372df01243,0x0f70df50f70df4c2,0x203b012d0dfb42df,0x922df02462df0350,0x1dfb5f0338f018cf,0x2df25be8f0104dcf,0x050f90df0f90df5c,0xf050203b0108d0df,0x010100b472df0118,0xf00a0df00a0dfaaf,0x030133f02010cd0d,0xdf7c2df05b30308b,0x7d0df50e90df0e90,0xf0128f050203b010,0xbf892df08b01572d,0x020213e92df0f0f7,0xe5f02eb202013202,0x0df50d90df0d90df,0xf95f050203b0104d,0x25b0d012df01272d,0x0df050040df9c2df,0x8081280850206004,0x040df03036a2df05,0xdf040df5e32dfbaf,0xe1f2ce1fe52dfc42,0xf12df2c12c162df1,0x1a22df2c0562df15,0x0b08f932df2c0ecf,0xf53f11b672df143f,0x2dfef1df0f72df5a,0x0922f7a2df011b30,0x2df6b0df0fb2fb23,0x59ffb42fb26264bc,0xf2364aa2dffb4202,0x2df69bfd5f12e80d,0xfd5f1261212121ea,0xaf21bf23b2df1a1d,0x20c2df61214b2df9,0x5f7b0df26262612a,0x2df8b2df2eb2df11,0xb0dfbd2bd402df7b,0x9b2dfa2bc1c2df27,0x2121262c2df31212,0x3c2dfd7f1248f121,0x8f21cb121cb090df,0xdf12121212623f14,0x64f23dbf9c2df702,0x3212670facb2df2a,0xc11c1570df2a3212,0xf802df1211c11c11,0xdf3ebfcbfbaf3c2d,0x1d3fadb2df07f8b2,0xd7fc5f121cb121cb,0xafdcf3212125c2df,0xe5f212621263a3aa,0xc5f1cb1cb12a2eaf,0x3a14bf14bf3a223f,0xdfa12a23238bfa2a,0x2dfa1262626a20a1,0xdf1111df3b31a211,0xa123a31aafa3a111,0x2dfa1a34bf1a4bf1,0x684fa2a7b2df317c,0xf2bfa2a2a2a326a2,0x3bf2bfa3bf2bfa3b,0xf212dfa125fa80df,0xbc9b2dfa2a80dfe5,0xc14c14c1770df31a,0x12fbf7d1df124c14,0x26262626baf9c2df,0x4f212aaf19c2df26,0x53b53beaf11fe5f7,0xf3c2df153b53b53b,0xf6af5c2df19cf2ba,0xf1c2df2602df7c2d,0xfbd4c2df81f71fe5,741]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 446 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[61680,Jb,Jc,Ja,Je,Jd,Jg],[KO,Jb,Jc,Ja,Je,Jd,Jg],[KO,Jb,Jc,Ja,Je,Jd,Jf],[JW,Jb,Jc,Ja,Je,Jd,Jg],[JW,Jb,Jc,Ja,Je,Jd,Jf],[252641280,Jb,Jc,Ja,Je,Jd,Jg],[4042260480,Jb,Jc,Ja,Je,Jd,Jg],[J2,Jz,Jb,Jc,Ja,Je,Jd,Jg],[J2,Jl,Jb,Jc,Ja,Je,Jd,Jg],[J2,Jb,Jc,Ja,Je,J1,Jd,Jg],[J2,Jb,Jc,Ja,Je,J1,Jg],[J2,Jb,Jc,Ja,Je,Jd,JU,Jg],[J2,Jb,Jc,Ja,Je,Jd,Ji,Jg],[J2,Jb,Jc,Ja,Je,Jd,Jh,Jg],[J2,Jb,Jc,Ja,Je,Jd,JH],[J2,Jb,Jc,Ja,Je,Jd,Jf],[J2,Jb,Jc,Ja,Je,JU,Jg],[J2,Jc,Jj,Ja,Je,Jd,Jg],[4293984240,Jb,Jc,Ja,Je,Jd,Jg],[JI,JB,Jb,Jc,Ja,Je,Jd,Jg],[JI,Jq,Jb,Jc,Ja,Je,Jd,Jg],[JI,Jb,Jc,QJ,Ja,Je,Jd,Jg],[JI,Jb,Jc,Ja,Ku,Je,Jd,Jg],[JI,Jb,Jc,Ja,Je,Kc,Jd,Jg],[JI,Jb,Jc,Ja,Je,Jr,Jd,Jg],[JI,Jb,Jc,Ja,Je,Jd,Ji,Jg],[JI,Jb,Jc,Ja,Je,Jd,Jh,Jg],[JI,Jb,Jc,Ja,Je,Jd,JH],[JI,Jb,Jc,Ja,Je,Jd,Jf],[JI,Jb,Jc,Ja,Je,Jd,JY],[JI,Jc,Jj,Ja,Je,Jd,Jg],[Kl,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Kl,Jb,Jc,Ja,Je,Jd,Jg],[J3,Jb,Jc,Ja,Je,Jd,Jh,Jg],[J3,Jb,Jc,Ja,Je,Jd,Jg],[J7,Jb,Jc,Ja,Je,Jd,Jh,Jg],[J7,Jb,Jc,Ja,Je,Jd,Jg],[JB,Jz,Jb,Jc,Ja,Je,Jd,Jg],[JB,Ka,Jb,Jc,Ja,Je,Jd],[JB,Jl,Jb,Jc,Ja,Je,Jd,Jg],[JB,Jl,Jb,Jc,Ja,Je,Jg],[JB,Jl,Jb,Jc,Je,Jd,Jg],[JB,Jb,Jc,JL,Je,Jd,Jg],[JB,Jb,Jc,Ja,Je,Jd,0xffff0f0f00000000],[JB,Jb,Jc,Ja,Je,Jd,Ji,Jg],[JB,Jb,Jc,Ja,Je,Jd,Jh,Jg],[JB,Jb,Jc,Ja,Je,Jd,Jg,Jf],[JB,Jb,Jc,Ja,Je,Jd,Jg,JY],[JB,Jb,Jc,Ja,Je,Jd,Kd],[JB,Jb,Jc,Ja,Je,Jd,Jf],[JB,Jb,Jc,Ja,Je,Ji,Jg],[JB,Jc,Jj,Ja,Je,Jd,Jg],[Kh,Jb,Jc,Ja,Je,Jd,Jg],[KQ,Jb,Jc,Ja,Je,Jd,Jg],[Jo,Jb,Jc,Ja,Je,Jd,Jg],[Jo,Jb,Jc,Ja,Je,Jd,Jg,Jf],[Jo,Jb,Jc,Ja,Je,Jd,Jf],[Qg,Jb,Jc,Ja,Je,Jr,Jd,Jg],[Qg,Jb,Jc,Ja,Je,Jd,Jg],[0x00f0000000f00000,Jb,Jc,Ja,Je,Jd,Jg],[Jq,Jl,Jb,Jc,Ja,Je,Jd,Jg],[Jq,Jb,Jc,Ja,Je,Qb,Jd,Jg],[Jq,Jb,Jc,Ja,Je,Jd,JJ,Jg],[Jq,Jb,Jc,Ja,Je,Jd,Ji,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 1015 [0xb454178f1919d2df,0x92df282df12b4542,0x547b45414f72df2d,0xdf382df2a2df14b4,0x414082dfe72dfe92,0x54601df542d14141,0xf19b2dfb52df22b4,0x1df242db25b2952d,0x44b454601df54260,0xa52df1ab2dfc52df,0x01df44d43a2dfdb4,0x6ddb42db262647d6,0x9210f43ddbdd4202,0x15c4270321662df2,0x79f212375f02145c,0x121d9f2192121017,0xf3fcf2190213015c,0x472df39fcf10e62d,0x2df219103fcf2121,0xb60df01370df0317,0x03372df58f010121,0xdf01392df03892df,0x01ed01b60df01370,0x139472dfe62df19d,0xa2df482df2a2df10,0x14154572dff62df1,0x0135cfcf149d1414,0xc2df25d2df2c2df1,0x390142582df12130,0x032abf0180324020,0x2393201f80320403,0x8482383284824828,0x862df2db28082424,0x151201df24242703,0xf21f0102ecf01808,0x0f4801d03203201d,0x805c02626380928f,0x026264d02db10824,0xf4145b4fd840f032,0x0f011df78f49762d,0xf11f402027032036,0x52df414549c0dfa3,0x0df5493a2dfdb41d,0xdb42db26264b3f9c,0xf4fddb50f420201f,0x424270729862df02,0x261db2df21bb2df2,0x12b3f60f61bf21f3,0x880df70f03902962,0x03c3f0222f0612f0,0x9623880df9409802,0x880df4391a62df42,0x4094202703203d3f,0x5b108121460df949,0xb6f0460dfc6f0252,0xfa6f02e3f06d01df,0xf5b432f896f20f86,0xdb1e52df4626460d,0xdb262642f460df42,0x505b4db5b4202db2,0x1b4a2df10c0507b0,0xa8f015b692df01b1,0x15180fd6f0152f01,0x992df31b12b1512b,0x3f211b11b162f319,0x139199a1df301011,0x95f2121402df2123,0xdf0b1df121dc2121,0xdf34f212dc15c602,0x15104f72fdc21802,0xf312178f39121212,0x50df019292df02c8,0xa2df10dc2136f014,0x792df0511b11b154,0x0136f01450df015b,0x9141031392f14f01,0x450df01882df0141,0x0203e6f010136f01,0x92df102020234324,0x1b62f151072f1932,0x2df982df1c92df41,0x2f24f04f51f82f78,0xc41f90f1912b1039,0x78fbd0d2df32b10d,0xdf411b12121c80df,0x341b62df30191a92,0x6dafa3f344f0378f,0x31f0262df37f1062,0x4fdafcd0d40d17bf,0x2c2f020d20d2626a,0x1daf02fcd0dcd54f,0xcd0d0cd1362df062,0xf068071f8dafb4f2,0x84f80a2f864f7281,0xbcdaf404cd94fd8f,0x0462dfb2f10bcd0f,0xf046ccd0d18bff3f,0xfbc74fc4fdaf4d30,0xcd0f0bc0dd0fbcd0,0x6bf0d07fd0f017fb,0xf8f61ff6fd2f027f,0x0f0cd09f91f0de8f,0xb5a2df01b0110f43,0x20b20b21b2010101,0x18f14cf1b012100b,0xb0d4f310130b030b,0xf01020177f013011,0x015015030b017139,89857]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[Jq,Jb,Jc,Ja,Je,Jd,Jg,JY],[Jq,Jb,Jc,Ja,Jr,Jd,Jg],[Jq,Jb,Jc,Ja,Jd,Jg,Jf],[Jq,Jb,Jc,Ja,Jd,Jf],[Jq,Jc,Jj,Ja,Je,Jd,Jg],[Jz,Jl,Jb,Jc,Ja,Je,Jg],[Jz,Jb,Jc,QG,Ja,Je,Jd,Jg],[Jz,Jb,Jc,Ja,Kb,Je,Jd,Jg],[Jz,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Jz,Jb,Jc,Ja,Je,Jd,Jg,JH],[Jz,Jb,Jc,Ja,Je,Ji,Jg],[Jz,Jb,Jc,Ja,Jd,Jh,Jg],[Jz,Jc,Jj,Ja,Je,Jd,Jg],[Jt,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Jt,Jb,Jc,Ja,Je,Jd,Jg],[Ka,Jl,Jb,Jc,Ja,Je,Jd],[Ka,Jb,Jc,JL,Ja,Je,Jd],[Ka,Jb,Jc,Ja,Je,Jd,Ji],[Ka,Jc,Jj,Ja,Je,Jd],[KV,Jb,Jc,Ja,Je,Jd,Jg],[Qj,Jb,Jc,Ja,Je,Jd,Jg],[Jl,Jb,Jc,JL,Ja,Je,Jg],[Jl,Jb,Jc,Ja,Je,JQ,Jd,Jg],[Jl,Jb,Jc,Ja,Je,Jr,Jd,Jg],[Jl,Jb,Jc,Ja,Je,Jd,Ji,Jg],[Jl,Jb,Jc,Ja,Je,Jd,Jh,Jg],[Jl,Jb,Jc,Ja,Je,Jd,Jg,JH],[Jl,Jb,Jc,Ja,Je,Jd,Jg,Jf],[Jl,Jb,Jc,Ja,Je,Jd,Jf],[Jl,Jb,Jc,Ja,Je,Jh,Jg],[Jl,Jb,Jc,Je,Jd,Ji,Jg],[Jl,Jc,Jj,Ja,Je,Jd,Jg],[Js,Jb,Jc,Ja,Je,Jd,Jh,Jg],[Js,Jb,Jc,Ja,Je,Jd,Jg],[Jk,Jb,Jc,Ja,Je,Jd,Jg],[Jk,Jb,Jc,Ja,Je,Jd,Jg,Jf],[Jk,Jb,Jc,Ja,Je,Jd,Jf],[K0,Jb,Jc,Ja,Je,Jd,Jg],[JR,Jb,Ja,Je,Jd,Ji,Jg],[JE,Jb,Ja,Je,Jd,Jh,Jg],[Ju,Jb,Ja,Je,Jd,Jg,Jf],[Ju,Jb,Ja,Je,Jd,Jf],[JK,Jc,Ja,Je,Jd,Ji,Jg],[Jv,Jc,Ja,Je,Jd,Jh,Jg],[Jp,Jc,Ja,Je,Jd,Jg,Jf],[Jp,Jc,Ja,Je,Jd,Jf],[Jb,JS,Ja,Je,Jd,Ji,Jg],[Jb,JC,Ja,Je,Jd,Jh,Jg],[Jb,Jw,Ja,Je,Jd,Jg,Jf],[Jb,Jw,Ja,Je,Jd,Jf],[Jb,Jc,QG,Ja,Je,Jd,Jg],[Jb,Jc,JL,Ja,Je,Jd,Ji,Jg],[Jb,Jc,JL,Ja,Je,Jd,Jh,Jg],[Jb,Jc,JL,Ja,Je,Jd,Jg,Jf],[Jb,Jc,JL,Ja,Je,Jd,Jf],[Jb,Jc,JL,Ja,Je,Ji,Jg],[Jb,Jc,JL,Je,Jd,Ji,Jg],[Jb,Jc,Jy,Ja,Je,Jd,Jh,Jg],[Jb,Jc,Jy,Ja,Je,Jd,Jg],[Jb,Jc,QJ,Ja,Je,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 1264 [0xf03032343039d2df,0xf3939ea2df315349,0x1001f49ff2f57f05,0x77f62ffa2df39f15,0xfeb0df9b29f125f9,0x51567f15151a1f59,0x25f19fd4f15f1f4f,0xbf6d35f87fe4fa0f,0x20b59f31323c2df6,0x20b20b2121b20b21,0x7bbf2121b17211b1,0x7072711b27271272,0x37072b0f72126261,0x71278b0202324240,0xb0df30301b0f1b10,0x203f1626555fc1ff,0x5271b20212545f21,0x5269f0b1fb0f2626,0xc1f2560c21cb2df2,0x0cf011b707121265,0xf0e50dfb7f0160df,0xfa7f01785f016fc7,0x160dfcbf71b23ffb,0xf1b201be50df16f1,0x160df20404020123,0xf1b80116f010a1df,0xbf1bd7f80a7f8189,0x20b20b920b20ebfd,0xf91b921212120b21,0x62652a1df99fdb0d,0x1df2120bf3a1df61,0xfbd5bd11b212151a,0x435299f150bfdb0d,0xe7f35d35d2682df3,0xeb25241562df211f,0x021212325a9f2eb2,0xb212c0f0bf9f20b2,0xb0120b9c1df20b20,0x0b1bc0f5a2dff9f0,0xf10bc0f1010b1303,0x2127072626102328,0x233fa7fc0f1a5fdc,0x153fa5f262610721,0x210af20b20bc0f10,0x9f32725c42342707,0xb20232328f143f2e,0x425c4242926a2df0,0x03262f52df062df6,0x0b2cf28f1243f101,0x4fa2f25c25c11af2,0x3f1525214b0df0b5,0x2df9c1df0b1bb5f3,0x08f4249cfb9f217a,0x7cf3af4b0df162df,0xd4f0b6cf212f7f61,0xf1c1df04fb5f33f1,0x8f8cf22af0af0b3c,0x52520c0df61ff6f3,0x4af210b1b53fa5f1,0x126b1df1c9f0c0df,0xb2e9f10bacf15cf2,0x2b86fbcf22af1af0,0x25dc2b5f053f2626,0x21265eb2df22b22b,0x10b012123af4af61,0x48fb70df5e1df202,0x6b7d1dfdcf16bc5f,0xfed1df06af5af6b1,0x7af09d1df10b4e1d,0x1df69f69f0bd6f01,0x6fdd1df7c0e1dffd,0xf9d1df16b1b70df9,0xd4ad1df7c10b1b7a,0x6b16e1dfb70df7c8,0xd1df10b6b16b16b1,0xd1df10b14f1e1df8,0xdf7c0b7ced3e1dfb,0x1d41bb176f40fcd1,0x82df2f1df2ba1df3,0x1d8bde1df31f5bfa,0x1dbb1bb1bf1df76f,0x9f1df4f1df18b38b,0x50f1d8b4142cfe6f,0x18b20231d012176f,0x419e1df476fcf1df,0xe1df4bbbe1df41bb,0xdf418b41f2f038b7,0x40f1df1d41d8b7f1,0x1df8b41bb176fd8f,0xdfb9fca1df8b9b6f,0xdff3fb8fb82df3f1,0x6fdf1df1b42dfee1,0x1df1bb1bb1ae1df7,0xfa0f8b8e1dfbb4ce,0x24faf1df5f1df1e4,0xf1d8f1df8b4143cf,0x2e8fdd4fe1df1f1d,0xfef1df321c62df24,0x0df22babff1df656,0x1f0c02df2707ab3f,0xdf0545f012df8024,0x1dfd02df85f05e02,0xdf0d60df41f36f1a,0x60dfc3ff02df0d60,0xf2512df0257b0c5d,0x2df8212df112df5c,0x525206af5af52f31,0x12df02712df612df,0x257f57b63f52a6f4,0xfa12df4e0f4e0f20,0x0f4e0fe12df57e1d,0xf4f57b98f564f42e,0x6cf51fd12df912df,0x12df58e1df4b12df,0xbab07f4c12dfe0ff,0x707122df022dfab2,0x2df80290f0222df2,0x7f05422df0555f62,0x450df2a1df322dfb,0xf0e60df0e60df90f,0x57b5e60df12f522d,0x22df02822df722df,0x8a22df922dfc9f2d,0x20c5f48fa8fb22df,0xf02f22dfe22df525,0x2df457b52b6fc22d,0xf1f4f1f20205f513,0x32df59e1df432df4,0x7b571f42f1f4f1f8,0xdf332dfa1f232df5,0xf4532df7cf82f732,0x2dff1f932df5ae1d,0x2df022df2b74f463,0xd32df0361616ab12,0xfc7f01b32df0103f,0x2df03033a1dfa32d,0x2df722df0c322fc3,0xb1df6042df016582,0xd1dfdcf1e32df016,0xdf780df6780df607,0xff32df06242df142,0xe0f4b132df44b3e3,0xdf4163f41601398f,0xf463f642df98fbe1,0xf5232df4b81f4663,0xf4f7f542df167f98,0xf63f742df98fce1d,0xdf3512b117f4442d,0xdf21212313219b92,0x12126121402df302,0x42df21210120b10b,0x41258a2df1212619,0x0902dfa02df14191,0xf912df332df12121,0xb02df1410b159a2d,0x842df2942dfa42df,0xdfc02df222df127f,0x26263123602df502,0xa42df0802df702df,0xdfa22df922df1012,0x10b10b15212df112,0x152df01252df0120,0xdfd42dfb1fb1f101,0x215120fc42df3e42,0x1f42df313052df13,0x0021321378f1912b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[Jb,Jc,JA,Ja,Je,Jd,Jg],[Jb,Jc,JA,Ja,Je,Jd,Jg,Jf],[Jb,Jc,JA,Ja,Je,Jd,Jf],[Jb,Jc,0xf0f0f0f0f0f00000,Ja,Je,Jd,Jg],[Jb,Jc,Ja,Ku,Je,Jd,Jg],[Jb,Jc,Ja,Kb,Je,Jd,Jg],[Jb,Jc,Ja,Je,QP,Jd,Jg],[Jb,Jc,Ja,Je,Kc,Jd,Jg],[Jb,Jc,Ja,Je,Kw,Jd,Jg],[Jb,Jc,Ja,Je,Qb,Jd,Jg],[Jb,Jc,Ja,Je,JQ,Jd,Jg],[Jb,Jc,Ja,Je,0xfff00000fff00000,Jd,Jg],[Jb,Jc,Ja,Je,Kx,Jd,Jg],[Jb,Jc,Ja,Je,Jr,Jd,Ji,Jg],[Jb,Jc,Ja,Je,Jr,Jd,JF,Jg],[Jb,Jc,Ja,Je,Jr,Jd,Jg,JH],[Jb,Jc,Ja,Je,Jr,Jd,Jg,JV],[Jb,Jc,Ja,Je,Jr,Jd,Jg,JY],[Jb,Jc,Ja,Je,J1,Jd,Jg],[Jb,Jc,Ja,Je,J1,Jg],[Jb,Jc,Ja,Je,QU,Jd,Jg],[Jb,Jc,Ja,Je,Jn,Jd,Jg],[Jb,Jc,Ja,Je,Jn,Jd,Jg,Jf],[Jb,Jc,Ja,Je,Jn,Jd,Jf],[Jb,Jc,Ja,Je,Jd,JU,Jg],[Jb,Jc,Ja,Je,Jd,JJ,Jg],[Jb,Jc,Ja,Je,Jd,Ji,Jh,Jg],[Jb,Jc,Ja,Je,Jd,Ji,JF,Jg],[Jb,Jc,Ja,Je,Jd,Ji,Jg,JH],[Jb,Jc,Ja,Je,Jd,Ji,Jg,Jf],[Jb,Jc,Ja,Je,Jd,Ji,Jg,JY],[Jb,Jc,Ja,Je,Jd,Ji,Jg,Kp],[Jb,Jc,Ja,Je,Jd,Ji,Jf],[Jb,Jc,Ja,Je,Jd,Jh,JF,Jg],[Jb,Jc,Ja,Je,Jd,Jh,Jg,JH],[Jb,Jc,Ja,Je,Jd,Jh,Jg,JY],[Jb,Jc,Ja,Je,Jd,Jh,Jg,JG],[Jb,Jc,Ja,Je,Jd,JF,Jg],[Jb,Jc,Ja,Je,Jd,Jg,Kd],[Jb,Jc,Ja,Je,Jd,Jg,0xffffffff00f000f0],[Jb,Jc,Ja,Je,Jd,Jg,0xffffffff00ff0000],[Jb,Jc,Ja,Je,Jd,Jg,0xffffffff0f0f0000],[Jb,Jc,Ja,Je,Jd,Jg,0xfffffffff0f00000],[Jb,Jc,Ja,Je,Jd,Jg,JV],[Jb,Jc,Ja,Je,Jd,Jg,Kp],[Jb,Jc,Ja,Je,Jd,Jg,JG],[Jb,Jc,Ja,Je,Jd,Kd],[Jb,Jc,Ja,Je,Jd,JH,Jf],[Jb,Jc,Ja,Je,Jd,Jf,JV],[Jb,Jc,Ja,Je,Jd,Jf,JY],[Jb,Jc,Ja,Je,Jd,Jf,JG],[Jb,Jc,Ja,Je,JU,Jg],[Jb,Jc,Ja,Je,Ji,Jh,Jg],[Jb,Jc,Ja,Jd,Jh,Jg,Jf],[Jb,Jc,Ja,Jd,Jh,Jf],[Jc,Jj,JL,Ja,Je,Jd,Jg],[Jc,Jj,Ja,Je,Jr,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 1428 [0x13512092df19d2df,0x41432df4314752df,0x19151201213a12df,0x3552df141410318b,0x32df184f4352df34,0xf192df1915b12df5,0xf14852df19f18bcc,0x21f8f4452df3652d,0x26411dfbb2df2121,0x282fb8fb28323236,0xf893919bfecf8fb9,0x6cb2df711df9d52d,0x272721b21b212162,0xdf4121b24747211b,0xdff0f12892df12a2,0x26db2626db2dfe01,0xa1df71ecf017db26,0xdb202762df5b202a,0xf962df5bdb3a2df4,0x41211b4a2df1862d,0x1212b012091c92df,0x21311dfeb2df20b2,0x1b05a2df0b21210b,0x6a2df0b20202010b,0x121212404027a2df,0x410b159a2df8a2df,0x9f05010150150121,0x0150100b01b21718,0x181020189f00b015,0x501501021f0f1303,0xdf9af03103138b01,0xf0173eb501203301,0xb01202010401ef1d,0xfe62df21172df212,0x2df21372df21492d,0xf121f01df0c2dff6,0x72df1472df5c172d,0x1592df3572df5c22,0x21e82df24d672df2,0x24d929772dfa72df,0x262c72df6528b0df,0xdf352df802020107,0x04d2ca2df04d90f1,0xf8b0df04244d0d29,0x24d2626632df1c2d,0xf20442df65210501,0x82df01287f4dc12d,0x8cf2b72df0b9f21f,0x1f1df872df4452df,0x4d9baa2df4dfe1df,0x30f042da2dfba2df,0x0f0d72df972df40d,0x188f12c2dfcb0df3,0x29d9f2191212188f,0x2df0179f2158f013,0xf919482df97f0189,0x2c0df013c2df690d,0x1b132c0df12c0df1,0x2df1b3218f1b18f1,0xf34040303fa2dfea,0x870df50870df4c2d,0x00c014c0770dfab0,0x5f01ab0202b01502,0xd1df052df01253fa,0xdfd7f05b0f1e1df8,0xe0df5c2df011b0b2,0xfab0ce0df422df0c,0x2df0cbb32df0090d,0xc0f01ab0202b01e0,0x23f01b1e1df8d1df,0x66f03850df030101,0xaf12940303030323,0xab0670df50670dfa,0x02b0190150204b06,0x52df01901203ab02,0x7b2df9f1df4f1df7,0xa72df090919dbf05,0x4c82df0940409c2f,0x902023262631f040,0x80df7c2df0394090,0x6ab0580df522df05,0xb01f02df02c32df0,0x4093090203ab0202,0x5322dfe5f670df02,0xc570df732df670df,0xa32df11c01570df1,0xdf15d02df1c11c4b,0x15f1bd12df1c0542,0xb33fb5f33fa42df1,0x5f1df0852df1b5f0,0xb2df0b2df1baf1df,0xfb72df019ebfcbf8,0xdff3f0404d82dfd2,0xdfb22df0c40df9c2,0xcbe32df01cb50c40,0xf050200c01312df0,0xaf9d1df152df01ac,0xaf012b2dfd7f00b7,0xa0df850df01a0dfb,0x166f020301ed0df1,0xfbd1df0301e9f020,0x033b2df08b013e1d,0x2026261384048304,0x5b2df0201cd1df03,0xbc2df2eb340902eb,0xb90dfc22df0b90df,0x02f32df060d0df50,0xcf050200c01412df,0x2df01dd1dfc42dfb,0xf02405b0d02d5f00,0x0df5032dfcafc40d,0xcb2b342df1cb01c4,0x0f018015812dfcb1,0x1b8017af0b9d1dfc,0x341030404020123f,0xeb2342435d343434,0x4245c427032eb242,0xf2424032f01df242,0x4bf0154dc2dfa70d,0x28f0135d54242b43,0x2f424f0f35d48b41,0x20354ec2df580dfe,0x2020270354242b43,0xf43498a1df410940,0xb262654fc2dfe20d,0x14202eb54242b46e,0xf40d45b2eb102df4,0xdf1470df10d2df78,0xf1395f292df13470,0xcf3c92df413f792d,0x014ab0df1d2df341,0x3f0135d4541111df,0xfe7f33b2df5d4194,0xf45772df44f4672d,0x4a70df42d2dfa70d,0xd54544b4144bf015,0x48b411c1df0125f5,0xe7f45df0f4b2df5d,0x1df47f182df872df,0x626801df43d2df80,0x20249feb54142eb2,0x95b2dfebff1df414,0x4eb9c72df4a9f2eb,0xe20df44d2dfe20df,0xeb3bf2bf3bf2bf54,0x54544b4143bf02bf,0x1438f0842df35feb,0x4eb5bd5feb202df4,0x40dd72df972dfa9f,0xf188f15d2dfcb0df,0x965f8af1d9f91988,0xf6d2df870df1a2df,0xfd22df870df5622d,0x32df1770df4c770d,0x2df15012df4c14cd,0x5f1801512df4c004,0xf11b252df153f0ba,0xfbf1b804e1dfed1d,0x3018b2df7b2dfb0f,0x22df7d2df350df30,0xdf65052626832dfe,0x53b53b612df50142,0xdf0e12df20642df6,0xf303d42df1af27b2,0x2df9d3b2df5bfd1d,0x5b2df5b57f1df055,0xb94f025bca2df2fd,0xf350df0b232fd5f5,0x3b932dff22df8d2d,0x42df3b53b53b53b5,0x42df3b712df53b52,0xf942dff12df53b57,0xf0af92f8b2df0b2d,0xb2dff42dfe42df2a,0x52df0e1df62f80f2,0x2df8f1df2d4b2df6,0xf91f3dd5fda2dfba,0x5b3dd5f9b1b2df09,0x12caf152b1212121,0x000021f9af3dc2df]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[Jc,Jj,Ja,Je,Jd,Ji,Jg],[Jc,Jj,Ja,Je,Jd,Jh,Jg],[Jc,Jj,Ja,Je,Jd,Jg,JH],[Jc,Jj,Ja,Je,Jd,Jg,Jf],[Jc,Jj,Ja,Je,Jd,Jg,JY],[Jc,Jj,Ja,Je,Jd,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 446) (nx := stop_x_7) (decHints stop_P 140 [0xb2bab2bab2b9d2df,0xd2df4c2df132121a,0xcfcaf5c2df1c1f26,0x99f3e5faaf0a1df0,0xf70fec2df7c2df32,0xc2df150c50c50cd3,0x9c2df14af26d2df4,0xbaf6e1df5e1dfcaf,0xf28d2df7d2df5252,0x342fc6ffc2dfbc2d,0xd2df32baf1366f2b,0xec2df60f31dc2df1,0xaaf1354b54b54b32,0x2dfa1bd11d2dfbd2,0xdf5bf1dfcf1df3dc,0xfa2b3f3d2dfbd7d2,0xf3261a4fb4f2fc2d,0xf21ec2df2a80df9a,0x4b54b21fc2df3d2d,0xdf3afe5f159f54b5,0xbd8d2df5df1df2d2,0x0c4f7d4d2df1c2df]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 187 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[J2,Jb,Jc,Ja,Je,Jd,Jg],[JI,Jb,Jc,Ja,Je,Jd,Jg],[JB,Jb,Jc,Ja,Je,Jd,Jg],[Jq,Jb,Jc,Ja,Je,Jd,Jg],[Jz,Jb,Jc,Ja,Je,Jd,Jg],[Ka,Jb,Jc,Ja,Je,Jd],[Jl,Jb,Jc,Ja,Je,Jd,Jg],[Jb,Jc,JL,Ja,Je,Jd,Jg],[Jb,Jc,Ja,Je,Jr,Jd,Jg],[Jb,Jc,Ja,Je,Jd,Ji,Jg],[Jb,Jc,Ja,Je,Jd,Jh,Jg],[Jb,Jc,Ja,Je,Jd,Jg,JH],[Jb,Jc,Ja,Je,Jd,Jg,Jf],[Jb,Jc,Ja,Je,Jd,Jg,JY],[Jb,Jc,Ja,Je,Jd,Jf],[Jc,Jj,Ja,Je,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 187) (nx := stop_x_8) (decHints stop_P 710 [0xb60df2b1511dfdcf,0xd1510febf15192b1,0xf2d0af3cf21f01f8,0xbaa1df9a1df02fa3,0x0df160f511df50f9,0x9d11f19bb60df1b6,0xffd9bed40f150f9b,0xd22b252522b27c0d,0x5b7f22f7d23f70f8,0x20f9bdbdd2fbfd3f,0x2626262632f7c0df,0xbc3f96f212f86fdb,0xfe3f9b2a6fdbb6f9,0xf36fc80df390df20,0x151490df72f1c80d,0x70df51fdc580f0cf,0xf2dacf28f34f3919,0x80df90f390df9b04,0x6f136f1c80df36fc,0x1fb8f51fdc72f133,0xfe6f62f14f13f3f3,0x11dfc3f24f5bf341,0x2f171f8c2b152b18,0xfd8f80f0b1dfe8fa,0x1df910f95f390a1d,0x371f8c3515117f81,0xf381f74f8c61f64f,0xb252b23e0df12f07,0xbf54fdbf8bfa2f22,0xd43f292b2f8cbbf7,0x52562630f3e0df9d,0xf62f37f84f28c252,0xc9b2b2f8cedf8f27,0xf50bfa4f611df9b8,0x94f8c50bf50bf50b,0xb2590df91f5bf09f,0xdfa1fa0f2b252522,0x4f21a1df47f0b970,0xf25c490dfe2f20b5,0x62667f590df97d9c,0x2f261fd4f0b26262,0xf3f31fb8fa1fa0fe,0x7f20b05ff2f9de4f,0xc291f5c0bf4f57f2,0xb1512b153f490df5,0x51390df72f121512,0xdfe2f25a2f3a1df1,0xf198d1c1df291590,0x3e2f272f75f65f79,0x94f2197fc1f2b0f1,0x52b152b13af911df,0x171f8cf0f1515151,0x1f8cf0fe7fd4f99f,0x82fc0f1cf2a1df17,0x3f138fa9f954ff6f,0x70df86f8a1dff0fb,0xb970df00f9bf4af9,0xb1b2bab2bab2bab2,0xbd1f55f2bab2bab2,0xbab2b00f25fab2ba,0x65f79f64f99f1b92,0x0fa1fa0f51fdc75f,0x11f6cf9a1f590dfa,0xcf37f84f1af4cf1b,0xf7fc9fd2fc2fc0f5,0xf951f390dfdc09f9,0xc6fd9f6b1df96f7c,0x0fabfccf9b0df42f,0xc50c50c50c9b0df0,0x9f50c5d1f03f0c50,0xb0f8c5b0c55b00f4,0xf05ff2f14f1af4cf,0x0fa8fc0f08f85fa7,0xc40f8cf5b77f19f8,0xf5bb5f2afb2fb2f8,0x2fd6fa5f33fa6f18,0x5d366f35af211df5,0xb366f2b366f366f3,0x4f6cf35de7f366f2,0x9bf8f8cf5d50f9be,0x9bb4f3538f45de9f,0x37dd9f4ba1df3b6f,0x6af270df50f9b92f,0xb54b54b54b00f69f,0xd1fb1f4b54b54b54,0xf74f8c00f35f54b5,0xe9f9b57fe6fc9fc1,0xf10f38f4c7f89ffd,0xff9f9b2af8c29f87,0xdda5f4ca1dfb9fe3,0x648f701df5c8f44f,0x522b2522b2626262,0x4f7cf207f8a1dfeb,0x15f22dd9f4d7f242,0x5f4ebf9f9b2eb18f,0xdf20f20f9bc4f25a,0xb54b54b45fc5f270,0x9f54b513f4b54b54,0xf41ff7f97f81f8c5,0xb5f39f6dbcfcbff4,0xf6bf3d9c1df2cf9b,0xf53f17f3af500fd1,0x60f5afbd67f90f4a,0xfbdc5f6af30fccf5,854888356]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Jb,Jc,Ja,Je,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 38 [0x00fd1ffda11df21f,0x8cd1f00f8c00fd1f,0x0f9b00fd1f00fd1f,0x3feddd9d8c9bd1f0,0x2f8c2d01f9b8d6da,0x40f7d9b50f11f3d0,271]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 15119094125984534543
def wit : Circuit := ⟨[⟨.and, [2,3]⟩,⟨.and, [1,2]⟩,⟨.or, [6,4]⟩,⟨.or, [2,4]⟩,⟨.or, [3,5]⟩,⟨.and, [8,10]⟩,⟨.or, [0,1]⟩,⟨.not, [12]⟩,⟨.or, [7,13]⟩,⟨.and, [14,11]⟩,⟨.or, [9,10]⟩,⟨.not, [16]⟩,⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 12) (p3 := 13) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130956__k13

theorem PEqualNP.Outside.V_meta_130956__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15119094125984534543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15119094125984534543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130956__k13.upper, PEqualNP.Outside.V_meta_130956__k13.lower⟩
