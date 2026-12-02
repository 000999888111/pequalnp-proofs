import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127756__k13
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

def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)

def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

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


def w0 : Nat := 0x88888888

def w1 : Nat := 0xaaaaaaaa

def w2 : Nat := 0xcccccccc

def w3 : Nat := 0xf0f0f0f0

def w4 : Nat := 0xff00ff00

def w5 : Nat := 0xffff0000

def w6 : Nat := 0x888800008888

def w7 : Nat := 0xaaaa0000aaaa

def w8 : Nat := 0xaaaaa0a0aaaa

def w9 : Nat := 0xaaaaaaaaaaaa

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xf0f00000f0f0

def w12 : Nat := 0xf0f0f0f0f0f0

def w13 : Nat := 0xff000000ff00

def w14 : Nat := 0xffff00000000

def w15 : Nat := 0xffff0000f0f0

def w16 : Nat := 0xaa00aa00aa00aa

def w17 : Nat := 0xaaaaaa00aaaaaa

def w18 : Nat := 0xcc00cc00cc00cc

def w19 : Nat := 0xf000f000f000f0

def w20 : Nat := 0xf0f0f000f0f0f0

def w21 : Nat := 0xa0a0a0a0a0a0a0a

def w22 : Nat := 0xa0a0a0aaaaaaaaa

def w23 : Nat := 0xa0aaaaa0a0aaaaa

def w24 : Nat := 0xaaa0aaa0aaa0aaa

def w25 : Nat := 0xc0c0c0c0c0c0c0c

def w26 : Nat := 0xc0ccccc0c0ccccc

def w27 : Nat := 0xccc0ccc0ccc0ccc

def w28 : Nat := 0xf000f000f000f00

def w29 : Nat := 0xf00ff000f00ff00

def w30 : Nat := 0xf0c0f0c0f0c0f0c

def w31 : Nat := 0xf0f00000f0f0000

def w32 : Nat := 0xf0f0000ffff0000

def w33 : Nat := 0xf0f0f0f00000000

def w34 : Nat := 0xfff00000fff0000

def w35 : Nat := 0xfff0fff00000000

def w36 : Nat := 0x22002200aaaaaaaa

def w37 : Nat := 0x22220000aaaaaaaa

def w38 : Nat := 0x2222222222222222

def w39 : Nat := 0x22222222aaaaaaaa

def w40 : Nat := 0x2222aaaa2222aaaa

def w41 : Nat := 0x22aa22aa22aa22aa

def w42 : Nat := 0x2a2a2a2a2a2a2a2a

def w43 : Nat := 0x2f222f222f222f22

def w44 : Nat := 0x3030303030303030

def w45 : Nat := 0x30303030f0f0f0f0

def w46 : Nat := 0x30f030f030f030f0

def w47 : Nat := 0x3232323232323232

def w48 : Nat := 0x3300330033003300

def w49 : Nat := 0x3333000033330000

def w50 : Nat := 0x33330000ffff0000

def w51 : Nat := 0x3333333300000000

def w52 : Nat := 0x3333333330303030

def w53 : Nat := 0x4444444444444444

def w54 : Nat := 0x4444cccc4444cccc

def w55 : Nat := 0x44cc44cc44cc44cc

def w56 : Nat := 0x4c4c4c4c4c4c4c4c

def w57 : Nat := 0x4f444f444f444f44

def w58 : Nat := 0x5050505050505050

def w59 : Nat := 0x50505050f0f0f0f0

def w60 : Nat := 0x5050f0f05050f0f0

def w61 : Nat := 0x50f050f050f050f0

def w62 : Nat := 0x5500ff005500ff00

def w63 : Nat := 0x5544554455445544

def w64 : Nat := 0x5555000055550000

def w65 : Nat := 0x55550000ffff0000

def w66 : Nat := 0x5555ffff00000000

def w67 : Nat := 0x55ff000055ff0000

def w68 : Nat := 0x70007000f0f0f0f0

def w69 : Nat := 0x70700000f0f0f0f0

def w70 : Nat := 0x7070707070707070

def w71 : Nat := 0x70707070f0f0f0f0

def w72 : Nat := 0x77000000ff00ff00

def w73 : Nat := 0x7700770077007700

def w74 : Nat := 0x77007700ff00ff00

def w75 : Nat := 0x77007700ffff7700

def w76 : Nat := 0x7700ff007700ff00

def w77 : Nat := 0x7700ffff77007700

def w78 : Nat := 0x7777000077770000

def w79 : Nat := 0x77770000ffff0000

def w80 : Nat := 0x7777777700000000

def w81 : Nat := 0x7777777777770000

def w82 : Nat := 0x77ff000077ff0000

def w83 : Nat := 0x7f007f007f007f00

def w84 : Nat := 0x7f7f00007f7f0000

def w85 : Nat := 0x7f7f7f7f00000000

def w86 : Nat := 0x8080808080808080

def w87 : Nat := 0x8080f0f08080f0f0

def w88 : Nat := 0x8080ff808080ff80

def w89 : Nat := 0x80f080f080f080f0

def w90 : Nat := 0x8800880088008800

def w91 : Nat := 0x8800ff008800ff00

def w92 : Nat := 0x8888000088880000

def w93 : Nat := 0x88880000ffff0000

def w94 : Nat := 0x8888888800000000

def w95 : Nat := 0x8888888888888888

def w96 : Nat := 0x88888888aaaaaaaa

def w97 : Nat := 0x88888888f8f8f8f8

def w98 : Nat := 0x88888888ffff8888

def w99 : Nat := 0x8888aaaa8888aaaa

def w100 : Nat := 0x8888f8f88888f8f8

def w101 : Nat := 0x8888ff888888ff88

def w102 : Nat := 0x8888ffff00000000

def w103 : Nat := 0x8888ffff88888888

def w104 : Nat := 0x88aa88aa88aa88aa

def w105 : Nat := 0x88ff000088ff0000

def w106 : Nat := 0x88ff88ff00000000

def w107 : Nat := 0x8a8a8a8a8a8a8a8a

def w108 : Nat := 0x8f8f00008f8f0000

def w109 : Nat := 0xa0a00000a0a00000

def w110 : Nat := 0xa0a0a0a0a0a0a0a0

def w111 : Nat := 0xa0aaa0aaa0aaa0aa

def w112 : Nat := 0xa2a22222a2a22222

def w113 : Nat := 0xa2a2a2a2a2a2a2a2

def w114 : Nat := 0xaa00aa00aa00aa00

def w115 : Nat := 0xaa88aa88aa88aa88

def w116 : Nat := 0xaaaa0000aaaa0000

def w117 : Nat := 0xaaaa0000aaaaaaaa

def w118 : Nat := 0xaaaa00aaaaaa00aa

def w119 : Nat := 0xaaaa0a0aaaaa0a0a

def w120 : Nat := 0xaaaa2222aaaa2222

def w121 : Nat := 0xaaaa8888aaaa8888

def w122 : Nat := 0xaaaaaaaa00000000

def w123 : Nat := 0xaaaaaaaa0000aaaa

def w124 : Nat := 0xaaaaaaaa0a0a0a0a

def w125 : Nat := 0xaaaaaaaa88888888

def w126 : Nat := 0xaaaaaaaaaaaa0000

def w127 : Nat := 0xaaaaaaaaaaaaaaaa

def w128 : Nat := 0xb0b0b0b0b0b0b0b0

def w129 : Nat := 0xbb00bb00bb00bb00

def w130 : Nat := 0xbbbb0000bbbb0000

def w131 : Nat := 0xbbbbaaaabbbbaaaa

def w132 : Nat := 0xc0c00000c0c00000

def w133 : Nat := 0xc0c0c0c0c0c0c0c0

def w134 : Nat := 0xc0ccc0ccc0ccc0cc

def w135 : Nat := 0xc4c4c4c4c4c4c4c4

def w136 : Nat := 0xcc00cc00cc00cc00

def w137 : Nat := 0xcc44cc44cc44cc44

def w138 : Nat := 0xcccc0000cccc0000

def w139 : Nat := 0xcccccccc00000000

def w140 : Nat := 0xcccccccc0000cccc

def w141 : Nat := 0xcccccccc0c0c0c0c

def w142 : Nat := 0xcccccccc44444444

def w143 : Nat := 0xccccccccc0c0c0c0

def w144 : Nat := 0xcccccccccccccccc

def w145 : Nat := 0xcceecceecceeccee

def w146 : Nat := 0xcf00cf00cf00cf00

def w147 : Nat := 0xdcdcdcdcdcdcdcdc

def w148 : Nat := 0xdd00dd00dd00dd00

def w149 : Nat := 0xddddccccddddcccc

def w150 : Nat := 0xe0e0e0e0e0e0e0e0

def w151 : Nat := 0xeaeaeaeaeaeaeaea

def w152 : Nat := 0xeeaaeeaaeeaaeeaa

def w153 : Nat := 0xeeeecccceeeecccc

def w154 : Nat := 0xeeeeeeeeeeeeeeee

def w155 : Nat := 0xf000f000f000f000

def w156 : Nat := 0xf030f030f030f030

def w157 : Nat := 0xf0c0f0c0f0c0f0c0

def w158 : Nat := 0xf0f00000f0f00000

def w159 : Nat := 0xf0f00000f0f0f0f0

def w160 : Nat := 0xf0f00000ffff0000

def w161 : Nat := 0xf0f000f0f0f000f0

def w162 : Nat := 0xf0f03030f0f03030

def w163 : Nat := 0xf0f05050f0f05050

def w164 : Nat := 0xf0f07070f0f07070

def w165 : Nat := 0xf0f0f0f000000000

def w166 : Nat := 0xf0f0f0f00000f0f0

def w167 : Nat := 0xf0f0f0f050505050

def w168 : Nat := 0xf0f0f0f0f0f00000

def w169 : Nat := 0xf0f0f0f0f0f0f0f0

def w170 : Nat := 0xf0f0fffff0f0f0f0

def w171 : Nat := 0xf0ff0000f0ff0000

def w172 : Nat := 0xf300f300f300f300

def w173 : Nat := 0xf3f30000f3f30000

def w174 : Nat := 0xf5f50000f5f50000

def w175 : Nat := 0xf888f888f888f888

def w176 : Nat := 0xf8f88888f8f88888

def w177 : Nat := 0xf8f8f8f888888888

def w178 : Nat := 0xf8f8f8f8f8f8f8f8

def w179 : Nat := 0xfa00fa00fa00fa00

def w180 : Nat := 0xfafafafaf0f0f0f0

def w181 : Nat := 0xfafafafafafafafa

def w182 : Nat := 0xfcccfcccfcccfccc

def w183 : Nat := 0xfcf0fcf0fcf0fcf0

def w184 : Nat := 0xfcfcfcfcfcfcfcfc

def w185 : Nat := 0xff000000ff000000

def w186 : Nat := 0xff000000ff00ff00

def w187 : Nat := 0xff007700ff007700

def w188 : Nat := 0xff00f000ff00f000

def w189 : Nat := 0xff00ff0000000000

def w190 : Nat := 0xff00ff000000ff00

def w191 : Nat := 0xff00ff0077007700

def w192 : Nat := 0xff00ff00f000f000

def w193 : Nat := 0xff00ff00ff00ff00

def w194 : Nat := 0xff30ff30ff30ff30

def w195 : Nat := 0xff888888ff888888

def w196 : Nat := 0xff88ff88ff88ff88

def w197 : Nat := 0xffaaffaaffaaffaa

def w198 : Nat := 0xffccffccffccffcc

def w199 : Nat := 0xfff0fff0fff0fff0

def w200 : Nat := 0xffff000000000000

def w201 : Nat := 0xffff00000f0f0000

def w202 : Nat := 0xffff000055550000

def w203 : Nat := 0xffff000077770000

def w204 : Nat := 0xffff000088880000

def w205 : Nat := 0xffff0000f0f00000

def w206 : Nat := 0xffff0000ffff0000

def w207 : Nat := 0xffff7700ffff7700

def w208 : Nat := 0xffff777700000000

def w209 : Nat := 0xffff888888888888

def w210 : Nat := 0xffff8888ffff8888

def w211 : Nat := 0xffffccccffffcccc

def w212 : Nat := 0xfffff0f0fffff0f0

def w213 : Nat := 0xffffffff00000000

def w214 : Nat := 0xffffffff00008888

def w215 : Nat := 0xffffffff77007700

def w216 : Nat := 0xffffffff77770000

def w217 : Nat := 0xffffffff80808080

def w218 : Nat := 0xffffffff88888888

def w219 : Nat := 0xffffffffaaaa0000

def w220 : Nat := 0xffffffffcccccccc

def w221 : Nat := 0xfffffffff000f000

def w222 : Nat := 0xfffffffff0f0f0f0

def w223 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x2e2e2e2e2e2e2e2e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,32]
def n3_QM : List Nat := [1,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 15 4 4 16 0x1111 0xffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d2_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 1) rfl rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 1 = n3_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 3 :=
  lowSearch n3_B n3_l2 (by decide +kernel)

def n7_T : Nat := 0x808a808a808a808a
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,0x80,0x8000]
def n7_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n14_T : Nat := 0xa8eca8eca8eca8ec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n14_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n16_T : Nat := 0xaea0aea0aea0aea
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n16_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n18_T : Nat := 0x9898989898989898
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,16,0x80]
def n18_QM : List Nat := [1,2,4,32,64]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 31 3 5 32 0x421 0x7fff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d1_0 : List (List Nat) := [[w47,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1_0 : LevelN true n18_T 1 n18_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_d1 : List (List Nat) := n18_d1_0
theorem n18_l1 : LevelN true n18_T 1 n18_d1 := n18_l1_0
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2_0 : List (List Nat) := [[w127,w144,w181],[w44,w127,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 64 [0]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 2 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 2) (nx := n18_x2) (hintWords 4 32 [0x6c]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0x8282828282828282
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,0x80]
def n19_QM : List Nat := [1,4,8,16,32,64]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 63 2 6 64 65 0xfff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w21,w95]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w95,w127,w169],[w21,w127,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [0]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0x8280828082808280
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n18_B n18_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [0x80,0x200,0x8000]
def n20_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x2c2c2c2c2c2c2c2c
def n21_R : List Nat := [0,1,2]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,32]
def n21_QM : List Nat := [1,2,16,64,0x80]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 31 3 5 32 0x421 0x7fff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d1_0 : List (List Nat) := [[w144,w150],[w147,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l1_0 : LevelN true n21_T 1 n21_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n21_cfg (LevelN_nil true n21_T 0) rfl rfl (by decide +kernel)
def n21_d1 : List (List Nat) := n21_d1_0
theorem n21_l1 : LevelN true n21_T 1 n21_d1 := n21_l1_0
def n21_x1 := toC16 n21_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len1 : 2 = n21_d1.length := by decide +kernel
def n21_d2_0 : List (List Nat) := [[w144,w154,w169],[w38,w144,w169],[w110,w144,w169],[w58,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l2_0 : LevelN true n21_T 2 n21_d2_0 :=
  levelStep_fast (nl := 2) (nx := n21_x1) (hintWords 2 64 [2]) n21_cfg n21_l1 n21_len1 rfl (by decide +kernel)
def n21_d2 : List (List Nat) := n21_d2_0
theorem n21_l2 : LevelN true n21_T 2 n21_d2 := n21_l2_0
def n21_x2 := toC16 n21_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len2 : 4 = n21_d2.length := by decide +kernel
def n21_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 4) (nx := n21_x2) (hintWords 4 32 [0xe4]) n21_cfg n21_l2 n21_len2 rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0x828a828a828a828a
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n22_B n21_B n21_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,4,[3,2,1],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,0x80,0x200,0x8000]
def n22_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0xacacacacacacacac
def n23_R : List Nat := [0,1,2]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,32,0x80]
def n23_QM : List Nat := [1,2,16,64]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 15 4 4 16 0x1111 0xffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d2_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l2_0 : LevelN true n23_T 2 n23_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n23_cfg (LevelN_nil true n23_T 1) rfl rfl (by decide +kernel)
def n23_d2 : List (List Nat) := n23_d2_0
theorem n23_l2 : LevelN true n23_T 2 n23_d2 := n23_l2_0
def n23_x2 := toC16 n23_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len2 : 1 = n23_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 3 :=
  lowSearch n23_B n23_l2 (by decide +kernel)

def n24_T : Nat := 0x99b899b899b899b8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n24_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n24_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s2 : SliceProp true n24_R n24_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n24_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s3 : SliceProp true n24_R n24_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n24_B n23_B n23_L (by decide +kernel)
def n24_Z : List SliceD := [(0x3333,3,[2,3,0],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,1,0],true),(0xff,3,[0,2,1],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n24_s0
  · exact n24_s1
  · exact n24_s2
  · exact n24_s3
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(1,[(1,0,2)]),(2,[(3,0,2)]),(2,[]),(2,[(1,0,1),(0,2,3)]),(1,[(1,1,2),(3,0,3)]),(2,[(1,0,1)]),(1,[(1,1,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def n24_QM : List Nat := [1,2,4,64,0x200,0x400,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w115,w144,w169,w193],[w63,w144,w169,w193],[w115,w144,w169,w198],[w63,w144,w169,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xfbe]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 4 = n24_d3.length := by decide +kernel
def n24_d4_0 : List (List Nat) := [[w127,w144,w154,w169,w193],[w38,w127,w144,w169,w193],[w127,w144,w169,w193,w197],[w16,w127,w144,w169,w193],[w127,w144,w169,w193,w198],[w127,w144,w169,w198],[w48,w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 :=
  levelStep_fast (nl := 4) (nx := n24_x3) (hintWords 16 16 [0x81000dc25981ba43,0x11019]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 7 = n24_d4.length := by decide +kernel
def n24_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l5_0 : LevelN true n24_T 5 n24_d5_0 :=
  levelStep_fast (nl := 7) (nx := n24_x4) (hintWords 32 12 [0xb5811084202d40,0x8040f7004201440,0x2211441]) n24_cfg n24_l4 n24_len4 rfl (by decide +kernel)
def n24_d5 : List (List Nat) := n24_d5_0
theorem n24_l5 : LevelN true n24_T 5 n24_d5 := n24_l5_0
def n24_x5 := toC16 n24_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len5 : 1 = n24_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 6 :=
  lowSearch n24_B n24_l5 (by decide +kernel)

def n25_T : Nat := 0xa8cca8cca8cca8cc
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,64,0x80,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x9990999099909990
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n26_B n19_B n19_L (by decide +kernel)
def n26_Z : List SliceD := [(0xf0f,4,[3,0,1],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n26_s0
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [16,0x80,0x100,0x800,0x1000,0x8000]
def n26_QM : List Nat := [1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 1 = n26_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 :=
  lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x9990b8b09990b8b0
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n27_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0x33333333,4,[2,3,4,0],false) :=
  mkSlice (w := 0) n27_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n27_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xf000f0,4,[4,1,0],true) :=
  mkSlice (w := 4) n27_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xff00ff,5,[2,0,1,4],false) :=
  mkSlice (w := 0) n27_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s6 : SliceProp true n27_R n27_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n27_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s7 : SliceProp true n27_R n27_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n27_B n26_B n26_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[2,3,4,0],false),(0xf0f0f0f,5,[3,0,1,4],false),(0xf000f0,4,[4,1,0],true),(0xff00ff,5,[2,0,1,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff,4,[0,2,3,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
  · exact n27_s5
  · exact n27_s6
  · exact n27_s7
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(7,[(1,2,3)]),(7,[(3,2,3)]),(1,[]),(0,[]),(5,[(2,0,1)]),(2,[]),(4,[]),(5,[(3,1,3)]),(3,[]),(5,[]),(6,[]),(5,[(0,0,1),(2,3,4)]),(5,[(0,0,1)]),(5,[(1,0,1)]),(5,[(1,1,3)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(5,[(3,0,1),(2,3,4)]),(5,[(3,0,1)]),(5,[(0,0,3)]),(4,[(0,1,3)]),(5,[(3,0,3)]),(2,[(3,1,3)]),(5,[(0,1,3)]),(2,[(3,2,3)]),(2,[(1,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[4,5,7,11,12,13,15,20,23,24,27,28,31],[0,1,2,3,6,8,9,10,14,16,17,18,19,21,22,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [16,32,0x80,0x800,0x1000,0x2000,0x8000,0x100000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def n27_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x80000,0x200000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 29 29 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w28,w78,w127,w144,w169],[w95,w153,w169,w193,w206],[w43,w127,w144,w169,w206],[w28,w127,w130,w144,w169],[w57,w127,w144,w169,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 5 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w78,w127,w144,w169,w193],[w95,w116,w144,w169,w193,w206],[w64,w95,w144,w169,w193,w206],[w28,w95,w127,w144,w169,w206],[w127,w144,w154,w169,w193,w211],[w49,w127,w144,w154,w169,w193],[w28,w127,w144,w154,w169,w206],[w38,w127,w144,w148,w169,w206],[w38,w127,w144,w169,w193,w211],[w38,w49,w127,w144,w169,w193],[w28,w38,w127,w144,w169,w206],[w127,w130,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 5) (nx := n27_x4) (hintWords 64 10 [0xdd08078074c000,0x1df4480d03ca,0x812]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5_1 : List (List Nat) := [[w53,w116,w144,w169,w193,w206],[w28,w53,w127,w144,w169,w206],[w127,w144,w153,w169,w193,w206],[w28,w116,w127,w144,w169,w206],[w127,w144,w149,w169,w193,w206],[w28,w64,w127,w144,w169,w206],[w40,w127,w144,w169,w193,w206],[w28,w127,w138,w144,w169,w206],[w28,w127,w144,w169,w211],[w99,w127,w144,w169,w193,w206],[w28,w49,w127,w144,w169,w206],[w49,w127,w131,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_1 : LevelN true n27_T 5 n27_d5_1 :=
  levelStep_fast (nl := 5) (nx := n27_x4) (hintWords 64 10 [0x2c07a0086247840,0x506402872c4100,0x211083099082082]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5_2 : List (List Nat) := [[w49,w99,w127,w144,w169,w193],[w28,w49,w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_2 : LevelN true n27_T 5 n27_d5_2 :=
  levelStep_fast (nl := 5) (nx := n27_x4) (hintWords 32 12 [0x10b31]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := (n27_d5_0 ++ (n27_d5_1 ++ n27_d5_2))
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := (LevelN_append n27_l5_0 (LevelN_append n27_l5_1 n27_l5_2))
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 26 = n27_d5.length := by decide +kernel
def n27_d6_0 : List (List Nat) := [[w95,w127,w144,w169,w193,w206],[w127,w144,w154,w169,w193,w206],[w38,w127,w144,w169,w193,w206],[w53,w127,w144,w169,w193,w206],[w116,w127,w144,w169,w193,w206],[w64,w127,w144,w169,w193,w206],[w127,w138,w144,w169,w193,w206],[w127,w144,w169,w193,w211],[w49,w127,w144,w169,w193,w206],[w49,w127,w144,w169,w193],[w28,w127,w144,w169,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 :=
  levelStep_fast (nl := 26) (nx := n27_x5) (hintWords 64 10 [0x283183243104143,0x74b0c00000c31c3,0x80d0c37de1030c4,0x8a11051041040c4,0x10b10a107109106,0x2461040c38ce100,0x1c790a28a147189,0x9a50c41032c000b,0x2491040c41049c5,0x10428a104186104,0xa0b1040001041c7,0xa930c31290c4104,0x18b2460cbac3000,0x4a5e1041cb287,0x152c0b142c0100,0x1842440c4b44104,0x10411f0041c4284,0x103017b962c0004,0x28318324300012f,0x6030000080031c3,0x41a6db6839610f0,0xc00000000103cf,0x80100cf0da0db,0xc5068f6da,0xc8410b000000000,0x1cb28718b246000,0x32c000b003,0x112c0019cc8000,0x640000d4bd0b2c0,0x9a20d12c84592dc,0xd120845971c643,0x21c6510c80d90dc,0x1c71c71c71f6459,0x8e01c2087187187,0xb820ac186186aa7,0xdb30b10b0186186,0x182086]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_d6 : List (List Nat) := n27_d6_0
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := n27_l6_0
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 11 = n27_d6.length := by decide +kernel
def n27_d7_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_0 : LevelN true n27_T 7 n27_d7_0 :=
  levelStep_fast (nl := 11) (nx := n27_x6) (hintWords 64 10 [0x28718924681f79d,0x1892468800211ca,0x9a50240231ca287,0x2400069c718a246,0x280007]) n27_cfg n27_l6 n27_len6 rfl (by decide +kernel)
def n27_d7 : List (List Nat) := n27_d7_0
theorem n27_l7 : LevelN true n27_T 7 n27_d7 := n27_l7_0
def n27_x7 := toC16 n27_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len7 : 1 = n27_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 8 :=
  lowSearch n27_B n27_l7 (by decide +kernel)

def n28_T : Nat := 0x2e002e002e002e
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,32]
def n28_QM : List Nat := [1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n30_T : Nat := 0xa8aca8aca8aca8ac
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := []
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by simp [n30_Z]
def n30_C : List (Nat × List (Nat × Nat × Nat)) := []
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n30_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)

def n32_T : Nat := 0xacfcacfcacfcacfc
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n32_B n3_B n3_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)

def n34_T : Nat := 0x8880bbf08880bbf0
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n34_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n34_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xf0f0f0f,4,[3,0,1,4],false) :=
  mkSlice (w := 0) n34_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xf000f00,3,[4,1,0],true) :=
  mkSlice (w := 8) n34_B n3_B n3_L (by decide +kernel)
def n34_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[3,0,1,4],false),(0xf000f00,3,[4,1,0],true)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[4,5,6,7,8,9,11,12,13,15,23,27,31],[0,1,2,3,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x800000,0x8000000,0x80000000]
def n34_QM : List Nat := [1,2,4,8,0x400,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d5_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe4]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)

def n35_T : Nat := 0x6e6e6e6e6e6e6e6e
def n35_R : List Nat := [0,1,2]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,32,64]
def n35_QM : List Nat := [1,16,0x80]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 7 5 3 8 0x1249 0x7fff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d1_0 : List (List Nat) := [[w113,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l1_0 : LevelN true n35_T 1 n35_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n35_cfg (LevelN_nil true n35_T 0) rfl rfl (by decide +kernel)
def n35_d1 : List (List Nat) := n35_d1_0
theorem n35_l1 : LevelN true n35_T 1 n35_d1 := n35_l1_0
def n35_x1 := toC16 n35_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len1 : 1 = n35_d1.length := by decide +kernel
def n35_d2_0 : List (List Nat) := [[w110,w127,w144],[w21,w127,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l2_0 : LevelN true n35_T 2 n35_d2_0 :=
  levelStep_fast (nl := 1) (nx := n35_x1) (hintWords 2 64 [1]) n35_cfg n35_l1 n35_len1 rfl (by decide +kernel)
def n35_d2 : List (List Nat) := n35_d2_0
theorem n35_l2 : LevelN true n35_T 2 n35_d2 := n35_l2_0
def n35_x2 := toC16 n35_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len2 : 2 = n35_d2.length := by decide +kernel
def n35_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 2) (nx := n35_x2) (hintWords 4 32 [0xe4]) n35_cfg n35_l2 n35_len2 rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)

def n36_T : Nat := 0x606060606060606
def n36_R : List Nat := [0,1,2]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4]
def n36_QM : List Nat := [1,8,16,32,64,0x80]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 63 2 6 64 65 0xfff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d1_0 : List (List Nat) := [[w181,w184],[w21,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l1_0 : LevelN true n36_T 1 n36_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 0) rfl rfl (by decide +kernel)
def n36_d1 : List (List Nat) := n36_d1_0
theorem n36_l1 : LevelN true n36_T 1 n36_d1 := n36_l1_0
def n36_x1 := toC16 n36_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len1 : 2 = n36_d1.length := by decide +kernel
def n36_d2_0 : List (List Nat) := [[w127,w169,w184],[w21,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 :=
  levelStep_fast (nl := 2) (nx := n36_x1) (hintWords 2 64 [2]) n36_cfg n36_l1 n36_len1 rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 2 = n36_d2.length := by decide +kernel
def n36_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 2) (nx := n36_x2) (hintWords 4 32 [0xc6]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x6ae06ae06ae06ae
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n37_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n37_B n36_B n36_L (by decide +kernel)
def n37_Z : List SliceD := [(0xcccc,3,[3,2,0],true),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[]),(1,[]),(2,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,2,3,5,7,9,10],[0,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,4,8,32,0x80,0x200,0x400]
def n37_QM : List Nat := [1,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w127,w144,w178,w193],[w127,w129,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 2 = n37_d3.length := by decide +kernel
def n37_d4_0 : List (List Nat) := [[w95,w127,w144,w169,w193],[w53,w127,w144,w169,w193],[w114,w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 2) (nx := n37_x3) (hintWords 8 21 [0xcd1d]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 3 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 3) (nx := n37_x4) (hintWords 8 21 [0x44db4e493c6dbc95,0xdb6a2]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0x6a6a6a6a6a6a6a6a
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,32,64]
def n38_QM : List Nat := [1,4,16,0x80]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 15 4 4 16 0x1111 0xffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d1_0 : List (List Nat) := [[w127,w133]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1_0 : LevelN true n38_T 1 n38_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_d1 : List (List Nat) := n38_d1_0
theorem n38_l1 : LevelN true n38_T 1 n38_d1 := n38_l1_0
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 1 = n38_d1.length := by decide +kernel
def n38_d2_0 : List (List Nat) := [[w127,w133,w144],[w127,w133],[w25,w127,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2_0 : LevelN true n38_T 2 n38_d2_0 :=
  levelStep_fast (nl := 1) (nx := n38_x1) (hintWords 2 64 [0]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_d2 : List (List Nat) := n38_d2_0
theorem n38_l2 : LevelN true n38_T 2 n38_d2 := n38_l2_0
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 3 = n38_d2.length := by decide +kernel
def n38_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 3) (nx := n38_x2) (hintWords 8 21 [0x5458]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0x1a1a1a1a1a1a1a1a
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16]
def n39_QM : List Nat := [1,4,32,64,0x80]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 31 3 5 32 0x421 0x7fff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w127,w128],[w151,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 2 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w127,w154,w169],[w53,w127,w169],[w127,w133,w169],[w44,w127,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 2) (nx := n39_x1) (hintWords 2 64 [2]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 4 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 4) (nx := n39_x2) (hintWords 4 32 [0xe4]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0x1af01af01af01af0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n40_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n40_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n40_B n39_B n39_L (by decide +kernel)
def n40_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(1,0,1),(0,2,3)]),(1,[(2,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [16,32,64,0x80,0x200,0x800,0x1000]
def n40_QM : List Nat := [1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d3_0 : List (List Nat) := [[w127,w144,w169,w179]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n40_cfg (LevelN_nil true n40_T 2) rfl rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w110,w127,w144,w169,w193],[w127,w144,w169,w181,w193],[w21,w127,w144,w169,w193],[w58,w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 1) (nx := n40_x3) (hintWords 8 21 [0x2aa2314d1]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 4 = n40_d4.length := by decide +kernel
def n40_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 4) (nx := n40_x4) (hintWords 16 16 [0x9876211111,0x111121]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 1 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 6 :=
  lowSearch n40_B n40_l5 (by decide +kernel)

def n41_T : Nat := 0x3cdc3cdc3cdc3cdc
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n41_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n41_B n18_B n18_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[1,3,0],true)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n41_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w127,w144,w156,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
def n41_d4_0 : List (List Nat) := [[w127,w136,w144,w169,w193],[w127,w144,w169,w193,w198],[w18,w127,w144,w169,w193],[w48,w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 1) (nx := n41_x3) (hintWords 8 21 [0x6e4082c1]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := n41_d4_0
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := n41_l4_0
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 4 = n41_d4.length := by decide +kernel
def n41_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 4) (nx := n41_x4) (hintWords 16 16 [0x100200000000100,0x2222229876222200]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5 : List (List Nat) := n41_d5_0
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := n41_l5_0
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 1 = n41_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 6 :=
  lowSearch n41_B n41_l5 (by decide +kernel)

def n42_T : Nat := 0x8f008f008f008f0
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n42_B n21_B n21_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [16,32,64,0x80,0x800]
def n42_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n44_T : Nat := 0x38c038c038c038c
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n44_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n39_B n39_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n44_s0
  · exact n44_s1
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(1,[(1,0,1)]),(0,[(2,0,2)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(0,[(1,1,2)]),(1,[(3,1,2)]),(0,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,0x80,0x100,0x200]
def n44_QM : List Nat := [1,2,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 12 12 2047 5 11 2048 0x100200400801 0x7fffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d3_0 : List (List Nat) := [[w127,w144,w169,w194],[w127,w144,w146,w169],[w127,w144,w183,w193],[w46,w127,w144,w193],[w127,w144,w157,w193],[w30,w127,w144,w193],[w18,w48,w127,w169],[w127,w169,w182,w193],[w27,w127,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x85]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 9 = n44_d3.length := by decide +kernel
def n44_d4_0 : List (List Nat) := [[w127,w133,w144,w169,w193],[w127,w144,w169,w184,w193],[w25,w127,w144,w169,w193],[w44,w127,w144,w169,w193],[w127,w136,w144,w169,w193],[w127,w144,w169,w193,w198],[w18,w127,w144,w169,w193],[w48,w127,w144,w169,w193],[w127,w144,w155,w169,w193],[w127,w144,w169,w193,w199],[w19,w127,w144,w169,w193],[w28,w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 9) (nx := n44_x3) (hintWords 32 12 [0x600240042018820,0x8230081ee004cd,0x813499c0190032,0x16a00420]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 12 = n44_d4.length := by decide +kernel
def n44_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5_0 : LevelN true n44_T 5 n44_d5_0 :=
  levelStep_fast (nl := 12) (nx := n44_x4) (hintWords 32 12 [0x80000002000000,0x8c1ee6b00000400,0x2f6ad272]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_d5 : List (List Nat) := n44_d5_0
theorem n44_l5 : LevelN true n44_T 5 n44_d5 := n44_l5_0
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)

def n47_T : Nat := 0x2828282828282828
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [8,32]
def n47_QM : List Nat := [1,2,4,16,64,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 63 2 6 64 65 0xfff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w95,w110],[w21,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l1_0 : LevelN true n47_T 1 n47_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n47_cfg (LevelN_nil true n47_T 0) rfl rfl (by decide +kernel)
def n47_d1 : List (List Nat) := n47_d1_0
theorem n47_l1 : LevelN true n47_T 1 n47_d1 := n47_l1_0
def n47_x1 := toC16 n47_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len1 : 2 = n47_d1.length := by decide +kernel
def n47_d2_0 : List (List Nat) := [[w95,w127,w169],[w21,w127,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 2) (nx := n47_x1) (hintWords 2 64 [2]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 2 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 2) (nx := n47_x2) (hintWords 4 32 [0x6c]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
def n47_d3 : List (List Nat) := n47_d3_0
theorem n47_l3 : LevelN true n47_T 3 n47_d3 := n47_l3_0
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 1 = n47_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 4 :=
  lowSearch n47_B n47_l3 (by decide +kernel)

def n48_T : Nat := 0x28aa28aa28aa28aa
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n48_B n19_B n19_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaa,4,[3,1,2],true)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,7,11,13],[0,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,0x80,0x800,0x2000]
def n48_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n49_T : Nat := 0x8a008a008a008a0
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n49_B n21_B n21_L (by decide +kernel)
def n49_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [32,0x80,0x800]
def n49_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n50_T : Nat := 0x8a0aaaa08a0aaaa
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,17,21),(3,19,27),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n50_B n48_B n48_L (by decide +kernel)
def n50_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,5,7,9,11,13,15,21,23,27],[0,2,4,6,8,10,12,14,16,17,18,19,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x8000,0x200000,0x800000,0x8000000]
def n50_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 11 11 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8700000065432100,0xa9]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n53_T : Nat := 0x8780878087808780
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n18_B n18_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [0x80,0x100,0x200,0x400,0x8000]
def n53_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x2ac02ac02ac02ac0
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n21_B n21_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n54_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n54_cfg (LevelN_nil true n54_T 3) rfl rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 1 = n54_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 5 :=
  lowSearch n54_B n54_l4 (by decide +kernel)

def n55_T : Nat := 0xacccacccacccaccc
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n55_B n23_B n23_L (by decide +kernel)
def n55_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def n55_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l3_0 : LevelN true n55_T 3 n55_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n55_cfg (LevelN_nil true n55_T 2) rfl rfl (by decide +kernel)
def n55_d3 : List (List Nat) := n55_d3_0
theorem n55_l3 : LevelN true n55_T 3 n55_d3 := n55_l3_0
def n55_x3 := toC16 n55_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len3 : 1 = n55_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 4 :=
  lowSearch n55_B n55_l3 (by decide +kernel)

def n56_T : Nat := 0x8787f7808787f780
def n56_R : List Nat := [0,1,2,3,4]
def n56_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x11111111,3,[3,4,2],false) :=
  mkSlice (w := 0) n56_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xaaaaaaaa,6,[2,1,3,4],false) :=
  mkSlice (w := 1) n56_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n56_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xff00ff00,5,[4,0,1,2],true) :=
  mkSlice (w := 8) n56_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xffff,4,[2,3,0,1],false) :=
  mkSlice (w := 0) n56_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0xff0000,4,[2,0,1],true) :=
  mkSlice (w := 16) n56_B n38_B n38_L (by decide +kernel)
def n56_Z : List SliceD := [(0x11111111,3,[3,4,2],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[4,0,1,2],true),(0xffff,4,[2,3,0,1],false),(0xff0000,4,[2,0,1],true)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(4,[]),(1,[]),(3,[]),(5,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[7,8,9,10,12,13,14,15,16,17,18,23,24,25,26,31],[0,1,2,3,4,5,6,11,19,20,21,22,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x4000000,0x80000000]
def n56_QM : List Nat := [1,2,4,8,16,32,64,0x800,0x80000,0x100000,0x200000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 8 8 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d6_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x110b0c2082080490,0x13216db221618c28,0x1edb]) n56_cfg (LevelN_nil true n56_T 5) rfl rfl (by decide +kernel)
def n56_d6 : List (List Nat) := n56_d6_0
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := n56_l6_0
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 1 = n56_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 7 :=
  lowSearch n56_B n56_l6 (by decide +kernel)

def n57_T : Nat := 0x6eee6eee6eee6eee
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n57_B n35_B n35_L (by decide +kernel)
def n57_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n57_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n58_T : Nat := 0x88fa88fa88fa88fa
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
def n58_Z : List SliceD := []
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by simp [n58_Z]
def n58_C : List (Nat × List (Nat × Nat × Nat)) := []
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n58_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l3_0 : LevelN true n58_T 3 n58_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n58_cfg (LevelN_nil true n58_T 2) rfl rfl (by decide +kernel)
def n58_d3 : List (List Nat) := n58_d3_0
theorem n58_l3 : LevelN true n58_T 3 n58_d3 := n58_l3_0
def n58_x3 := toC16 n58_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len3 : 1 = n58_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 4 :=
  lowSearch n58_B n58_l3 (by decide +kernel)

def n59_T : Nat := 0x6e006e006e006e
def n59_R : List Nat := [0,1,2,3]
def n59_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_B : baseOK n59_T n59_R n59_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_s0 : SliceProp true n59_R n59_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n59_B n35_B n35_L (by decide +kernel)
def n59_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n59_Z_ok : ∀ s ∈ n59_Z, SliceProp true n59_R n59_T s := by
  simp only [n59_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n59_s0
def n59_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n59_t : Tabs := (n59_C.map (mkCut true n59_Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_tp : TabsP true n59_R n59_T n59_t :=
  mkTabsP (cutsGood n59_Z_ok (by decide +kernel)) (by decide +kernel)
def n59_PM : List Nat := [2,4,8,32,64]
def n59_QM : List Nat := [1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n59_C16 := toC16 n59_t.cuts
def n59_K16 := toC16 (n59_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_cfg : DagCfg true n59_R n59_T n59_E n59_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n59_PM n59_QM n59_C16 n59_K16 := mkDagCfg n59_B n59_tp (by decide +kernel)
def n59_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_l4_0 : LevelN true n59_T 4 n59_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x124a3488]) n59_cfg (LevelN_nil true n59_T 3) rfl rfl (by decide +kernel)
def n59_d4 : List (List Nat) := n59_d4_0
theorem n59_l4 : LevelN true n59_T 4 n59_d4 := n59_l4_0
def n59_x4 := toC16 n59_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_len4 : 1 = n59_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59_L : LowN true n59_R n59_T 5 :=
  lowSearch n59_B n59_l4 (by decide +kernel)

def n61_T : Nat := 0x6aca6aca6aca6aca
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,4,[2,1,3],true) :=
  mkSlice (w := 1) n61_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n61_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n61_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s3 : SliceProp true n61_R n61_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n61_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s4 : SliceProp true n61_R n61_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n61_B n38_B n38_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,4,[2,1,3],true),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff,3,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
  · exact n61_s3
  · exact n61_s4
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(2,[]),(0,[]),(4,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[],[1,3,6,7,9,11,13,14],[0,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x2000,0x4000]
def n61_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x249444918492249,0x492009]) n61_cfg (LevelN_nil true n61_T 4) rfl rfl (by decide +kernel)
def n61_d5 : List (List Nat) := n61_d5_0
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := n61_l5_0
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 1 = n61_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 6 :=
  lowSearch n61_B n61_l5 (by decide +kernel)

def n62_T : Nat := 0x2ce02ce02ce02ce0
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n62_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n62_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n62_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s3 : SliceProp true n62_R n62_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n62_B n21_B n21_L (by decide +kernel)
def n62_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
  · exact n62_s3
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n62_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d3_0 : List (List Nat) := [[w127,w133,w136,w169],[w127,w144,w146,w169],[w44,w127,w136,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n62_cfg (LevelN_nil true n62_T 2) rfl rfl (by decide +kernel)
def n62_d3 : List (List Nat) := n62_d3_0
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := n62_l3_0
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 3 = n62_d3.length := by decide +kernel
def n62_d4_0 : List (List Nat) := [[w127,w133,w144,w169,w193],[w44,w127,w144,w169,w193],[w127,w136,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 3) (nx := n62_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 3 = n62_d4.length := by decide +kernel
def n62_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 3) (nx := n62_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n64_T : Nat := 0x1afa1afa1afa1afa
def n64_R : List Nat := [0,1,2,3]
def n64_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n64_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n64_B n3_B n3_L (by decide +kernel)
def n64_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n64_s0
  · exact n64_s1
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n64_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l4_0 : LevelN true n64_T 4 n64_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xe114]) n64_cfg (LevelN_nil true n64_T 3) rfl rfl (by decide +kernel)
def n64_d4 : List (List Nat) := n64_d4_0
theorem n64_l4 : LevelN true n64_T 4 n64_d4 := n64_l4_0
def n64_x4 := toC16 n64_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len4 : 1 = n64_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 5 :=
  lowSearch n64_B n64_l4 (by decide +kernel)

def n65_T : Nat := 0x1af0fa101af0fa10
def n65_R : List Nat := [0,1,2,3,4]
def n65_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_B : baseOK n65_T n65_R n65_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s0 : SliceProp true n65_R n65_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n65_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s1 : SliceProp true n65_R n65_T (0x22222222,4,[3,2,4],false) :=
  mkSlice (w := 1) n65_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s2 : SliceProp true n65_R n65_T (0x33333333,6,[2,3,0,4],false) :=
  mkSlice (w := 0) n65_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s3 : SliceProp true n65_R n65_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n65_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s4 : SliceProp true n65_R n65_T (0xf0f0f0f0,5,[3,4,0,1],true) :=
  mkSlice (w := 4) n65_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s5 : SliceProp true n65_R n65_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n65_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s6 : SliceProp true n65_R n65_T (0xffff,4,[3,2,0,1],false) :=
  mkSlice (w := 0) n65_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_s7 : SliceProp true n65_R n65_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n65_B n40_B n40_L (by decide +kernel)
def n65_Z : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0x22222222,4,[3,2,4],false),(0x33333333,6,[2,3,0,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[3,4,0,1],true),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[3,2,0,1],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n65_Z_ok : ∀ s ∈ n65_Z, SliceProp true n65_R n65_T s := by
  simp only [n65_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n65_s0
  · exact n65_s1
  · exact n65_s2
  · exact n65_s3
  · exact n65_s4
  · exact n65_s5
  · exact n65_s6
  · exact n65_s7
def n65_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(4,[]),(5,[]),(6,[]),(1,[]),(3,[]),(2,[]),(7,[]),(3,[(0,1,2)]),(2,[(0,0,1)]),(0,[(0,0,1)]),(1,[(0,1,2)]),(3,[(0,1,3)]),(2,[(0,0,3)]),(5,[(0,2,3)])]
def n65_t : Tabs := (n65_C.map (mkCut true n65_Z),[],[[]],[4,9,11,12,13,14,15,20,21,22,23,25,27,28],[0,1,2,3,5,6,7,8,10,16,17,18,19,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_tp : TabsP true n65_R n65_T n65_t :=
  mkTabsP (cutsGood n65_Z_ok (by decide +kernel)) (by decide +kernel)
def n65_PM : List Nat := [16,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000]
def n65_QM : List Nat := [1,2,4,8,32,64,0x80,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x4000000,0x20000000,0x40000000,0x80000000]
def n65_C16 := toC16 n65_t.cuts
def n65_K16 := toC16 (n65_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_cfg : DagCfg true n65_R n65_T n65_E n65_t 16 16 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n65_PM n65_QM n65_C16 n65_K16 := mkDagCfg n65_B n65_tp (by decide +kernel)
def n65_d5_0 : List (List Nat) := [[w29,w127,w144,w158,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l5_0 : LevelN true n65_T 5 n65_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xfcd]) n65_cfg (LevelN_nil true n65_T 4) rfl rfl (by decide +kernel)
def n65_d5 : List (List Nat) := n65_d5_0
theorem n65_l5 : LevelN true n65_T 5 n65_d5 := n65_l5_0
def n65_x5 := toC16 n65_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len5 : 1 = n65_d5.length := by decide +kernel
def n65_d6_0 : List (List Nat) := [[w127,w144,w155,w169,w193,w206],[w127,w144,w158,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l6_0 : LevelN true n65_T 6 n65_d6_0 :=
  levelStep_fast (nl := 1) (nx := n65_x5) (hintWords 32 12 [0x314c55aca028149,0x108884104210c42,0x605cc0b58110843,0x605e16082210481,0x7b04210842231a4,0x108507bc82409af,2]) n65_cfg n65_l5 n65_len5 rfl (by decide +kernel)
def n65_d6 : List (List Nat) := n65_d6_0
theorem n65_l6 : LevelN true n65_T 6 n65_d6 := n65_l6_0
def n65_x6 := toC16 n65_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len6 : 2 = n65_d6.length := by decide +kernel
def n65_d7_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_l7_0 : LevelN true n65_T 7 n65_d7_0 :=
  levelStep_fast (nl := 2) (nx := n65_x6) (hintWords 32 12 [0x180a0100e5018a0,0x31842394a0280a0,0x10c504150530c65,0x681a04840a28]) n65_cfg n65_l6 n65_len6 rfl (by decide +kernel)
def n65_d7 : List (List Nat) := n65_d7_0
theorem n65_l7 : LevelN true n65_T 7 n65_d7 := n65_l7_0
def n65_x7 := toC16 n65_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_len7 : 1 = n65_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n65_L : LowN true n65_R n65_T 8 :=
  lowSearch n65_B n65_l7 (by decide +kernel)

def n66_T : Nat := 0x8afa8afa8afa8afa
def n66_R : List Nat := [0,1,2,3]
def n66_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_B : baseOK n66_T n66_R n66_E = true := by decide +kernel
def n66_Z : List SliceD := []
theorem n66_Z_ok : ∀ s ∈ n66_Z, SliceProp true n66_R n66_T s := by simp [n66_Z]
def n66_C : List (Nat × List (Nat × Nat × Nat)) := []
def n66_t : Tabs := (n66_C.map (mkCut true n66_Z),[],[],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_tp : TabsP true n66_R n66_T n66_t :=
  mkTabsP (cutsGood n66_Z_ok (by decide +kernel)) (by decide +kernel)
def n66_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x8000]
def n66_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000]
def n66_C16 := toC16 n66_t.cuts
def n66_K16 := toC16 (n66_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_cfg : DagCfg true n66_R n66_T n66_E n66_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n66_PM n66_QM n66_C16 n66_K16 := mkDagCfg n66_B n66_tp (by decide +kernel)
def n66_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_l3_0 : LevelN true n66_T 3 n66_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n66_cfg (LevelN_nil true n66_T 2) rfl rfl (by decide +kernel)
def n66_d3 : List (List Nat) := n66_d3_0
theorem n66_l3 : LevelN true n66_T 3 n66_d3 := n66_l3_0
def n66_x3 := toC16 n66_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_len3 : 1 = n66_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n66_L : LowN true n66_R n66_T 4 :=
  lowSearch n66_B n66_l3 (by decide +kernel)

def n67_T : Nat := 0x88888afa88888afa
def n67_R : List Nat := [0,1,2,3,4]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n67_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s1 : SliceProp true n67_R n67_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n67_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s2 : SliceProp true n67_R n67_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n67_B n66_B n66_L (by decide +kernel)
def n67_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n67_s0
  · exact n67_s1
  · exact n67_s2
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[[]],[1,3,4,5,6,7,9,11,15,19,23,27,31],[0,2,8,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n67_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 3 3 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d4_0 : List (List Nat) := [[w38,w127,w169,w193,w206],[w19,w127,w144,w169,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l4_0 : LevelN true n67_T 4 n67_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n67_cfg (LevelN_nil true n67_T 3) rfl rfl (by decide +kernel)
def n67_d4 : List (List Nat) := n67_d4_0
theorem n67_l4 : LevelN true n67_T 4 n67_d4 := n67_l4_0
def n67_x4 := toC16 n67_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len4 : 2 = n67_d4.length := by decide +kernel
def n67_d5_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5_0 : LevelN true n67_T 5 n67_d5_0 :=
  levelStep_fast (nl := 2) (nx := n67_x4) (hintWords 8 21 [0x292858]) n67_cfg n67_l4 n67_len4 rfl (by decide +kernel)
def n67_d5 : List (List Nat) := n67_d5_0
theorem n67_l5 : LevelN true n67_T 5 n67_d5 := n67_l5_0
def n67_x5 := toC16 n67_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len5 : 1 = n67_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 6 :=
  lowSearch n67_B n67_l5 (by decide +kernel)

def n68_T : Nat := 0x8a808a808a808a8
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
def n68_Z : List SliceD := []
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by simp [n68_Z]
def n68_C : List (Nat × List (Nat × Nat × Nat)) := []
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [8,32,0x80,0x800]
def n68_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 2) rfl rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 1 = n68_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 4 :=
  lowSearch n68_B n68_l3 (by decide +kernel)

def n69_T : Nat := 0x38caf8c038caf8c
def n69_R : List Nat := [0,1,2,3,4]
def n69_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,10,26)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s0 : SliceProp true n69_R n69_T (0x55555555,5,[1,3,4,2],false) :=
  mkSlice (w := 0) n69_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s1 : SliceProp true n69_R n69_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n69_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s2 : SliceProp true n69_R n69_T (0x5050505,4,[1,3,4],false) :=
  mkSlice (w := 0) n69_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s3 : SliceProp true n69_R n69_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n69_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s4 : SliceProp true n69_R n69_T (0xff00ff00,4,[4,2,1,0],true) :=
  mkSlice (w := 8) n69_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_s5 : SliceProp true n69_R n69_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n69_B n44_B n44_L (by decide +kernel)
def n69_Z : List SliceD := [(0x55555555,5,[1,3,4,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by
  simp only [n69_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n69_s0
  · exact n69_s1
  · exact n69_s2
  · exact n69_s3
  · exact n69_s4
  · exact n69_s5
def n69_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(0,[]),(1,[]),(2,[]),(5,[(0,1,3)]),(5,[(3,1,3)]),(5,[])]
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[2,3,7,8,9,10,11,13,15,18,19,23,24,25],[0,1,4,5,6,12,14,16,17,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [4,8,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x800000,0x1000000,0x2000000]
def n69_QM : List Nat := [1,2,16,32,64,0x1000,0x4000,0x10000,0x20000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d6_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l6_0 : LevelN true n69_T 6 n69_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11249129a012492,0x73f8820227ffe26c,15]) n69_cfg (LevelN_nil true n69_T 5) rfl rfl (by decide +kernel)
def n69_d6 : List (List Nat) := n69_d6_0
theorem n69_l6 : LevelN true n69_T 6 n69_d6 := n69_l6_0
def n69_x6 := toC16 n69_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len6 : 1 = n69_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 7 :=
  lowSearch n69_B n69_l6 (by decide +kernel)

def n71_T : Nat := 0x8a8f00008a8f000
def n71_R : List Nat := [0,1,2,3,4]
def n71_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n71_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0x33333333,5,[2,0,3,4],false) :=
  mkSlice (w := 0) n71_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s2 : SliceProp true n71_R n71_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n71_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s3 : SliceProp true n71_R n71_T (0x30303030,4,[0,3,4],false) :=
  mkSlice (w := 4) n71_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s4 : SliceProp true n71_R n71_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n71_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s5 : SliceProp true n71_R n71_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n71_B n68_B n68_L (by decide +kernel)
def n71_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,4,3],false),(0x33333333,5,[2,0,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x30303030,4,[0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n71_s0
  · exact n71_s1
  · exact n71_s2
  · exact n71_s3
  · exact n71_s4
  · exact n71_s5
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(2,[]),(3,[]),(4,[]),(0,[])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[],[12,13,14,15,19,21,23,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000]
def n71_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 6 6 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d6_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_0 : LevelN true n71_T 6 n71_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb49b6491b6c2000,0x4923881200000010,0x84c64b]) n71_cfg (LevelN_nil true n71_T 5) rfl rfl (by decide +kernel)
def n71_d6 : List (List Nat) := n71_d6_0
theorem n71_l6 : LevelN true n71_T 6 n71_d6 := n71_l6_0
def n71_x6 := toC16 n71_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len6 : 1 = n71_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 7 :=
  lowSearch n71_B n71_l6 (by decide +kernel)

def n72_T : Nat := 0x28a028a028a028a
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
def n72_Z : List SliceD := []
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by simp [n72_Z]
def n72_C : List (Nat × List (Nat × Nat × Nat)) := []
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,8,0x80,0x200]
def n72_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d3_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l3_0 : LevelN true n72_T 3 n72_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n72_cfg (LevelN_nil true n72_T 2) rfl rfl (by decide +kernel)
def n72_d3 : List (List Nat) := n72_d3_0
theorem n72_l3 : LevelN true n72_T 3 n72_d3 := n72_l3_0
def n72_x3 := toC16 n72_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len3 : 1 = n72_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 4 :=
  lowSearch n72_B n72_l3 (by decide +kernel)

def n73_T : Nat := 0xaa20aa20aa20aa2
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n73_B n18_B n18_L (by decide +kernel)
def n73_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n73_s0
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [2,32,0x80,0x200,0x800]
def n73_QM : List Nat := [1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n73_cfg (LevelN_nil true n73_T 3) rfl rfl (by decide +kernel)
def n73_d4 : List (List Nat) := n73_d4_0
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := n73_l4_0
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 1 = n73_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 5 :=
  lowSearch n73_B n73_l4 (by decide +kernel)

def n75_T : Nat := 0x8aaa02008aaa02
def n75_R : List Nat := [0,1,2,3,4]
def n75_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_B : baseOK n75_T n75_R n75_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s0 : SliceProp true n75_R n75_T (0xaaaaaaaa,6,[4,3,2,1],true) :=
  mkSlice (w := 1) n75_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s1 : SliceProp true n75_R n75_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n75_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s2 : SliceProp true n75_R n75_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n75_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s3 : SliceProp true n75_R n75_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n75_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_s4 : SliceProp true n75_R n75_T (0xff00ff,4,[0,4,1,2],false) :=
  mkSlice (w := 0) n75_B n7_B n7_L (by decide +kernel)
def n75_Z : List SliceD := [(0xaaaaaaaa,6,[4,3,2,1],true),(0x33333333,4,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,4,1,2],false)]
theorem n75_Z_ok : ∀ s ∈ n75_Z, SliceProp true n75_R n75_T s := by
  simp only [n75_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n75_s0
  · exact n75_s1
  · exact n75_s2
  · exact n75_s3
  · exact n75_s4
def n75_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(4,[]),(0,[]),(3,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n75_t : Tabs := (n75_C.map (mkCut true n75_Z),[],[],[1,9,11,13,15,17,19,23],[0,2,3,4,5,6,7,8,10,12,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_tp : TabsP true n75_R n75_T n75_t :=
  mkTabsP (cutsGood n75_Z_ok (by decide +kernel)) (by decide +kernel)
def n75_PM : List Nat := [2,0x200,0x800,0x2000,0x8000,0x20000,0x80000,0x800000]
def n75_QM : List Nat := [1,4,8,16,32,64,0x80,0x100,0x400,0x1000,0x4000,0x10000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n75_C16 := toC16 n75_t.cuts
def n75_K16 := toC16 (n75_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_cfg : DagCfg true n75_R n75_T n75_E n75_t 11 11 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n75_PM n75_QM n75_C16 n75_K16 := mkDagCfg n75_B n75_tp (by decide +kernel)
def n75_d6_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_l6_0 : LevelN true n75_T 6 n75_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x3332141111033330,0x5011041033333323,0x1121141280702605,0xa29211]) n75_cfg (LevelN_nil true n75_T 5) rfl rfl (by decide +kernel)
def n75_d6 : List (List Nat) := n75_d6_0
theorem n75_l6 : LevelN true n75_T 6 n75_d6 := n75_l6_0
def n75_x6 := toC16 n75_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_len6 : 1 = n75_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n75_L : LowN true n75_R n75_T 7 :=
  lowSearch n75_B n75_l6 (by decide +kernel)

def n112_T : Nat := 0x2ce42ce42ce42ce4
def n112_R : List Nat := [0,1,2,3]
def n112_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_B : baseOK n112_T n112_R n112_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s0 : SliceProp true n112_R n112_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n112_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s1 : SliceProp true n112_R n112_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n112_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s2 : SliceProp true n112_R n112_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n112_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s3 : SliceProp true n112_R n112_T (0xff,3,[2,1,0],false) :=
  mkSlice (w := 0) n112_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s4 : SliceProp true n112_R n112_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n112_B n21_B n21_L (by decide +kernel)
def n112_Z : List SliceD := [(0xaaaa,4,[2,1,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,3,[0,1,3],false),(0xff,3,[2,1,0],false),(0xff00,4,[0,1,2],false)]
theorem n112_Z_ok : ∀ s ∈ n112_Z, SliceProp true n112_R n112_T s := by
  simp only [n112_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n112_s0
  · exact n112_s1
  · exact n112_s2
  · exact n112_s3
  · exact n112_s4
def n112_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(4,[]),(1,[(3,0,2)]),(4,[(0,0,2)]),(0,[(0,1,2)]),(1,[(1,0,2)]),(1,[(3,1,2)]),(4,[(2,0,1)]),(1,[(1,1,2)]),(4,[(1,0,1)]),(0,[(2,1,2)])]
def n112_t : Tabs := (n112_C.map (mkCut true n112_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_tp : TabsP true n112_R n112_T n112_t :=
  mkTabsP (cutsGood n112_Z_ok (by decide +kernel)) (by decide +kernel)
def n112_PM : List Nat := [4,32,64,0x80,0x400,0x800,0x2000]
def n112_QM : List Nat := [1,2,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n112_C16 := toC16 n112_t.cuts
def n112_K16 := toC16 (n112_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_cfg : DagCfg true n112_R n112_T n112_E n112_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n112_PM n112_QM n112_C16 n112_K16 := mkDagCfg n112_B n112_tp (by decide +kernel)
def n112_d3_0 : List (List Nat) := [[w56,w127,w136,w169],[w127,w135,w136,w169],[w41,w136,w137,w169],[w41,w46,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l3_0 : LevelN true n112_T 3 n112_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [12]) n112_cfg (LevelN_nil true n112_T 2) rfl rfl (by decide +kernel)
def n112_d3 : List (List Nat) := n112_d3_0
theorem n112_l3 : LevelN true n112_T 3 n112_d3 := n112_l3_0
def n112_x3 := toC16 n112_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len3 : 4 = n112_d3.length := by decide +kernel
def n112_d4_0 : List (List Nat) := [[w86,w127,w144,w169,w193],[w70,w127,w144,w169,w193],[w95,w110,w144,w169,w193],[w56,w127,w144,w169,w193],[w110,w127,w133,w144,w193],[w25,w110,w127,w144,w193],[w110,w127,w136,w144,w169],[w18,w110,w127,w144,w169],[w110,w127,w144,w155,w193],[w28,w110,w127,w144,w193],[w127,w135,w144,w169,w193],[w21,w127,w133,w144,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l4_0 : LevelN true n112_T 4 n112_d4_0 :=
  levelStep_fast (nl := 4) (nx := n112_x3) (hintWords 16 16 [0x2f52647e11e35]) n112_cfg n112_l3 n112_len3 rfl (by decide +kernel)
def n112_d4_1 : List (List Nat) := [[w21,w127,w136,w144,w169],[w18,w21,w127,w144,w169],[w21,w127,w144,w155,w193],[w55,w127,w144,w169,w193],[w61,w127,w144,w169,w193],[w133,w144,w151,w169,w193],[w42,w127,w144,w169,w193],[w42,w133,w144,w169,w193],[w42,w144,w169,w193],[w113,w127,w144,w169,w193],[w41,w127,w144,w169,w193],[w41,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l4_1 : LevelN true n112_T 4 n112_d4_1 :=
  levelStep_fast (nl := 4) (nx := n112_x3) (hintWords 16 16 [0xaa9a9045585015f1,0xa0900]) n112_cfg n112_l3 n112_len3 rfl (by decide +kernel)
def n112_d4_2 : List (List Nat) := [[w46,w127,w144,w169,w193],[w136,w144,w152,w169],[w41,w127,w136,w144,w169],[w41,w136,w144,w169],[w127,w136,w144,w169,w183],[w46,w127,w136,w144,w169],[w24,w127,w144,w169,w193],[w27,w127,w144,w169,w193],[w111,w127,w144,w169,w193],[w111,w144,w169,w193],[w127,w134,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l4_2 : LevelN true n112_T 4 n112_d4_2 :=
  levelStep_fast (nl := 4) (nx := n112_x3) (hintWords 32 12 [0x390273b16702c00,0x882204820901ce9,0x46330001]) n112_cfg n112_l3 n112_len3 rfl (by decide +kernel)
def n112_d4 : List (List Nat) := (n112_d4_0 ++ (n112_d4_1 ++ n112_d4_2))
theorem n112_l4 : LevelN true n112_T 4 n112_d4 := (LevelN_append n112_l4_0 (LevelN_append n112_l4_1 n112_l4_2))
def n112_x4 := toC16 n112_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len4 : 35 = n112_d4.length := by decide +kernel
def n112_d5_0 : List (List Nat) := [[w95,w127,w144,w169,w193],[w110,w127,w144,w169,w193],[w21,w127,w144,w169,w193],[w114,w127,w144,w169,w193],[w127,w133,w144,w169,w193],[w25,w127,w144,w169,w193],[w127,w136,w144,w169,w193],[w127,w136,w144,w169],[w18,w127,w144,w169],[w127,w144,w155,w169,w193],[w28,w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l5_0 : LevelN true n112_T 5 n112_d5_0 :=
  levelStep_fast (nl := 35) (nx := n112_x4) (hintWords 64 10 [0x1003c30ce042041,0x41090081041004,0x10008244104e0c3,0x1860830c2090004,0x430835d65544d2,0x1450031030c3603,0xdc6da0d90c20c3,0x7830c0740040100,0x100100000004000,0x6520a286009f08e,0xc10041000410c3,0x438c3083041043,0xc30d30031030c3,0x240800800410c1,0x400041001c1025,0x10010009830c0,0xa271c0004100004,0x1d41c1041041029,0x6b02a0011011da,0x44044104101041,0x355041041104104,0x2c08004104135b,0x10002d040100716,0xc30c00030c3100,0xc03043bee0c3082,0xc31000d70030c3,3]) n112_cfg n112_l4 n112_len4 rfl (by decide +kernel)
def n112_d5 : List (List Nat) := n112_d5_0
theorem n112_l5 : LevelN true n112_T 5 n112_d5 := n112_l5_0
def n112_x5 := toC16 n112_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len5 : 11 = n112_d5.length := by decide +kernel
def n112_d6_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l6_0 : LevelN true n112_T 6 n112_d6_0 :=
  levelStep_fast (nl := 11) (nx := n112_x5) (hintWords 32 12 [0x110911404f1042e,0x25c36206b40cc32,0x304]) n112_cfg n112_l5 n112_len5 rfl (by decide +kernel)
def n112_d6 : List (List Nat) := n112_d6_0
theorem n112_l6 : LevelN true n112_T 6 n112_d6 := n112_l6_0
def n112_x6 := toC16 n112_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len6 : 1 = n112_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_L : LowN true n112_R n112_T 7 :=
  lowSearch n112_B n112_l6 (by decide +kernel)

def n117_T : Nat := 0x99b099b099b099b0
def n117_R : List Nat := [0,1,2,3]
def n117_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_B : baseOK n117_T n117_R n117_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s0 : SliceProp true n117_R n117_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n117_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s1 : SliceProp true n117_R n117_T (0x3333,3,[2,3,0],false) :=
  mkSlice (w := 0) n117_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s2 : SliceProp true n117_R n117_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n117_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s3 : SliceProp true n117_R n117_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n117_B n21_B n21_L (by decide +kernel)
def n117_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,3,[2,3,0],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,1,0],true)]
theorem n117_Z_ok : ∀ s ∈ n117_Z, SliceProp true n117_R n117_T s := by
  simp only [n117_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n117_s0
  · exact n117_s1
  · exact n117_s2
  · exact n117_s3
def n117_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(2,[]),(3,[(0,0,2)]),(3,[(3,0,2),(1,1,3)]),(3,[(3,0,2)]),(3,[(1,0,1),(0,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)])]
def n117_t : Tabs := (n117_C.map (mkCut true n117_Z),[],[[]],[4,5,7,8,11,12,15],[0,1,2,3,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_tp : TabsP true n117_R n117_T n117_t :=
  mkTabsP (cutsGood n117_Z_ok (by decide +kernel)) (by decide +kernel)
def n117_PM : List Nat := [16,32,0x80,0x100,0x800,0x1000,0x8000]
def n117_QM : List Nat := [1,2,4,8,64,0x200,0x400,0x2000,0x4000]
def n117_C16 := toC16 n117_t.cuts
def n117_K16 := toC16 (n117_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_cfg : DagCfg true n117_R n117_T n117_E n117_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n117_PM n117_QM n117_C16 n117_K16 := mkDagCfg n117_B n117_tp (by decide +kernel)
def n117_d3_0 : List (List Nat) := [[w127,w145,w169,w193],[w115,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l3_0 : LevelN true n117_T 3 n117_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n117_cfg (LevelN_nil true n117_T 2) rfl rfl (by decide +kernel)
def n117_d3 : List (List Nat) := n117_d3_0
theorem n117_l3 : LevelN true n117_T 3 n117_d3 := n117_l3_0
def n117_x3 := toC16 n117_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len3 : 2 = n117_d3.length := by decide +kernel
def n117_d4_0 : List (List Nat) := [[w38,w127,w144,w169,w193],[w114,w127,w144,w169,w193],[w16,w127,w144,w169,w193],[w127,w144,w169,w193,w198],[w48,w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l4_0 : LevelN true n117_T 4 n117_d4_0 :=
  levelStep_fast (nl := 2) (nx := n117_x3) (hintWords 16 16 [0x93082b61a4302]) n117_cfg n117_l3 n117_len3 rfl (by decide +kernel)
def n117_d4 : List (List Nat) := n117_d4_0
theorem n117_l4 : LevelN true n117_T 4 n117_d4 := n117_l4_0
def n117_x4 := toC16 n117_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len4 : 5 = n117_d4.length := by decide +kernel
def n117_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_0 : LevelN true n117_T 5 n117_d5_0 :=
  levelStep_fast (nl := 5) (nx := n117_x4) (hintWords 16 16 [0x1012c2b20202a21,0x30000e1d1]) n117_cfg n117_l4 n117_len4 rfl (by decide +kernel)
def n117_d5 : List (List Nat) := n117_d5_0
theorem n117_l5 : LevelN true n117_T 5 n117_d5 := n117_l5_0
def n117_x5 := toC16 n117_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len5 : 1 = n117_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_L : LowN true n117_R n117_T 6 :=
  lowSearch n117_B n117_l5 (by decide +kernel)

def n128_T : Nat := 0x9a9a9a9a9a9a9a9a
def n128_R : List Nat := [0,1,2]
def n128_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_B : baseOK n128_T n128_R n128_E = true := by decide +kernel
def n128_Z : List SliceD := []
theorem n128_Z_ok : ∀ s ∈ n128_Z, SliceProp true n128_R n128_T s := by simp [n128_Z]
def n128_C : List (Nat × List (Nat × Nat × Nat)) := []
def n128_t : Tabs := (n128_C.map (mkCut true n128_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_tp : TabsP true n128_R n128_T n128_t :=
  mkTabsP (cutsGood n128_Z_ok (by decide +kernel)) (by decide +kernel)
def n128_PM : List Nat := [2,8,16,0x80]
def n128_QM : List Nat := [1,4,32,64]
def n128_C16 := toC16 n128_t.cuts
def n128_K16 := toC16 (n128_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_cfg : DagCfg true n128_R n128_T n128_E n128_t 0 0 15 4 4 16 0x1111 0xffff n128_PM n128_QM n128_C16 n128_K16 := mkDagCfg n128_B n128_tp (by decide +kernel)
def n128_d1_0 : List (List Nat) := [[w44,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l1_0 : LevelN true n128_T 1 n128_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n128_cfg (LevelN_nil true n128_T 0) rfl rfl (by decide +kernel)
def n128_d1 : List (List Nat) := n128_d1_0
theorem n128_l1 : LevelN true n128_T 1 n128_d1 := n128_l1_0
def n128_x1 := toC16 n128_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len1 : 1 = n128_d1.length := by decide +kernel
def n128_d2_0 : List (List Nat) := [[w127,w133,w169],[w127,w144,w184],[w44,w127,w144],[w44,w127,w169],[w44,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l2_0 : LevelN true n128_T 2 n128_d2_0 :=
  levelStep_fast (nl := 1) (nx := n128_x1) (hintWords 2 64 [0]) n128_cfg n128_l1 n128_len1 rfl (by decide +kernel)
def n128_d2 : List (List Nat) := n128_d2_0
theorem n128_l2 : LevelN true n128_T 2 n128_d2 := n128_l2_0
def n128_x2 := toC16 n128_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len2 : 5 = n128_d2.length := by decide +kernel
def n128_d3_0 : List (List Nat) := [[w127,w144,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_l3_0 : LevelN true n128_T 3 n128_d3_0 :=
  levelStep_fast (nl := 5) (nx := n128_x2) (hintWords 8 21 [0x4688]) n128_cfg n128_l2 n128_len2 rfl (by decide +kernel)
def n128_d3 : List (List Nat) := n128_d3_0
theorem n128_l3 : LevelN true n128_T 3 n128_d3 := n128_l3_0
def n128_x3 := toC16 n128_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_len3 : 1 = n128_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n128_L : LowN true n128_R n128_T 4 :=
  lowSearch n128_B n128_l3 (by decide +kernel)

def n129_T : Nat := 0x87f087f087f087f0
def n129_R : List Nat := [0,1,2,3]
def n129_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_B : baseOK n129_T n129_R n129_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_s0 : SliceProp true n129_R n129_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n129_B n38_B n38_L (by decide +kernel)
def n129_Z : List SliceD := [(0xff00,4,[2,0,1],true)]
theorem n129_Z_ok : ∀ s ∈ n129_Z, SliceProp true n129_R n129_T s := by
  simp only [n129_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n129_s0
def n129_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[])]
def n129_t : Tabs := (n129_C.map (mkCut true n129_Z),[],[],[4,5,6,7,8,9,10,15],[0,1,2,3,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_tp : TabsP true n129_R n129_T n129_t :=
  mkTabsP (cutsGood n129_Z_ok (by decide +kernel)) (by decide +kernel)
def n129_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x8000]
def n129_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000]
def n129_C16 := toC16 n129_t.cuts
def n129_K16 := toC16 (n129_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_cfg : DagCfg true n129_R n129_T n129_E n129_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n129_PM n129_QM n129_C16 n129_K16 := mkDagCfg n129_B n129_tp (by decide +kernel)
def n129_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_l4_0 : LevelN true n129_T 4 n129_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3fe40]) n129_cfg (LevelN_nil true n129_T 3) rfl rfl (by decide +kernel)
def n129_d4 : List (List Nat) := n129_d4_0
theorem n129_l4 : LevelN true n129_T 4 n129_d4 := n129_l4_0
def n129_x4 := toC16 n129_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_len4 : 1 = n129_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n129_L : LowN true n129_R n129_T 5 :=
  lowSearch n129_B n129_l4 (by decide +kernel)

def n130_T : Nat := 0x98aa98aa98aa98aa
def n130_R : List Nat := [0,1,2,3]
def n130_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_B : baseOK n130_T n130_R n130_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_s0 : SliceProp true n130_R n130_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n130_B n18_B n18_L (by decide +kernel)
def n130_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n130_Z_ok : ∀ s ∈ n130_Z, SliceProp true n130_R n130_T s := by
  simp only [n130_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n130_s0
def n130_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n130_t : Tabs := (n130_C.map (mkCut true n130_Z),[],[],[1,3,5,7,11,12,15],[0,2,4,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_tp : TabsP true n130_R n130_T n130_t :=
  mkTabsP (cutsGood n130_Z_ok (by decide +kernel)) (by decide +kernel)
def n130_PM : List Nat := [2,8,32,0x80,0x800,0x1000,0x8000]
def n130_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x2000,0x4000]
def n130_C16 := toC16 n130_t.cuts
def n130_K16 := toC16 (n130_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_cfg : DagCfg true n130_R n130_T n130_E n130_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n130_PM n130_QM n130_C16 n130_K16 := mkDagCfg n130_B n130_tp (by decide +kernel)
def n130_d4_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_l4_0 : LevelN true n130_T 4 n130_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1]) n130_cfg (LevelN_nil true n130_T 3) rfl rfl (by decide +kernel)
def n130_d4 : List (List Nat) := n130_d4_0
theorem n130_l4 : LevelN true n130_T 4 n130_d4 := n130_l4_0
def n130_x4 := toC16 n130_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_len4 : 1 = n130_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n130_L : LowN true n130_R n130_T 5 :=
  lowSearch n130_B n130_l4 (by decide +kernel)

def n131_T : Nat := 0x8f208f208f208f2
def n131_R : List Nat := [0,1,2,3]
def n131_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_B : baseOK n131_T n131_R n131_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s0 : SliceProp true n131_R n131_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n131_B n128_B n128_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s1 : SliceProp true n131_R n131_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n131_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s2 : SliceProp true n131_R n131_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n131_B n19_B n19_L (by decide +kernel)
def n131_Z : List SliceD := [(0xaaaa,4,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n131_Z_ok : ∀ s ∈ n131_Z, SliceProp true n131_R n131_T s := by
  simp only [n131_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n131_s0
  · exact n131_s1
  · exact n131_s2
def n131_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def n131_t : Tabs := (n131_C.map (mkCut true n131_Z),[],[],[1,4,5,6,7,11],[0,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_tp : TabsP true n131_R n131_T n131_t :=
  mkTabsP (cutsGood n131_Z_ok (by decide +kernel)) (by decide +kernel)
def n131_PM : List Nat := [2,16,32,64,0x80,0x800]
def n131_QM : List Nat := [1,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n131_C16 := toC16 n131_t.cuts
def n131_K16 := toC16 (n131_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_cfg : DagCfg true n131_R n131_T n131_E n131_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n131_PM n131_QM n131_C16 n131_K16 := mkDagCfg n131_B n131_tp (by decide +kernel)
def n131_d5_0 : List (List Nat) := [[w127,w144,w169,w193]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l5_0 : LevelN true n131_T 5 n131_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xaa0020055aaa004]) n131_cfg (LevelN_nil true n131_T 4) rfl rfl (by decide +kernel)
def n131_d5 : List (List Nat) := n131_d5_0
theorem n131_l5 : LevelN true n131_T 5 n131_d5 := n131_l5_0
def n131_x5 := toC16 n131_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len5 : 1 = n131_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_L : LowN true n131_R n131_T 6 :=
  lowSearch n131_B n131_l5 (by decide +kernel)

def n132_T : Nat := 0x8a8f47408a8f474
def n132_R : List Nat := [0,1,2,3,4]
def n132_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,7,15),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_B : baseOK n132_T n132_R n132_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s0 : SliceProp true n132_R n132_T (0xaaaaaaaa,7,[1,2,4,3],false) :=
  mkSlice (w := 1) n132_B n112_B n112_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s1 : SliceProp true n132_R n132_T (0xcccccccc,5,[2,3,4,0],true) :=
  mkSlice (w := 2) n132_B n129_B n129_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s2 : SliceProp true n132_R n132_T (0xf000f,4,[1,0,4],false) :=
  mkSlice (w := 0) n132_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s3 : SliceProp true n132_R n132_T (0xf0f0f0f0,5,[4,3,1,0],true) :=
  mkSlice (w := 4) n132_B n130_B n130_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s4 : SliceProp true n132_R n132_T (0xff00ff,6,[0,4,2,1],false) :=
  mkSlice (w := 0) n132_B n117_B n117_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_s5 : SliceProp true n132_R n132_T (0xff00ff00,6,[1,0,2,4],false) :=
  mkSlice (w := 8) n132_B n131_B n131_L (by decide +kernel)
def n132_Z : List SliceD := [(0xaaaaaaaa,7,[1,2,4,3],false),(0xcccccccc,5,[2,3,4,0],true),(0xf000f,4,[1,0,4],false),(0xf0f0f0f0,5,[4,3,1,0],true),(0xff00ff,6,[0,4,2,1],false),(0xff00ff00,6,[1,0,2,4],false)]
theorem n132_Z_ok : ∀ s ∈ n132_Z, SliceProp true n132_R n132_T s := by
  simp only [n132_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n132_s0
  · exact n132_s1
  · exact n132_s2
  · exact n132_s3
  · exact n132_s4
  · exact n132_s5
def n132_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(4,[]),(0,[]),(2,[]),(5,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n132_t : Tabs := (n132_C.map (mkCut true n132_Z),[],[],[2,4,5,6,10,12,13,14,15,19,21,23,27],[0,1,3,7,8,9,11,16,17,18,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_tp : TabsP true n132_R n132_T n132_t :=
  mkTabsP (cutsGood n132_Z_ok (by decide +kernel)) (by decide +kernel)
def n132_PM : List Nat := [4,16,32,64,0x400,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000]
def n132_QM : List Nat := [1,2,8,0x80,0x100,0x200,0x800,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n132_C16 := toC16 n132_t.cuts
def n132_K16 := toC16 (n132_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_cfg : DagCfg true n132_R n132_T n132_E n132_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n132_PM n132_QM n132_C16 n132_K16 := mkDagCfg n132_B n132_tp (by decide +kernel)
def n132_d7_0 : List (List Nat) := [[w127,w144,w169,w193,w206]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_l7_0 : LevelN true n132_T 7 n132_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11b6d549280464b,0x242082a091e71451,18]) n132_cfg (LevelN_nil true n132_T 6) rfl rfl (by decide +kernel)
def n132_d7 : List (List Nat) := n132_d7_0
theorem n132_l7 : LevelN true n132_T 7 n132_d7 := n132_l7_0
def n132_x7 := toC16 n132_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_len7 : 1 = n132_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n132_L : LowN true n132_R n132_T 8 :=
  lowSearch n132_B n132_l7 (by decide +kernel)

def n133_T : Nat := 0x720088887a7a8afa
def n133_R : List Nat := [0,1,2,3,4,5]
def n133_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12),(4,7,23),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_B : baseOK n133_T n133_R n133_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s0 : SliceProp true n133_R n133_T (0x1111111111111111,4,[2,4,3,5],false) :=
  mkSlice (w := 0) n133_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s1 : SliceProp true n133_R n133_T (0xaaaaaaaaaaaaaaaa,8,[4,1,5,2,3],true) :=
  mkSlice (w := 1) n133_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s2 : SliceProp true n133_R n133_T (0x3333333333333333,6,[4,3,0,2,5],false) :=
  mkSlice (w := 0) n133_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s3 : SliceProp true n133_R n133_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5],false) :=
  mkSlice (w := 0) n133_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s4 : SliceProp true n133_R n133_T (0xf0f0f0f0f0f0f0f0,7,[0,1,4,5,3],true) :=
  mkSlice (w := 4) n133_B n56_B n56_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s5 : SliceProp true n133_R n133_T (0xff00ff00ff00ff00,8,[2,5,0,4,1],false) :=
  mkSlice (w := 8) n133_B n65_B n65_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s6 : SliceProp true n133_R n133_T (0xffff0000ffff,6,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n133_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s7 : SliceProp true n133_R n133_T (0xffff0000ffff0000,7,[3,2,5,0,1],false) :=
  mkSlice (w := 16) n133_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s8 : SliceProp true n133_R n133_T (0xffffffff00000000,7,[3,2,0,1,4],false) :=
  mkSlice (w := 32) n133_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s9 : SliceProp true n133_R n133_T (0x2222222222222222,4,[5,2,3,4],true) :=
  mkSlice (w := 1) n133_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s10 : SliceProp true n133_R n133_T (0x4444444444444444,4,[2,4,3,5],false) :=
  mkSlice (w := 2) n133_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s11 : SliceProp true n133_R n133_T (0xa5a5a5a5a5a5a5a5,7,[0,3,5,1,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n133_B n75_B n75_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s12 : SliceProp true n133_R n133_T (0xa0a0a0a0a0a0a0a,5,[5,4,1,3],true) :=
  mkSlice (w := 1) n133_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s13 : SliceProp true n133_R n133_T (0x1010101010101010,3,[5,3,4],true) :=
  mkSlice (w := 4) n133_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s14 : SliceProp true n133_R n133_T (0xa0a0a0a0a0a0a0a0,6,[4,1,5,3],true) :=
  mkSlice (w := 5) n133_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s15 : SliceProp true n133_R n133_T (0xaa00aa00aa00aa,4,[4,5,2,1],true) :=
  mkSlice (w := 1) n133_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s16 : SliceProp true n133_R n133_T (0xaa00aa00aa00aa00,5,[1,4,2,5],true) :=
  mkSlice (w := 9) n133_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s17 : SliceProp true n133_R n133_T (0xaaaa0000aaaa0000,4,[1,5,2,3],true) :=
  mkSlice (w := 17) n133_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s18 : SliceProp true n133_R n133_T (0xaaaaaaaa,5,[2,1,4,3],true) :=
  mkSlice (w := 1) n133_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s19 : SliceProp true n133_R n133_T (0xa0a0a0a00000000,4,[3,1,4],false) :=
  mkSlice (w := 33) n133_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s20 : SliceProp true n133_R n133_T (0xc0c0c0c0c0c0c0c0,6,[4,0,5,3],true) :=
  mkSlice (w := 6) n133_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s21 : SliceProp true n133_R n133_T (0xcc00cc00cc00cc,6,[0,2,5,4],false) :=
  mkSlice (w := 2) n133_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s22 : SliceProp true n133_R n133_T (0x3300330033003300,4,[4,0,2,5],false) :=
  mkSlice (w := 8) n133_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s23 : SliceProp true n133_R n133_T (0xcc00cc00cc00cc00,6,[2,5,0,4],false) :=
  mkSlice (w := 10) n133_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s24 : SliceProp true n133_R n133_T (0x333300003333,4,[0,2,3,5],false) :=
  mkSlice (w := 0) n133_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s25 : SliceProp true n133_R n133_T (0xcccc0000cccc0000,6,[3,2,5,0],false) :=
  mkSlice (w := 18) n133_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s26 : SliceProp true n133_R n133_T (0x33333333,4,[4,0,2,3],false) :=
  mkSlice (w := 0) n133_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s27 : SliceProp true n133_R n133_T (0xcccccccc,6,[3,0,2,4],false) :=
  mkSlice (w := 2) n133_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s28 : SliceProp true n133_R n133_T (0xcccccccc00000000,5,[2,3,0,4],false) :=
  mkSlice (w := 34) n133_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s29 : SliceProp true n133_R n133_T (0xf000f000f000f0,4,[4,5,0,1],true) :=
  mkSlice (w := 4) n133_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s30 : SliceProp true n133_R n133_T (0xf000f000f000f00,5,[0,1,4,5],false) :=
  mkSlice (w := 8) n133_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s31 : SliceProp true n133_R n133_T (0xf000f000,4,[4,0,1],false) :=
  mkSlice (w := 12) n133_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s32 : SliceProp true n133_R n133_T (0xf0f0f0f0,5,[0,1,4,3],true) :=
  mkSlice (w := 4) n133_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s33 : SliceProp true n133_R n133_T (0xf0f0f0f00000000,5,[0,3,1,4],false) :=
  mkSlice (w := 32) n133_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s34 : SliceProp true n133_R n133_T (0xf0f0f0f000000000,5,[3,0,1,4],false) :=
  mkSlice (w := 36) n133_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s35 : SliceProp true n133_R n133_T (0xff000000ff,4,[0,1,2,5],false) :=
  mkSlice (w := 0) n133_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s36 : SliceProp true n133_R n133_T (0xff000000ff0000,5,[0,2,1,5],false) :=
  mkSlice (w := 16) n133_B n59_B n59_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s37 : SliceProp true n133_R n133_T (0xff000000ff000000,5,[2,5,0,1],false) :=
  mkSlice (w := 24) n133_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s38 : SliceProp true n133_R n133_T (0xff00ff,5,[0,2,1,4],false) :=
  mkSlice (w := 0) n133_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s39 : SliceProp true n133_R n133_T (0xff00ff00,6,[0,4,2,1],false) :=
  mkSlice (w := 8) n133_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s40 : SliceProp true n133_R n133_T (0xff00ff0000000000,6,[2,0,4,1],false) :=
  mkSlice (w := 40) n133_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s41 : SliceProp true n133_R n133_T (0xffff00000000ffff,8,[3,2,0,1,4],false) :=
  mkEqSlice (src := 4) (dst := 5) n133_B n132_B n132_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s42 : SliceProp true n133_R n133_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n133_B n66_B n66_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s43 : SliceProp true n133_R n133_T (0xff0000,4,[0,2,1],false) :=
  mkSlice (w := 16) n133_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_s44 : SliceProp true n133_R n133_T (0xffff000000000000,4,[3,2,0,1],false) :=
  mkSlice (w := 48) n133_B n68_B n68_L (by decide +kernel)
def n133_Z : List SliceD := [(0x1111111111111111,4,[2,4,3,5],false),(0xaaaaaaaaaaaaaaaa,8,[4,1,5,2,3],true),(0x3333333333333333,6,[4,3,0,2,5],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,4,5,3],true),(0xff00ff00ff00ff00,8,[2,5,0,4,1],false),(0xffff0000ffff,6,[0,1,2,3,5],false),(0xffff0000ffff0000,7,[3,2,5,0,1],false),(0xffffffff00000000,7,[3,2,0,1,4],false),(0x2222222222222222,4,[5,2,3,4],true),(0x4444444444444444,4,[2,4,3,5],false),(0xa5a5a5a5a5a5a5a5,7,[0,3,5,1,4],false),(0xa0a0a0a0a0a0a0a,5,[5,4,1,3],true),(0x1010101010101010,3,[5,3,4],true),(0xa0a0a0a0a0a0a0a0,6,[4,1,5,3],true),(0xaa00aa00aa00aa,4,[4,5,2,1],true),(0xaa00aa00aa00aa00,5,[1,4,2,5],true),(0xaaaa0000aaaa0000,4,[1,5,2,3],true),(0xaaaaaaaa,5,[2,1,4,3],true),(0xa0a0a0a00000000,4,[3,1,4],false),(0xc0c0c0c0c0c0c0c0,6,[4,0,5,3],true),(0xcc00cc00cc00cc,6,[0,2,5,4],false),(0x3300330033003300,4,[4,0,2,5],false),(0xcc00cc00cc00cc00,6,[2,5,0,4],false),(0x333300003333,4,[0,2,3,5],false),(0xcccc0000cccc0000,6,[3,2,5,0],false),(0x33333333,4,[4,0,2,3],false),(0xcccccccc,6,[3,0,2,4],false),(0xcccccccc00000000,5,[2,3,0,4],false),(0xf000f000f000f0,4,[4,5,0,1],true),(0xf000f000f000f00,5,[0,1,4,5],false),(0xf000f000,4,[4,0,1],false),(0xf0f0f0f0,5,[0,1,4,3],true),(0xf0f0f0f00000000,5,[0,3,1,4],false),(0xf0f0f0f000000000,5,[3,0,1,4],false),(0xff000000ff,4,[0,1,2,5],false),(0xff000000ff0000,5,[0,2,1,5],false),(0xff000000ff000000,5,[2,5,0,1],false),(0xff00ff,5,[0,2,1,4],false),(0xff00ff00,6,[0,4,2,1],false),(0xff00ff0000000000,6,[2,0,4,1],false),(0xffff00000000ffff,8,[3,2,0,1,4],false),(0xffff,4,[0,1,2,3],false),(0xff0000,4,[0,2,1],false),(0xffff000000000000,4,[3,2,0,1],false)]
theorem n133_Z_ok : ∀ s ∈ n133_Z, SliceProp true n133_R n133_T s := by
  simp only [n133_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n133_s0
  · exact n133_s1
  · exact n133_s2
  · exact n133_s3
  · exact n133_s4
  · exact n133_s5
  · exact n133_s6
  · exact n133_s7
  · exact n133_s8
  · exact n133_s9
  · exact n133_s10
  · exact n133_s11
  · exact n133_s12
  · exact n133_s13
  · exact n133_s14
  · exact n133_s15
  · exact n133_s16
  · exact n133_s17
  · exact n133_s18
  · exact n133_s19
  · exact n133_s20
  · exact n133_s21
  · exact n133_s22
  · exact n133_s23
  · exact n133_s24
  · exact n133_s25
  · exact n133_s26
  · exact n133_s27
  · exact n133_s28
  · exact n133_s29
  · exact n133_s30
  · exact n133_s31
  · exact n133_s32
  · exact n133_s33
  · exact n133_s34
  · exact n133_s35
  · exact n133_s36
  · exact n133_s37
  · exact n133_s38
  · exact n133_s39
  · exact n133_s40
  · exact n133_s41
  · exact n133_s42
  · exact n133_s43
  · exact n133_s44
def n133_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(16,[]),(17,[]),(10,[]),(29,[]),(24,[]),(26,[]),(44,[]),(5,[(0,2,4)]),(21,[]),(3,[]),(34,[]),(6,[]),(36,[]),(38,[]),(33,[]),(30,[]),(1,[]),(14,[]),(4,[]),(5,[]),(7,[]),(27,[]),(8,[]),(20,[]),(25,[]),(12,[]),(35,[]),(41,[]),(13,[]),(9,[]),(4,[(0,0,1)]),(21,[(3,0,1)]),(12,[(3,2,3)]),(30,[(0,0,1)]),(22,[]),(25,[(2,1,3)]),(21,[(3,0,3)]),(19,[]),(33,[(0,0,2)]),(31,[]),(37,[]),(28,[(1,1,2)]),(23,[(3,2,3)]),(5,[(0,2,4),(2,3,5)]),(40,[]),(23,[]),(20,[(1,1,3)]),(14,[(1,1,3)]),(25,[(1,0,3)]),(40,[(0,1,3)]),(14,[(3,1,3)]),(28,[(2,1,2)]),(43,[(0,0,2)]),(21,[(1,0,2)]),(20,[(3,1,3)]),(25,[(2,0,3)]),(21,[(2,1,2)]),(1,[(3,1,4)]),(43,[]),(36,[(2,1,3)]),(32,[]),(21,[(0,0,3)]),(42,[]),(28,[]),(14,[(2,0,1)]),(20,[(2,0,1)]),(1,[(2,0,1)]),(5,[(0,2,4),(1,1,5)]),(18,[]),(34,[(0,1,2)]),(7,[(0,3,4)]),(3,[(0,0,2)]),(32,[(0,0,1)]),(36,[(0,0,2)]),(38,[(0,0,2)]),(25,[(2,1,2)]),(14,[(1,0,1)]),(37,[(0,2,3)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(21,[(3,2,3)]),(5,[(3,1,3)]),(5,[(3,1,3),(0,2,4)]),(21,[(2,0,1)]),(19,[(1,0,1)]),(29,[(0,2,3)]),(4,[(0,0,1),(2,4,5)]),(36,[(2,1,2),(2,0,4)]),(19,[(2,0,1)]),(4,[(0,0,1),(2,2,5)]),(36,[(2,0,2)]),(1,[(0,1,4),(2,0,5)]),(1,[(0,1,4)]),(7,[(3,1,3),(0,3,4)]),(5,[(2,2,4)]),(37,[(2,2,3)]),(1,[(1,1,4),(1,0,1)]),(1,[(2,0,1),(1,1,4)]),(39,[(0,0,3)]),(1,[(1,1,4)]),(4,[(0,0,1),(1,4,5)]),(12,[(1,2,3)]),(34,[(0,1,2),(1,0,4)]),(5,[(3,0,2),(0,2,4)]),(32,[(0,0,1),(1,3,4)]),(30,[(2,0,1)]),(1,[(3,1,4),(2,0,5)]),(34,[(0,1,2),(2,0,4)]),(32,[(0,0,1),(2,3,4)]),(1,[(3,1,4),(1,0,5)]),(38,[(2,0,2)]),(18,[(3,1,3)]),(14,[(3,1,3),(2,2,4)]),(1,[(3,1,4),(1,0,1)]),(1,[(3,1,4),(2,0,1)]),(21,[(2,1,3)]),(1,[(3,2,3),(3,1,4)]),(21,[(1,2,3)]),(43,[(2,0,2)]),(1,[(0,0,1),(2,4,5)]),(1,[(0,0,1)]),(21,[(2,0,3)]),(31,[(0,1,2)]),(16,[(1,2,3)]),(1,[(3,2,3),(0,0,1)]),(6,[(2,0,1)]),(1,[(0,0,1),(0,0,4)]),(2,[(3,0,1)]),(1,[(3,0,4),(0,0,1)]),(26,[(3,0,3)]),(7,[(2,3,4)]),(4,[(0,0,1),(1,2,5)]),(1,[(3,2,3),(1,0,1)]),(1,[(3,0,1),(2,4,5)]),(1,[(3,2,3),(3,0,1)]),(1,[(3,0,1),(0,0,4)]),(1,[(2,0,1),(2,3,5)]),(1,[(3,2,3),(2,0,1)]),(5,[(0,2,4),(2,1,5)]),(14,[(3,1,2)]),(34,[(0,1,2),(0,0,3)]),(32,[(3,2,3),(0,0,1)]),(5,[(0,2,4),(1,0,5)]),(5,[(1,0,1),(0,2,4)]),(5,[(0,2,4),(1,0,1)]),(16,[(3,2,3)]),(5,[(3,0,1),(0,2,4)]),(34,[(2,1,2)]),(1,[(3,2,3)]),(14,[(0,0,3)]),(1,[(0,0,4),(1,1,5)]),(1,[(0,0,4)]),(1,[(3,0,4),(1,1,5)]),(1,[(3,0,4)]),(14,[(3,0,3)]),(15,[]),(5,[(0,1,3),(0,2,4)]),(5,[(0,2,4),(0,1,3)]),(18,[(3,2,3)]),(19,[(0,0,2)]),(3,[(2,0,2)]),(21,[(0,1,3)]),(33,[(2,0,2)]),(4,[(2,0,1)]),(5,[(3,1,3),(2,2,4)]),(7,[(0,1,3)]),(23,[(0,0,2)]),(21,[(0,0,1)]),(3,[(0,1,3)]),(33,[(0,1,3)]),(3,[(0,1,4)]),(40,[(0,0,1)]),(21,[(0,2,3)]),(3,[(0,3,4)]),(21,[(2,2,3)]),(3,[(3,3,4)]),(5,[(3,0,2),(2,3,5)]),(11,[]),(5,[(3,0,2)]),(34,[(0,0,3)]),(7,[(3,1,3)]),(32,[(3,2,3)]),(3,[(0,0,1)]),(5,[(0,2,3)]),(33,[(0,0,3)]),(38,[(0,0,3)]),(3,[(0,0,3)]),(30,[(0,0,2)]),(21,[(0,1,2)]),(40,[(0,1,2)]),(30,[(2,0,2)]),(33,[(2,0,3)]),(3,[(2,0,3)]),(38,[(2,0,3)]),(5,[(0,1,2),(1,0,5)]),(20,[(0,1,2)]),(5,[(0,1,2)]),(3,[(0,0,4)]),(30,[(0,0,3)]),(21,[(2,0,2)]),(5,[(3,1,2),(2,3,5)]),(5,[(3,1,2)]),(5,[(3,1,2),(0,3,4)]),(37,[(3,1,2)]),(30,[(2,0,3)]),(3,[(2,0,4)]),(30,[(0,1,3)]),(38,[(0,1,2)]),(3,[(0,2,4)]),(5,[(3,0,4),(2,3,5)]),(5,[(3,0,4)]),(23,[(0,0,3)]),(5,[(0,3,4)]),(5,[(0,1,4),(2,2,5)]),(5,[(0,1,4)]),(5,[(3,1,4)]),(4,[(2,2,4)]),(5,[(1,0,1)]),(5,[(3,0,1)]),(28,[(0,0,3)]),(12,[(0,0,1)]),(30,[(0,2,3)]),(18,[(0,0,2)]),(12,[(2,0,1)]),(30,[(3,2,3)]),(38,[(2,1,3)]),(5,[(3,0,3)]),(28,[(3,0,3)]),(20,[(2,0,2)]),(5,[(1,0,1),(0,4,5)]),(5,[(1,0,1),(0,3,5)]),(40,[(2,1,2)]),(39,[]),(5,[(0,1,3)]),(5,[(0,1,3),(2,2,5)])]
def n133_t : Tabs := (n133_C.map (mkCut true n133_Z),[],[[]],[1,3,4,5,6,7,9,11,15,17,19,20,21,22,25,27,28,29,30,35,39,43,47,57,60,61,62],[0,2,8,10,12,13,14,16,18,23,24,26,31,32,33,34,36,37,38,40,41,42,44,45,46,48,49,50,51,52,53,54,55,56,58,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_tp : TabsP true n133_R n133_T n133_t :=
  mkTabsP (cutsGood n133_Z_ok (by decide +kernel)) (by decide +kernel)
def n133_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x800000000,0x8000000000,0x80000000000,0x800000000000,0x200000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n133_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000,0x10000,0x40000,0x800000,0x1000000,0x4000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x100000000000,0x200000000000,0x400000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x8000000000000000]
def n133_C16 := toC16 n133_t.cuts
def n133_K16 := toC16 (n133_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_cfg : DagCfg true n133_R n133_T n133_E n133_t 237 237 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n133_PM n133_QM n133_C16 n133_K16 := mkDagCfg n133_B n133_tp (by decide +kernel)
def n133_d5_0 : List (List Nat) := [[w21,w70,w73,w206,w210,w213],[w3,w76,w95,w181,w206,w213],[w21,w92,w169,w193,w195,w213],[w92,w169,w181,w193,w195,w213],[w3,w95,w181,w187,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l5_0 : LevelN true n133_T 5 n133_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n133_cfg (LevelN_nil true n133_T 4) rfl rfl (by decide +kernel)
def n133_d5 : List (List Nat) := n133_d5_0
theorem n133_l5 : LevelN true n133_T 5 n133_d5 := n133_l5_0
def n133_x5 := toC16 n133_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len5 : 5 = n133_d5.length := by decide +kernel
def n133_d6_0 : List (List Nat) := [[w73,w97,w127,w144,w169,w206,w213],[w3,w95,w120,w169,w193,w206,w213],[w88,w95,w127,w169,w193,w206,w213],[w13,w95,w108,w127,w169,w193,w213],[w21,w70,w95,w196,w206,w213],[w21,w70,w73,w95,w193,w206,w213],[w70,w73,w127,w169,w206,w210,w213],[w21,w70,w73,w95,w206,w213],[w21,w70,w95,w193,w206,w210,w213],[w21,w70,w78,w95,w193,w206,w213],[w21,w70,w95,w185,w193,w206,w213],[w13,w21,w70,w95,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l6_0 : LevelN true n133_T 6 n133_d6_0 :=
  levelStep_fast (nl := 5) (nx := n133_x5) (hintWords 256 8 [0x1e1e000047000300,0x659232323230000,0xed002300571e00ed,0x491e00ed00]) n133_cfg n133_l5 n133_len5 rfl (by decide +kernel)
def n133_d6_1 : List (List Nat) := [[w21,w82,w95,w169,w193,w206,w213],[w21,w95,w169,w196,w206,w210,w213],[w21,w78,w95,w169,w196,w206,w213],[w23,w95,w169,w196,w206,w213],[w95,w100,w127,w169,w196,w206,w213],[w95,w119,w169,w196,w206,w213],[w21,w95,w105,w169,w193,w206,w213],[w23,w73,w95,w169,w193,w206,w213],[w21,w73,w95,w169,w206,w207,w213],[w21,w73,w95,w105,w169,w206,w213],[w36,w73,w95,w169,w206,w213],[w68,w73,w95,w127,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l6_1 : LevelN true n133_T 6 n133_d6_1 :=
  levelStep_fast (nl := 5) (nx := n133_x5) (hintWords 128 9 [0x1e0000000,0x230000000048c323,0x570001180468c01e,0x22440001e3c02600,0x441f8070e8c3a2]) n133_cfg n133_l5 n133_len5 rfl (by decide +kernel)
def n133_d6_2 : List (List Nat) := [[w21,w73,w95,w169,w206,w210,w213],[w21,w73,w78,w95,w169,w206,w213],[w23,w73,w95,w169,w206,w213],[w73,w95,w100,w127,w169,w206,w213],[w73,w95,w119,w169,w206,w213],[w22,w73,w95,w169,w206,w213],[w73,w95,w97,w127,w169,w206,w213],[w73,w95,w124,w169,w206,w213],[w73,w127,w169,w206,w209,w213],[w73,w81,w95,w127,w169,w206,w213],[w73,w81,w127,w169,w206,w213],[w75,w95,w127,w169,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l6_2 : LevelN true n133_T 6 n133_d6_2 :=
  levelStep_fast (nl := 5) (nx := n133_x5) (hintWords 256 8 [0x2300570000ed59,0x2300020000,0x23005700000057,0x230002,0x6e71060200005700,0x4b4b02020000,0x7806060606066d6d,0x6066d6d0606]) n133_cfg n133_l5 n133_len5 rfl (by decide +kernel)
def n133_d6_3 : List (List Nat) := [[w77,w95,w127,w169,w206,w213],[w73,w95,w117,w169,w206,w213],[w73,w95,w127,w159,w206,w213],[w21,w76,w95,w169,w206,w213],[w3,w76,w95,w127,w169,w206,w213],[w21,w92,w95,w169,w185,w193,w213],[w13,w21,w92,w95,w169,w193,w213],[w92,w95,w127,w169,w193,w206,w221],[w92,w127,w169,w193,w195,w213],[w95,w124,w169,w193,w206,w210,w213],[w21,w95,w169,w187,w206,w213],[w3,w95,w127,w169,w187,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l6_3 : LevelN true n133_T 6 n133_d6_3 :=
  levelStep_fast (nl := 5) (nx := n133_x5) (hintWords 256 8 [0x4b6e715c070707,0x1e1e00570000074b,0x22225c070723,0x1f000000005700,0x3f4b7d7b02ef02ee,0xeff0060606066106,0x3f4f06064f3f,0x3000000000300,0xf1]) n133_cfg n133_l5 n133_len5 rfl (by decide +kernel)
def n133_d6_4 : List (List Nat) := [[w6,w21,w95,w169,w185,w193,w213],[w37,w78,w95,w169,w193,w206,w213],[w69,w78,w95,w127,w193,w206,w213],[w72,w78,w95,w127,w169,w206,w213],[w24,w78,w95,w169,w193,w206,w213],[w78,w95,w127,w169,w193,w206,w221],[w35,w78,w95,w127,w169,w193,w206],[w22,w78,w95,w169,w193,w206,w213],[w78,w95,w124,w169,w193,w206,w213],[w21,w95,w169,w193,w195,w206,w213],[w21,w95,w101,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l6_4 : LevelN true n133_T 6 n133_d6_4 :=
  levelStep_fast (nl := 5) (nx := n133_x5) (hintWords 256 8 [0x570200ef577d4b02,0x20049575f]) n133_cfg n133_l5 n133_len5 rfl (by decide +kernel)
def n133_d6 : List (List Nat) := ((n133_d6_0 ++ n133_d6_1) ++ (n133_d6_2 ++ (n133_d6_3 ++ n133_d6_4)))
theorem n133_l6 : LevelN true n133_T 6 n133_d6 := (LevelN_append (LevelN_append n133_l6_0 n133_l6_1) (LevelN_append n133_l6_2 (LevelN_append n133_l6_3 n133_l6_4)))
def n133_x6 := toC16 n133_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len6 : 59 = n133_d6.length := by decide +kernel
def n133_d7_0 : List (List Nat) := [[w70,w73,w127,w144,w169,w206,w213],[w70,w78,w127,w144,w169,w193,w206,w213],[w78,w127,w144,w169,w196,w206,w213],[w73,w78,w127,w144,w169,w206,w213],[w73,w127,w144,w169,w206,w213,w218],[w3,w73,w95,w127,w144,w169,w206,w213],[w73,w127,w144,w158,w169,w206,w213],[w3,w73,w127,w144,w169,w206,w213],[w3,w92,w127,w144,w169,w193,w206,w213],[w78,w127,w144,w169,w193,w206,w213,w218],[w3,w78,w127,w144,w169,w193,w206,w213],[w95,w107,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_0 : LevelN true n133_T 7 n133_d7_0 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 256 8 [0x1e051e0005021e05,0x1e04041e000a001e,0x60e1e0600000100,0x241e1e2307221e07,0x1e001e001e001e1e,0x606211e1e211e00,0x62606031e06221e,0x2001e0b1e1e061e,0x6040406000006,0x6020611061e0601,0x607062b0600000a,0x6002d0600002c,0x6051c062d060106,0x60200061c061c,0x601000604040600,0x635060000220605,0x6000000260607,0x707240737360606,0x3707070502,0x7000736070002,0x704000401070007,0x60607220507071e,0xed00000007060e06,0x40400001f0022,0x6061c383a223411,0x200220606051c,0x6040004001e0606,0x507063c0606060e,0x50e06223c060606,0x20200050f0f,0xe0e060707000404,0x223d3d0f23050506,0x73c221e1e222222,0xc00083e00070505,0x3060708070f110b,0x3e06070606070706,0x4747000c0b1b0608,0x23001e4700471e00,0x1a001a000a0a002f,0x1e004a4a00284a00,0x1b0023001e470002,0x1b0028001b001b00,0x1e491e491e491e49,0x230a230a1e491e49,0x4a28284a2328234a]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_1 : List (List Nat) := [[w3,w95,w127,w138,w169,w193,w206,w213],[w95,w120,w169,w193,w206,w213],[w3,w10,w95,w127,w169,w193,w206,w213],[w39,w95,w169,w193,w206,w213],[w50,w95,w127,w169,w193,w206,w213],[w127,w144,w169,w176,w193,w206,w213],[w23,w95,w144,w169,w193,w206,w213],[w95,w97,w127,w144,w169,w193,w206,w213],[w95,w124,w144,w169,w193,w206,w213],[w83,w95,w127,w169,w206,w213],[w84,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_1 : LevelN true n133_T 7 n133_d7_1 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 256 8 [0x4d0800494a00001f,0x1000001000019,0x1000101001e001e,0x1060001030001,0x4700470300070007,0x3000300030003,0x4f1e4b0300030003,0xee1e07060303061e,0x7063f03033f0607,0x3060306074b4f,0x47ee1b000300494a,0x1000019462849,0x1e4700471e000001,0x6001f004c001f00,0x1e001e0007001f00,0x600010100010100,0x107000107000600,0x6361e061e241e4c,0x64c240607461e07,0x7064606074c4c07,0x3030000060300,0x4b06020649061e06,0x4606070603040000,0x7064a4606060606,0x1e06030003001b06,0x400040106004906,0x2700030506060606,0x306050602061b,0xb00000706080606,0xa00000000000000,0x1e00,0x400060000000b1e,0x400040004000400,0x2908040004000400,0x41000404000002ed,0xb0000,0x800001e0000,0x1e00004a00000000,0x400040004000000,0x400040004000400,0x1010101000400,0x491e1e49004b2300,0x7282307064b2306,0x1e001e001b0100,0x7000700060006,0x4b001e1b001b1e,0x491e060700280006,0x6280607491e0706,0x303000006030007,0x602064906030600,0x60706280600004b,0x1b0000060606061b,0x1b0100490600001b,0x100011e00011e00,0x600060001010001,0x1e00270700070100,0x1f0023001e470047,0x700280006001f00,0x6491e061e491e49,0x633230607491e07,0x706280607282307]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_2 : List (List Nat) := [[w85,w95,w127,w169,w193,w206],[w13,w86,w95,w127,w169,w193,w206,w213],[w95,w108,w127,w169,w193,w206,w213],[w70,w95,w127,w169,w196,w206,w213],[w70,w73,w95,w127,w169,w193,w206,w213],[w70,w73,w95,w127,w169,w206,w213],[w70,w95,w127,w169,w193,w206,w210,w213],[w70,w78,w95,w127,w169,w193,w206,w213],[w21,w70,w95,w193,w206,w213],[w70,w95,w127,w169,w185,w193,w206,w213],[w13,w70,w95,w127,w169,w193,w206,w213],[w82,w95,w127,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_2 : LevelN true n133_T 7 n133_d7_2 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 256 8 [0x7280000070700,0x2807230749071e07,0x1b010006072806,0x1000101001e001e,0x1b1e000600060001,0x4c0023001e1b00,0x61e491e4906001f,0x64c230606491e,0x4c334b02550003ef,0x6061e0606000600,0x300000303000606,0x6064b0602061e06,0x1e061e1e07062806,0x1e001e1ef0061b1e,0x2f001e1e021e,0x6231e061e021e23,0x1e001e1e07231e07,0x1e00561e231e1e00,0x1e06061e23f11e00,0x571e491e49232323,0x23491e1e021e4b0a,0x1e1e1e021e4bf2,0xa001e1e581e1e,0x221e07064b1e0600,0x1e1e241e1e2307,0x5a1e1ef31e001e,0x221e0606f41e001e,0x603030606031a03,0x6031e060606f5f3,0xf61e491e061e1a5b,0x1b1b1e,0x1b001b001b0023,0x1e4947471e470028,0x1e491e491e491e49,0xf4f200f123001e49,0x4a002800f600f500,0x2328234a23f823f7,0x1e060a574a28284a,0x3f7064b024b0649,0x30a03491e49031e,0x30000060300f8f0,0x30649061e060003,0x706280600004b06,0xf95d000006065c06,0x4b060000]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_3 : List (List Nat) := [[w21,w90,w95,w169,w193,w206,w213],[w95,w127,w169,w196,w206,w210,w213],[w78,w95,w127,w169,w196,w206,w213],[w21,w95,w169,w196,w206,w213],[w95,w127,w158,w169,w196,w206,w213],[w11,w95,w127,w169,w196,w206,w213],[w95,w105,w127,w169,w193,w206,w213],[w73,w78,w95,w127,w169,w193,w206,w213],[w21,w73,w95,w169,w193,w206,w213],[w73,w95,w127,w158,w169,w193,w206,w213],[w73,w89,w95,w127,w169,w206,w213],[w73,w95,w127,w169,w206,w207,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_3 : LevelN true n133_T 7 n133_d7_3 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x11c00000d8000000,0x57000000000,0x15c00002395c0000,0xbe002c15c001b,0x46000a000f9,0x18c20600000ae00,0x180c0000818004b,0x80000003e8c406,0x180c230f0180c00,0x6278080c4f,0xc06038189e06,0x8c0c1e030000c02,0x180000168180406,0xb40c2c0301c0c56,0x3ecc601030000c00,0xbc0000168180000,0x4020f000cc00,0x19c00670019c0002,0x1983c0034000d000,0xd25834bc43c00,0x1a80068003ec00fa,0x8c3c230f0083c23,0x1a4d21e11878461e,0x1a0046a011a4d202,0x1ac0c6a341a0d402,0x180c06030000c00,0x180002030080023,0x183c061188c0cfc,0x180c23030080c23,0x180c1e03818ac06,0x1580c230308cac06,0x846000008dfa00,0x180cfe0008c0402,0x1c3c1e118080423,0x8c966b1801c4656,0x783c060f0784623,0x18004f2b08c4606,0x180c062e0180c00,0x780c000180c0006,0x180c03030009206,0x185006030180201,0x180c2425bfcd807,0xc0406258900c4b,0x12c0c02030184806,0x15c14570015c002d,0x15cae002b800ae57,0x572b95cae02,0x15c50577f95cbe57,0x1a4ae69003c8ae46,0x15cae572b95cae00,0x1b8ae6d2b9a4ae69,0x40004230312c4806,0x8c3c1e258180406,0x78961e258783c23,0x8480012028480a,0x15c04090115c0000,0x12c96062592c7000,0x884807121680e06,0x12c9e4b2b95c4824,0x909606030189606,0x4001212cb824,0x8000200404de24,0x1c964b0f12c3c22,0x1c6c4b]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_4 : List (List Nat) := [[w73,w95,w105,w127,w169,w206,w213],[w73,w95,w127,w169,w206,w213,w215],[w73,w95,w106,w127,w169,w206,w213],[w73,w95,w127,w169,w206,w210,w213],[w73,w78,w95,w127,w169,w206,w213],[w73,w95,w127,w169,w206,w213,w218],[w73,w80,w95,w127,w169,w206,w213],[w21,w73,w95,w169,w206,w213],[w73,w95,w127,w158,w169,w206,w213],[w11,w73,w95,w127,w169,w206,w213],[w73,w95,w127,w165,w169,w206,w213],[w3,w73,w95,w127,w169,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_4 : LevelN true n133_T 7 n133_d7_4 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x18484b0312c0c4b,0x18004b120189606,0xc062e0180c00,0x12c0c1e030000c02,0x1b00e06258180c06,0x1c9624260909902,0x90e0240381c0e4b,0x1b4da4c00008004c,0x168040001000b44c,0x12c961e12078984c,0x130964b258189606,0x13048242601c9807,0xe000392c0e07,0x1c0007039c00e07,0x1e06000381c1202,0x4104407038d03c07,0x1c40e070301c9606,0x1c9607391c40e6e,0x12c04060312c0c4b,0x1800f3031700c06,0x1cc0c36030180c00,0x180002000000105,0x1800000312c3c06,0x1896240301c0c4b,0xc06030900c2d,0x880c1e030000c02,0x180e062d0180000,0xd80c06000180026,0x900e45000020c74,0xdc0e07258080e07,0x1c0e00038000e36,0x80000001b4da07,0x883c07038780e00,0x1c0c4b030180c07,0x1300e4b2601c0000,0x800070381c9807,0x1844070f01c0007,0x1c00e00000180e4b,0xe001b01cb407,0x1c3c00001b8e207,0xae002b8000c06,0x160ae002c0001400,0x1b40022000880058,0x15cae66349a4da00,0x15e04578095cae57,0xb057001b8ae6d,0x20c0082801e81e,0x15c4457111b8006d,0x1b4da6e2b9b4ae6d,0x18962403018466e,0x180c00030004406,0x180034030080006,0x183c06110880d07,0x1c0c5a030180c4b,0x18445a030180c1e,0x420004b2592c965a,0x8680225800004b,0x783c0603424004b,0x1d446230392c6c07,0x780c1e0f088445c,0x1c0e23258d80c1e,0x1c00700381c964c,0x6807010000e00,0x780e6d3681e1407,0x1c0c07258184407,0x9096070381c3c07,0x22858009624,0x4300022010d00422,0x780c4b258180e07,0x88744c2608c461e,0x88da76368884434,0x783c071a0883c1e,7]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_5 : List (List Nat) := [[w73,w95,w127,w169,w200,w206,w213],[w73,w95,w127,w169,w206,w213,w223],[w5,w73,w95,w127,w169,w206,w213],[w14,w73,w95,w127,w169,w206,w213],[w76,w95,w127,w169,w206,w213],[w21,w92,w95,w169,w193,w206,w213],[w92,w95,w127,w155,w169,w193,w206,w213],[w3,w92,w95,w127,w169,w193,w206,w213],[w92,w95,w127,w169,w185,w193,w213],[w13,w92,w95,w127,w169,w193,w213],[w4,w92,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w210,w213,w218]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_5 : LevelN true n133_T 7 n133_d7_5 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x180c4b260180c4c,0x18010d030180070,0xdc71030180c01,0x18441e030180002,0x180e06030186c06,0x12c964f258180c07,0xb8772592c964b,0x43c970e0012c024b,0x88040001000da6d,0x1c0c0703078961e,0x900c06030180e07,0x18000a258180d10,0x180006010000006,0x12c0c06030880c1e,0x1b40c063c0180c36,0x1c0e07030180c6d,0x144b0381e224b,0xd00407000000e07,0x780e07890000e07,0x12c0f131101c0e34,0x1c0e4b0392c0c06,0x1c0c4b2d1b8e25c,0x40201008000e06,0x7896002587c0000,0x1c0c4b25818481e,0x14010001c964c,0x18000600078001e,0x1e43c00038000e00,0x18004b0007a2800,0x12c3c06038003e00,0x12c0c078a8780e06,0x3600000000e06,0x780000000008e00,0x8e57000000000,0x1a404000006c3c00,0xb6008a15c0000,0x1180028,0x1ee2f1600000be00,0x7c960224800f800,0x12494001f81e3000,0x8c9247268003e00,0x1ecf60603018fd15,0x80c06030080c06,0x4640c063f8180c06,0xfe2c80030180c06,0x2047e3f122040c24,0x2040603030190281,0x205020201204f67b,0x20e2e8240a047e81,0x8f600141f00083,0x180c03030d87e4b,0x18180606]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_6 : List (List Nat) := [[w21,w95,w169,w193,w206,w210,w213],[w3,w95,w127,w169,w193,w206,w210,w213],[w95,w127,w164,w193,w206,w213],[w95,w127,w169,w187,w206,w213],[w95,w127,w169,w193,w206,w214],[w95,w127,w169,w193,w206,w208],[w6,w21,w95,w169,w193,w206,w213],[w3,w6,w95,w127,w169,w193,w206,w213],[w6,w95,w127,w169,w185,w193,w213],[w78,w87,w95,w127,w169,w193,w206,w213],[w78,w91,w95,w127,w169,w193,w206,w213],[w78,w95,w127,w169,w193,w206,w213,w216]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_6 : LevelN true n133_T 7 n133_d7_6 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x36000180d0a1a,0x17c01057d3d50a1b,0x124ae492f96cbe00,0x22b808ae57,0x1a3403230a05046,0x8e49430180603,0x3c000f0003601,0xc0001008000201,0xe00038000c00,0xc00030d8003603,0x600018000600,0x78921e2480c0003,0x1243c070300c0606,0x8c0e060180c0c07,0x606018180e28,0x3c000f0001401,0xc0001008000201,0xe00038000c00,0xc00038d8010e03,0x600018000600,0x789e1e2580c0003,0x4703c070300c0606,0x13c0e060180c0c07,0x606018180e4b,0x3c000f0010801,0xc0001008000201,0xe00038000c00,0xc0003238008e03,0x600018000600,0x78501e1400c0003,0xa03c070300c0606,0xa00e060180c0c07,0x606018180e28,0x3c000f0008c01,0xc0001008000201,0xe00038000c00,0xc0003250008c03,0x600018000600,0x789e1e2580c0003,0x1183c070300c0606,0x13c0e060180c0c07,0x606018180e4b,0x11c00000006c0000,0x8e57000000000,0x1a404000006c3c00,0x10a008d95c0000,0x1288c000011c5000,0x18000000,0x17e3a5f000000000,0x3b80003001249400,0x2208c288e08c9247,0x180c3f1f8180c06,0x180c02010180c06,0x180c062e0180c06,0xc064f25c751206,0x10c900603078964f,0x180c8103018048a,7]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_7 : List (List Nat) := [[w78,w95,w102,w127,w169,w193,w206,w213],[w78,w95,w127,w169,w193,w206,w213,w218],[w78,w80,w95,w127,w169,w193,w206,w213],[w21,w78,w95,w169,w193,w206,w213],[w78,w95,w127,w155,w169,w193,w206,w213],[w78,w95,w127,w165,w169,w193,w206,w213],[w3,w78,w95,w127,w169,w193,w206,w213],[w78,w95,w127,w169,w189,w193,w206,w213],[w4,w78,w95,w127,w169,w193,w206,w213],[w71,w95,w127,w193,w206,w213],[w74,w95,w127,w169,w206,w213],[w79,w95,w127,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_7 : LevelN true n133_T 7 n133_d7_7 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x47c851e240180c28,0x180606038a2402d,0x189006038180e07,0x6c062401c4e03,0x16cb65b0d06c001b,0x15c92572b9250a5f,0xa08c000015c0402,0x20cfb7b16c8c28,0x1240c7c0317c005f,0x1a472290908044b,0x1280d242101c0c47,0x22c8e49929080c49,0x189602038186606,0x78000225818507c,0x3c1b0f000001e,0x780c1e24878921b,0xe490f01c0c49,0x40001008003601,0x1c0006000180001,0x9800118000e00,0x1c002800018001f,0xa04607031304606,0x40007030a00c07,0x12c3e00000040201,0x12c0c240f0789600,0xe4b2601c0c4b,0x3c000f0008c01,0x1c0007000180006,0x3c4a001183c00,0x1c001f00018004b,0x1183c070312c3c06,0xc00070312c0c07,0x180003018000006,0x12c0c02031240c1e,0x180e06018180000,0x180c00000180c46,0xe06000009446]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_8 : List (List Nat) := [[w95,w127,w169,w193,w200,w206,w218],[w95,w127,w169,w193,w204,w206,w213],[w95,w127,w169,w191,w206,w213],[w95,w127,w169,w193,w203,w206,w213],[w93,w95,w127,w169,w193,w206,w213],[w5,w80,w95,w127,w169,w193,w206],[w21,w95,w169,w185,w193,w206,w213],[w13,w21,w95,w169,w193,w206,w213],[w95,w127,w169,w175,w193,w206,w213],[w24,w95,w169,w193,w206,w213],[w34,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_8 : LevelN true n133_T 7 n133_d7_8 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x180000030188c06,0x183c000011c8e07,0xc0e06030185006,0x180006031fc0c03,0x8e47030180c00,0x18921e0300c0003,0x180c4b010185006,0xc0007030180c33,0x78000a008000c07,0x40001008003c00,0x1c0006000180001,0x11c00470f0000e00,0x12c004b0007c001e,0xa00e00140000c00,0x18501e03078501e,0x12c9606038a03c07,0xa00c07140a00e06,0xc063f8180e06,0x180c00000180003,0x600018008e47,0xa00c06248780c00,0x1800000312c0406,0x1800061400c0c28,0x180003018000006,0x80406031240c1e,0xc060512c0c06,0x180c460301c0c03,0x189806251180c06,0x1180c07,0xa00c06030180c1e,0xa00c460300c0606,0x15cae0a2391c0c06,0x15cae570015c0057,0x1a4ae0093001ee57,0x15cae572bc762c57,0x15c04572b95cae57,0x15cae692b918ae28,0x572b800ae8e,0x11cae572b800af27,0x15cae570d95cae57,0x15c14462b8a0ae02,0x45cae697c15c0603,0x23cae692b95cae5f,0x12c924924924360a,0x361b0512c1490,0xc140a000083603,0x7800490f1243c1e,0x402902586c4e1e,0x180603030783c00,0x29200a038a05007,0x14000d8000090,0x3c47000083c00,0x6c004b0012c0002,0x3c00260005000,0x28960034808001e,0x5000908009600,0x78921e24878924c,0x12c3c490f1243c49,0x85002258089602,0x180c00258a0504c,0xc0c000180c0000,0x189606018189206,0x1700c07030a00c06,0xd892060d86c0c06,0x124360a0d92c0c1b,0x1f5227d259248e47,0x132444b25c60144b,0x11c8e7d249305028,0x6cfa7d3e9f49247,0x1f4507d261f4967d,0x1248e4911924fa49,0x289628248a09247,0x1f4144b491f4967d,0x12c502826248fa28]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_9 : List (List Nat) := [[w35,w95,w127,w169,w193,w206],[w95,w127,w169,w176,w193,w206,w213],[w23,w95,w169,w193,w206,w213],[w95,w100,w127,w169,w193,w206,w213],[w95,w119,w169,w193,w206,w213],[w95,w127,w169,w177,w193,w206,w213],[w22,w95,w169,w193,w206,w213],[w32,w95,w127,w169,w193,w206,w213],[w95,w97,w127,w169,w193,w206,w213],[w95,w124,w169,w193,w206,w213],[w95,w127,w169,w193,w201,w206,w213],[w95,w127,w169,w193,w195,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_9 : LevelN true n133_T 7 n133_d7_9 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x1d26070381c0e07,0x6c9207230a00e28,0x1c50071401d2607,0x1c36070d8283628,0x2896074a24c0e49,0x6d26499181c9607,0x24d269349924361b,0x12526494992d261b,0x24c961b2492c9223,0x1892060d819264b,0x6c3606030180c06,0x280c00010180600,0x61e030780c03,0x189606010183627,0x1c0c28030180003,0xa0006c0000,0x8c001e23800041e,0xc000d8003600,0x261e0006c0028,0x40000fc11800361e,0xa00006000180107,0x183c490f1244e00,0x78921e24818921e,0xa046270317c4606,0xc065f030a00c23,0xe10fd249243643,0x10c06020186c0003,0x12c0c000f1241400,0x1806030012c0402,0x78361b038a05007,0x3600000180c1e,0x3c000f0001400,0xc010925801fc23,0x6c00140009000,0xc0003238000403,0x600018000600,0x78921e2480c0003,0x1243c490f00c0649,0x8c96230180c961e,0x1c0628018d84628,0x1c0e07039240e95,0x1c06002391c0e07,0x780e032381c0002,0x1c0e1e001243c07,0xc0c47038080e07,0xe000381c0c03,0x780000238003600,0x46000f11c0002,0xa000470011c0047,0x3c000f0000e00,0xd8010a26000c823,0x1240e00038024800,0x78921e24878921e,0x130464c039243c07,0xa00e071408c0e23,0x6030000e28,0x1240c03030000603,0x180c06258180406,0x180c950301c0c03,0x188e47248188e47,0x124921b209249207,0xc3600140a2167c,0x78924a001280602,0x1896020112c0e00,0x1c501e000180603,0x78941b0f0788e47,0x12800000d800001e,0x361e001283c00,0x468010c3e000f823,0x8c00140024a00,0x6c3c4700008361e,0x36000d8004600,0x78921b000a0001b,0x1243c490f1243c49,0x8cf8233e078921e,0xa05046118a04646,0x180c060306c0c46,0x8e47030000c00,0x1892030300c0003,0x180c4b010189206,0x185003030a00c06,0x28960603018c206,0x180d19030180c06,0x180600018024c98,0x18921e0313c144f,0xc03008180206,0x80c060513c0c06,0x185006030000c03,7]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_10 : List (List Nat) := [[w95,w101,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w209,w213],[w81,w95,w127,w169,w193,w206,w213],[w95,w98,w127,w169,w193,w206,w213],[w95,w127,w169,w190,w206,w213],[w95,w103,w127,w169,w193,w206,w213],[w95,w117,w169,w193,w206,w213],[w95,w127,w159,w193,w206,w213],[w95,w127,w169,w186,w206,w213],[w38,w127,w169,w193,w201,w206,w213],[w50,w110,w127,w144,w169,w193,w206,w213],[w110,w127,w144,w169,w186,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_10 : LevelN true n133_T 7 n133_d7_10 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 512 7 [0x285a4b050280603,0x120068101a04144b,0x783c490000c0600,0x180001008b49649,0x8062d018010206,0x49d3407140a00e06,0x185a0a03018909a,0x1a1a4c030180c46,0x1288c07030180c06,0x1243c06018000600,0xc0c06258080c06,0xc0600038180006,0x7892000180c0003,0x1896020112c921e,0xc28038000603,0x438664b140a08241,0x11c50280180e1e4b,0x1e00c06030180c47,0xa00c06030185006,0x780c000180c0006,0x180402030189206,0x180003030289606,0x288e47038180600,0x18500623818140a,0x180c0a25818660a,0xa09806140180c06,0x28096282391c8e47,0x1300c4b25818969d,0x11c5047141305028,0xa05028030a08e06,0xa096062592c0c28,0xc9606140189828,0xc0607039180e03,0xc0403038000e07,0x1240e1e038280007,0x12c0e07010080e07,0x1c0e060180c000a,0xc06251180c00,0x78000a000008c00,0x12c0064278003c00,0x1c00480000c0112,0x11c0047018000e00,0xc00030000c0003,0x12c0600018000600,0xc0627240789e1e,0x12c0e460f01c3c48,0x1c964f0392c0603,0x6c2e1b019180607,0x19046072481c3607,0x120060303c4c9607,0x6c06490381c0e07,0xc46032580c361b,0xa006070180c0603,0xc92232488c9203,0x12c0e491401c3603,0x1c50230388c0603,0x1181446018a00607,0x1909e075081c9407,0x1200603038289607,0x11806460381c0e07,0xc9e032580c9446,0x11806070180c0603,0xc904b2793c9603,0x12c0e462301c9403,0x1c964f0392c0603,0xc06019180607,0xc00030007c001f,0x17144a20f28806a2,0x290e0a251008b802,0x18780052290061e,0x1d560a038140a00,0x700aab150140603,0x1c1008038700603,0x6050280c8c46]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7_11 : List (List Nat) := [[w3,w54,w127,w144,w169,w193,w206,w213],[w116,w127,w144,w169,w193,w206,w221],[w35,w116,w127,w144,w169,w193,w206],[w92,w120,w127,w169,w193,w206,w213],[w3,w120,w127,w144,w169,w193,w206,w213],[w112,w127,w144,w169,w193,w206,w213],[w8,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l7_11 : LevelN true n133_T 7 n133_d7_11 :=
  levelStep_fast (nl := 59) (nx := n133_x6) (hintWords 256 8 [0x81c0f0800040400,0xb05051c3f1c0a1c,0x81c1c1c051c1c05,0x1c1c1c7d1b1b0f1c,0x1c1c1c3f1c1cbc1c,0x401c0710070e1c3c,0x1c0a070e1c1cba40,0x1c1c050b05051c07,0x1c1c931b1b1c1c05,0x200001c1cbc1c1c,0x3000000840000,0x37f0003000300,0x81e0b0ca2000303,0xee,0x200030005000002,0x800060003000500,0x100000700,0x40004,0x2001e00050000,0x8000600030005,0x81e0600000007]) n133_cfg n133_l6 n133_len6 rfl (by decide +kernel)
def n133_d7 : List (List Nat) := (((n133_d7_0 ++ (n133_d7_1 ++ n133_d7_2)) ++ (n133_d7_3 ++ (n133_d7_4 ++ n133_d7_5))) ++ ((n133_d7_6 ++ (n133_d7_7 ++ n133_d7_8)) ++ (n133_d7_9 ++ (n133_d7_10 ++ n133_d7_11))))
theorem n133_l7 : LevelN true n133_T 7 n133_d7 := (LevelN_append (LevelN_append (LevelN_append n133_l7_0 (LevelN_append n133_l7_1 n133_l7_2)) (LevelN_append n133_l7_3 (LevelN_append n133_l7_4 n133_l7_5))) (LevelN_append (LevelN_append n133_l7_6 (LevelN_append n133_l7_7 n133_l7_8)) (LevelN_append n133_l7_9 (LevelN_append n133_l7_10 n133_l7_11))))
def n133_x7 := toC16 n133_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len7 : 139 = n133_d7.length := by decide +kernel
def n133_d8_0 : List (List Nat) := [[w127,w144,w158,w169,w193,w206,w213],[w86,w127,w144,w169,w193,w206,w213],[w70,w95,w127,w144,w169,w193,w206,w213],[w70,w127,w144,w169,w193,w206,w213],[w95,w127,w144,w169,w196,w206,w213],[w73,w95,w127,w144,w169,w206,w213],[w73,w127,w144,w169,w206,w213],[w92,w127,w144,w169,w193,w206,w213],[w78,w95,w127,w144,w169,w193,w206,w213],[w78,w127,w144,w169,w193,w206,w213],[w95,w127,w144,w169,w193,w206,w213,w218],[w38,w95,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_0 : LevelN true n133_T 8 n133_d8_0 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 256 8 [0xb06061b1b1b1b06,0xb0b0b061b0b020b,0x1b061c11111c0b0b,0x10101010061b0e0e,0xb0601060a060106,0x1c0611060b060b06,0x1006100606060606,0x6021c0b060b0b0b,0xb060c0b06111c0b,0xb1c100b0b06100b,0x60b0b0e0b0b1c0b,0x60b0b0b100b0b0b,0x6111c111c061c1c,0x1b01001010061010,0x1000b011e010100,0x101010015020101,0x1000e0601000a11,0x1810010701000d06,0x100171001070100,0xb1e00001b0000,0x1f00110011001e0b,0x400070010000600,0x40004000401000b,0x4010004000400,0x1e061e0b1e0b1004,0x1106070b1e07060b,0x1006071111070611,0x1e1e000c1e1e0706,0x1001e0a001e1e20,0x1e1b041e20041e,0x61e021e1b000001,0x1e071b1e07061b1e,0x1e011e001e1e1e,0x1e1e11111e1e011e,0x101eee1e251eed21,0x1e191e1e1e1e271e,0x11e00191e001e00,0x1e231e1e011e001e,0x1e281e191e191e19,0x1e0b1e1b1e060627,0xa1b0b1e0b1e020b,0x1e0b1e0c0b1e011e,0xb0b01011e13010b,0xb0b111e0b0b021e,0xb0b0d1e0b0b0e1e,0x1b1e101e0b0b101e,0xb1e0b1e1e1b1e1e,0x111e111e1e0b1b1e,0x101e101e1b1e1b1e,0x1e0b011e0b1e011e,0x211e211e111e111e,0x1e0b10101e10101e,0x131e0b1e0b0b1e0b,0x11111e0b0b101e0b,0x1010111111111111,0x101000a01001010,0x111e0100291e0100,0x2a0601000a0a0101,0x2e070100ef060100,0x1020029070100,0x301e0001002f012f,0x20002001e3000,0x7000200060002,0x2f040100310401,0x9040100020401,0x2f0401002f0401,0x92f0401002f0401,0x706321e061e021e,0x90902090607331e,0x633060709020706,0x1f1f0015010a0107,0xa040a04010000,0xa2406241e1e0a01,0xa0100070a240706,0x341e0100010100,0xe060100ed1e01,0xf1070100f00601,0xa00010a000f0701,0x381e0001000a01,0x1f0006001f001e38,0x1000a0401000700,0x1000a0401000a04,0x1000a0401000a04,0x1e0706391e060a04,0xa0e0706390607f2,0xa010e0a0a010a0e,0xe0e0e0e0a0e0a0e,0xa0a3b010f0e0f0e,0xe3b34343434010a,0xa010f3b340f340e,0xa010a010e010a01,0x340f340e0ef30f01,0x1000e3c0e0f0ff4,0xc1e01000101001a,0x11c01000b1e0100,0xa0e011c01001502,0x100701000d0106,0x1a000001000f0701,0x1f001e001e0000,0x1f0006001f001c,0x4000400040007,0x401000d040004,0x61c241e1c040004,0x607f51e07060d1e,0x1c2407063f1c1c0d,0xe06060706400607,0x601000600060200,0x100060a04060a04,0xa0602061b061e06,0x2606070641060000,0x606ee0642060606,0x600f01c0606ef2d,0x6f6060106000601,0x43061a061a064240,0x61a064206000043,0x60106001a062d,0x61a061a06060106,0x60a0d0206020d0d,0xd060d060e0d0601,0xc060c0d0b061301,0x206021c0e060b0d,0x400f060101060e1c,0x2644060f40100610,0x1c42424242061a26,0x1a0d0d0d061c2d2d,0x626064044424006,0x601061c06260626,0x62606060d01060d,0xd0d061c2d2d1c40,0x1c1c0640f7424006,0x64006401c2d1c06,0x70c070707370740,0x3707072e45070710,0x10700f6070807f1,0x460f070707010700,0x47470741074107,0x747070700020000,0x741074107450728,0x107000701070041,0xa070401070007,0x7071e4607040107,0x6070a0207071b1e,0xa00000706480606,0xa200a200a0a090a,0xa0a0a0a0a0a0a0a,0x190113010a0a0a0a,0x1a010a0a012f0a01,0xa0a170141011a01,0x4119131913190a0a,0xa0a0a0a0a0a1341,0x174141170a0a]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_1 : List (List Nat) := [[w95,w127,w133,w169,w193,w206,w213],[w44,w95,w127,w169,w193,w206,w213],[w95,w127,w136,w169,w193,w206,w213],[w48,w95,w127,w169,w193,w206,w213],[w95,w127,w138,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w211,w213],[w10,w95,w127,w169,w193,w206,w213],[w49,w95,w127,w169,w193,w206,w213],[w95,w127,w139,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w213,w220],[w2,w95,w127,w169,w193,w206,w213],[w51,w95,w127,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_1 : LevelN true n133_T 8 n133_d8_1 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 256 8 [0x1010001001b0100,0x1e00010001010014,0x100011e01000c01,0x600060001010001,0x1003e0700070100,0x19011b0013010200,0x1e1b001b1e000100,0x6001f001f002300,0x1b011e07002800,0xa010100020101,0x19060100480601,0x4946070100270701,0x706491e061e491e,0x7060a230607491e,0x407062806072823,0x13021b041b04131b,0x11ef81b1b040204,0x1e0204021e1b0401,0x1e1b04481e1b040a,0x1e1b04271e1b041a,0x40c1e041b0a0446,0xa0a042f23041e0c,0x4283e041a041a04,0x1e1b041b1e043e27,0x1b041b041b042304,0x1e491e491b042804,0x1e491e491e491e49,0x2328230a230a230a,0xa010027282827,0x101001501010001,0x1001e001e000100,0x600010101000201,0x100070007000600,0x2f012f00010200,0x1e1900191e0001,0x6000200020002,0x201e0100070002,0x1000a01011b1e01,0x1002f0601004806,0x1e4b460701002707,0x1e07064b1e061e02,0x207064b02060733,0x20407064b06074b,0x4020402040a0402,0x24200420241b0409,0x484b0a040101011b,0x274c46041a4b0a04,0x40a0a04464c0a04,0x1502090204190434,0x1a044b040a4b0204,0x41902044c044104,0xa02040902040219,0x204020402040204,0x4b194b0902020a4b,0x24b4c41414c344b,0x4b4c024b024b024b,0x1000a01004b36,0x100010100160101,0x101001e001e00,0x1000e0106000101,0x100070007000106,0x1a011a00010200,0x1e1900191e0001,0x6001f001f001f,0x201e010007001f,0x20101001b1e01,0x1000a01060a0101,0x1e0a460701002707,0x1e0706481e061e24,0x60a0a240a0607f9,0x7064806070a2407,0x419044e040a0a04,0x30d040a4b042f4f,0x41040a44040d0604,0x319041903043604,0x304030403040304,0x2040a0402045004,0x4b4f4f4b03040304,0x20041b0606030306,0x3641413620061b04,0x2040a0606030306,0x4f4b4f4b02060a04,0x603060306010103,0x460427060a0446,0x1001301010001,0x2010001000101,0x1e0100fa51010001,0x101001b1e010020,0xa01030a01010002,0x4607010027070100,0x1e001e000a0100,0x301000101000101,0x7000d01060001,0x3190019030007,0x3000300030003,0x61e4f1e4b030003,0x607fb1e07060303,0x4b4f07060a03030a,0x500a040306030607,0x4404020402040a04,0x1b0a2004200a1b04,0xa0a0204020a0a04,0x4270a4604010106,0x42040a0a04460a0a,0xa0a042f0a041904,0x4104060e040e0604,0x4219041942041704,0x60448040a040a04,0xa0a0a0a42044104,0x4241411906484806,0xa0a0a0a060a0a06,0x46010048064806,0x101001301010001,0x101e001e01000100,0x600010100010100,0x100100107000600,0x1020001000107,0x461e000100fc0146,0x4c001f001e4a00,0x7001f0006001f,0x1b1e0100201e01,0xa010100020101,0x7fd060100480601,0x1e061e241e4c4601,0x240607461e070636,0x4606074c4c07064c,0x447040a0a040706,0x40a0a042f0a0428,0x704070f041a041a,0x44747044646040f,0x4604460446042847,0x2704070428044604,0x472802040a040204,0x2807472847284728,0x1b0420041b070728,0x28070a0a0a0a2007,0xa0402040a070728,0x1a07072828070207,0x10748070a040a04,0x13010100010001,0x100010001010001,0x17270100010002,0x1b1e0100201e01,0xa010100020101,0x717060100480601,0x1e000a01000a01,0x101000101001e,0x1070100060006,0x4700471e000f0107,0x1f001f001f001e,0x281e280700280006,0x281e0706281e061e,0x282807060a240607,0x2746040706280607,0x4604020402044604,0x1b46460420461b04,0xa4c0204024c4604,0x1a46460448464604,0x1004460a04010107,0x42f0a041027044a,0x7041a0436040a4c,0x446460407100410,0x46044c044604464a,0x4a4c070446044604,0x46074a364a274c0a,0x4c07364c364c0746,0x7464607074c]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_2 : List (List Nat) := [[w95,w127,w144,w158,w169,w193,w206,w213],[w3,w95,w127,w144,w169,w193,w206,w213],[w5,w95,w127,w144,w169,w193,w206,w213],[w86,w95,w127,w169,w193,w206,w213],[w70,w95,w127,w169,w193,w206,w213],[w90,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w196,w206,w213],[w73,w95,w127,w169,w193,w206,w213],[w73,w95,w127,w169,w206,w213],[w92,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w210,w213],[w6,w95,w127,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_2 : LevelN true n133_T 8 n133_d8_2 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x40c00030183606,0x180206003f80c06,0x18280c030181606,0x4422060302c1606,0x180c06798700c06,0x183640030400c06,0x180400030640c1b,0x6c36067f8180013,0x180801030003c06,0x6c0c0400818000a,0x184606248183606,0xa00c06030180c19,0x1804060d8184e06,0x1c0c41030180c0a,0x183627030180c1e,0xfa001b008001027,0x2000d82c3608,0x404001b0104c041b,0x12414040d8040049,0x1c0e010006c3604,0x6c900605008041b,0x6c361b1d0783c06,0x2c360c06030260b,0x3c82211088cc1e0b,0x3dee08043d5e80f,0xe8361b0d83c1008,0x6c8e192386c3641,0xcc9247239243c1e,0x105f6417c9044623,0x6c741b230a05046,0xc070f0780e13,0x400c061e0180c01,0xc02000040006,0x181404030040006,0x780c01000181404,0x181202030183606,0x1200c06030281406,0x18180603018a406,0x180c53150180c10,0x180c0603018781c,0xf01e06030401006,0x11c0c41031040c46,0x1500c280311c0c47,0x180c06030186c06,0x1c0c06031180c28,0x643601000040200,0x402010006c021e,0x280201008001202,0x40048030040102,0x9c0207008020606,0x4148c01038040104,0x36010f06c0200,0x201000043c01,0xc00030000201,0x780027038000e01,0x46000f06c001b,0xa000060007c001f,0x183c490f1240e00,0x1c921e03818921e,0xa04607034184606,0x6c3c07030a00c07,0x80041b0f06c3c20,0x79f01b0d878041e,0x124041e0d9240201,0x1203c1b248283c02,0x783649838783649,0x643c460f06c9227,0x43c1b0f0043c1b,0x42a121e8408c3c1b,0xa04e1e8607a161e,0x6c3c1b0f09c4e1e,0x8c3c1e8686c361e,0x78361e0d878361e,0x78921e2486c3c28,0x124261e248783649,0x8e1c1e0d9244e1e,0x9c46281189c470f,0x2010009c5028,0x803c01000bc5e01,0x2802010d8780200,0x4004803004003b,0x4e07008022006,0x1401001180e01,0x40100878001e,0x180006000040201,0x1783c00038000e00,0x800020007a2200,0x400030000400,0x780c1e010789607,0x180e330f01c0c4b,0x1c9602038189602,0x1805e2f038189606,0x247609840046201,0x46601898062401,0xa2831328086264,0x1940465010080402,0x8120219808c802,0x190631618c541202,0x240409048c46631,0x1900409010240409,0x12c0402011906633,0x24480201008040a,0x90404b10090364b,0x12c144b00804021b,0x1189717258289648,0x288c4c0512c4e4c,0x612011a004140a,0x40209010240401,0xcc03180092c0202,0x464683b010d09801,0x240409010280402,0x130044b010ec1402,0x24040a258086602,0x12c971a0512c1202,0x28964c198d09834,0x12c12020512c1202,0x24040a25824040a,0x241209258d8964c,0x28680a1d828120a,0x478151d05470151b,0xd0020a0502a3e0a,0x64201900061401,0xd076341a48c0322,0xec683b1a0ec6924,0xd24c34928d07634,0x4ae55291a4a06927,0x68020000804012c,0x400200f004001a,0x8020100800361e,0x4b41401008040009,0x9c0e01001100206,0x6802002301c0200,0x402000f0003c00,0x9001030040200,0x1c0007000040c01,0x3d2e001e83c00,0x18001f0007c001f,0x903d2f038003e00,0x780e06240780c1e,0x4c89024988180f30,0x1200c07998900e06,0x1380c840d0680e06,0x12c0d122781a1606,0x180203240040d20,0x1a6806241100c48,0xe6a4e2800c9c36,0xca0030193c064b,0x806500180c9003,0x14006360100c1403,0xc0c4b2793c9603,0xc40030d8180c03,0xda6c4e1b0800c1b,0xc14060300c0606,0x13c9602030280602,0xc0c010080c9e4b,0x189003230180606,0x201001180627,0x43c01003e8a201,0x6c021e008002620,0x240401008040137,0xe700a008040200,0x9c0207008009001,0x4e88c01038040139,0x78001e002100200,0x201000040200,0x9001030040601,0xa2030001c0007,0x60001800073b,0xc00030000c0003,0xc06060f13c3c4b,0x4f40c079e0780e06,0x12c9e07031200603,0x30300c0c07]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_3 : List (List Nat) := [[w78,w95,w127,w169,w193,w206,w213],[w94,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w213,w218],[w0,w95,w127,w169,w193,w206,w213],[w80,w95,w127,w169,w193,w206,w213],[w21,w95,w169,w193,w206,w213],[w95,w127,w155,w169,w193,w206,w213],[w95,w127,w158,w169,w193,w206,w213],[w11,w95,w127,w169,w193,w206,w213],[w95,w127,w165,w169,w193,w206,w213],[w3,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w185,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_3 : LevelN true n133_T 8 n133_d8_3 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x8900a031209006,0x1083606221100406,0x280c1b9f0800c20,0x18153f01018042d,0x184f40230180201,0x18341a0d11a8227,0x1a262d034300c42,0x1890060081a4318,0x10a8606a10189001,0xb48842a21088842,0x110904822018842d,0xb68a42221088806,0x5180c4824018842d,0x18902d0310a8e42,0x18900616d245b48,0x1180200008040048,0x4c40010f00400fc,0x2941b008780200,0x40009010040201,0x180200a58280201,0x40f4c030040048,0x780200230040046,0x2010009c3c00,0x1c0c00030000201,0x207008008c01,0x7c001e250008c1e,0xc000f8009800,0x78481e2601c001f,0x1183c07030d83c06,0x1300e06260900c07,0x1040e06230180e4c,0x1c50072381c8241,0x4d00f221981c6645,0x40e460081e8407,0x11c50462301c8c07,0x1148c271411c8e47,0x9c0e46139184e46,0xa04e070389c5028,0x11c5002038285002,0x1c8e28238a08e28,0x6c0e27038a04e28,0xcc40070d8a04028,0x1c5028039146645,0x1c1428010a01407,0x1c4e28145340e02,0x1c4e28240a29c07,0x40200008040e48,0x7802000b89c0200,0x4001b0f0040020,0x40200048080201,0x1200c010053c1401,0x9c0207a80180200,0x78001e001040200,0x201000040200,0x40e01000180006,0x8e1e001180207,0x3e000f8003c47,0x1c002800018001f,0xa03c060f0a03c28,0x900c07140780e06,0x180e281401c0c33,0x1c4e460381c0c28,0x1188c02038088c46,0x1188c07101183607,0x80e02261180e1b,0x1c90462301c144c,0x118020103d448c46,0x9c0e4a1381c8c17,0x48c9807322300e27,0x1c0207a181c6c07,0x1188c46230040e46,0x1308c46261189446,0x1188c07231188c46,0x131184a2601c8c46,0x2348c07250d89427,0xd89836261180e46,0x1188c07039309807,0x11df01b2381ea446,0x6c8e201011c3620,0x11c36470d91c3647,0x11c40470d91c8e47,0x464d31434c461a1b,0x11c95449dcd65d24,0x6c8e1b2386c9447,0x11c8e472391c3647,0x11c8e4a34d50d353,0x28364a2391c944a,0x437550d804921b,0x12c921b0d9243649,0x12e5e0a258081202,0x1249828141328a4b,0x6c36130d808041b,0x6c044901126ac1b,0x8041b01124361b,0x130044b0106c041b,0x8c0402248085002,0x124904b0d924401b,0x6c501b24d5c961b,0x11836280d926b027,0x8c04490106c0559,0xa0921b2492c921b,0x8144b1406c9227,0xa0040a25824044b,0x6c9628141301202,0x1ab406008183619,0x18261b0306c0c01,0x4680d15118183649,0xa00c06030180d25,0x6c041b0d8184e06,0x80d5b0d86c3613,0x6c921b0d86c3649,0x6c361b0306c4623,0x12436281406c0c1b,0x1804230d818361b,0x18401b030284602,0x118501b0309c501b,0x120361b119244649,0x9c50490d8183649,0x189023030a03649,0xa04e06118a04627,0x57036010189c9006,0xc36030086c3603,0x6c06020184c041b,0x6c061b0d926ba1b,0xc14230100c0423,0xc4e280d80c401b,0x12436190d918501b,0x8e2c2325924361b,0xd89003019224c4b,0x6c3603248d85028,0xc06230192c061b,0xc36030d80c061b,0x1244649119240628,0x124901b0d86c061b,0x8c0603258a09228,0xc4e36118a0464b,0x1c36190d9200628,0x6c0e0103d780e01,0x19046072481c8e07,0x5180e3603c9c9807,0x11c36070381c0e07,0x57c8e1b2384c8e02,0x11c8e47239240407,0x6c364c1188c9849,0x6c50280d81c361b,0x8c36070d86c9207,0x6c0e0a118080e02,0x1ec0470d81c9047,0x1244649119248c1b,0x1248c1b1411c9247,0x8c98232606c0e1b,0xa05007038a04607,0x6c93610d8049207,0x8361b0d924021b,0x588361b0d8089213,0x8461b2486c3649,0x6c36490508c0449,0x6c51630d86c9248,0x4c8e490d9043620,0x8c66231986c9247,0x11a8f3c9b4c25033,0x11c3647249185028,0x8c361b2491c8e96,0x6c361b0d86c3623,0x6c921b0d8a0501b,0x11c36490988c9223,0x6c501b2484c8e49,0x8c6623199183628,0xa05046118a04646,0x192e06050281446,0x40d64030040d0e,0x12c0c09010181406,0x1a7a06034c40c0a,0x2640497260186606,0x8040a0300aa697,0x8040201019324f,0x19324b012640c02,0x13c3606010cc044c,0x2896200306c9e20,0x12c9606258240402,0x28964c19a5c9806,0x13c8c06010080c0a,0x80446278280c27,0x89602030289609,0x189606010289609,75]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_4 : List (List Nat) := [[w13,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w189,w193,w206,w213],[w4,w95,w127,w169,w193,w206,w213],[w95,w127,w169,w193,w200,w206,w213],[w95,w127,w169,w193,w206,w213,w223],[w5,w95,w127,w169,w193,w206,w213],[w14,w95,w127,w169,w193,w206,w213],[w38,w127,w158,w169,w193,w206,w213],[w3,w38,w127,w169,w193,w206,w213],[w5,w38,w127,w169,w193,w206,w213],[w109,w127,w144,w169,w193,w206,w213],[w110,w127,w136,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_4 : LevelN true n133_T 8 n133_d8_4 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x281403b28280203,0x80602018280601,0xc400a0d80d3603,0xc140a2586c1420,0xc4e4c2300c0402,0x418140a05118980a,0x8120225c3d389c,0x120060399120144b,0xd384c198cc9848,0x8060201d51389b,0xc900301a6c0603,0x8044b018cc064c,0x27098480180c904b,0x804030512c9833,0x896020512c1202,0x288c031b00c9809,0x40e27039280e46,0x1c8c070081c6607,0x12c0e0a2581c1202,0x1180e070381e9007,0x1180e02251188c02,0x80407231180402,0x89602230080402,0x1183607039180407,0x2896460386c8c20,0x12c9627258240402,0x1189607231180e4a,0x1180e48259180e0a,0x896020101c664b,0x1180402010289609,0x11896070101c8c4b,0x285064050045007,0x80402050a0020a,0x80501b1409d3a02,0x1188c4b0d8a04028,0x12c14282412c1428,0x28140a010080464,0x24044b1411c8e28,0x524964b998289602,0x11c0428260a0504c,0x80402010088e47,0xa0044c0112c0427,0x11c5047010085002,0x12c5028140a08e28,0x11896090112c040a,0xa09846010080402,0x1280c460b9189628,0x1300c644f0184e06,0x40d66030040d29,0x180c06030188c06,0x1188c460381a9a07,0x1188c4c231288c46,0x1188c02231180c4c,0x1c0c46230180406,0x1313e4a2601c8c46,0x183646101183606,0x184e362509c0c46,0x1308c06039188c07,0xd80c02030289802,0x180e4c2601c0c4c,0x1208c462301c4e46,0x1048246039180c46,0x13c96282391c5084,0xc06489512c9e33,0x49046140a08c48,0xa2ce480080c9003,0xc96032391c8e03,0x11806030180c064f,0x806270180c5003,0xa08e280100c9003,0xa050470180c5047,0xc40030d8a05028,0x12c060325880501b,0xc144b278a0504b,0x1208c02258280602,0x1180646019205046,0x1802062409c5046,0x9c0c010309c0d68,0x184e36010180446,0x6c502003080501b,0x181202138d81406,0x1180d690509c6c02,0x1048241241205046,0xcca806140188e06,0x180c06034ac6c06,0xa2a4460309c5006,0x1186c282391c8e47,0x1180c36230188c54,0x11c5047141185028,0xa05028030a08e06,0xa08c061b0d80c28,0x1189028230188c28,0xed4070080c8c48,0x1180646018040e46,0x1188c030100c2602,0x4c40462306c076b,0xed81b231188c03,0x80609011189646,0x1208c03b68288c4b,0x1c8c17231188c07,0x1cc84f0389c0e4a,0x1c90030181e584b,0x1188c032301c0e07,0xc064f0192c064a,0xc8c030380c0603,0xc4e482593c9e4b,0x1c8c46039289003,0x12c9e072580c064b,0x1208c46019180e07,0x6c36a20d8643646,0x6d441b510283619,0x1fd466b35a8d441b,0x9d48a4519fd4684,0x288361b0106c36a2,0x1ac36a20d86d4402,0x6c361b0d86c366b,0x6d441b52290361b,0x944023586d441b,0x6d44a50d86c146b,0x2888ca40da8882a4,0x289081b0d9ad446b,0x2884ea45106c361b,0x28cd6a3359fd481b,0x29148273f9ad486b,0x288821b0da884e84,0x8361b51028361b,0x6c36a20d86c04a2,0x1ac04a2011ac36a2,0x6d44840d86d440a,0x10436a50da92dc1b,0x6d449520a55441b,0xe8823a1d1acd63a,0x2554446522908c41,0x1acd61b0da892a1b,0x6c361b0d86c361b,0x1ac36a20d86d48a4,0x2892a1b510e8d6a2,0x29036a40da882695,0x118d63a358e88c1b,0x11948a4231ad486b,0x1e082a4209e014a4,0x9480223105480a,0x2914aa40da904e78,0x104f00a5206d48a5,0x28827801290c002,0x21108a4231188c0a,0x2912a955209c8241,0x1e0f07f3c148a478,0x2554846522908c7f,0x1fc8ca6231e14895,0x11948a423118f046,0x2912aa44aa912aa4,0x1e0fea4522914895,0x1188ca452118fe78,0x8c84232114846,0x140000800360b,0x160b0f004000b,0x44380b00008380b,0x40160b000341606,0x36000802c1600,0x78001e000003600,0x36000e0002200,0x100010000400006,0x800020000800,0x100004000100004,0x2c3c060e02c3c1c,0x700c1e058781606,0x18221c088700c1c,0x400c10,0x2c0000098000001,0x40000,0xa00010003c00,0x1c004100018000e,0,0x780000000000005,0x14e00020003c00,0x800460004000a8,0]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_5 : List (List Nat) := [[w110,w127,w138,w144,w169,w193,w206,w213],[w10,w110,w127,w144,w169,w193,w206,w213],[w110,w127,w139,w144,w169,w193,w206,w213],[w110,w127,w144,w169,w185,w193,w206,w213],[w13,w110,w127,w144,w169,w193,w206,w213],[w110,w127,w144,w169,w189,w193,w206,w213],[w110,w127,w144,w169,w193,w200,w206,w213],[w14,w110,w127,w144,w169,w193,w206,w213],[w127,w144,w169,w174,w193,w206,w213],[w21,w127,w144,w169,w185,w193,w206,w213],[w13,w21,w127,w144,w169,w193,w206,w213],[w61,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_5 : LevelN true n133_T 8 n133_d8_5 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x1000000000,0x40000058000013,0x3c00000000000,0x18000e00070002a,0x38008200,0x1e000000000,0x3c000f0000000,0x400004002a40002,0x2a40000538008c00,0x4c00000080000a9,0x1600000040000,0x780000000000000,0x15200010003c00,0x46000400004,0x600000000000,0x18000300038002a,0x38001000,0x29c000000000001e,0x400000000152a9,0x1600001040000,0x1000000200,0x90001e000002000,0xc001e0001e00,0x1c0010,0xf0000000,0x8001e000780000,0x2de00538015200,0x10000780004,0x80c11050180a05,0xa85411058180002,0x141c060882c2200,0x18220e030140402,0x95297078452e11,0x80002000080a05,0x2a40800020012e97,0x2a9541e0587816a9,0x4020460100822a9,0x2ac2202548440446,0xc26115482c0003,0x8000b000441c11,0x2c0004020000002,0x2c16110f0503ca9,0x4020460100822a9,0x2a4220a088140a46,0x700a02010140603,0x3c1008088700603,0x27006050280d529c,0x44040254aa552a7,0x4414070281422a9,0x441607000080407,0x1c220b088002646,0x383805010080a0e,0x1180e110801c3811,0x80002028140446,0x2c0800020000400,0x4420ac56078161e,0x440402569194e46,0x3020020804404a9,0x702010030415c06,0x40160600070202a,0x18200b040002608,0x200e06040200c0f,0x402046231180e08,0x100002000080010,0x2bc3c0b0f02c0800,0x402002548088caf,0xc8c10080402046,0x400613081181600,0x8040005800200e,0x1181600020100000,0x118160b08078281e,0x5c15246010440446,0x1c1810081182010,0xa820030181c20b0,0x1c8003018401c10,0x4006462301c1008,0x40204658ac40610,0x18361b0d86c0c10,0x6c16060d830181b,0x6c38020306c3602,0x6c361b0d818381b,0x300c40060308006,0x181406008183606,0x700cb20306c0c01,0x181806030180c06,0x2c360c0602c0c40,0x18381b060700406,0x30180c0306c180c,0x18041c07018180c,0x18180c030383802,0x3c801003040180f,0x70181c030703806,0xf88006060f80c40,0x140c05050182205,0xa80a05060180005,0x141c06028300a00,0x380a05028a80a05,0x145205030141c06,0x14aa55a99552e0f,0x140002000140405,0x1540800020012e97,0x140a05028140a55,0x142005010140a05,0x156a0502ad00a46,0xc3605028300003,0x8000c000141c05,0x140004020000005,0x6c0a05028300a05,0x142005010140a05,0x1540a0a028440a46,0x140a05028140603,0x3c0a08028700603,0xc0a552ad50aa9c,0x14aa555b2700a03,0x2c3cb702ad00a05,0x780405058780405,0x40a0b0f0280a01,0x80a0b0282c1605,0x14160b010141605,0x2c160d0282c160e,0x7820050582c2005,0x2c3c1e010783c02,0x7804050f0080a05,0x83c020f0083c05,0x143c0502878041e,0x283c0e0f0143c02,0x14160508078201e,0x141605058080a05,0x140a0b058400a0b,0x80a02028080a02,0x80402010]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_6 : List (List Nat) := [[w67,w127,w144,w169,w193,w206,w213],[w114,w127,w144,w158,w169,w193,w206,w213],[w54,w116,w127,w144,w169,w193,w206,w213],[w54,w127,w144,w169,w193,w206,w213],[w60,w116,w127,w144,w169,w193,w206,w213],[w60,w127,w144,w169,w193,w206,w213],[w62,w116,w127,w144,w169,w193,w206,w213],[w116,w127,w144,w169,w193,w206,w213,w219],[w66,w116,w127,w144,w169,w193,w206,w213],[w116,w127,w133,w144,w169,w193,w206,w213],[w116,w127,w136,w144,w169,w193,w206,w213],[w116,w127,w139,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_6 : LevelN true n133_T 8 n133_d8_6 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x80406010080406,0x80c0e030040c02,0x181802058180206,0x838020302c0402,0x380406010700406,0x80406080080406,0x180402010080c0e,0x8041c010080402,0x180402010080c1c,0x181406010080402,0x180c1c030080c0a,0x701e061e0180c06,0x380c1c01008040e,0x181e3c1e03c0c0e,0x83806010703802,0x701c0607018041c,0x1800060e28c0c11,0x38380001070380b,0x2c38110e02c0c1c,0x700c1c0e018381c,0x8001b0d9003810,0x70381c0e0443800,0x44380400010001e,0x700a05028703805,0x700ab80e03c383c,0x1c1c088f00a1c,0x1400,0x100004000100000,0x800020000800,0x100004,0xc000d000000001,0x600018000600,0x30000c0003,0x180800000000600,0x800010000c0c03,0x402000b0000200,0x100200060100200,0x4000202004000b,0x1c04008001c04,0x400801000340801,0x200078100200,0xc0003000003400,0x600018000600,0x1000030000c0003,0x800020000800,0x10000d020000801,0x183c240f0fc0800,0x1ee21e038180603,0x1c0c3f0180c7e06,0xc0c030301c7e24,0x603000300603,0xc0000000100800,0xc040301870061e,0xc3c030186c0603,0xc3c030f00c061e,0x343c000182c3c00,0x78060301878061e,0x30180c3c03,0x7800000180c0603,0x34361e0180c3603,0x2c06020182c0603,0xc141e0080c3603,0xc160b0f0043c0b,0x443c0b018083c0b,0xc16030600c1603,0x2c06100f02c060d,0x6c3c030d878201e,0xc361e0182c3c03,0xc060301878061e,0x2c3c030f00c3c03,0x78221e0f04c3c1e,0x403c0d0180c3c11,0x2c3c0b0f02c201e,0x78160d0f00c060b,0xc06110f02c1610,0xc2011088442211,0xc00020180c0610,0xc0004020000003,0xc06000006c061e,0xc063f0180c0602,0xc380301900063c,0x60501870061c,0xc1a1c0000c1c05,0xc06030e00c3803,0x1006030180c0000,0xc1a030e00c3804,0xc8003019003803,0x100060c018400640,0x10000030180c8003,0xc060308020000d,0xc06030180c060f,0x600018000000,0xc80035d0100004,0xc061c019003c03,0xc06030180c0602,0xc00100180c0000,0xc0004020000003,0x7006020186c061e,0xc00000180c0603,0xc80032000c0e03,0xc06400183c0640,0x10000030781c0003,0xc06030180c060d,0xc06bb019000000,0x200000000003,0xd000003200,1,0x161e00000281e,0x400006000280011,0xe00,0x180000,0x3800010000800,0x1000027000180003,0x184e00000003c00,0xfc0c1e,0x340000178000001,0x40000,0x38000f0000a00,0x1c003c000180005,0,0x780000000000006,0x600020003c00,0x700040000f00006,0x38060f0180000,0x1040000008000000,0x200000340000,0x78001e000000000,0xc00078004800,0x1c0010,0x30000000,0x8001e000780000,0xc00018003800,0x40000780004,0x5d8183c06]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_7 : List (List Nat) := [[w2,w116,w127,w144,w169,w193,w206,w213],[w116,w127,w144,w155,w169,w193,w206,w213],[w116,w127,w144,w158,w169,w193,w213],[w11,w116,w127,w144,w169,w193,w213],[w116,w127,w144,w165,w169,w193,w206,w213],[w3,w116,w127,w144,w169,w193,w206,w213],[w116,w127,w144,w169,w185,w193,w213],[w13,w116,w127,w144,w169,w193,w213],[w116,w127,w144,w169,w189,w193,w206,w213],[w4,w116,w127,w144,w169,w193,w206,w213],[w127,w144,w163,w169,w193,w206,w213],[w7,w127,w144,w158,w169,w193,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_7 : LevelN true n133_T 8 n133_d8_7 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x2e00000040000,0xd000000200,0x3c00000000000,0xc001c00008001e,0x20000c00,0x78001e000000000,0xc00078004800,0x1800000001c0008,0x188000000000000,0x28380e0e0fc0c1e,0x70060b028007e1c,0x2c0a03068700029,0x380a1c058140a1c,0x70380508870381c,0x361b07870201c,0x70041e0e00c0003,0xfc080002000381c,0x18381c0e008381c,0x700c1b01870061b,0x5cc801c0e5c8781c,0xf1781c0e070381e,0x70381c1f870381b,0x180c060d8343c3c,0x18281b068180c06,0x301a1e030080c0c,0x1838060d8781806,0xf880065d0f80c1c,0x180c1b0f0783606,0x80c1b0f06c041b,0x797a1c0f0783c1e,0x180c400f2e83c1c,0x183c060f0180c06,0x1000cba030700cbd,0x18381b0306c36bc,0x7174065d0187e1c,0x2f04e1e5e071781e,0xd7a1c5e8703c1b,0x806020180c261b,0x6d781e0186c0603,0xfd7a035e86c061b,0x381c035d00d7403,0x30061e01878061e,0xc3c030f00c181e,0x787c030f00c7c1e,0xc3c030d878061b,0x78061e01878061e,0x783c1e0f00c3c03,0x79741e070797a1e,0x79781e5e079783c,0x1017aba5e8383cbc,0x1c0007202f80e1b,0x30180006030060b,0x2c180c0582c0e03,0x1c804007844220f,0xc001b0d81c2010,0x7880402006c0600,0x6c800400010001e,0xc06060e008041c,0x1003cbc5e0783c06,0x2c00085daec3c40,0x6c1603040f8061b,0x3018007c00,0x83840200000804,0x780c03018183802,0x5c4743a7a820101e,0x2c360c06030260b,0x6c360f088441e0b,0x6c361b07820100f,0x783c1b04020361b,0x101781b202f0781b,0x397ebf200783c40,0x180c06068181c0e,0x180c0d030340c3f,0x80c0203054540d,0x700406010343806,0x2640cbb031000c0d,0x25c0497030fc7e02,0xa8542a010080c02,0x2ec3802010700406,0xfc0c3f030097e02,0x180406030180c06,0x6c0cbb030fc0c1c,0x87e1c0306c542a,0x2ed7e975d8717202,0xa80c2a030fc1a1c,0xc043f0e2e4041c,0x806020180c0402,0x6c063f018fc0603,0x341a1c0d8fc063f,0x381c035d80d7603,0x707e030e00c7e1c,0x7004030e00c3803,0xfc061c018700602,0xd38031f8fc069b,0x2ec060201870069c,0xfc7e3f1f80d7e03,0xfc7ebb0e008041c,0x271761c0100838bb,0x838021f87176bf,0x1c380a0383838b9,0x380e00088140a1c,0xc1a1c000b83803,0x702a1c0e0141c07,0x400e1c0e0380a1c,0x600231180e1c,0x10001c0e0700403,0x70381b0f0700800,0xc0c1c0e03838b9,0x70381c010700c03,0x14381c200707e1c,0xc0a29018702000,0xc0600068003810,0x783800020100000,0xc06060e070361c,0x2838080e0083806,0x142205028707e1c,0x20381c0e014381c,0x7038021f89c1e1c,0x707e1c0e2e8381c,0x6c3c400e070381c,0x78161e0f06c3c1e,0x2c3c0b0f06c3c02,0x78221e0f06c3c1e,0x403c1b0f0383c11,0x78141e00878201e,0x78261e0f02c3c01,0x78221e08878161e,0x403c100f0583c0e,0x83c0b0582c161e,0x78160b08878160b,0x2c160c0f02c160e,0x2c201e0582c201e,0x7816110f02c3c0b,0x403c0b0f02c160e,0x44221108878160b,0x402010088442211,0x783c1e0d8343c10,0x303c1e0d858361e,0x383cc00f078181e,0x787c3c0f3047c1e,0x6c3c1e0d8783c1b,0x783c1e013083c02,0x3043c0e0f3003c1e,0x79841e0d878361e,0x383cc00f0783c1e,0x381cc21e079821e,0x3081cc0613001cc2,0x79841e6130584c1,0x383c1b6109c3cc2,0x30182c0]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_8 : List (List Nat) := [[w3,w7,w127,w144,w169,w193,w206,w213],[w7,w127,w144,w169,w185,w193,w213],[w127,w144,w180,w193,w206,w213],[w59,w127,w144,w169,w193,w206,w213],[w59,w127,w144,w193,w206,w213],[w65,w127,w144,w169,w193,w206,w213],[w3,w122,w127,w144,w169,w193,w206],[w127,w142,w144,w169,w193,w206,w213],[w127,w144,w167,w169,w193,w206,w213],[w127,w144,w169,w193,w202,w206,w213],[w1,w127,w138,w144,w169,w193,w206,w213],[w1,w10,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_8 : LevelN true n133_T 8 n133_d8_8 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 256 8 [0x8083e08080b0008,0x303000e00080b,0x2081b0800040400,0x808080303080e08,0x8084d083a081b08,0x11080b0b08080c0c,0x808080808080f08,0x81b08081b1b1b1b,0x81b08c23d3d081e,0xe083c081e080808,0x7b0e0e0e0e0e0d0e,0xe0202020e0e0e0e,0xe0e0e0e02020202,0x97027b7b02997b0e,0x20e02020e029702,0x3c02c30202020202,0xe0e0e7b7b7b7b02,0x3c3cc30e02020e0e,0xe0e2a0e0e0e0ec3,0x3c3cc30e2a02020e,0xe0e0e0e0e0e0ec3,0x1313020e0e2a020e,0x460c0c1446131346,0x463c46130fc4460f,0xc0c14140f0c0c0f,0x3c190fc4c40f1414,0x140f0f0c0c0f193c,0x3c0c14140c14140c,0xc140c0c140c0c14,0xcc40c0f3c0f3c0f,0xb1e0f0c0c0fc40f,0x11e1b1e0b1e021e,0xb1e011e0b1e3e1e,0x1e0b0b021e0b0b0b,0x1e0b0b0e1e0b0b11,0x1e0b0b101e0b0b3e,0x1e1e1b1e1e1b1e10,0x1e0b1e1b1e1b1e0b,0x1e1b1e1b1e111e11,0x1e3e1e0b1e101e10,0x1e111e111e0b1e3e,0xb101e101ec51e3c,0xb111e0b0b111e0b,0xb3e1e0b0b3e1e0b,0x11101e0b0b101e0b,0x1011111111111111,0xb1b0b1b0b101010,0xb110b110b3e0b3e,0x17100b100b3e0b3e,0x11110f1b17171b96,0x10100f1b3c1b960f,0x3c3c170f11110f0f,0xf110f0f10100f17,0x10100f1110110f11,0xd0206024610060f,0x60d063c0601063c,0xd0c060c3e0b0601,0x1c0206021c0e060b,0x104002060f0f060e,0x274627060f0f1006,0x461c463e46270627,0x63c0d460d061c3c,0x27063e060f46460f,0x60606061c063c06,0x1c3c3e1c0f063c06,0xf3e3e0f060d3e06,0xf1c0f1c061c1c06,0x1b1b0f0f06400f06,0x1e1e02c7021b1e3e,0xc8c70f0fc71ec71b,0x1bc71bc7c802c702,0x1e1e1e1e1e10101e,0x1b1e0c1e140c3e1e,0x3e1e3e1e0f1ec81e,0x1e1e1e1b1e1e1b1e,0xf1ec81e1b1e1e1b,0x1e1e1e1e1b1e1b1e,0x411e3c1e0f1ec81e,0x1bc70f1ec71e0fc7,0xc80fc80f3e1ec71e,0x100460002000100,0x1e00004600000100,0x1f001f001f001e00,0x100070010000600,0x401000c04010001,0x40100020401000b,0x401000e0401000e,0x40100100401000d,0x1004000401000f,0x4000400040004,0x101e100401001004,0x101e0706101e061e,0x10100706c9240607,0x1e1b1e0706100607,0x1e021e0b1e1e1b1e,0xc1e1e0b1e0b1e0c,0x1e1b1e111e111e1e,0x1e011e101e101e1b,0x1e1e1e0b1e011e0c,0x1e411e111e111e1e,0xb0b1e101e101e41,0x111e0b0b021e0b0b,0xc1e0b0b0c1e0b0b,0x101e0b0b101e0b0b,0x1e0b1e0b1e0b1e0b,0x11111e0b0b101e0b,0x1010111111111111,0x646464646061010,0x1c46461c100c0c10,0x206460802080f06,0x840064608084606,0xca0610060c064008,0x1060a0601061c06,0x806060606064606,0xb061c100c1c4006,0x10060c060b080c08,0x1008081006100808,0x2060e1c021c0e06,0x401c081c061c1c06,0x610080f06101006,0x10061008060e0802,0x10000000008,0x1000010000046,0x1e001e00000000,0x6000e001c002a,31,0x1e000000070000,0x4000f0002001e,0x1e000008000f0008,0x10000ccccc9c91e,0x100000460000,1,0xe002a001e001e,0x300060003,0x1e001e00000000,0x80004000f0002,0x7000000000008,0x8083c081e080000,0xcd]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_9 : List (List Nat) := [[w1,w127,w144,w165,w169,w193,w206],[w127,w132,w144,w169,w193,w206,w213],[w127,w133,w139,w169,w193,w206,w213],[w127,w144,w169,w172,w206,w213],[w127,w144,w169,w173,w193,w206,w213],[w107,w127,w144,w169,w193,w206,w213],[w107,w144,w169,w193,w206,w213],[w127,w136,w144,w158,w169,w193,w206,w213],[w104,w127,w144,w169,w193,w206,w213],[w3,w127,w138,w144,w169,w193,w206,w213],[w121,w127,w144,w169,w193,w206,w213],[w120,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_9 : LevelN true n133_T 8 n133_d8_9 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x783c1e0f03c201e,0x78201e0f0402010,0x78201e670783c10,0x783c1b0f0403c10,0x33c3c02080783c1b,0x3383c1e0f0783c02,0x78361e0d8781e1e,0x783c1e0f33c3c10,0x78781e078799c1e,0x99ccf080419e41,0x419e1067b3804cf,0x33c3ccf0f33c3ccf,0x400ce07b381e1e,0x2000d8000400,0x7800000d8000001,0x3800088003c00,0x1c001000018001f,0x16010f0040200,0x443801000083801,0x400e01000340206,0x3c000801c0200,0x18001c00004001e,0x700e00038000c00,0x18161e03070161e,0x7038060382c3c07,0x400c070e0440e06,0x9c0000008000e06,0x4e00000040000,0x1a0000f0003c00,0x4000060007c00d1,0x500201000000e00,0x40021e008000200,0xc00008000200,0x400100081c0006,0x20010f0000207,0x40001000043c01,0x400207030000c00,0x3483c060f3483cd2,0x3400c07690780e06,0x180e106801c0cd1,0x2814130081c0c10,0x38280c06050020a,0x4c1c0e09838140a,0x4180107830180f,0x38020e008280214,0x381e01060041401,0x301c0c0a030280c,0x381c0e06030180c,0x301e0f060301c0e,0x4d46a3098181c0c,0x340c14060302806,0x70040609834040d,0x341a0d03071a6d3,0x18800c061000c13,0x380c01030500c0c,0x194606068180206,0x180206030040c1c,0x301606200181806,0x30380c0302c1a0c,0x181a0c060183814,0x380c0c06030180c,0x181c1c01018041c,0x18200c078180201,0x18381c0303c8010,0x307c0620070181c,0x160b000f88006,0x6c001b00024021b,0x83c0100004000c,0x441c00058781800,0x34000e0d8080002,0x361b070001c1b,0x3c361000040200f,0x36007c0283600,0x2c001b00028141b,0x161e0d800361e,0x6c361100044220a,0x6c34000d86c3400,0x4000100809c001b,0x6c001b02000361b,0x100004000100004,0x100004138000800,0x78161e05878160a,0x283c0b0f02c3c0b,0x442011050441411,0x6df00a138402027,0x2c361b0586c4020,0x68361a0d844220a,0x80161b080404e1b,0x44220a058804020,0x5c140a05028140a,0x2c220b050282010,0x401620058801611,0x28220a08828200b,0x5c20100b8442011,0x14606033543606,0x180c1e030180002,0x5e06030040c00,0x180c0b030180206,0x18160b030182811,0x400c06030180c1c,0x180c00030008006,0x700c11030180c1c,0x187806030180a06,0x447806030180a07,0x24000e070001c06,0x80400050001201,0x181e058000200,0x2404010002c3c0c,0x281c0a070080002,0x2741c00070381a00,0x4000104e83c000d,0x1400048001e0f,0x643c0000028140a,0x24040e000783200,0x400070280400,0x100002000080002,0x80002020000800,0x100004000100004,0x24041e050380800,0x781e1e07078321e,0x38040e010383c41,0x38780e078081c02,0x400080007c3e00,0xf81641040f8343e,0x1c000a050000200,0x380c1c150a83807,0x13436f50f0780c0e,0x783c7e0c905f21b,0x3c160c0602c1008,0x201e3a1d03c2211,0xf07408040e81e08,0x1c3c1e03900803c,0x140000e07000743a,0x341400050001201,0x1803058000200,0x8060e0002c060c,0xc1a000700c0400,0x3c000201804000e,0x1e03080002003,0x28140a000280050,0xc32000c80c0000,0x380600018000600,0x82030000c1c00,0x800020000641,0x816000100004,0x380800020001404,0x18060303078541e,0xc06060f1043c3c,0xc0c2a070a81c06,0x5d00001008000606,0x28141a000080001,0x1803058000200,0x8060e0002c060c,0xc1a000700c0400,0x3c000201838000e,0x1e03080002003,0x3400003e80251,0xc00030000c0001,0x38000e018000600,0x1000030000c0003,0x800020000800,0x100016020000816,0x583c2a0f0380800,0x7aea1e1e0780603,0x381c3f0180c7e0e,0xc78031e0a81c2a]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_10 : List (List Nat) := [[w127,w144,w162,w169,w193,w206,w213],[w3,w10,w127,w144,w169,w193,w206,w213],[w99,w127,w144,w169,w193,w206,w213],[w39,w127,w144,w169,w193,w206,w213],[w45,w127,w144,w169,w193,w206,w213],[w50,w127,w144,w169,w193,w206,w213],[w127,w139,w144,w158,w169,w193,w206,w213],[w125,w127,w144,w169,w193,w206,w213],[w96,w127,w144,w169,w193,w206,w213],[w24,w127,w144,w169,w193,w206,w213],[w34,w127,w144,w169,w193,w206,w213],[w127,w144,w169,w193,w206,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_10 : LevelN true n133_T 8 n133_d8_10 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x783c1b0f078361e,0x2c3c1b0f0083c0b,0x78161e0f06c3c1e,0x6c3c0e0f0443c11,0x78021e08078201e,0x43c0b0f0043c0c,0x78221e0f0043c1e,0x403ca30f0383c11,0x2c160100878201e,0x2c221e0582c041e,0x303c0b058383c0b,0x78160b08078160b,0x78160b088781610,0x2c3c0b058383c0b,0x44221e0582c201e,0x402211088442211,0x200200040402010,0x100b040207c08,0x2800000180c0001,0x2054080381c0008,0x2010060180c0c0e,0x208208ba8203608,0x2c1608040301808,0x201008078202208,0xf81008040401008,0x20101e4406482fb,0x20103d1e8207408,0x103c038781007,0x1201220001a0d,0x20007028000a,0x2c3c0c000303c0b,0x280400010281c00,0x38000224004000e,0x2041078001a0d,0x2800440003c2e10,0x780000050281400,0x14000f0640019,0x341a0024034000a,0x800210008200,0x100004000100004,0x80002120000a,0x781a1e050781404,0x343c410f0643c48,0x28140a05034140a,0x4020024034900d,0x1180002000048c00,0x78160000800140a,0x38000b0f030000c,0x1c0f01000041f,0x1183e0e000383e0d,0x3c20000107c1e00,0xfc00918000f,0x78001e000040046,0x3e00078003e00,0x3c1e000f83c001f,0x8204000104e00,0x100004000100004,0x3c0846001180800,0x78781e13879ae1e,0x3c780f0f1183c0f,0x1181e0f0783c1e3c,0x78041e058781e46,0x303c010f06c3c0b,0x4021e00878161e,0x78160b01078160b,0x2c160e0f02c1611,0x2c201e0582c7c1e,0x783c1b0f0403c0b,0x783c1b0f0783c1b,0x6c3c110f0443c0b,0x78201e08078361e,0x443c1e008783c01,0x78741e1e078221e,0x2c3c0b058403c10,0x78161e0582c221e,0x403c0b0f02c163e,0x442211088442211,0x340c10080402011,0x18780d010180446,0x40c0d030380c01,0x341806060f81606,0x80c020e0380c0b,0x3c0c01008181c1c,0x181e0f080182040,0x11ade06209488cfd,0x18383c230708c3e,0x3c8c46078181a46,0x187806290187c06,0x180206030040c1c,0xf07c1c078187806,0xf81e06068f80c1c,0x700c1c0e0181e3e,0x18800f0303c380f,0x180c270d8181e0f,0x780c060007c0027,0x180c01030000c06,0x2c0c06008180041,0x2c0c060a0400c06,0x180c1c030440c0b,0xc00080180c06,0x180c10033480c06,0x181e06120182006,0x183c07030400c06,0x2006080400c06,0x1201138002010,0x20007918000a,0x2c3c0c000303c0b,0x280400010281c00,0x38000e13834000e,0x2007078001a27,0x280027000080e01,0x780000050281400,0x8c000f030000c,0x400046001180046,0x800038400010,0x100004000100004,0x100004230000800,0x78201e080782046,0x280e100f01c3c10,0x1c201003828140a,0x3c1e00038402007,0x8c00048048c00,0x781600008002046,0x38000b0f030000c,0x1c0f010000446,0x1188c0e000388c0d,0x3c2000011180200,0x118004600118000f,0x8c1e00000140a,0x3c0046078003c3e,0x1188c0023068000f,0x1e0f001181e00,0x10000a020000827,0x800020000800,0x781e04230008c04,0x3c3c3c0f09c3c0a,0xf01e3c078788c1e,0x1188c0f0783c1e0f,0x2000582c000f,0x2c000100028001b,0x161e06000041e,0x381c0200008040c,0x6c1c00070381a00,0x4000100803c001b,0x2ac0a0d8001e0f,0x7816000d8003600,0x40e0002c3c00,0x400010001c02,0x100004000080002,0x800020000800,0x781604000100004,0x2c3c0b0f02c3c0b,0x81c0207078161e,0x40200f01040040e,0x80c02070340c0e,0x181c06008181c0e,0x301c0b030040c0d,0x7018060582c1806,0x2c0c0e0e0080c02,0x400c100803c0c0b,0x28141bab8181c0e,0x44380b0d86c1606,0x3c0c0e070183811,0x2c0cda0303c2010,0x180c060e0182206,0x44380f030400c06,0x2c160e05818380b,0x40780b1e0401606,0x700c0e0e0701c06,0x380c10030443811,0x2c360a0506eb00a,0x3822110702c180c,0x40200f0d8381d72,0x441c0b06030160f,0x3c140e070281c11,0x4416110583c2010,0x2c200b0602c180b,0x36c220e088281c10,0x3db61108044140e,0x382010]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_11 : List (List Nat) := [[w35,w127,w144,w169,w193,w206],[w127,w144,w169,w171,w193,w206,w213],[w23,w127,w144,w169,w193,w206,w213],[w26,w127,w144,w158,w169,w193,w206,w213],[w26,w127,w144,w169,w193,w206,w213],[w127,w144,w158,w193,w206,w213,w222],[w3,w127,w144,w158,w193,w206,w213],[w127,w144,w158,w169,w189,w193,w206,w213],[w127,w144,w158,w169,w193,w200,w213],[w14,w127,w144,w158,w169,w193,w213],[w127,w144,w169,w188,w206,w213],[w119,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_11 : LevelN true n133_T 8 n133_d8_11 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x3c200f0803c200f,0x3701610170401610,0x38200f08044220e,0x6c140a0dd641410,0x44220e0586c360b,0xf8161b0703ae60e,0x281c1108838163e,0x441611058281c0e,0x38220e1f02c1c0b,0x18140a0504c0c11,0x442206088442211,0x443802030382202,0x381c0e068183811,0x440c0f060301e06,0x181c06008182206,0x700c11030440c01,0x181806030180c06,0x2c22110882c0c0f,0x442211088700406,0x440c11088440c1c,0x182211088f02211,0x44380203008380b,0x402211030302206,0x702206070442206,0x4438110e018221c,0x1c0e030301e06,0x360000800160b,0x83c0b00004000a,0x441c00058781800,0x30000e0d8080002,0x361b07000041b,0x3c361000040200f,0x6c0000adbfc3600,0x78001e058003600,0x34001b00044000b,0x20000d86c001b,0x10000400010001b,0x800020000800,0x78161e058100004,0x2c3c0b0f02c3c0b,0x444e115b0441a1e,0x196c10080342210,0x180c060306c0c1b,0x440c0b0302c0c0a,0x180c06030183806,0x7c001b030400c10,0x40c000f0180c00,0x181606058180c06,0x440c110302c0c06,0x780e06080180c06,0x400c0b080180c06,0x200010000200,0x780200008040176,0x4000b0f004000c,0x1c01008000401,0x340c01000380c01,0x1c02000801c0200,0x320000004000f,0x22000f0003c00,0x4000060007c001f,0x78001e008000e00,0x4000100004000b,0xe00068180006,0x780c1e058781607,0x180e0b0f01c0c0b,0x1c2011038194611,0x6c4e27038182006,0x408c100586c4edd,0x1003611088f0200b,0x202040138201027,0x2c2008040402008,0xf022111e02c2010,0x201010200201040,0x402008040402010,0x401e1105844200b,0x4010080802c1810,0x201040080402010,0x442208088202011,0x202011040202010,0x401010040201010,0x58200e040202008,0x2c100b0402c1608,0x2c1608058201608,0x20160b058202c0b,0x3816080402c100b,0x401608058201608,0x2c361b0d86c361b,0x44220b0582c360b,0x6c10080d9002211,0x4020080406c2040,0x4422110582c160b,0x202040040208011,0x2c160b0582c2008,0x20160b0602c1611,0x2022100582c100b,0x202208040442208,0x28c4e10040201010,0x9c361c0e09c041c,0x700e0a03838381c,0x18221c0e0194606,0x700c2e0e0701607,0x7038050701c380b,0x140a0e028703815,0x70221c038702007,0x2b0381c058701614,0x702210028703805,0x4438060e0700c1c,0x70381c08870381c,0x184e276f09c0c10,0x4020af030402006,0xf80c1c6fb7c38af,0x4020100309dc0de,0x400c06030180c10,0x1838066f8195e06,0x400c10030180c06,0x700c1c0304020af,0x400c141f0400c06,0x182010080182006,0x715edf0e0402010,0x1820af1f0402006,0x4020af080415e10,0x71be1c030703806,0x3847c0e080f820df,0xf81c3e0709dc00e,0x407c10588401810,0x3881c10588402014,0x407c101f039c43e,0x2c5c22713b844e27,0x2c4201058ac42010,0x40201007389c40e,0x4162b1080416210,0x401ce2710396210,0x2c42010588402010,0x2c4201058b8962e2,0x2c5c4b1712c42010,0x3882010082c42010,0x28140a09829c410,0xa81c1406030280a,0x3c2c0e070581c2a,0x50180c0a03c180c,0x381c0a070a8540e,0x301c0f060301e0a,0x30180e06050182a,0x381c0e07030180c,0x30180f15030180e,0x2000582c000e,0x2c000100028001b,0x1603060000403,0x38060200008060e,0xc18000700c1a00,0x4000100183c0002,0x2ba1a0d8001e03,0xc16000d8003600,0xc00030002c0600,0x60e000380600,0x1000040000c0003,0x800020000800,0x781604000100004,0x2c3c030182c3c0b,0x44060307078161e,0x40063c08840220e,3]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_12 : List (List Nat) := [[w11,w127,w144,w169,w193,w200,w213],[w3,w31,w127,w144,w193,w206,w213],[w22,w127,w144,w169,w193,w206,w213],[w32,w127,w144,w169,w193,w206,w213],[w127,w143,w169,w193,w206,w213],[w52,w127,w169,w193,w206,w213],[w127,w144,w169,w192,w206,w213],[w127,w144,w169,w193,w205,w206,w213],[w127,w144,w169,w193,w205,w213],[w15,w127,w144,w169,w193,w213],[w124,w127,w144,w169,w193,w206,w213],[w127,w141,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_12 : LevelN true n133_T 8 n133_d8_12 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x202008080202008,0x21be08080415e10,0x4010080604010df,0x9dbc27138202008,0x395e10082bdbc27,0x20103e71839bedf,0x2bc200804041c627,0x39bedf072bc2010,0x2010107182010e3,0x215edf57b7d5e10,0x2010af080401010,0x2020df040201c10,0x30181007021be08,0x30100c04030100c,0x202208088201808,0x301008060201c08,0x30180c0d830180c,0x44180c06030180c,0x30160b0583c1811,0x4c260c06020100c,0x44223c0d84dca1b,0xf8184004020801b,0x44223c060301008,0x20184004020803c,0x302208041001808,0x201008040441008,0x6c00010002c1600,0x781600008001800,0x30000b0f0300002,0x1c0c010000411,0x6c180c00038180c,0x302000010401800,0x15f0b86c000c,0x3c0b0006c001b,0x1e0008800161e,0x200c0006c001b,0x80002000180c,0x100004000100004,0x2c3c0b020000800,0x78161e05878161e,0x30220f0883c3c0b,0x302010060442011,0x300406010301806,0x300c3c030040c3c,0x18180c058180206,0x8380c0302c160c,0x2c1606070700406,0x302006080401806,0x182ee60dd800c0c,0x44221c05830180b,0x4018060686c0c1c,0x181606060181810,0x180c06030700c11,0x2c221c060182006,0x18160b0602c0c1c,0x18200c05830200b,0x4438110e018381c,0x4180c030401806,0x302001099048213,0x4c4ee77384c200c,0xf820101f09c2627,0x5ce01080041801,0x400241009040241,0x401810060407c01,0x40201008030200c,0x40203e738b9ce2e,0x28143e080407c3e,0x30181009828140a,0x28140a050281410,0x407c10080f8140a,0x28140a05040180c,0x40203e1384c4e13,0x30200c08030203e,0x282010080401810,0xf820101f028140a,0x28260a1f040203e,0x40180c08028140a,0x381c1307028140e,0x30200f080401e27,0x281c0a05038200c,0x3c2010078281c0e,0x401810060401810,0x381c1008040200c,0x3c200a080381c0e,0x4c0c0e080401e0a,0x3018100304c8241,0x340c1c743a03810,0x180406098200408,0x340c130409c100d,0x181806200201040,0x40c1c033a00c10,0x181a06008181406,0x340c19031040c0d,0x40181c200181006,0x2c100c0402c0c1c,0x201808080181806,0x401008080300c10,0x181c1c010701c06,0xb838e80e0340c02,0x18801c040701a06,0x182008078182010,0x40103e03038100b,0x10426131f0202006,0x40180c0809c2641,0x4c4e0d13ba1d013,0x30203e080407c0d,0x3482e874064200c,0xf820101f0343241,0x401810060401810,0x3a01a1008040200c,0xf87c10080f81a2e,0x581c16070f82010,0x5018100b0382c0e,0x381c0e07058200c,0x10426131f040200e,0x40180c0809c2641,0x40203e070a8540e,0xa81c1006030203e,0x407c10080f81c2a,0x40201008030200c,0x2c160015040200e,0x7c000d8000200,0x41b0f02c0001,0x3800170586c3c0c,0x1c1b010000411,0x6c360e00038363e,0x6c2000080401e00,0x1628086c0002,0x6c3c0b0006c001b,0x22000586c3c00,0x40001b0006c001b,0x8000d8400010,0x100004000100004,0x2c0800020000800,0x78161e05878161e,0xa422290f02c3c0b,0x408c11080448c11,0x400008008c10,0x1000040041,0x3c000f0000041,0x18001f0007c0011,0x40200038002000,0x780200060780200,0x4000200804000b,0x1c06008001c01,0x400e01000340c01,0x7802000781c0200,0x400010002c3c00,0x400e00030000c00,0x78161e0581c0200,0x2c3c070302c3c06,0x440e061d0440c07,0xe06080180e10]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_13 : List (List Nat) := [[w127,w144,w169,w193,w201,w206,w213],[w127,w144,w160,w169,w193,w206,w213],[w17,w127,w144,w169,w193,w206,w213],[w20,w127,w144,w169,w193,w206,w213],[w118,w127,w144,w169,w193,w206,w213],[w127,w144,w161,w169,w193,w206,w213],[w9,w127,w144,w169,w193,w206,w213],[w12,w127,w144,w169,w193,w206,w213],[w126,w127,w144,w169,w193,w206,w213],[w127,w144,w168,w169,w193,w206,w213],[w123,w127,w144,w169,w193,w206,w213],[w127,w140,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_13 : LevelN true n133_T 8 n133_d8_13 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x2c0d6e2086ec606,0x7022110e02c180c,0x1aee08010207c06,0x208006040200c02,0x181606060188008,0x280c01030700c11,0x180c061f0180206,0x443840030200c06,0x20180805818380b,0x20100b030300c0b,0x1820080402c0c0b,0x80c0e0e008380e,0x70101c030703806,0x201e060582c0c11,0x200c0e040400c10,0x1184e06040400c10,0x82010030184e27,0x402010010187810,0x340c1c1e1183810,0x402010030f01a46,0x40c3c030040c10,0x182006080182006,0x180c06030700c3c,0x401606080182006,0x400c0b080400c10,0x181c1c01018041c,0x182010058181810,0x7020100e0402010,0x402006080402006,0x700c10080402010,0x18201c080700c1c,0x380010080182010,0xa8000a00004000e,0x181e058000200,0x8040e0002c3c0c,0x80400070380400,0xa8002a150380002,0x1e2a08000202a,0x780000050000099,0x80002070003c00,0xa80400010a8000e,0x800010000400,0x100004000100004,0x380800020000800,0x78541e150083c0a,0x383ce90f03c3c0e,0x81c02070081c02,0x14160b070a81c2a,0x4161b0282c1602,0x1402050582c1405,0x14040505814160b,0x300a0b058440a0b,0x14160b15014160b,0x6c36100282c1610,0x140a0b0d86c361b,0x6c5405088440a0b,0x402010150a81c0e,0x440a0b028141610,0x40540e070a80a11,0x140a0b028402010,0x1416050582c2205,0x440a0505814162a,0x402205088142205,0x1c0e000402010,0x4000a000280001,0xc18000600c1600,0x8000201838000b,0x1c03068001c03,0x40060f000080602,0x136000780c2000,0xc0003000001400,0x1c030000c1c00,0xc0003070001c03,0x800020000600,0x100004000100004,0x83c0e020000800,0x781e1e0180c2c1e,0x380403018383cbf,0xc7803078081c02,0x2c361b0d86c361b,0x2c161b028080a0b,0x14161b02814160b,0x381c1b0d8142211,0x2c201008040361b,0x2c1601028280a01,0x14160b028280a0b,0x281c0e050142211,0x2c1605080402010,0x141605010141605,0x2c160e0282c1611,0x2c20050582c1805,0x140a0b028400a0b,0x2c160e0282c2205,0x14160b080141605,0x142211028441405,0x402011088142210,0x4000f078002010,0x200050008c00,0x2c3c0c000303c0b,0x3c0400011181c00,0x38000204040000e,0x408070008c08,0x460003c1010,0x3c000f0000046,0x34000f078008c0f,0x201e00231180008,0x1000040003c1e00,0x800020000800,0x781e04000100004,0x9c1008138343cec,0x201e1e040201e1e,0x201e080403c1a08,0x8160b040201008,0x2c02080d82c1608,0x2c16010582c103e,0x2c10020582c100b,0x20180805820220b,0x40100b040f8100b,0x6c361b080201608,0x2c360b0586c361b,0x6c221108844160b,0x4010080806c1008,0x4422110582c160b,0x20200d040201a11,0x2c160b0582c2008,0xf816080402c1611,0x44200b04020160b,0x441008088441008,0x402000040201008,0x1400050000200,0x30000c0182c0001,0x403070001603,0x38060d000380602,0xc1e000100c1c00,0x9c0002018400010,0x6000009c0000,0xc00030000c0003,0x40060001838000e,0x1000040000c2000,0x800020000800,0x782004000100004,0x403c03018403c10,0x38060307078201e,0x40064015040200e,0x6c361b0d86c3603,0x2c180b0102c160b,0x44220b0582c160b,0x40800e071002211,0x301601058402010,0x2c160b0582c020b,0x38801108844220b,0x2c201008040800e,0x2c040b0582c160b,0x30160b05844160b,0x2c160b0602c160b,0x2c16100582c1610,0x2c160c0582c160b,0x2c160b0802c160b,0x442211088442211,0x402010080402011,0x280001000402000,0x781600008007800,0x38000b0f030000c,0x1c3c01000043c,0x341a0e000088c0f,0x1182000080401e00,0x4e000009c0002,0x8c000f0003c00,0x348c00230340046,0x8c10000402000,0x100004000100004,0x800020000800,0x78201e080782004,0x343c100f0403c10,0x118201023034783c,0x200230402046,0x40001001040002,0x3c00001040000,0x7c001f0007c001e,0xe00080000c00,0x181e008000201,0x802010002c3c01,0x180200070040200,0x4000d03004000e,0x1e07008002007,0x400100f0003c01,0x180006008000200,0x1c02000801c000d,0x403c060f0403c10,0x900c07080780e06,0x180e100801c0c3c,0x1c0c10]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8_14 : List (List Nat) := [[w127,w144,w166,w169,w193,w206,w213],[w127,w144,w169,w190,w206,w213],[w117,w127,w144,w169,w193,w206,w213],[w127,w144,w170,w193,w206,w213],[w127,w144,w159,w169,w193,w206,w213],[w127,w144,w159,w193,w206,w213],[w127,w144,w169,w186,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l8_14 : LevelN true n133_T 8 n133_d8_14 :=
  levelStep_fast (nl := 139) (nx := n133_x7) (hintWords 512 7 [0x2c361b0d86c361b,0x2c160c05808160b,0x4422110582c160b,0x40201b0d86c3611,0x2c180b0082c2010,0x2c160b0582c1601,0xf0780d088442211,0x2c161008040200d,0x2c16020582c160b,0x2c180b0582c220b,0x40160b05830160b,0x2c160b0802c160b,0x30160b0582c160b,0x44160b05840160b,0x442211088442211,0x282010080402010,0x30200a050281569,0x341c0a05038200c,0x3c2010078341c0e,0x28140e080301810,0x401e0d070381a0e,0x401810060401e10,0x40201008030200c,0x40200e070381c0e,0x38000e080401e0f,0x28004600004000e,0x1803058000200,0x8060e0002c060c,0xc1a000700c0400,0x3c000201840000e,0x1e03080000403,0x8c00005ac2e46,0xc00030000c0046,0x38000e018000600,0x3c06000183c0003,0x800020000800,0x100004000100004,0x583c2a0f0380800,0x781e1e0b00c0627,0x381c03018383c46,0xc8c03078a81c2a,0x508c13099182613,0x38542a07118180c,0x30180f230381c16,0xa81c1406030280f,0x3c2c0e070581c2a,0x30540c0703c180c,0x301814070302814,0x381c0e07030180c,0x30180f15030180e,0x6c361b0d86c360e,0x2c360b0102c160b,0x6c161b0582c160b,0x6c221108844160b,0x4020100806c1c0e,0x2c020b1f02c020b,0xf8163e0582c160b,0x58221108844160b,0x402010080581c0e,0x8160b0582c160b,0x2c160b0882c160b,0x2c160c0582c160e,0x2c200b0582c200b,0x44160b05844160b,0x2c160b0702c160b,0x2c16100582c163e,0x44221108844200b,0x402010080442211,0x2c36170b86ed817,0x3822110702c361b,0x40200f0d8381c16,0x441c0b1f0f8160f,0x3c2c0e070581c11,0x4416110583c2010,0x2c200b1f02c1c0b,0x441c11070441c10,0x281c100803c2210,0x11ae046050288d6d,0x581c2a150388c3e,0x3c8c46079181c0e,0xa8540e050f87c0a,0x281e0a07038140e,0x581c2a150381e0a,0x3c7c3e078f81c0e,0x38540e070381c0e,0xe1e0381e2a]) n133_cfg n133_l7 n133_len7 rfl (by decide +kernel)
def n133_d8 : List (List Nat) := (((n133_d8_0 ++ (n133_d8_1 ++ n133_d8_2)) ++ ((n133_d8_3 ++ n133_d8_4) ++ (n133_d8_5 ++ n133_d8_6))) ++ (((n133_d8_7 ++ n133_d8_8) ++ (n133_d8_9 ++ n133_d8_10)) ++ ((n133_d8_11 ++ n133_d8_12) ++ (n133_d8_13 ++ n133_d8_14))))
theorem n133_l8 : LevelN true n133_T 8 n133_d8 := (LevelN_append (LevelN_append (LevelN_append n133_l8_0 (LevelN_append n133_l8_1 n133_l8_2)) (LevelN_append (LevelN_append n133_l8_3 n133_l8_4) (LevelN_append n133_l8_5 n133_l8_6))) (LevelN_append (LevelN_append (LevelN_append n133_l8_7 n133_l8_8) (LevelN_append n133_l8_9 n133_l8_10)) (LevelN_append (LevelN_append n133_l8_11 n133_l8_12) (LevelN_append n133_l8_13 n133_l8_14))))
def n133_x8 := toC16 n133_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len8 : 175 = n133_d8.length := by decide +kernel
def n133_d9_0 : List (List Nat) := [[w95,w127,w144,w169,w193,w206,w213],[w95,w127,w169,w193,w206,w213],[w38,w127,w144,w169,w193,w206,w213],[w38,w127,w169,w193,w206,w213],[w110,w127,w144,w169,w193,w206,w213],[w21,w127,w144,w169,w193,w206,w213],[w114,w127,w144,w169,w193,w206,w213],[w116,w127,w144,w169,w193,w206,w213],[w7,w127,w144,w169,w193,w206,w213],[w122,w127,w144,w169,w193,w206,w213],[w1,w127,w144,w169,w193,w206,w213],[w127,w133,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l9_0 : LevelN true n133_T 9 n133_d9_0 :=
  levelStep_fast (nl := 175) (nx := n133_x8) (hintWords 512 7 [0x4261300828140a,0x3c1de140085026ee,0x42a15788241401,0x3d002f3053c81415,0x5ecf50b0042c1a,0x5c2e1800861ee17,0x3e0141205028260a,0x6426190984c2601,0x4c240a048241413,0x426120985c261a,0x3e814130084c14f9,0x28120104829f601,0x3fc02fe053f402fc,0x6040a80806000a,0x281209054101503,0x4182617098682705,0x241409050241413,0x482f070d05c120a,0x42a121309c2024f8,0x43e1d0d860261609,0x4e2b1489c4a2310,0x2424138b04c2413,0x482612098482609,0x4c12098b84c2413,0x46c271a09c642718,0x263c098e8263813,0x2a472290c80131f,0x28140a05028240a,0x28320a0a028280a,0x28140a05028140a,0x28140a0b028140a,0x28141805028141a,0x29f00a090282e0a,0x4c26130504c140a,0x4c340a050281413,0x2826412085c261a,0x281413050281419,0x28140a05028140a,0x68140a05068140a,0x28140a0b828140a,0x28140a050281417,0x1048219098642619,0x28140a050281413,0x482e412085c140a,0x28320a0982824f8,0x68141a05028140a,0x4c26130b8282e0a,0x4c240a301801413,0x2826120985c261a,0x4c341392028c060,0x28c00a09c942617,0x682e60051801460,0x3b816140a06c2f26,0x2c26130502c1413,0x2c2a110502c2613,0x582727058282215,0x402e0b0984c2c0b,0x4c2613080601613,0x50261b0d84c261b,0x4422130982c281b,0x404e1b0986c261b,0x4a016140a02c3610,0x665419948642211,0x2c220b0c840212b,0x401614058501611,0x4b8232d08cb0200b,0x4c02010978442011,0x2836140604c281b,0x50280c0c86c280c,0x6c280c0a86c280c,0x5018160d850180a,0x30300c0a032621b,0x45832130985c1814,0x5036130d84c261b,0x6c26145986c280c,0xf836130d84c36b4,0x6c180c0d86c180c,0x6432190cad16819,0x30363e060307c19,0x30181b0606c181b,0x2d266b499030180c,0x30183e1f030183e,0x8140e0a828043e,0x281c0a010281c0a,0xa68020a0382802,0x382c0205038140a,0x60040a074d4040a,0x8240a0b808140e,0x8260209808140a,0x28040a010282a02,0xb8040f010380412,0x81c0a050281402,0x3c140e070281c02,0x8040a0703c140a,0x3c260e074d81c15,0x81c020703c5c13,0xf01c0f01038040e,0x69e80d0b0582c0e,0x49c1b389b8281a0a,0x3675390a0342813,0x2a761506855720a,0x6278170684c260d,0x4c24120bcf43a0d,0x4c26130984c241a,0x58261609ae57212,0x482612098342c16,0x2e67e1a0984e7c13,0x5001a160b03434b9,0x4d72b9a106a821a,0x5141b440b05a860d,0x5973470684e8c13,0x35734a5cd241b48,0x3824160b0581a16,0x682c0a070282c16,0x58280e0a0582c0e,0x541c15070281d4b,0x581c160b038140e,0x682e3c0b038303c,0x4c26130d0682612,0x581c2a150382613,0xf02c130b0581c16,0x6826130d0f02413,0x381c16070a8540e,0xa81c3c0d0687816,0x581c0ea60581c2a,0x5381c3ca684c7816,0x38540e070581c0e,0x608c0e1e038782a,0x281e0a1385c1e18,0x502e3e0b83c2e27,0x546a0171f0501f4f,0x3c2a0f0a83c140f,0x581e161e05c1e0a,0x482e130983ea43c,0xf88c272305c2e46,0x118240f631181e46,0x608c18099188c3c,0x3c4e3e1f09c260f,0x5c783c0b83d8cc6,0x3187c0f0789c4e0f,0x5c1e3e1e0f84e0f,0x3c780f07d4c7c3e,0x3181e0f6303c1e3c,0x5c3046078f0780f,0x1181410051183010,0x502014080602154,0x402a4605042aa10,0x588c1d080288c15,0x4c2610ab1182c10,0x408c12209182412,0x119964617040180c,0x403046230488c12,0x3018100c04c8c13,0x106ae4165b2c5c10,0x408c10081188358,0x30200c08030200c,0xb8201808042b210,0x4196102332c5ccb,0x48c10081199646,0x4c02190d84c36ee,0x2c02190506df201,0x6c22110502c361b,0x4020270d868373e,0x28140b0a050021b,0x442a010a8441401,0x5802160cd68020a,0x432100b8043219,0x4280a0a0642018,0x280211008281614,0x42b601050041401,0x441611058641401,0x2c200b0a02c280b,0x441411050441410,0x2e100805c2210]) n133_cfg n133_l8 n133_len8 rfl (by decide +kernel)
def n133_d9_1 : List (List Nat) := [[w127,w144,w169,w184,w193,w206,w213],[w25,w127,w144,w169,w193,w206,w213],[w44,w127,w144,w169,w193,w206,w213],[w127,w136,w144,w169,w193,w206,w213],[w48,w127,w144,w169,w193,w206,w213],[w127,w138,w144,w169,w193,w206,w213],[w127,w144,w169,w193,w206,w211,w213],[w10,w127,w144,w169,w193,w206,w213],[w49,w127,w144,w169,w193,w206,w213],[w127,w139,w144,w169,w193,w206,w213],[w127,w144,w169,w193,w206,w213,w220],[w2,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l9_1 : LevelN true n133_T 9 n133_d9_1 :=
  levelStep_fast (nl := 175) (nx := n133_x8) (hintWords 512 7 [0x50140a05028260a,0x5018130a050180c,0x28140a09850280c,0x307c130984c260a,0x501814050507c0c,0x281414050502814,0xf8140a05028140a,0x502814060f8180c,0x30280c0a030280c,0x30141406030180c,0x682814060282814,0x30280c0b050280c,0x501818060501817,0x30183e05028140a,0x50023e060307c3e,0x426140a0042614,0x5002140a0303214,0x5028010a8542814,0x58281400d701414,0x302801ae8502801,0x4c0217060500218,0x3018140084c140a,0x4c260a6a3501414,0x47c0c060f82613,0x4280a0a0501814,0x28020a00828020a,0x5018141f0041801,0x30180c0a030280c,0xf9a80a6a028180c,0xf8180c1f0f8180c,0x2c24130506c140b,0x50295faf028360a,0x44140b0c8281614,0x28160a08828160a,0x2c340a0502c2c0a,0x5c200a05860200a,0x2c360a0506df40a,0x6c22110502c361b,0x4020270d868361a,0x2828140a028161b,0x28140a088441414,0x2820100b828140a,0x50161105844160a,0x28200b0802c280b,0x442011050441411,0x2814010b8402017,0x3ec020a008bc1413,0x64332800828140a,0x3a7e0e050281c5e,0x41e2e1703cbc0e,0x4280a05004140a,0x4140a070bc1414,0xbc1c0a008581c0a,0x3c14010c03c1401,0x28140a00828022f,0x38020a07028020a,0x381e01050041401,0x641c0eb0038140a,0x381c0e078b8320f,0x381e0f0703c1c0e,0x38260a050381c3c,0x38140a05584140a,0x64141407050140a,0x581c0a07028140e,0x3c140e0d038140e,0x3f01417078281c18,0x64321905028140a,0x281c0a0a8281c19,0x104820f0d0381c1a,0x281c0a05028140f,0x38140a05028140a,0x381e0a0503c140e,0x38320e0a828140a,0x381e412083c320e,0x3c1c0f070381c0e,0x69e801070f01c0f,0x3f40213008683413,0x64332900868140a,0x581a0a6b358147a,0x42f573d05c1a16,0x42819ad0042c16,0x55ac0a008683414,0x28140d050282a01,0x5c3a010c0682e01,0x28020a008280217,0x580216050281401,0x28140105004140d,0x342c1606829acd6,0x358140d0cd883217,0x35814d605034140a,0x29fc0a0b0342c0d,0x6432190c828140a,0x381c16070a8540e,0x281c0a0758c1416,0x287841208f0260a,0x38542a07028140a,0x28140a07058140a,0xf0140a1e028140a,0x381c16070a8540e,0x281c14070641416,0x387841208f0280a,0x281c0a070381c0e,0x38540e05038140e,0xf01c3c050581c2a,0x60780a0705c780e,0x426160b004140e,0x4341600d902c16,0x5942c14008502c16,0x382a010a8381401,0xf02c01050281c0a,0x3fc02171e0580218,0x64332a00868140a,0x382c0e150a81c51,0x47958288f02c0e,0x38022a00828020a,0x58140a050382c01,0xa8540e1e0041401,0x647816070382c0e,0x281c0e050387966,0x38782a070a81c0e,0x34260a050341c3c,0x34140a0559c140a,0x64141406850140a,0x28140d05028140d,0x28140d0d0281a0a,0x4001417050281a18,0x64321905028140a,0x581a0a050281419,0x282e412085c1a16,0x28140a05028140a,0x58140a05028140d,0x28140a05028140a,0x104320d0b0581a0a,0x281a0a050343241,0x581a1606828140a,0x6d046099182e01,0x42e0a234040213,0x3608c0f230f88d2b,0x1181e461e11a800f,0x5c02180c0041e46,0x6d23e0a004283e,0x281e15008541e0a,0xf02c010b0f02e01,0xfab601050281f6a,0x3c020a0085c1401,0x60140a050047801,0x3607c0f0503c3001,0xf81e3e1e0fad60f,0x3c780f1e03c1e3e,0x3c783c0783c1e0f,0x40140a0502a040a,0x28140a05040180c,0x402027138684e1a,0x28200a085b01427,0x28200c06040260a,0x28140a05028140a,0x28140a08060140a,0x30200c08028140a,0x402010060401810,0x282014080642010,0x28140a050282810,0x28200a050282010,0x402018050281410,0x28200a080681418,0x60020a0c0402c0a,0x42e27098042627,0x428100c0042e18,0x55b20a0085c2014,0x603a01050282a01,0x2820170c0580216,0x42e0a0540c020a,0x365b20a080301810,0x404e270d09e820a,0x42001060044e10,0x28020a00828020a,0x60140a050403001,0x401810060401810,0x364141008040200c,0x61b21008029b20a,0x602010]) n133_cfg n133_l8 n133_len8 rfl (by decide +kernel)
def n133_d9_2 : List (List Nat) := [[w51,w127,w144,w169,w193,w206,w213],[w127,w144,w155,w169,w193,w206,w213],[w28,w127,w144,w169,w193,w206,w213],[w127,w144,w158,w169,w193,w206,w213],[w127,w144,w169,w193,w206,w212,w213],[w11,w127,w144,w169,w193,w206,w213],[w31,w127,w144,w169,w193,w206,w213],[w127,w144,w165,w169,w193,w206,w213],[w127,w144,w169,w193,w206,w213,w222],[w3,w127,w144,w169,w193,w206,w213],[w33,w127,w144,w169,w193,w206,w213],[w127,w144,w169,w185,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l9_2 : LevelN true n133_T 9 n133_d9_2 :=
  levelStep_fast (nl := 175) (nx := n133_x8) (hintWords 512 7 [0x118140f09918140f,0xf8140f05028156d,0x281e191f0501e14,0x3c140f0503c140f,0x68780a07858780a,0x288d040505c140f,0x3c8c3e230648c0a,0x11878460d03c1446,0xf8320a079188c0f,0x3c140a07828143e,0x28140f050f0780a,0x287c0f0c028140a,0xf81e3e1e0f8320f,0x3c780f1e03c1e3e,0x3c783c0783c1e0f,0x2c360a0506e2e0a,0x28176e0d84c360a,0x44140e0586c360b,0x6c1c0ea10382a11,0x28140b07840200f,0x50160a05828140a,0x38220a088381614,0x401e0a07038140a,0x5022150502c1e10,0x281616070281614,0x6014100502ede0e,0x5c42e0a080281770,0x50220a058282811,0xb8200b0a02c1c0b,0x38220a070405c0b,0x442011050382a11,0x50180e080401e15,0x3026110a0302611,0x282214060282214,0x301414088502811,0x5c82214060582214,0x44280c0c044280c,0x28140a0504c1417,0x44220e088301811,0x301e1307038260e,0x38220c060441e0c,0x281c0e050382211,0x44281107830180f,0x441811050502214,0x305c110a030220c,0x30220e08838220e,0x4620a0e060301e11,0x6e4e0b0dc90321b,0x6c161305dcc3613,0x34361108cd8161b,0x404e1ba60583743,0x5d01419ad02c3610,0x2c2814058281775,0x582c0d0c8442360,0x58161908042d60d,0x541615088281616,0x5c16140a0341411,0x2c2e100e82c3010,0x2c2c140a0441611,0x2eec10058501a16,0x5e02216088342177,0x402179068442011,0x4c26130984ef416,0xa81c14060302813,0x502c0e070581c2a,0x4c2814060501813,0x3018141f030183e,0x382c0e150a81c14,0x30280c0c8502c0e,0xf8180c1f0282814,0x582814060a8180e,0x50280c0a030280e,0x381c0e06030180c,0x50197b0a0281c0e,0x382a140a838280c,0xf82816070a8180c,0x50181706038180c,0x6c2c0b0a030300c,0x58177c0d8581613,0x2c34160502c1416,0x2c2a110502dda16,0x2c2814070282215,0x5c2016058602016,0x2c361a0c86e321a,0x3822110702c361b,0xf036160703a8816,0x2c28140586c2010,0x381c1607044220e,0x44163c080407816,0x50280e0b02c220b,0x38200b0802c2c14,0x442011070441c11,0x302c0e08042fa3c,0x4c28140604c2814,0x50280c05050280c,0x50280c0a0501819,0x501a0a0a0501815,0x5018180605018ed,0x4c26130984c2e0c,0x3902614060302813,0xf81a160b03426e4,0x50180c0a0f8180c,0x582c0d0cb91c819,0x30283e060307c0d,0x50280c0a0341814,0x5f81814060302c14,0x307c0d0b3901a0c,0x5c7c0c060f87c0c,0x5c161b0b864371a,0x2c260bbf830260c,0x3c22110782c180c,0x402e0f0d8f03745,0x2818170583eb210,0x30180b0502c2e0c,0xf02e0f088441e0b,0x2c1e100803c323c,0x2c2a110502c3018,0x581817058282215,0x502810c00302c0b,0x2c180b0882c220b,0x40300b0c050200c,0x441e11078441e14,0x4c1e100803c2210,0x302027099048213,0x36db613098401814,0x407c270989c2627,0x402810098507c10,0x40180c0804c2814,0x64821920b6db619,0x64283e080407c41,0x5028100a0430214,0x40182e08608280a,0x30200cbb040280c,0x4028100c0502014,0xb9b62e0a0502014,0x36c7c106d8407cdb,0x402810c18501414,0x407c150a0542814,0x430a14c20507c10,0x61828160a0502014,0x4c3618058503010,0xf8300bc386c260b,0x6017881f028160a,0x541615088281617,0x2c2c3e0e82c1411,0x4182814086247c16,0x30161b92904371b,0x44222e4b02c1896,0x54c7c1ba686e8c1b,0x30180b0d8602010,0x106c441088445c0b,0x2c7c10080f88366,0x5dc162e0882c222e,0x40300bbf030160c,0xb8222e0c0502014,0x407c11080447c11,0x3026100a0307c10,0x2820140604c2014,0x5028100c840280c,0x40280c0a840280c,0x50181608050180a,0x4c26170a0431410,0x3018102304c2646,0x118260f6e1181e10,0x401e100803c8c3c,0x3db8dc07840180c,0x40200f0c8f07819,0x30200c08030200f,0x4028100a0401810,0x3c780f1e03c3014,0x401edc07841b810,0x28140a8e0281e10,0x281c9999266580a,0x38140ec58a8262a,0x381d4706838542a,0x281e2e1703c1b4e,0x28540a07028140a,0xa8540e05038142a,0x34140e070281a0e,0xa8140e07828140f,0x281c14076305414,0x381c0d07054542a,0x281c0f170b81e0d,0xa8140e0a8281c0a,0x281c17150281c18,0xa81c0a070281c15,0x341c0f150281c15,14]) n133_cfg n133_l8 n133_len8 rfl (by decide +kernel)
def n133_d9_3 : List (List Nat) := [[w13,w127,w144,w169,w193,w206,w213],[w127,w144,w169,w189,w193,w206,w213],[w4,w127,w144,w169,w193,w206,w213],[w127,w144,w169,w193,w200,w206,w213],[w127,w144,w169,w193,w206,w213,w223],[w5,w127,w144,w169,w193,w206,w213],[w14,w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l9_3 : LevelN true n133_T 9 n133_d9_3 :=
  levelStep_fast (nl := 175) (nx := n133_x8) (hintWords 512 7 [0x28140e09828140e,0x281c0a050281d8d,0x38280a05038140a,0x38140a076381414,0x38300f050382a0a,0x28151d0505c1e0a,0x3937334dcb4140a,0x381d480b038542a,0x281e2e1703c2c16,0x38542a07028140a,0x3c140a07038140a,0x38542a0703c140a,0xb85c0f0b0381c16,0x281c0a070281c0f,0x54540e150281c15,0x11a3c0a070f01c0f,0x1187c4697118140a,0x385c4609918140e,0x3a920e051181c0a,0x281e462303c8c0e,0x28140a070287c3e,0x28140e05038140a,0x281e0a07038140e,0xf8283e050381e0a,0x287c0a070501c2e,0x3c7c0e075e01c15,0x38140a0703c7c3e,0xb81c0a070581c0a,0x382a0e07054140f,0x281c150503c1c0a,0x401c3c0703c140f,0x3a8140a0804c140a,0x281410050281410,0x50201408028200a,0x28200a05039d410,0x41d40e050402c0e,0x28140a8f8282a0a,0x281c1006030200a,0x3c4e0e075281c0a,0x40180c0803c2010,0x381c0a07028140e,0x30200f080401e0a,0x401810060401810,0x381c0a070402010,0x3c1410050382a0e,0x5c1c100803c2a0a,0x11a5e460b85c8d20,0x3c1eeb2303c8c3e,0x4c1f8f2304c8c17,0x1188c0f230f08c0d,0x3ac1e171f0f82e0f,0x5c14170b83c1eeb,0x34783c068281e17,0x3ac7c0f07860300f,0x6407c141f05c1e0f,0x5f4783ebc834280f,0x281e0f1f0f81e3e,0x3c2a0f0503c2a0f,0x3c1e0f078341e3c,0xf02c16078743a0d,0x682c0f0e8343016,0x3020270d1048321,0x581c2a15038200c,0xf020101e0581c0e,0x582c100b0432216,0xa81c10060302013,0xf02c0e070581c2a,0x28201a0b0f02010,0x401810050582c10,0x40200c08030200c,0x402810c90402010,0x381c0e070502016,0x40140e15040200e,0x587815070282015,0x581c16070582018,0xf03a100b0742016,0x7421931e04c2013,0x43283c05040143c,0x654201408050201d,0x402a150e8f01410,0x741b96050747815,0x10645070b0582017,0x40180c0809e4c41,0xf0780d1e14ca63c,0x30203c08040780d,0x347853298f0200c,0xf020101e034783c,0x401810060401810,0xf01a1008040200c,0x347810080f01a3c,0x383a161e058201d,0x65c8c160704c8c16,0x58140e050582c0e,0x66028161f0581c17,0x3b35990b0f8280e,0x541c150a8581c0a,0x582c0ecd8282c0e,0x5c8d230b85c2c0f,0x388c3e234c08c17,0x1181c0e0b038542a,0xf87c17079188c0f,0x382c0e150a81c17,0x381e180c03c2c0e,0x381d7a0b038542a,0x381e3e1f03c7c16,0xa81c2a070381c0e,0x742c3c0b0382c0f]) n133_cfg n133_l8 n133_len8 rfl (by decide +kernel)
def n133_d9 : List (List Nat) := ((n133_d9_0 ++ n133_d9_1) ++ (n133_d9_2 ++ n133_d9_3))
theorem n133_l9 : LevelN true n133_T 9 n133_d9 := (LevelN_append (LevelN_append n133_l9_0 n133_l9_1) (LevelN_append n133_l9_2 n133_l9_3))
def n133_x9 := toC16 n133_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len9 : 43 = n133_d9.length := by decide +kernel
def n133_d10_0 : List (List Nat) := [[w127,w144,w169,w193,w206,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_l10_0 : LevelN true n133_T 10 n133_d10_0 :=
  levelStep_fast (nl := 43) (nx := n133_x9) (hintWords 512 7 [0x3c424f077849dced,0x482a1579849e412,0x3dc24f6093d424f4,0x55f8fb7d3e5f012,0x40a03007fbf9fa15,0x41c2a15834160903,0x43a1b0c85c2a1308,0x56241588856210f,0x22f168ac502b13]) n133_cfg n133_l9 n133_len9 rfl (by decide +kernel)
def n133_d10 : List (List Nat) := n133_d10_0
theorem n133_l10 : LevelN true n133_T 10 n133_d10 := n133_l10_0
def n133_x10 := toC16 n133_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_len10 : 1 = n133_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n133_L : LowN true n133_R n133_T 11 :=
  lowSearch n133_B n133_l10 (by decide +kernel)


def raw : Nat := 10232028233633985797
def wit : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n133_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 13) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n133_B n133_L h hlt

end PEqualNP.Outside.V_meta_127756__k13

theorem PEqualNP.Outside.V_meta_127756__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10232028233633985797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10232028233633985797 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127756__k13.upper, PEqualNP.Outside.V_meta_127756__k13.lower⟩
