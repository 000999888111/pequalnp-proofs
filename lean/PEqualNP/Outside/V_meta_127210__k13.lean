import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127210__k13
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
def w0:=0xf0f0f0f0f0f0f0f0
def w1:=0xffff0000ffff0000
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00
def w4:=0xcccccccccccccccc
def w5:=0xf0f00000f0f00000
def w6:=0xf000f000f000f000
def w7:=0xfcfcfcfcfcfcfcfc
def w8:=0xff000000ff000000
def w9:=0xcc00cc00cc00cc
def w10:=0xffffccccffffcccc
def w11:=0xffaaffaaffaaffaa
def w12:=0xfafaaaaafafaaaaa
def w13:=0xc0ccccc0c0ccccc
def w14:=0xf0f00000f0f0
def w15:=0xfcfcccccfcfccccc
def w16:=0xf0f0f000f0f0f0
def w17:=0xfff00000fff0000
def w18:=0xf0f00000f0f0000
def w19:=0xeeaaeeaaeeaaeeaa
def w20:=0xf000f000f000f0
def w21:=0xcc00cc00cc00cc00
def w22:=0xfaaafaaafaaafaaa
def w23:=0xff000000ff0000
def w24:=0x3030303030303030
def w25:=0xfffff0f0fffff0f0
def w26:=0xc0c0c0c0c0c0c0c
def w27:=0xf00ff000f00ff00
def w28:=0xccc0ccc0ccc0ccc
def w29:=0xf0000000f0000000
def w30:=0xcccc0000cccc
def w31:=0xf0f03030f0f03030
def w32:=0x5500550055005500
def w33:=0xcc00cccccc00cccc
def w34:=0xa0aaaaa0a0aaaaa
def w35:=0xfc00fc00fc00fc00
def w36:=0x4444444444444444
def w37:=0xfcccfcccfcccfccc
def w38:=0x3333000033330000
def w39:=0xfafa0000fafa0000
def w40:=0xfafafafafafafafa
def w41:=0xf000f0f0f000f0f0
def w42:=0xff000000ff00
def w43:=0xfc00cc00fc00cc
def w44:=0xf000f000f000f00
def w45:=0xff00cc00ff00cc
def w46:=0xeeeeeeeeeeeeeeee
def w47:=0xf3f30000f3f30000
def w48:=0xff0f0000ff0f0000
def w49:=0xf0ff0f00f0ff0f0
def w50:=0xf030f030f030f030
def w51:=0xff00cc00ff00cc00
def w52:=0xfff0fff0fff0fff0
def w53:=0x5555000055550000
def w54:=0xc0c0c0c0c0c0c0c0
def w55:=0xf0fcccc0f0fcccc
def w56:=0x5050505050505050
def w57:=0xfc00fc00fc00fc
def w58:=0xf0f000f0f0f000f0
def w59:=0xf0f0fcfcf0f0fcfc
def w60:=0xf0a0f0a0f0a0f0a0
def w61:=0xffff00ccffff00cc
def w62:=0xffff0c0cffff0c0c
def w63:=0x5555444455554444
def w64:=0xcc88cc88cc88cc88
def w65:=0xfff0ff00fff0ff00
def w66:=0xaaff0000aaff0000
def w67:=0xf0fc00ccf0fc00cc
def w68:=0xfafa0000fafa
def w69:=0xffaa0000ffaa
def w70:=0xf000ff00f000ff00
def w71:=0xf0ff0000f0ff0000
def w72:=0xff00ff00ff00ff0
def w73:=0xfeaafeaafeaafeaa
def w74:=0xff000f00ff000f00
def w75:=0xffaa0000ffaa0000
def w76:=0xffffff00ffffff00
def w77:=0xaaeeaaeeaaeeaaee
def w78:=0xf0fcf0fcf0fcf0fc
def w79:=0xffccffccffccffcc
def w80:=0xffffaaaaffffaaaa
def w81:=0xfff0ccc0fff0ccc
def w82:=0x30f030f030f030f0
def w83:=0xf0000000f00000
def w84:=0xaaa0aaa0aaa0aaa
def w85:=0xfff0f0f0fff0f0f0
def w86:=0x44004400440044
def w87:=0xffff0000ffff00
def w88:=0xbabababababababa
def w89:=0xff330000ff330000
def w90:=0x3300330033003300
def w91:=0xfffff000fffff000
def w92:=0xc00cc000c00cc
def w93:=0x404444404044444
def w94:=0xf0a0f0a0f0a0f0a
def w95:=0x33ff000033ff0000
def w96:=0xcccc0000cccc0000
def w97:=0xfc00cc00fc00cc00
def w98:=0xfc30fc30fc30fc30
def w99:=0xeeee0000eeee
def w100:=0xf0affaa0f0affaa
def w101:=0xccffccccccffcccc
def w102:=0xf0fff0f0f0fff0f0
def w103:=0xfafababafafababa
def w104:=0xfcecfcecfcecfcec
def w105:=0xfaaa0000faaa
def w106:=0xcccccc00cccccc
def w107:=0x22aa22aa22aa22aa
def w108:=0x88cc88cc88cc88cc
def w109:=0xa0a0a0a0a0a0a0a0
def w110:=0xaaaaffaaaaaaffaa
def w111:=0xfcf0fcf0fcf0fcf0
def w112:=0xff00fff0ff00fff0
def w113:=0xffff00f0ffff00f0
def w114:=0xffff3030ffff3030
def w115:=0xffff4444ffff4444
def w116:=0xc0cfcfc0c0cfcfc
def w117:=0xf00cf000f00cf00
def w118:=0x30f0303030f03030
def w119:=0xaafaaaaaaafaaaaa
def w120:=0xeeffcccceeffcccc
def w121:=0xfaaaaaaafaaaaaaa
def w122:=0xee00ee00ee00ee
def w123:=0xa0a8a8a0a0a8a8a
def w124:=0xccccccc0ccccccc
def w125:=0xcc00ff00cc00ff00
def w126:=0xcc0ccccccc0ccccc
def w127:=0xf000f030f000f030
def w128:=0xf4f4f4f4f4f4f4f4
def w129:=0xfefeccccfefecccc
def w130:=0xff30ff30ff30ff30
def w131:=0xffccccccffcccccc
def w132:=0xa0a0a0a0a0a0a0a
def w133:=0xe0e0e0e0e0e0e0e
def w134:=0x5050000050500000
def w135:=0xa0f0a0f0a0f0a0f0
def w136:=0xaaaa8888aaaa8888
def w137:=0xc0c0f0f0c0c0f0f0
def w138:=0xcf00cf00cf00cf00
def w139:=0xe0a0e0a0e0a0e0a0
def w140:=0xeeee0000eeee0000
def w141:=0xf000fcccf000fccc
def w142:=0xf0f0a0a0f0f0a0a0
def w143:=0xf0f0c0c0f0f0c0c0
def w144:=0xf0f0f000f0f0f000
def w145:=0xf0f0fff0f0f0fff0
def w146:=0xfc0cccccfc0ccccc
def w147:=0xfcf0fcfcfcf0fcfc
def w148:=0xff00f000ff00f000
def w149:=0xff030000ff030000
def w150:=0xff0cffccff0cffcc
def w151:=0xffff0cccffff0ccc
def w152:=0xfccc0000fccc
def w153:=0xfcfc0000fcfc
def w154:=0xc00cccc0c00cccc
def w155:=0xcfcfcfc0cfcfcfc
def w156:=0xf0f0c0c0f0f0c0c
def w157:=0xf5f00000f5f0000
def w158:=0xfcf00000fcf0000
def w159:=0xfcf00cc0fcf00cc
def w160:=0x8c8ccccc8c8ccccc
def w161:=0xcfcf0000cfcf0000
def w162:=0xfabafabafabafaba
def w163:=0xff00ffccff00ffcc
def w164:=0xffffcc00ffffcc00
def w165:=0xffcc0000ffcc
def w166:=0xfff00000fff0
def w167:=0x50f0f00050f0f0
def w168:=0xfa00fa00fa00fa
def w169:=0xfcfcfc00fcfcfc
def w170:=0xff00f000ff00f0
def w171:=0xe0aeeaa0e0aeeaa
def w172:=0xe0eeeee0e0eeeee
def w173:=0xeee0eee0eee0eee
def w174:=0xf00fff00f00fff0
def w175:=0xf0cffcc0f0cffcc
def w176:=0xfff00f00fff00f0
def w177:=0x33ff00cc33ff00cc
def w178:=0x4400cccc4400cccc
def w179:=0x5000f0f05000f0f0
def w180:=0xaafaaafaaafaaafa
def w181:=0xaeaeeeeeaeaeeeee
def w182:=0xb0b0b0b0b0b0b0b0
def w183:=0xf3f3f0f0f3f3f0f0
def w184:=0xfc0cfc0cfc0cfc0c
def w185:=0xff0cff0cff0cff0c
def w186:=0xff33ff00ff33ff00
def w187:=0xff44ff44ff44ff44
def w188:=0xffaaaaaaffaaaaaa
def w189:=0xfff00000fff00000
def w190:=0xeeaa0000eeaa
def w191:=0xf030f000f030f0
def w192:=0xfff0f000fff0f0
def w193:=0x3ff000003ff0000
def w194:=0x404cccc0404cccc
def w195:=0x505444405054444
def w196:=0xa8a0a8a0a8a0a8a
def w197:=0xe0a0e0a0e0a0e0a
def w198:=0xfff0aaa0fff0aaa
def w199:=0x3030000030300000
def w200:=0xaafa0000aafa0000
def w201:=0xacacccccacaccccc
def w202:=0xc0c00000c0c00000
def w203:=0xc0cc00ccc0cc00cc
def w204:=0xcc0ccc0ccc0ccc0c
def w205:=0xeeaa0000eeaa0000
def w206:=0xf0303030f0303030
def w207:=0xfaaa0000faaa0000
def w208:=0xfaaaffaafaaaffaa
def w209:=0xfcb8fcb8fcb8fcb8
def w210:=0xfcfcececfcfcecec
def w211:=0xff00ccccff00cccc
def w212:=0xff00f0f0ff00f0f0
def w213:=0xff0fff00ff0fff00
def w214:=0xffaa0f0affaa0f0a
def w215:=0xfffaffaafffaffaa
def w216:=0xccf0fc00ccf0fc
def w217:=0xeeeeee00eeeeee
def w218:=0xafa0afa0afa0afa
def w219:=0xc0c0ccc0c0c0ccc
def w220:=0xc0c4c4c0c0c4c4c
def w221:=0xc4c0c4c0c4c0c4c
def w222:=0xf005f000f005f00
def w223:=0xf0c0f0c0f0c0f0c
def w224:=0xfffcccc0fffcccc
def w225:=0xffff0f00ffff0f0
def w226:=0x2a2a2a2a2a2a2a2a
def w227:=0x3c3c3c3c3c3c3c3c
def w228:=0x5454444454544444
def w229:=0x7530753075307530
def w230:=0x8888cccc8888cccc
def w231:=0x8a8a8a8a8a8a8a8a
def w232:=0xaa00ff00aa00ff00
def w233:=0xaaff88ccaaff88cc
def w234:=0xbb00bb00bb00bb00
def w235:=0xbbbb0000bbbb0000
def w236:=0xc4c4c4c4c4c4c4c4
def w237:=0xcc00fcf0cc00fcf0
def w238:=0xcc88ffaacc88ffaa
def w239:=0xcf8acf8acf8acf8a
def w240:=0xcfcfcccccfcfcccc
def w241:=0xe0e0e0e0e0e0e0e0
def w242:=0xeaeaaaaaeaeaaaaa
def w243:=0xee00ee00ee00ee00
def w244:=0xeeaacc88eeaacc88
def w245:=0xeeaaffaaeeaaffaa
def w246:=0xf000fc00f000fc00
def w247:=0xf0a0ffaaf0a0ffaa
def w248:=0xf0f00050f0f00050
def w249:=0xf0f000c0f0f000c0
def w250:=0xf0f50000f0f50000
def w251:=0xf0fc0000f0fc0000
def w252:=0xf300f300f300f300
def w253:=0xf4f44444f4f44444
def w254:=0xf5f0f5f0f5f0f5f0
def w255:=0xfafafaaafafafaaa
def w256:=0xfc00fcccfc00fccc
def w257:=0xfc00fcfcfc00fcfc
def w258:=0xfc0cfcfcfc0cfcfc
def w259:=0xfca8fca8fca8fca8
def w260:=0xfcccccccfccccccc
def w261:=0xfcfc0000fcfc0000
def w262:=0xfcfcfcccfcfcfccc
def w263:=0xff000500ff000500
def w264:=0xff0c0c0cff0c0c0c
def w265:=0xff0ff0f0ff0ff0f0
def w266:=0xff303030ff303030
def w267:=0xffaacc88ffaacc88
def w268:=0xffff0f00ffff0f00
def w269:=0xffff5500ffff5500
def w270:=0xff000000ff0
def w271:=0xf00f0000f00f0
def w272:=0xc000c000c000c0
def w273:=0xf0fcfc00f0fcfc
def w274:=0xfafafa00fafafa
def w275:=0x2aa02aa02aa02aa
def w276:=0x3ff00cc03ff00cc
def w277:=0x555044405550444
def w278:=0xa0a0aaa0a0a0aaa
def w279:=0xaaa08880aaa0888
def w280:=0xafafafa0afafafa
def w281:=0xeeeeeee0eeeeeee
def w282:=0xf0c0c0c0f0c0c0c
def w283:=0xf0f0a0a0f0f0a0a
def w284:=0xf0f0f000f0f0f00
def w285:=0xfff0c0c0fff0c0c
def w286:=0x2222222222222222
def w287:=0x3070307030703070
def w288:=0x3232323232323232
def w289:=0x3333cccc3333cccc
def w290:=0x33cc33cc33cc33cc
def w291:=0x33f3000033f30000
def w292:=0x3c3ccccc3c3ccccc
def w293:=0x4400440044004400
def w294:=0x4c4c4c4c4c4c4c4c
def w295:=0x5454545454545454
def w296:=0x5500f5f05500f5f0
def w297:=0x5544554455445544
def w298:=0x5f0f00005f0f0000
def w299:=0x7030703070307030
def w300:=0x8888888888888888
def w301:=0x8c8c8c8c8c8c8c8c
def w302:=0xa0a0f0f0a0a0f0f0
def w303:=0xa0aaa0aaa0aaa0aa
def w304:=0xa2a2a2a2a2a2a2a2
def w305:=0xa8fca8fca8fca8fc
def w306:=0xaaaa00aaaaaa00aa
def w307:=0xaaaaeeeeaaaaeeee
def w308:=0xaaee0000aaee0000
def w309:=0xaafafafaaafafafa
def w310:=0xaeaeaeaeaeaeaeae
def w311:=0xaf00af00af00af00
def w312:=0xafaaffaaafaaffaa
def w313:=0xbabaaaaababaaaaa
def w314:=0xbbaabbaabbaabbaa
def w315:=0xc0ccc0ccc0ccc0cc
def w316:=0xc0f0c0f0c0f0c0f0
def w317:=0xc888c888c888c888
def w318:=0xcc000000cc000000
def w319:=0xcc0c0c0ccc0c0c0c
def w320:=0xccccfcfcccccfcfc
def w321:=0xccfcccccccfccccc
def w322:=0xccfcfcfcccfcfcfc
def w323:=0xccff0000ccff0000
def w324:=0xcf0f0000cf0f0000
def w325:=0xcf0fcccccf0fcccc
def w326:=0xdcdcccccdcdccccc
def w327:=0xdcdcdcdcdcdcdcdc
def w328:=0xe0a0eeaae0a0eeaa
def w329:=0xeaeaeaeaeaeaeaea
def w330:=0xeeaa0e0aeeaa0e0a
def w331:=0xeeaaaaaaeeaaaaaa
def w332:=0xeeaae0a0eeaae0a0
def w333:=0xf00000f0f00000f0
def w334:=0xf000fafaf000fafa
def w335:=0xf00c00ccf00c00cc
def w336:=0xf0300000f0300000
def w337:=0xf0a00000f0a00000
def w338:=0xf0b0f0b0f0b0f0b0
def w339:=0xf0c0f0c0f0c0f0c0
def w340:=0xf0f030f0f0f030f0
def w341:=0xf0f0b0b0f0f0b0b0
def w342:=0xf0f0f030f0f0f030
def w343:=0xf0fc00fcf0fc00fc
def w344:=0xf0fcfcfcf0fcfcfc
def w345:=0xf0ff00ccf0ff00cc
def w346:=0xf0fffff0f0fffff0
def w347:=0xf3330000f3330000
def w348:=0xf3ff0000f3ff0000
def w349:=0xf400f400f400f400
def w350:=0xf555c444f555c444
def w351:=0xf555f444f555f444
def w352:=0xf5f5f0f0f5f5f0f0
def w353:=0xfa000000fa000000
def w354:=0xfa00fa00fa00fa00
def w355:=0xfaaac888faaac888
def w356:=0xfaff0000faff0000
def w357:=0xfafff0f0fafff0f0
def w358:=0xfbfb0000fbfb0000
def w359:=0xfc0c0c0cfc0c0c0c
def w360:=0xfcccfcfcfcccfcfc
def w361:=0xfcf0cc00fcf0cc00
def w362:=0xfcffccccfcffcccc
def w363:=0xfeaaeeaafeaaeeaa
def w364:=0xfebafebafebafeba
def w365:=0xff000c00ff000c00
def w366:=0xff0fcc0cff0fcc0c
def w367:=0xff0fccccff0fcccc
def w368:=0xff0ff000ff0ff000
def w369:=0xff0ffff0ff0ffff0
def w370:=0xff440000ff440000
def w371:=0xffaaeeaaffaaeeaa
def w372:=0xffaaf0a0ffaaf0a0
def w373:=0xfff00f00fff00f00
def w374:=0xfff30000fff30000
def w375:=0xfffa0000fffa0000
def w376:=0xffff0ff0ffff0ff0
def w377:=0xfffff030fffff030
def w378:=0xfffff0a0fffff0a0
def w379:=0xcc000000cc
def w380:=0xf0000000f0
def w381:=0xc0c00000c0c
def w382:=0xf0000000f00
def w383:=0x303000003030
def w384:=0x330000003300
def w385:=0x444400004444
def w386:=0x505000005050
def w387:=0x550000005500
def w388:=0xc0c00000c0c0
def w389:=0xcc000000cc00
def w390:=0xf0000000f000
def w391:=0xfefe0000fefe
def w392:=0xffee0000ffee
def w393:=0xfffa0000fffa
def w394:=0xc000c000c000c
def w395:=0xf0000000f0000
def w396:=0x30003000300030
def w397:=0x33000000330000
def w398:=0x50005000500050
def w399:=0x54fcfc0054fcfc
def w400:=0x55000000550000
def w401:=0xc0f0f000c0f0f0
def w402:=0xcc000000cc0000
def w403:=0xccffcc00ccffcc
def w404:=0xec00ec00ec00ec
def w405:=0xf0fff000f0fff0
def w406:=0xf3f0f000f3f0f0
def w407:=0xf4004400f40044
def w408:=0xf400f400f400f4
def w409:=0xf4f4f400f4f4f4
def w410:=0xfaf0fa00faf0fa
def w411:=0xfe00ee00fe00ee
def w412:=0xfe00fe00fe00fe
def w413:=0xff004400ff0044
def w414:=0xff00aa00ff00aa
def w415:=0xff00ee00ff00ee
def w416:=0xff00fc00ff00fc
def w417:=0xff303000ff3030
def w418:=0x155004401550044
def w419:=0x28a028a028a028a
def w420:=0x300030003000300
def w421:=0x303000003030000
def w422:=0x404040404040404
def w423:=0x500050005000500
def w424:=0x500ff000500ff00
def w425:=0x500ffaa0500ffaa
def w426:=0x505000005050000
def w427:=0x545004405450044
def w428:=0xa0a88880a0a8888
def w429:=0xa0afaaa0a0afaaa
def w430:=0xa8a00880a8a0088
def w431:=0xaaa0a8a0aaa0a8a
def w432:=0xafa0aaa0afa0aaa
def w433:=0xafaaaaa0afaaaaa
def w434:=0xc000c000c000c00
def w435:=0xc00ff000c00ff00
def w436:=0xc0c00000c0c0000
def w437:=0xc0ccc0c0c0ccc0c
def w438:=0xc0cfccc0c0cfccc
def w439:=0xc0cff0c0c0cff0c
def w440:=0xcfccccc0cfccccc
def w441:=0xf0000000f000000
def w442:=0xf00cfcc0f00cfcc
def w443:=0xf00f0000f00f000
def w444:=0xf00ff300f00ff30
def w445:=0xf00ffaa0f00ffaa
def w446:=0xf04ff440f04ff44
def w447:=0xf0aff0a0f0aff0a
def w448:=0xf0f00cc0f0f00cc
def w449:=0xf0f44440f0f4444
def w450:=0xf0fff000f0fff00
def w451:=0xf4f00440f4f0044
def w452:=0xf5f0c4c0f5f0c4c
def w453:=0xfaaffaa0faaffaa
def w454:=0xfcc0fcc0fcc0fcc
def w455:=0xfcf0ccc0fcf0ccc
def w456:=0xfcfcccc0fcfcccc
def w457:=0xff000000ff00000
def w458:=0xff0ff000ff0ff00
def w459:=0xfff00300fff0030
def w460:=0xfff04440fff0444
def w461:=0xfff0f000fff0f00
def w462:=0x1010101010101010
def w463:=0x1050f0f01050f0f0
def w464:=0x1100110011001100
def w465:=0x1111000011110000
def w466:=0x1155004411550044
def w467:=0x1f5f0c4c1f5f0c4c
def w468:=0x3000300030003000
def w469:=0x3030f0f03030f0f0
def w470:=0x30f0000030f00000
def w471:=0x30f000f030f000f0
def w472:=0x30f0f0f030f0f0f0
def w473:=0x30fc30fc30fc30fc
def w474:=0x30ff000030ff0000
def w475:=0x30ff303030ff3030
def w476:=0x3222322232223222
def w477:=0x3300000033000000
def w478:=0x3300ff003300ff00
def w479:=0x3322332233223322
def w480:=0x3330333033303330
def w481:=0x3332333233323332
def w482:=0x3333222233332222
def w483:=0x3333303033333030
def w484:=0x3333330033333300
def w485:=0x3377000033770000
def w486:=0x33f300f033f300f0
def w487:=0x33ff30f033ff30f0
def w488:=0x33ffcccc33ffcccc
def w489:=0x3c3cfcfc3c3cfcfc
def w490:=0x3f003f003f003f00
def w491:=0x3f3f00003f3f0000
def w492:=0x3f3fcccc3f3fcccc
def w493:=0x3fff00003fff0000
def w494:=0x4040404040404040
def w495:=0x4040f0f04040f0f0
def w496:=0x4444000044440000
def w497:=0x4455444444554444
def w498:=0x44cc44cc44cc44cc
def w499:=0x4545444445454444
def w500:=0x4555444445554444
def w501:=0x4f4f00004f4f0000
def w502:=0x5000500050005000
def w503:=0x50f050f050f050f0
def w504:=0x5400fcfc5400fcfc
def w505:=0x5444544454445444
def w506:=0x5500000055000000
def w507:=0x5550555055505550
def w508:=0x5555004455550044
def w509:=0x5555044455550444
def w510:=0x5555505055555050
def w511:=0x5555545455555454
def w512:=0x5555550055555500
def w513:=0x5555554455555544
def w514:=0x5f0f4c0c5f0f4c0c
def w515:=0x5f0f55005f0f5500
def w516:=0x7070303070703030
def w517:=0x7070707070707070
def w518:=0x7373000073730000
def w519:=0x7733000077330000
def w520:=0x7733550077335500
def w521:=0x8080808080808080
def w522:=0x8a0a8a8a8a0a8a8a
def w523:=0x8ccc8ccc8ccc8ccc
def w524:=0x8fcf88cc8fcf88cc
def w525:=0xa0e0a0e0a0e0a0e0
def w526:=0xa0f00000a0f00000
def w527:=0xa0f0a0a0a0f0a0a0
def w528:=0xa0f0f0f0a0f0f0f0
def w529:=0xaa00aa00aa00aa00
def w530:=0xaaaaafaaaaaaafaa
def w531:=0xaaaababaaaaababa
def w532:=0xaaaabbaaaaaabbaa
def w533:=0xaaaaeeaaaaaaeeaa
def w534:=0xaaaafaaaaaaafaaa
def w535:=0xaaaafafaaaaafafa
def w536:=0xaabaaabaaabaaaba
def w537:=0xaaffa0f0aaffa0f0
def w538:=0xaaffaaaaaaffaaaa
def w539:=0xaafff0f0aafff0f0
def w540:=0xacacfcfcacacfcfc
def w541:=0xaeaaaeaaaeaaaeaa
def w542:=0xaeeeaeeeaeeeaeee
def w543:=0xafaaafaaafaaafaa
def w544:=0xafaf0000afaf0000
def w545:=0xafafaaaaafafaaaa
def w546:=0xafafccccafafcccc
def w547:=0xafff0000afff0000
def w548:=0xb0b0f0f0b0b0f0f0
def w549:=0xb0b0ffb0b0b0ffb0
def w550:=0xb0f0b0f0b0f0b0f0
def w551:=0xbaaabaaabaaabaaa
def w552:=0xbaff3030baff3030
def w553:=0xbbbbaaaabbbbaaaa
def w554:=0xbbff0000bbff0000
def w555:=0xbfbf0000bfbf0000
def w556:=0xc000c000c000c000
def w557:=0xc000ccccc000cccc
def w558:=0xc000f0f0c000f0f0
def w559:=0xc0c0ccccc0c0cccc
def w560:=0xc8c8c8c8c8c8c8c8
def w561:=0xca8aca8aca8aca8a
def w562:=0xcaca8a8acaca8a8a
def w563:=0xcacaaaaacacaaaaa
def w564:=0xcc44cc44cc44cc44
def w565:=0xcc88cccccc88cccc
def w566:=0xccc0ccc0ccc0ccc0
def w567:=0xccc0ccccccc0cccc
def w568:=0xccc8ccc8ccc8ccc8
def w569:=0xcccc00cccccc00cc
def w570:=0xcccc0c0ccccc0c0c
def w571:=0xcccc0ccccccc0ccc
def w572:=0xcccc8888cccc8888
def w573:=0xccccc0c0ccccc0c0
def w574:=0xcccccc00cccccc00
def w575:=0xccccfcccccccfccc
def w576:=0xccccffccccccffcc
def w577:=0xcccfcccccccfcccc
def w578:=0xccddccccccddcccc
def w579:=0xccfcccfcccfcccfc
def w580:=0xcececececececece
def w581:=0xcf0fcc00cf0fcc00
def w582:=0xcf8fcc88cf8fcc88
def w583:=0xcfcccfcccfcccfcc
def w584:=0xcfffcccccfffcccc
def w585:=0xdcccdcccdcccdccc
def w586:=0xddccddccddccddcc
def w587:=0xddddccccddddcccc
def w588:=0xe000eeeee000eeee
def w589:=0xe0e00000e0e00000
def w590:=0xe0e0a0a0e0e0a0a0
def w591:=0xe0ee00eee0ee00ee
def w592:=0xeaaaeaaaeaaaeaaa
def w593:=0xeaea0000eaea0000
def w594:=0xecececececececec
def w595:=0xecfcecfcecfcecfc
def w596:=0xee0e0e0eee0e0e0e
def w597:=0xeeeeaaaaeeeeaaaa
def w598:=0xf0000f00f0000f00
def w599:=0xf0003000f0003000
def w600:=0xf000ccccf000cccc
def w601:=0xf000f050f000f050
def w602:=0xf000f0c0f000f0c0
def w603:=0xf000feaaf000feaa
def w604:=0xf000feeef000feee
def w605:=0xf000ffccf000ffcc
def w606:=0xf000fff0f000fff0
def w607:=0xf00f0000f00f0000
def w608:=0xf010f010f010f010
def w609:=0xf030f000f030f000
def w610:=0xf030f0f0f030f0f0
def w611:=0xf040f040f040f040
def w612:=0xf040ff44f040ff44
def w613:=0xf044f044f044f044
def w614:=0xf050f000f050f000
def w615:=0xf0a0a0a0f0a0a0a0
def w616:=0xf0a0e0a0f0a0e0a0
def w617:=0xf0a0f0f0f0a0f0f0
def w618:=0xf0c00000f0c00000
def w619:=0xf0c0c0c0f0c0c0c0
def w620:=0xf0c0f000f0c0f000
def w621:=0xf0cc00ccf0cc00cc
def w622:=0xf0f00030f0f00030
def w623:=0xf0f01010f0f01010
def w624:=0xf0f01050f0f01050
def w625:=0xf0f03000f0f03000
def w626:=0xf0f04040f0f04040
def w627:=0xf0f05000f0f05000
def w628:=0xf0f0a0f0f0f0a0f0
def w629:=0xf0f0c000f0f0c000
def w630:=0xf0f0f0a0f0f0f0a0
def w631:=0xf0f0f0fcf0f0f0fc
def w632:=0xf0f0f4f4f0f0f4f4
def w633:=0xf0f0fcf0f0f0fcf0
def w634:=0xf0f0ff00f0f0ff00
def w635:=0xf0f0ffaaf0f0ffaa
def w636:=0xf0f30000f0f30000
def w637:=0xf0f40044f0f40044
def w638:=0xf0fe00eef0fe00ee
def w639:=0xf0ff00f0f0ff00f0
def w640:=0xf0ff4044f0ff4044
def w641:=0xf0ffa0aaf0ffa0aa
def w642:=0xf0fff000f0fff000
def w643:=0xf1f10000f1f10000
def w644:=0xf2f2f2f2f2f2f2f2
def w645:=0xf3000000f3000000
def w646:=0xf300f0f0f300f0f0
def w647:=0xf333f000f333f000
def w648:=0xf3f00000f3f00000
def w649:=0xf3f0f3f0f3f0f3f0
def w650:=0xf3f33030f3f33030
def w651:=0xf444f444f444f444
def w652:=0xf4f40000f4f40000
def w653:=0xf4f400f4f4f400f4
def w654:=0xf5550444f5550444
def w655:=0xf5f00000f5f00000
def w656:=0xf5f05500f5f05500
def w657:=0xf888f888f888f888
def w658:=0xf8fc88ccf8fc88cc
def w659:=0xfaaa0a0afaaa0a0a
def w660:=0xfaaaafaafaaaafaa
def w661:=0xfaaafeaafaaafeaa
def w662:=0xfafa00fafafa00fa
def w663:=0xfafa3030fafa3030
def w664:=0xfafaaafafafaaafa
def w665:=0xfc00ccccfc00cccc
def w666:=0xfc00fc30fc00fc30
def w667:=0xfc00ff00fc00ff00
def w668:=0xfc0cfcccfc0cfccc
def w669:=0xfc3cfc3cfc3cfc3c
def w670:=0xfc88fc88fc88fc88
def w671:=0xfcf00000fcf00000
def w672:=0xfcf0ccccfcf0cccc
def w673:=0xfcf8cc88fcf8cc88
def w674:=0xfcfc0cccfcfc0ccc
def w675:=0xfcfcf0f0fcfcf0f0
def w676:=0xfe00fe00fe00fe00
def w677:=0xfeeeccccfeeecccc
def w678:=0xfefe0000fefe0000
def w679:=0xfefe4444fefe4444
def w680:=0xfefeeeeefefeeeee
def w681:=0xfefefefefefefefe
def w682:=0xff003300ff003300
def w683:=0xff004400ff004400
def w684:=0xff00aa00ff00aa00
def w685:=0xff00cf00ff00cf00
def w686:=0xff00ee00ff00ee00
def w687:=0xff00fc00ff00fc00
def w688:=0xff00ff30ff00ff30
def w689:=0xff03ff00ff03ff00
def w690:=0xff050000ff050000
def w691:=0xff0a0e0aff0a0e0a
def w692:=0xff0affaaff0affaa
def w693:=0xff0c0000ff0c0000
def w694:=0xff0c0f0cff0c0f0c
def w695:=0xff0e0e0eff0e0e0e
def w696:=0xff110000ff110000
def w697:=0xff300000ff300000
def w698:=0xff33cc00ff33cc00
def w699:=0xff33f030ff33f030
def w700:=0xff3f0000ff3f0000
def w701:=0xff440044ff440044
def w702:=0xff440f04ff440f04
def w703:=0xff444444ff444444
def w704:=0xff44f040ff44f040
def w705:=0xff500000ff500000
def w706:=0xff505050ff505050
def w707:=0xff50dc50ff50dc50
def w708:=0xff50ff50ff50ff50
def w709:=0xff55ff00ff55ff00
def w710:=0xffaaf0f0ffaaf0f0
def w711:=0xffaf0000ffaf0000
def w712:=0xffb0b0b0ffb0b0b0
def w713:=0xffba3030ffba3030
def w714:=0xffbb0000ffbb0000
def w715:=0xffc00000ffc00000
def w716:=0xffc0c0c0ffc0c0c0
def w717:=0xffc0ffc0ffc0ffc0
def w718:=0xffcc0000ffcc0000
def w719:=0xffccff00ffccff00
def w720:=0xffcf0000ffcf0000
def w721:=0xffcfccccffcfcccc
def w722:=0xffee0000ffee0000
def w723:=0xffeeccccffeecccc
def w724:=0xffeeffeeffeeffee
def w725:=0xfff000f0fff000f0
def w726:=0xfff03030fff03030
def w727:=0xfffaf0f0fffaf0f0
def w728:=0xfffafffafffafffa
def w729:=0xfffcfffcfffcfffc
def w730:=0xffff000cffff000c
def w731:=0xffff0030ffff0030
def w732:=0xffff0404ffff0404
def w733:=0xffff0500ffff0500
def w734:=0xffff0c00ffff0c00
def w735:=0xffff30f0ffff30f0
def w736:=0xffff3300ffff3300
def w737:=0xffff5050ffff5050
def w738:=0xffffa0f0ffffa0f0
def w739:=0xffffc0c0ffffc0c0
def w740:=0xffffeeeeffffeeee
def w741:=0xfffffafafffffafa
def w742:=0xfffffcfcfffffcfc
def w743:=0xffffffaaffffffaa
def w744:=0xffffffccffffffcc
def w745:=0xfffffff0fffffff0
def w746:=0xffffffff00000000

def s0_T : Nat := 7957419012188434030
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32,64]
def s0_QM : List Nat := [1,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1:=[[w304,w4],[w2,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2:=[[w132,w2,w4],[w26,w2,w4],[w109,w2,w4],[w2,w54,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [1]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [0x1302]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 7668058320836127338
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,32,64]
def s1_QM : List Nat := [1,4,16,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3,4]]
def s1_d_1:=[[w2,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2:=[[w26,w2,w4],[w24,w2,w0],[w2,w54],[w2,w54,w4],[w2,w54,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 2 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 5 = s1_d_2.length := rfl
def s1_d_3:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 5) (nx := s1_x_2) (decHints s1_P 5 [0x10243]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10995706271387654296
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [1,2,4,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w288,w2],[w295,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w24,w2,w4],[w56,w2,w4],[w2,w4,w40],[w2,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [786]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 3182967604875373612
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32]
def s5_QM : List Nat := [1,2,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w4,w241],[w327,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w286,w4,w0],[w56,w4,w0],[w109,w4,w0],[w4,w46,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3237011625050123500
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s6_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0x5e0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 3234759790876175588
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (71777214294589695,3,[2,1,0],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(14757395258967641292,4,[2,3,0],true),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false),(71777214294589695,3,[2,1,0],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(4,[]),(3,[]),(0,[(0,1,2)]),(1,[(3,0,2)]),(0,[(2,1,2)]),(2,[(0,0,2)]),(1,[(3,1,2)]),(2,[(2,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,5,6,7,10,11,13],[0,1,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,32,64,128,1024,2048,8192]
def s7_QM : List Nat := [1,2,8,16,256,512,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 11 11 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,2,1,5,4,6,11,13,14,12,7,8,15,17,19],[33,9,10,16,18,20,21,34,35,36,37,22,23,24,25,26],[27,28,29,30,31,32,38,39,40,41,42,43,44,45]]
def s7_d_3:=[[w107,w82,w4,w0],[w107,w21,w564,w0],[w294,w2,w21,w0],[w2,w236,w21,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [4]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4:=[[w9,w132,w2,w4,w0],[w9,w109,w2,w4,w0],[w132,w2,w54,w4,w3],[w132,w2,w21,w4,w0],[w132,w2,w4,w6,w3],[w84,w2,w4,w0,w3],[w26,w109,w2,w4,w3],[w28,w2,w4,w0,w3],[w44,w109,w2,w4,w3],[w107,w2,w21,w4,w0],[w107,w2,w4,w0,w3],[w107,w21,w4,w0],[w107,w4,w0,w3],[w226,w2,w4,w0,w3],[w226,w54,w4,w0,w3],[w226,w4,w0,w3],[w82,w2,w21,w4,w0],[w82,w2,w4,w0,w3],[w498,w2,w4,w0,w3],[w294,w2,w4,w0,w3],[w503,w2,w4,w0,w3],[w517,w2,w4,w0,w3],[w521,w2,w4,w0,w3],[w300,w109,w4,w0,w3],[w109,w2,w54,w4,w3],[w109,w2,w21,w4,w0],[w109,w2,w4,w6,w3],[w303,w2,w4,w0,w3],[w303,w4,w0,w3],[w304,w2,w4,w0,w3],[w2,w315,w4,w0,w3],[w2,w236,w4,w0,w3],[w2,w21,w4,w0,w111],[w54,w4,w329,w0,w3],[w21,w4,w19,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 60 [0xe4020e4203104903,0xb1147b4716b1a410,0xe06810076637b16,0x619610511b11b348,0x2e410b1]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 35 = s7_d_4.length := rfl
def s7_d_5:=[[w9,w2,w4,w0],[w132,w2,w4,w0,w3],[w26,w2,w4,w0,w3],[w44,w2,w4,w0,w3],[w300,w2,w4,w0,w3],[w109,w2,w4,w0,w3],[w529,w2,w4,w0,w3],[w2,w54,w4,w0,w3],[w2,w21,w4,w0],[w2,w21,w4,w0,w3],[w2,w4,w6,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 35) (nx := s7_x_4) (decHints s7_P 230 [0x70ba1e01e20201e2,0x2133fc005351e00b,0x552b79580e356312,0x553b12210e05dc33,0x1ccbc10e3112e0,0xe212154b2122ec,0xe01221ac555b030,0x338c005b35003cb3,0xdb1b3350e3cb1221,0x7c001324bfbaeb3b,0x5b2121321e39c151,0x58db34c3c2c31d3,0x2d410e050012210e,0x20494eb42e010cab,0xbb31311e05c10d10,0xc1510212214031c1,0x38b3112210222e06,0x10e2109b01212bfb,0x11e2]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 11 = s7_d_5.length := rfl
def s7_d_6:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 11) (nx := s7_x_5) (decHints s7_P 26 [0xb3233b3a38b3002b,0x22bb07204bab0809,9]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 7 := lowSearch s7_B s7_l_6 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1:=[[w4,w644],[w580,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2:=[[w132,w4,w0],[w286,w4,w0],[w4,w46,w0],[w4,w0,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [1]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3:=[[w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [786]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 4539134736135503614
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s9_QM : List Nat := [1,256,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 15 12 4 16 18764998447377 281474976710655 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x5e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 4534631067787607790
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,16,256,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x4e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 16918030148870662856
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s11_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 9842767174326323352
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,128,2048,32768]
def s12_QM : List Nat := [1,2,4,32,64,256,512,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0xae0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 17213583384201326306
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s13_QM : List Nat := [1,4,8,16,256,4096]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1079191527864536826
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,32,64,128,512,1024,2048]
def s14_QM : List Nat := [1,4,256,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x5e0]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 16928163402653428460
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
def s15_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s15_QM : List Nat := [1,2,16,256,1024,4096]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4:=[[w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 1079452928164166840
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,2,4,3],false) := mkSlice (w := 1) s16_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,4,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (14757395258967641292,5,[0,3,2,4],false) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (17361641481138401520,5,[3,4,1,0],true) := mkSlice (w := 4) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (71777214294589695,5,[0,2,4,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (18374966859414961920,5,[1,0,2,4],false) := mkSlice (w := 8) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s16_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_9 : SliceProp true s16_R s16_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_10 : SliceProp true s16_R s16_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_11 : SliceProp true s16_R s16_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s16_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_12 : SliceProp true s16_R s16_T (5787213827046133840,4,[3,4,1],true) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_13 : SliceProp true s16_R s16_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_14 : SliceProp true s16_R s16_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_15 : SliceProp true s16_R s16_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_16 : SliceProp true s16_R s16_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_17 : SliceProp true s16_R s16_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_18 : SliceProp true s16_R s16_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_19 : SliceProp true s16_R s16_T (93823560602965,3,[3,2,1],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_20 : SliceProp true s16_R s16_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s16_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_21 : SliceProp true s16_R s16_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s16_B s4_B s4_L (by decide +kernel)
def s16_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false),(12297829382473034410,5,[1,2,4,3],false),(3689348814741910323,5,[0,2,4,3],false),(14757395258967641292,5,[0,3,2,4],false),(17361641481138401520,5,[3,4,1,0],true),(71777214294589695,5,[0,2,4,1],false),(18374966859414961920,5,[1,0,2,4],false),(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[2,1,0,3],false),(2459565876494606882,4,[2,4,3],false),(4919131752989213764,4,[3,2,4],false),(5787213827046133840,4,[3,4,1],true),(13889313184910721216,4,[0,3,4],false),(12249977906276641280,4,[1,2,4],false),(3674993371882992384,4,[0,2,4],false),(6148820867675914240,4,[1,2,3],false),(14757170082422194176,4,[0,2,3],false),(6124988953138320640,3,[1,2,4],false),(93823560602965,3,[3,2,1],false),(3689292520605548544,3,[0,2,3],false),(1095216660735,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_21
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(3,[]),(5,[]),(4,[]),(13,[]),(10,[]),(6,[]),(7,[]),(8,[]),(11,[]),(15,[]),(12,[]),(9,[]),(14,[]),(17,[]),(0,[]),(21,[]),(16,[]),(19,[]),(20,[]),(11,[(0,1,2)]),(13,[(1,0,1)]),(13,[(1,0,2)]),(0,[(0,1,3)]),(18,[]),(10,[(0,0,2)]),(12,[(3,0,2)]),(0,[(0,1,2)]),(0,[(0,1,3),(2,0,4)]),(17,[(1,0,1)]),(17,[(1,0,2)]),(0,[(0,2,3)]),(0,[(0,1,2),(2,0,4)]),(10,[(0,1,2)]),(12,[(3,1,2)]),(14,[(1,0,1)]),(0,[(0,1,3),(3,4,2)]),(0,[(2,1,2)]),(0,[(3,2,3)]),(14,[(0,1,2)]),(15,[(2,0,1)]),(16,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2),(0,1,2)]),(0,[(0,2,3),(2,1,4)]),(0,[(2,0,2)]),(0,[(3,2,3),(3,4,0)]),(0,[(3,2,3),(3,4,1)]),(0,[(0,0,3)]),(14,[(3,1,2)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,0,1)]),(0,[(2,1,3)]),(0,[(2,0,2),(0,2,3)]),(12,[(1,1,2)]),(14,[(1,0,2)]),(16,[(0,0,2)]),(0,[(0,1,3),(1,0,4)]),(0,[(2,0,2),(3,4,1)]),(0,[(0,1,2),(0,0,2)]),(14,[(2,1,2)]),(0,[(0,2,3),(0,0,2)]),(10,[(2,0,2)]),(15,[(1,0,1)]),(16,[(1,0,1)]),(0,[(2,0,2),(0,1,3)]),(0,[(2,1,2),(0,0,2)]),(10,[(2,1,2)]),(0,[(0,0,2),(3,4,1)]),(0,[(0,1,3),(0,0,2)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,1,3),(2,0,4),(3,5,1)]),(0,[(2,0,2),(3,4,1),(0,1,3)]),(11,[(2,1,2)]),(11,[(3,1,2)]),(12,[(1,0,2)]),(13,[(2,0,1)]),(13,[(2,0,2)]),(14,[(2,0,1)]),(0,[(0,0,3),(3,4,2)]),(0,[(0,1,3),(1,4,2)]),(0,[(2,1,3),(0,0,2)]),(0,[(3,2,3),(0,0,2)]),(0,[(0,1,3),(2,0,4),(3,4,2)]),(14,[(2,0,2)]),(17,[(2,0,1)]),(17,[(2,0,2)]),(0,[(0,0,1),(3,4,2)]),(0,[(0,0,3),(3,4,1)]),(0,[(2,1,2),(3,4,0)]),(0,[(2,1,3),(2,0,2)]),(0,[(0,0,2),(3,4,1),(0,1,3)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,7,10,12,13,14,15,17,19,20,21,22,23,25,26,27],[0,1,2,6,8,9,16,18,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,32,128,1024,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728]
def s16_QM : List Nat := [1,2,4,64,256,512,65536,262144,16777216,268435456,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 93 93 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[5,0,3,2,1,4,6,7,11,8,10,9,12,15,14,17],[13,18,19,20,16,21,22,23,24,26,28,29,27,25,30,31],[32,33,34,36,37,38,35,39,40,42,142,43,41,44,96,45],[102,222,279,111,154,300,325,46,95,168,204,957,93,101,104,105],[112,118,120,172,187,189,364,47,98,99,100,103,107,109,114,115],[117,125,130,134,136,137,140,141,149,190,241,818,48,94,97,106],[108,110,116,119,122,123,127,138,143,144,151,157,161,182,185,261],[366,389,410,457,478,579,634,1010,49,50,51,113,128,129,131,132],[133,135,147,150,159,160,162,165,166,167,169,171,186,188,191,197],[214,215,230,231,240,249,262,267,289,297,301,311,322,343,357,362],[387,412,415,431,460,565,632,806,52,53,54,121,124,126,139,145],[158,164,176,181,196,198,203,216,224,227,229,232,233,234,238,239],[246,250,257,263,276,277,288,298,299,310,314,334,337,344,345,349],[355,359,374,388,404,413,434,451,452,461,483,484,510,599,629,636],[677,699,704,705,791,825,863,898,922,55,57,58,59,148,152,153],[155,156,163,173,174,180,183,201,207,209,211,213,220,221,225,226],[237,242,251,256,264,265,274,275,278,280,284]]
def s16_d_3:=[[w155,w55,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 1 = s16_d_3.length := rfl
def s16_d_4:=[[w30,w16,w19,w0,w1],[w14,w17,w4,w19,w0],[w14,w4,w19,w0,w48],[w92,w2,w29,w7,w1],[w92,w2,w127,w15,w1],[w92,w2,w0,w146,w1],[w92,w2,w0,w15,w149],[w9,w155,w2,w5,w1],[w9,w155,w2,w0,w1],[w9,w17,w2,w5,w7],[w9,w2,w5,w258,w1],[w9,w2,w5,w7,w48],[w9,w2,w0,w359,w1],[w9,w2,w0,w146,w1],[w9,w29,w12,w7,w1],[w20,w171,w4,w0,w1],[w16,w197,w4,w19,w1],[w16,w133,w4,w11,w1],[w16,w55,w2,w4,w3],[w16,w200,w4,w0,w11],[w16,w4,w139,w19,w1],[w16,w4,w140,w0,w11],[w16,w4,w0,w39,w11],[w16,w19,w0,w1,w10],[w43,w34,w13,w0,w1],[w43,w13,w0,w12,w1],[w43,w2,w201,w0,w1],[w43,w2,w0,w146,w1],[w43,w119,w0,w15,w1],[w43,w127,w12,w15,w1],[w43,w0,w121,w15,w1],[w43,w0,w12,w15,w149],[w45,w244,w0,w1],[w418,w276,w0,w35,w1],[w93,w5,w39,w7,w3],[w195,w55,w5,w7,w3],[w277,w81,w21,w0,w1],[w34,w13,w31,w47,w3],[w279,w81,w21,w0,w1],[w280,w4,w0,w11,w1],[w13,w2,w335,w0,w1],[w116,w55,w2,w5,w3],[w116,w5,w12,w3,w10],[w28,w0,w654,w3,w1],[w28,w0,w350,w3,w1],[w28,w0,w351,w3,w1],[w155,w2,w5,w3,w10],[w171,w4,w0,w692,w1],[w281,w4,w0,w11,w1],[w117,w103,w7,w3,w1],[w27,w55,w2,w7,w3],[w27,w12,w7,w3,w10],[w55,w2,w29,w7,w3],[w55,w5,w12,w7,w3],[w49,w2,w33,w0,w3],[w49,w4,w0,w660,w3],[w81,w2,w64,w0,w1],[w81,w2,w19,w0,w1],[w81,w19,w0,w1],[w224,w2,w5,w7,w3],[w467,w19,w0,w3,w1],[w118,w2,w33,w70,w1],[w2,w33,w70,w147,w1],[w2,w4,w335,w0,w1],[w2,w29,w7,w65,w10],[w2,w5,w258,w3,w10],[w2,w5,w209,w3,w1],[w2,w5,w7,w3,w367],[w2,w0,w209,w8,w1],[w119,w5,w7,w3,w10],[w4,w19,w603,w0,w1],[w4,w19,w0,w691,w1],[w4,w5,w663,w12,w3],[w19,w41,w0,w1,w10],[w19,w0,w211,w1],[w29,w12,w7,w3,w10],[w5,w121,w7,w3,w10],[w0,w35,w209,w73,w1],[w0,w256,w73,w1],[w67,w12,w7,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 1) (nx := s16_x_3) (decHints s16_P 24 [0xeaba8b0ebb0e4b8,0x40df4b10f10f0ebb,0xb8b4b4babbb4bbbd,0xeb4]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 80 = s16_d_4.length := rfl
def s16_d_5_0:=[[w270,w72,w2,w4,w0,w1],[w270,w72,w2,w4,w3,w1],[w30,w16,w18,w2,w4,w3],[w30,w16,w2,w21,w0,w1],[w30,w275,w0,w35,w1],[w30,w173,w2,w0,w3,w1],[w30,w2,w0,w349,w1],[w30,w19,w6,w0,w1],[w30,w19,w0,w8,w1],[w30,w0,w22,w37,w3,w1],[w30,w0,w35,w73,w1],[w190,w197,w4,w0,w3,w1],[w190,w4,w19,w6,w0,w1],[w190,w4,w19,w5,w0,w3],[w99,w16,w2,w4,w0,w3],[w99,w26,w2,w0,w8,w3],[w99,w13,w2,w5,w0,w3],[w99,w27,w2,w4,w0,w3],[w99,w2,w4,w29,w0,w3],[w99,w4,w5,w0,w12,w3],[w14,w105,w4,w0,w22,w3],[w14,w9,w17,w2,w4,w0],[w14,w9,w2,w4,w0,w48],[w14,w20,w4,w19,w0,w1],[w14,w194,w2,w0,w39,w3],[w14,w18,w2,w33,w0,w3],[w14,w72,w2,w4,w3,w1],[w14,w17,w32,w2,w4,w0],[w14,w17,w2,w21,w4,w0],[w14,w17,w2,w4,w0,w11],[w14,w17,w2,w4,w40,w3],[w14,w178,w2,w66,w0,w3],[w14,w32,w2,w4,w0,w48],[w14,w32,w2,w120,w0,w3],[w14,w2,w308,w4,w0,w3],[w14,w2,w200,w4,w0,w3],[w14,w2,w66,w120,w0,w3],[w14,w2,w21,w4,w0,w48],[w14,w2,w4,w205,w0,w3],[w14,w2,w4,w0,w207,w3],[w14,w2,w4,w0,w48,w11],[w14,w66,w4,w0,w3,w11],[w14,w4,w205,w19,w0,w3],[w14,w4,w19,w6,w0,w1],[w14,w4,w6,w40,w11,w1],[w14,w4,w0,w207,w22,w3],[w14,w4,w0,w208,w3,w1],[w14,w4,w0,w39,w12,w3],[w14,w4,w0,w39,w3,w11],[w14,w19,w0,w3,w10],[w105,w17,w2,w4,w0,w3],[w105,w17,w4,w0,w22,w3],[w105,w4,w5,w0,w22,w3],[w105,w4,w0,w22,w263,w1],[w105,w4,w0,w22,w3,w91],[w105,w0,w22,w37,w3,w1],[w68,w16,w2,w4,w0,w3],[w68,w13,w2,w5,w0,w3],[w68,w28,w2,w6,w0,w3],[w68,w27,w2,w4,w0,w3],[w68,w17,w2,w4,w0,w3],[w68,w2,w4,w29,w0,w3],[w68,w2,w4,w6,w0,w263],[w68,w2,w4,w334,w0,w3],[w68,w4,w5,w0,w12,w3],[w152,w17,w2,w4,w0,w3],[w152,w17,w2,w0,w37,w3],[w152,w4,w0,w22,w3,w1],[w152,w0,w22,w37,w3,w1],[w153,w17,w2,w4,w0,w3],[w153,w2,w4,w0,w3,w48],[w153,w4,w0,w22,w3,w1],[w42,w2,w33,w41,w0,w1],[w69,w13,w2,w5,w0,w3],[w69,w157,w2,w4,w0,w3],[w69,w17,w2,w4,w0,w3],[w69,w17,w2,w4,w0,w11],[w69,w2,w4,w0,w250,w3],[w69,w2,w4,w0,w71,w3],[w69,w4,w5,w0,w12,w3],[w69,w4,w5,w0,w40,w3],[w69,w4,w0,w39,w3],[w165,w17,w2,w4,w0,w3],[w166,w17,w2,w4,w0,w3],[w92,w43,w2,w0,w15,w1],[w92,w34,w13,w0,w3,w1],[w92,w13,w2,w29,w0,w1],[w92,w2,w4,w29,w0,w1],[w92,w2,w5,w7,w3,w1],[w92,w2,w0,w15,w3,w1],[w271,w49,w2,w4,w0,w3],[w271,w49,w2,w4,w3,w1],[w86,w16,w2,w4,w0,w1],[w86,w17,w2,w4,w0,w1],[w86,w2,w4,w29,w0,w1],[w86,w2,w4,w70,w0,w1],[w86,w2,w6,w0,w37,w1],[w86,w2,w5,w7,w3,w1],[w86,w2,w0,w7,w8,w1],[w86,w0,w35,w7,w73,w1],[w167,w94,w2,w4,w3,w1],[w167,w2,w4,w6,w11,w1],[w399,w2,w4,w0,w3,w1],[w9,w83,w2,w5,w7,w1],[w9,w83,w2,w0,w15,w1],[w9,w20,w2,w5,w7,w1],[w9,w16,w26,w2,w0,w1],[w9,w16,w18,w2,w4,w1],[w9,w16,w2,w319,w0,w1],[w9,w16,w2,w4,w50,w1],[w9,w16,w2,w4,w5,w1],[w9,w16,w2,w4,w0,w1],[w9,w16,w2,w4,w78,w1],[w9,w16,w2,w322,w0,w1],[w9,w16,w2,w0,w7,w1],[w9,w419,w0,w98,w3,w1],[w9,w34,w13,w0,w3,w1],[w9,w34,w4,w29,w0,w1],[w9,w34,w5,w7,w3,w1],[w9,w84,w17,w4,w0,w1],[w9,w26,w17,w2,w0,w1],[w9,w26,w2,w29,w0,w1],[w9,w13,w2,w29,w0,w1],[w9,w28,w17,w2,w0,w1],[w9,w18,w2,w4,w41,w1],[w9,w18,w2,w98,w3,w1],[w9,w158,w2,w4,w0,w8],[w9,w17,w2,w4,w5,w0],[w9,w17,w2,w4,w0,w89],[w9,w17,w2,w4,w0,w1],[w9,w17,w2,w4,w0,w61],[w9,w17,w2,w0,w37,w1],[w9,w17,w2,w0,w7,w1],[w9,w17,w4,w0,w22,w1],[w9,w2,w4,w41,w5,w1],[w9,w2,w4,w621,w0,w1],[w9,w2,w4,w5,w0,w48],[w9,w2,w29,w5,w7,w1],[w9,w2,w29,w0,w15,w1],[w9,w2,w29,w0,w7,w1],[w9,w2,w6,w5,w7,w1],[w9,w2,w6,w0,w184,w1],[w9,w2,w6,w0,w98,w1],[w9,w2,w41,w0,w360,w1],[w9,w2,w41,w0,w7,w1],[w9,w2,w50,w0,w35,w1],[w9,w2,w5,w98,w3,w1],[w9,w2,w5,w7,w3,w89],[w9,w2,w0,w35,w98,w1],[w9,w2,w0,w257,w1],[w9,w2,w0,w184,w1],[w9,w2,w0,w98,w8,w1],[w9,w2,w0,w7,w48,w1],[w9,w4,w29,w0,w12,w1],[w9,w6,w0,w22,w7,w1],[w9,w5,w12,w7,w3,w1],[w9,w0,w22,w37,w1],[w9,w0,w12,w15,w3,w1],[w9,w0,w35,w7,w73,w1],[w216,w20,w2,w4,w0,w1],[w216,w2,w4,w6,w0,w1],[w404,w2,w60,w0,w104,w1],[w122,w16,w2,w4,w0,w1],[w122,w17,w2,w4,w0,w1],[w122,w2,w4,w29,w0,w1],[w217,w26,w2,w0,w3,w1],[w83,w43,w2,w0,w15,w1],[w83,w2,w4,w0,w67,w1],[w83,w2,w5,w7,w3,w10],[w20,w100,w2,w4,w0,w1],[w20,w49,w2,w4,w3,w1],[w20,w32,w2,w0,w15,w1],[w20,w2,w237,w4,w0,w1],[w20,w2,w4,w0,w67,w1],[w20,w2,w4,w0,w361,w1],[w20,w2,w4,w0,w214,w1],[w20,w2,w0,w15,w11,w1],[w20,w4,w19,w5,w0,w1],[w20,w19,w0,w1,w10],[w191,w2,w4,w0,w371,w1],[w191,w2,w4,w0,w11,w1],[w16,w57,w2,w4,w0,w1],[w16,w45,w2,w4,w0,w1],[w16,w87,w2,w4,w0,w1],[w16,w133,w2,w4,w3,w1],[w16,w94,w2,w4,w3,w1],[w16,w94,w2,w4,w11,w1],[w16,w282,w2,w4,w3,w1],[w16,w223,w2,w4,w3,w1],[w16,w156,w2,w4,w3,w1],[w16,w225,w2,w4,w3,w1],[w16,w291,w2,w4,w0,w3],[w16,w53,w4,w0,w11,w1],[w16,w63,w4,w0,w3,w1],[w16,w108,w2,w4,w0,w1],[w16,w2,w77,w4,w0,w1],[w16,w2,w200,w4,w0,w3],[w16,w2,w21,w0,w1,w10],[w16,w2,w33,w0,w3,w1],[w16,w2,w64,w4,w0,w1],[w16,w2,w4,w19,w0,w1],[w16,w2,w4,w140,w0,w3],[w16,w2,w4,w60,w11,w1],[w16,w2,w4,w5,w3,w10],[w16,w2,w4,w0,w47,w3],[w16,w2,w4,w0,w39,w3],[w16,w2,w4,w0,w3,w62],[w16,w2,w4,w0,w186,w1],[w16,w2,w4,w0,w11,w1],[w16,w2,w4,w59,w3,w1],[w16,w2,w4,w78,w3,w1],[w16,w2,w4,w344,w3,w1],[w16,w2,w4,w102,w3,w1],[w16,w2,w101,w0,w3,w1],[w16,w309,w4,w0,w11,w1],[w16,w4,w19,w0,w1],[w16,w4,w46,w0,w11,w1],[w16,w4,w0,w40,w11,w1],[w273,w2,w4,w0,w3,w1],[w273,w2,w4,w59,w3,w1],[w406,w2,w4,w0,w3,w1],[w407,w2,w4,w5,w0,w1],[w409,w2,w4,w0,w3,w1],[w168,w27,w2,w4,w0,w1],[w168,w2,w4,w0,w74,w1],[w410,w2,w4,w0,w3,w1],[w43,w34,w4,w5,w0,w1],[w43,w34,w5,w0,w15,w1],[w43,w13,w2,w5,w0,w1],[w43,w27,w2,w4,w0,w1],[w43,w27,w2,w0,w15,w1],[w43,w134,w2,w0,w15,w1],[w43,w2,w4,w29,w0,w1],[w43,w2,w4,w127,w5,w1],[w43,w2,w4,w5,w0,w149],[w43,w2,w4,w0,w67,w1],[w43,w2,w29,w0,w15,w1],[w43,w2,w127,w5,w15,w1],[w43,w2,w5,w0,w15,w149],[w43,w2,w0,w67,w15,w1],[w43,w2,w0,w12,w15,w1],[w43,w2,w0,w97,w1],[w43,w2,w0,w15,w65,w1],[w43,w4,w5,w0,w12,w1],[w43,w5,w0,w12,w15,w1],[w43,w0,w12,w15,w3,w1],[w43,w0,w12,w15,w1],[w57,w13,w2,w5,w0,w1],[w57,w27,w2,w4,w0,w1],[w57,w17,w2,w4,w0,w1],[w57,w2,w4,w29,w0,w1],[w57,w2,w4,w6,w5,w1],[w57,w2,w4,w5,w0,w149],[w57,w2,w4,w0,w343,w1],[w57,w2,w0,w98,w1],[w57,w4,w5,w0,w12,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 80) (nx := s16_x_4) (decHints s16_P 480 [0x50dfbc4b10f84b8d,0xb80eb04b0ea4b4b7,0xe4b2e84b8a4b0084,0x8e4f4b0e84b4b880,0x84b8b10f4b8b4b4b,0x5f4b0eeb4b0bbb8,0xbaaf30df4baa4b4b,0x63427bf1b4beb0e4,0xbbdd8283b46cb34,0xdd00bb01b22f074f,0x22fbb28bbbb23b00,0xb3bcb23bbb3b4b3b,0xb8b118b8b0e4bbb4,0x421b4621e8bbbbb8,0x601b41c60bc6028c,0x24b0b1b6cb58b3b9,0xc66ec63b64b0bbb6,0xb0e1b3b44666b663,0xf4b32f04b2b64b4,0xdd0f54f5bec0bbce,0xa4b00b3d2b3d6bf3,0xaa0dfa13fab2b94f,0xf30f42f330f01f07,0x3b5becbc0ba40f20,0x5d3042f40f140dfa,0xf3d30f83b7303b5d,0x5deb820f85df0f11,0x2b2baeb82001ceb0,0x82b82b33888caeb3,0xf2b33808eb2b2b8,0x80ff30df2c11fcb3,0xb5b3c0bcb2211f3c,0xf6bf70fa07f34bb4,0x3b4b3a4f57fabb4,0xb852f3bbb8bb4b28,0x78300882ebb84b84,0xf50f633bd30df62f,0x8d4b7b031f274b72,0x10f72f882250f41f,0x1f262f4b4b21f04f,0xab8aaba3b141f7b3,0xab51fcbab51fa3b5,0xb82fcb8851f60f03,0x2b83b77803b83a3,0x2b92f32f8aa2f83,0x3b84b2b0817fe0f8,0x4ba2b2b33083ab3b,0x60fcb4b5b30b00aa,0xb3c0bcb3c60faa3c,0x7f3c4b4b92fcb4b5,0xdf3abcb3b3bcbcb1,0x77803b83a3bbcf30,0xdfcb02baa8ca583b,0xaf30]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1:=[[w57,w4,w0,w35,w73,w1],[w169,w36,w2,w0,w3,w1],[w169,w32,w2,w4,w0,w1],[w169,w2,w4,w0,w11,w1],[w411,w4,w5,w0,w12,w1],[w23,w49,w2,w4,w0,w3],[w23,w159,w2,w4,w0,w1],[w23,w2,w4,w0,w67,w1],[w23,w19,w0,w1,w10],[w45,w431,w4,w127,w0,w1],[w45,w84,w4,w6,w0,w1],[w45,w13,w2,w5,w0,w1],[w45,w27,w2,w4,w0,w1],[w45,w17,w2,w4,w0,w1],[w45,w136,w21,w0,w1],[w45,w2,w4,w29,w0,w1],[w45,w2,w4,w127,w5,w1],[w45,w2,w4,w5,w0,w8],[w45,w2,w4,w0,w345,w1],[w45,w2,w0,w35,w1],[w45,w2,w0,w666,w1],[w45,w4,w5,w0,w12,w1],[w45,w19,w0,w1,w10],[w170,w27,w2,w4,w0,w1],[w417,w2,w4,w0,w8,w3],[w192,w2,w33,w0,w3,w1],[w87,w2,w33,w0,w1],[w87,w2,w4,w333,w0,w3],[w87,w2,w4,w333,w0,w1],[w87,w2,w4,w41,w0,w1],[w87,w2,w4,w0,w102,w1],[w87,w2,w4,w0,w346,w3],[w87,w2,w4,w0,w346,w1],[w87,w2,w4,w0,w85,w1],[w193,w2,w4,w0,w73,w1],[w193,w4,w0,w73,w1],[w276,w2,w0,w35,w1],[w93,w172,w4,w0,w3,w1],[w93,w2,w5,w0,w3,w10],[w93,w2,w5,w7,w3,w1],[w93,w2,w0,w15,w3,w1],[w93,w4,w5,w0,w39,w3],[w93,w5,w0,w12,w3,w10],[w93,w5,w12,w7,w3,w1],[w93,w0,w12,w15,w3,w1],[w425,w4,w0,w39,w3],[w195,w55,w4,w5,w0,w3],[w195,w55,w4,w0,w3,w1],[w195,w4,w5,w0,w3,w1],[w427,w159,w4,w0,w3,w1],[w277,w81,w4,w0,w3,w1],[w278,w219,w0,w3,w1],[w428,w55,w4,w5,w0,w3],[w123,w13,w31,w3,w1],[w123,w13,w0,w3,w1],[w123,w44,w4,w31,w3,w1],[w123,w117,w4,w31,w3,w1],[w123,w117,w4,w0,w3,w1],[w123,w31,w7,w3,w1],[w34,w13,w4,w31,w3,w1],[w34,w13,w4,w0,w47,w3],[w34,w13,w4,w0,w3,w1],[w34,w13,w5,w0,w3,w10],[w34,w13,w5,w7,w3,w1],[w34,w13,w31,w3,w1],[w34,w13,w0,w47,w3],[w34,w13,w0,w15,w3,w1],[w34,w13,w0,w3,w150,w1],[w34,w13,w0,w3,w79,w1],[w34,w13,w0,w3,w1],[w34,w13,w0,w3,w10],[w34,w13,w7,w3,w1],[w34,w116,w4,w5,w3,w1],[w34,w124,w4,w0,w3,w1],[w34,w124,w0,w3,w1],[w34,w175,w4,w0,w3,w1],[w34,w55,w4,w5,w0,w3],[w34,w203,w4,w0,w3,w1],[w34,w126,w4,w0,w3,w1],[w34,w126,w0,w3,w1],[w34,w4,w0,w67,w3,w1],[w429,w4,w0,w22,w3,w1],[w430,w159,w4,w0,w3,w1],[w196,w28,w0,w3,w1],[w196,w18,w4,w50,w3,w1],[w279,w81,w4,w0,w3,w1],[w84,w28,w0,w3,w1,w151],[w84,w28,w0,w3,w1,w10],[w84,w81,w4,w0,w3,w1],[w84,w4,w141,w0,w3,w1],[w432,w4,w0,w3,w1],[w218,w28,w2,w0,w3,w1],[w218,w4,w6,w0,w11,w1],[w433,w4,w0,w3,w1],[w280,w2,w4,w0,w3,w1],[w154,w2,w31,w71,w3,w1],[w154,w2,w71,w147,w3,w1],[w26,w63,w0,w8,w3,w1],[w26,w2,w5,w0,w3,w61],[w26,w2,w0,w67,w3,w1],[w26,w2,w0,w8,w3,w114],[w26,w2,w0,w3,w266,w1],[w26,w88,w0,w8,w3,w1],[w220,w222,w2,w0,w3,w1],[w13,w27,w2,w31,w3,w1],[w13,w27,w2,w0,w3,w10],[w13,w27,w2,w0,w3,w25],[w13,w27,w2,w0,w150,w1],[w13,w27,w2,w7,w3,w1],[w13,w174,w2,w0,w3,w1],[w13,w100,w2,w0,w3,w1],[w13,w175,w2,w0,w3,w1],[w13,w18,w2,w31,w3,w1],[w13,w55,w2,w5,w0,w3],[w13,w55,w2,w0,w3,w1],[w13,w49,w2,w0,w3],[w13,w49,w2,w0,w3,w1],[w13,w49,w2,w3,w1],[w13,w24,w2,w5,w47,w3],[w13,w38,w2,w5,w31,w3],[w13,w292,w2,w0,w3,w1],[w13,w489,w2,w5,w3,w1],[w13,w492,w2,w5,w0,w3],[w13,w63,w5,w0,w3,w1],[w13,w2,w29,w0,w3,w10],[w13,w2,w29,w7,w3,w1],[w13,w2,w5,w31,w47,w3],[w13,w2,w5,w31,w3,w10],[w13,w2,w5,w0,w650,w3],[w13,w2,w5,w0,w3,w61],[w13,w2,w5,w0,w3,w62],[w13,w2,w5,w0,w3,w115],[w13,w2,w5,w59,w3,w1],[w13,w2,w5,w78,w3,w1],[w13,w2,w5,w47,w7,w3],[w13,w2,w5,w128,w3,w1],[w13,w2,w0,w67,w3,w1],[w13,w2,w0,w253,w3,w1],[w13,w2,w0,w97,w1],[w13,w2,w0,w35,w1],[w13,w2,w0,w146,w3,w1],[w13,w2,w0,w8,w3,w25],[w13,w2,w0,w51,w1],[w13,w5,w0,w12,w3,w10],[w13,w5,w12,w7,w3,w1],[w13,w0,w12,w15,w3,w1],[w13,w0,w12,w3,w52,w1],[w13,w0,w12,w3,w1,w25],[w438,w2,w0,w3,w1],[w116,w2,w5,w3,w10],[w116,w4,w5,w12,w3,w1],[w116,w4,w0,w12,w3,w1],[w221,w157,w2,w0,w3,w1],[w28,w18,w2,w50,w3,w1],[w28,w455,w2,w0,w3,w1],[w28,w72,w2,w0,w1],[w28,w17,w2,w0,w3,w151],[w28,w17,w2,w0,w11,w1],[w28,w17,w2,w0,w52,w1],[w28,w176,w2,w0,w3,w1],[w28,w198,w2,w0,w3,w1],[w28,w81,w2,w0,w3,w1],[w28,w509,w6,w0,w3,w1],[w28,w63,w6,w0,w3,w1],[w28,w2,w5,w0,w3,w151],[w28,w2,w5,w7,w3,w1],[w28,w2,w0,w674,w3,w1],[w28,w0,w22,w3,w1,w25],[w124,w2,w5,w0,w3,w10],[w124,w2,w5,w7,w3,w1],[w124,w2,w0,w15,w3,w1],[w440,w2,w0,w15,w3,w1],[w155,w2,w4,w5,w3,w1],[w155,w2,w4,w0,w3,w1],[w197,w4,w19,w0,w8,w1],[w171,w2,w4,w0,w3,w1],[w171,w4,w19,w0,w3,w1],[w171,w4,w0,w3,w1],[w133,w4,w0,w8,w11,w1],[w172,w4,w0,w12,w3,w1],[w172,w4,w0,w3,w11,w1],[w173,w4,w6,w0,w11,w1],[w173,w4,w0,w11,w1],[w281,w2,w4,w0,w3,w1],[w44,w4,w31,w103,w3,w1],[w222,w2,w0,w210,w3,w1],[w117,w2,w4,w31,w8,w1],[w117,w2,w31,w7,w3,w1],[w117,w4,w31,w103,w3,w1],[w117,w4,w0,w103,w3,w1],[w443,w49,w2,w4,w0,w3],[w27,w55,w2,w4,w0,w3],[w27,w49,w2,w4,w0,w3],[w27,w24,w4,w12,w3,w1],[w27,w63,w4,w0,w3,w1],[w27,w2,w4,w31,w3,w1],[w27,w2,w4,w0,w3,w62],[w27,w2,w4,w0,w3,w114],[w27,w2,w4,w0,w163,w1],[w27,w2,w4,w0,w112,w1],[w27,w2,w4,w0,w185,w1],[w27,w2,w4,w0,w150,w1],[w27,w2,w4,w59,w3,w1],[w27,w2,w5,w7,w3,w10],[w27,w88,w4,w0,w3,w1],[w27,w4,w0,w12,w3,w10],[w27,w4,w0,w12,w3,w25],[w27,w4,w12,w7,w3,w1],[w444,w2,w4,w0,w3,w1],[w445,w2,w4,w0,w3,w1],[w174,w4,w0,w12,w3,w1],[w446,w2,w4,w0,w3,w1],[w94,w2,w4,w248,w3,w1],[w94,w2,w4,w58,w3,w1],[w447,w2,w4,w0,w3,w1],[w100,w2,w4,w6,w0,w1],[w100,w2,w4,w0,w3,w1],[w100,w2,w0,w15,w3,w1],[w100,w4,w46,w0,w3,w1],[w100,w4,w0,w12,w3,w1],[w100,w4,w0,w40,w3,w1],[w175,w4,w0,w12,w3,w1],[w18,w24,w2,w64,w3,w1],[w18,w287,w2,w4,w3,w1],[w18,w118,w2,w33,w3,w1],[w18,w118,w2,w4,w3,w1],[w18,w299,w2,w4,w3,w1],[w18,w2,w33,w147,w3,w1],[w18,w2,w4,w206,w3,w1],[w18,w2,w4,w338,w3,w1],[w18,w2,w4,w31,w8,w3],[w18,w4,w50,w162,w3,w1],[w18,w4,w31,w103,w3,w1],[w448,w2,w4,w5,w0,w3],[w156,w2,w33,w0,w3,w1],[w156,w2,w4,w41,w3,w1],[w449,w2,w4,w5,w0,w3],[w55,w36,w2,w5,w0,w3],[w55,w2,w4,w29,w0,w3],[w55,w2,w4,w5,w31,w3],[w55,w2,w4,w0,w8,w3],[w55,w2,w5,w7,w3],[w55,w4,w5,w0,w12,w3],[w55,w4,w0,w12,w3,w1],[w49,w2,w4,w598,w0,w3],[w49,w2,w4,w0,w8,w3],[w49,w2,w4,w0,w74,w3],[w49,w2,w4,w0,w3,w112],[w49,w2,w4,w0,w3,w369],[w49,w2,w4,w0,w3,w65],[w49,w2,w4,w3,w369,w1],[w49,w4,w0,w12,w3],[w49,w4,w0,w12,w3,w1],[w49,w4,w12,w3,w1],[w451,w2,w4,w0,w3,w1],[w157,w2,w0,w104,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 80) (nx := s16_x_4) (decHints s16_P 685 [0x4f0a3c6cb4ca3aa2,0xe4f8b84b8d4f83b7,0xda3b888b4b0e8b4b,0x8ec440df031da3b1,0xb1e0aa61f8ba0033,0x302b83b7703b83a3,0xaa00aa4ba82b338,0x2b00aa8ca82b330,0x4b8bb8a3c440dfcb,0xbbbaa61fa830dfa8,0x3b3b4b4b0ea8bba8,0xfa4c4b4c0e4b22aa,0xb1e0aa4ba82b3327,0x2b7bab0cb3c0b2b2,0xb2f6cbab800babab,0x2f0eab7b0eabcbcb,0x4663bcb5bab0babb,0x3b4b64b4b0e1b3b4,0x4fcb6b6b1b0e3b4b,0xaa6b3c6cba3c66a1,0x1d0b1d4b1d24f3b6,0x1d66abab6b7bcb4b,0xb4e67b7b1e60b6ec,0xb0eab6babab66aba,0x7b6abab1b0b0eab1,0xb0babecec66ab6ab,0xbab71fab4b7b71fa,0x7bab51f4bab5b0b5,0x5b5eab5bab0bab4b,0x7b3eab0b0b3eab5b,0x4b7babab1bab0b4b,0x1c41c1c66421ba0b,0x1f1c1d291f1c34fa,0xb3b1b24ba24a1d2a,0xb1bebbbeb223b4b4,0x2b0044f422c4b4b7,0xb054f450df30b62b,0x67b0017b0e04b680,0x105b002b0b0e011,0xec0317b0101100b1,0x1f60ab63d7bab606,0x2b0e0840dfab6007,0x60ab62bbc607bec6,0x13ab60ab600bc6bc,0xb2b0184b1ab0b310,0x4b02b0e4b03304b4,0xb033084b804b2b00,0x15bd0f4b0b804b4,0xbab88002b4b00801,0xf4b65b0babab7ba,0x4f1e02b4b000b066,0x64f3c0e081f00ab6,0x61c024b261ccb66,0xc62b16c2f36c2f2b,0x26017b6010262b11,0x20f3137ff0f84b38,0xb1f2a710b21f267f,0x662f24b4b52f1e4b,0xb2bb4c4b2cb3c40b,0xbbb4b4b22bbebebb,0xcbc1f12ebbb3b3bb,0xf6bfd2f0fc6fcfc0,0x73e2f9ce2f6d2fe2,0xba4ba0b70b75abab,0x3c64ba0b4b41b0b4,0x1bcbbb0b5bf19d1c,0x4b47f00ab1b2b12b,0xab8d4b2b70016b8d,0x81fab290df0014f,0x90dfcb1b00d2f47f,0xb1e1b2bf3c4a662,0x45b6b]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2:=[[w452,w2,w4,w0,w3,w1],[w453,w2,w4,w0,w11,w1],[w158,w2,w4,w0,w3,w61],[w158,w4,w0,w162,w3,w1],[w159,w2,w4,w0,w8,w1],[w456,w2,w4,w0,w3,w1],[w457,w72,w2,w4,w0,w1],[w72,w17,w2,w4,w0,w1],[w72,w2,w4,w607,w0,w1],[w72,w2,w4,w0,w48,w1],[w72,w2,w4,w0,w1,w113],[w72,w2,w4,w0,w1,w376],[w72,w2,w4,w0,w1,w91],[w72,w2,w4,w3,w1,w376],[w72,w4,w0,w22,w1],[w458,w2,w4,w0,w1],[w17,w225,w2,w4,w0,w3],[w17,w118,w2,w4,w3,w1],[w17,w500,w4,w0,w3,w1],[w17,w63,w4,w0,w3,w1],[w17,w108,w2,w4,w0,w1],[w17,w2,w77,w4,w0,w1],[w17,w2,w64,w4,w0,w1],[w17,w2,w4,w19,w0,w1],[w17,w2,w4,w5,w7,w3],[w17,w2,w4,w31,w3,w1],[w17,w2,w4,w0,w3,w61],[w17,w2,w4,w0,w3,w113],[w17,w2,w4,w0,w3,w62],[w17,w2,w4,w0,w3,w151],[w17,w2,w4,w0,w130,w1],[w17,w2,w4,w59,w3,w1],[w17,w2,w0,w37,w11,w1],[w17,w88,w4,w0,w3,w1],[w17,w4,w19,w0,w1],[w17,w4,w46,w0,w11,w1],[w17,w4,w0,w22,w11,w1],[w17,w4,w0,w22,w52,w1],[w17,w4,w0,w40,w11,w1],[w459,w2,w4,w0,w3,w1],[w176,w4,w0,w22,w3,w1],[w460,w2,w4,w0,w3,w1],[w198,w2,w0,w37,w3,w1],[w285,w2,w4,w0,w3,w1],[w285,w2,w4,w0,w3,w62],[w81,w36,w2,w0,w3,w1],[w81,w32,w2,w4,w0,w1],[w81,w2,w21,w0,w1],[w81,w2,w4,w0,w11,w1],[w81,w4,w0,w22,w3,w1],[w224,w2,w4,w5,w0,w3],[w224,w2,w4,w0,w3,w1],[w225,w2,w4,w0,w3,w1],[w463,w4,w19,w0,w3,w1],[w466,w0,w3,w1,w10],[w24,w2,w66,w4,w5,w3],[w24,w2,w64,w6,w0,w1],[w24,w2,w64,w5,w3,w1],[w24,w2,w64,w0,w8,w1],[w24,w2,w4,w5,w3,w75],[w24,w4,w5,w39,w12,w3],[w118,w522,w33,w0,w3,w1],[w118,w2,w33,w5,w3,w1],[w118,w2,w0,w147,w3,w1],[w82,w19,w0,w3,w1,w10],[w177,w63,w0,w3,w1],[w177,w2,w0,w51,w1],[w488,w2,w0,w3,w1],[w227,w2,w0,w8,w3,w1],[w292,w2,w0,w3,w1],[w178,w179,w2,w0,w3,w1],[w178,w2,w0,w357,w3,w1],[w36,w5,w0,w12,w3,w10],[w36,w5,w12,w7,w3,w1],[w36,w0,w12,w15,w3,w1],[w497,w66,w120,w0,w3,w1],[w179,w2,w120,w0,w3,w1],[w504,w2,w4,w0,w3,w1],[w228,w0,w12,w15,w3,w1],[w32,w2,w4,w0,w257,w1],[w32,w2,w4,w0,w366,w1],[w296,w2,w4,w6,w0,w1],[w63,w4,w29,w0,w3,w1],[w514,w2,w4,w0,w3,w1],[w229,w2,w4,w6,w0,w1],[w229,w2,w4,w0,w8,w1],[w230,w2,w0,w35,w1],[w108,w2,w5,w7,w3,w1],[w108,w2,w0,w7,w8,w1],[w160,w2,w5,w0,w3,w10],[w160,w2,w5,w7,w3,w1],[w160,w2,w0,w15,w3,w1],[w524,w2,w4,w0,w3,w1],[w305,w2,w4,w0,w8,w1],[w2,w77,w4,w29,w0,w1],[w2,w77,w4,w70,w0,w1],[w2,w77,w4,w0,w74,w1],[w2,w77,w4,w0,w148,w1],[w2,w77,w6,w0,w37,w1],[w2,w77,w5,w7,w3,w1],[w2,w77,w0,w7,w8,w1],[w2,w180,w4,w0,w74,w1],[w2,w180,w0,w15,w3,w1],[w2,w66,w539,w4,w0,w3],[w2,w66,w4,w5,w7,w3],[w2,w233,w4,w6,w0,w1],[w2,w233,w4,w5,w0,w3],[w2,w201,w4,w0,w3,w1],[w2,w201,w0,w15,w3,w1],[w2,w201,w0,w3,w1],[w2,w540,w4,w5,w3,w1],[w2,w181,w5,w0,w3,w10],[w2,w181,w5,w7,w3,w1],[w2,w181,w0,w15,w3,w1],[w2,w312,w0,w15,w3,w1],[w2,w546,w4,w5,w0,w3],[w2,w549,w4,w0,w3,w1],[w2,w552,w4,w0,w3,w1],[w2,w203,w5,w7,w3,w1],[w2,w203,w0,w15,w3,w1],[w2,w21,w41,w0,w1,w10],[w2,w21,w0,w211,w1],[w2,w33,w4,w70,w0,w1],[w2,w33,w325,w0,w3,w1],[w2,w33,w70,w0,w1],[w2,w33,w5,w0,w3,w10],[w2,w33,w5,w0,w3,w25],[w2,w33,w5,w147,w3,w1],[w2,w33,w58,w0,w3,w1],[w2,w33,w143,w0,w3,w1],[w2,w33,w0,w145,w3,w1],[w2,w33,w0,w35,w147,w1],[w2,w33,w0,w35,w1],[w2,w33,w0,w672,w3,w1],[w2,w33,w0,w8,w3,w25],[w2,w33,w0,w51,w1],[w2,w33,w0,w212,w3,w1],[w2,w33,w0,w3,w85,w1],[w2,w237,w4,w6,w0,w1],[w2,w125,w4,w41,w0,w1],[w2,w126,w5,w0,w3,w10],[w2,w126,w5,w7,w3,w1],[w2,w126,w0,w15,w3,w1],[w2,w64,w4,w29,w0,w1],[w2,w64,w4,w70,w0,w1],[w2,w64,w6,w0,w37,w1],[w2,w64,w6,w0,w1,w10],[w2,w64,w5,w0,w3,w10],[w2,w64,w143,w0,w3,w1],[w2,w64,w0,w8,w131,w1],[w2,w238,w4,w6,w0,w1],[w2,w238,w4,w5,w0,w3],[w2,w4,w325,w0,w3,w1],[w2,w4,w239,w6,w0,w1],[w2,w4,w239,w0,w8,w1],[w2,w4,w582,w0,w3,w1],[w2,w4,w588,w0,w3,w1],[w2,w4,w328,w0,w3,w1],[w2,w4,w591,w0,w3,w1],[w2,w4,w596,w0,w3,w1],[w2,w4,w330,w0,w3,w1],[w2,w4,w332,w0,w3,w1],[w2,w4,w29,w0,w67,w1],[w2,w4,w29,w0,w3,w62],[w2,w4,w29,w0,w65,w10],[w2,w4,w29,w59,w3,w1],[w2,w4,w29,w7,w65,w1],[w2,w4,w600,w0,w3,w1],[w2,w4,w6,w613,w0,w1],[w2,w4,w6,w0,w67,w1],[w2,w4,w6,w0,w365,w62],[w2,w4,w6,w0,w214,w1],[w2,w4,w6,w0,w267,w1],[w2,w4,w41,w5,w3,w10],[w2,w4,w41,w0,w35,w1],[w2,w4,w41,w0,w51,w1],[w2,w4,w41,w145,w3,w1],[w2,w4,w41,w3,w265,w1],[w2,w4,w41,w3,w85,w1],[w2,w4,w334,w0,w3,w1],[w2,w4,w246,w59,w8,w1],[w2,w4,w604,w0,w3,w1],[w2,w4,w70,w31,w3,w1],[w2,w4,w70,w0,w163,w1],[w2,w4,w70,w0,w112,w1],[w2,w4,w605,w0,w3,w1],[w2,w4,w606,w0,w3,w1],[w2,w4,w206,w3,w85,w1],[w2,w4,w50,w5,w3,w89],[w2,w4,w50,w5,w3,w61],[w2,w4,w612,w0,w3,w1],[w2,w4,w616,w0,w51,w1],[w2,w4,w60,w0,w51,w1],[w2,w4,w5,w31,w47,w3],[w2,w4,w5,w0,w635,w3],[w2,w4,w5,w0,w3,w367],[w2,w4,w5,w0,w3,w267],[w2,w4,w5,w78,w3,w89],[w2,w4,w5,w78,w3,w61],[w2,w4,w5,w258,w3,w1],[w2,w4,w5,w7,w3,w48],[w2,w4,w5,w7,w3,w75],[w2,w4,w249,w78,w3,w1],[w2,w4,w58,w0,w47,w3],[w2,w4,w58,w0,w39,w3],[w2,w4,w58,w78,w3,w1],[w2,w4,w58,w102,w3,w1],[w2,w4,w58,w128,w3,w1],[w2,w4,w31,w71,w3,w1],[w2,w4,w31,w3,w726,w1],[w2,w4,w0,w637,w3,w1],[w2,w4,w0,w251,w3,w61],[w2,w4,w0,w67,w8,w1],[w2,w4,w0,w67,w3,w1],[w2,w4,w0,w343,w3,w1],[w2,w4,w0,w638,w3,w1],[w2,w4,w0,w71,w3,w61],[w2,w4,w0,w71,w3,w113],[w2,w4,w0,w71,w3,w115],[w2,w4,w0,w345,w3,w1],[w2,w4,w0,w639,w3,w1],[w2,w4,w0,w640,w3,w1],[w2,w4,w0,w646,w3,w1],[w2,w4,w0,w653,w3,w1],[w2,w4,w0,w658,w3,w1],[w2,w4,w0,w12,w97,w1],[w2,w4,w0,w359,w3,w1],[w2,w4,w0,w146,w3,w1],[w2,w4,w0,w259,w8,w1],[w2,w4,w0,w673,w3,w1],[w2,w4,w0,w8,w701,w1],[w2,w4,w0,w8,w65,w25],[w2,w4,w0,w74,w185,w1],[w2,w4,w0,w51,w707,w1],[w2,w4,w0,w3,w694,w1],[w2,w4,w0,w3,w695,w1],[w2,w4,w0,w3,w48,w265],[w2,w4,w0,w3,w48,w114],[w2,w4,w0,w3,w265,w1],[w2,w4,w0,w3,w370,w25],[w2,w4,w0,w3,w702,w1],[w2,w4,w0,w3,w704,w1],[w2,w4,w0,w3,w75,w710],[w2,w4,w0,w3,w712,w1],[w2,w4,w0,w3,w713,w1],[w2,w19,w6,w0,w1,w10],[w2,w19,w5,w0,w3,w10],[w2,w46,w141,w0,w3,w1],[w2,w46,w0,w3,w264,w1],[w2,w29,w5,w7,w3,w10],[w2,w6,w0,w670,w37,w1],[w2,w6,w0,w15,w11,w1],[w2,w141,w0,w37,w3,w1],[w2,w141,w0,w7,w3,w1],[w2,w60,w0,w35,w104,w1],[w2,w5,w67,w7,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 80) (nx := s16_x_4) (decHints s16_P 390 [0xba5d028014a3b214,0x4b22f0e4b22884b4,0xa127434b4b3b4ba2,0x303024f34f4b04b3,0xb0e04b4bf2f4b84f,0x4b3b4a2d1fbba004,0x64b4b314a4b3bf1b,0xaa8b8bbba8b0ebba,0xbab194fbb1c3b066,0x61babc4f668b13f3,0x2b0033004b4b8161,0xab682b67b008ba2b,0xb0ab3ab0abab1bab,0x83b0ab3ab15b03b3,0x12ba4b3384b634a,0x1e0909a4384b017b,0xb05b0ab82f4b31ab,0x4bd4f22b14ab0830,0xb67b52b0e8e4f87c,0x174f017b9d5bf4b4,0xb3382b4b4b75b070,0x52274b01017b3b72,0x2270e04bd1f3b4b2,0x101b6330e13bb14a,0x303f3d101b603f7b,0x7ba9587c383b14b,0xb66b649587c43b4b,0x212b940df61163b5,0xa4f81b10ab682832,0x1f2b11b6116604b,0x30b10206030f857f,0xe321811b41e311b7,0xb31140f30ab33570,0x1884f0b3342342f4,0xf3bf37fedabf4f18,0xb4b4b08a82a47f03,0x2b08b80f8b]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3:=[[w2,w5,w7,w3,w150,w1],[w2,w5,w7,w3,w65,w10],[w2,w0,w67,w15,w3,w1],[w2,w0,w67,w7,w3,w1],[w2,w0,w22,w15,w3,w1],[w2,w0,w12,w97,w15,w1],[w2,w0,w665,w3,w1],[w2,w0,w35,w256,w1],[w2,w0,w256,w3,w1],[w2,w0,w146,w15,w3,w1],[w2,w0,w146,w3,w1],[w2,w0,w668,w3,w1],[w2,w0,w669,w3,w1],[w2,w0,w209,w3,w1],[w2,w0,w104,w8,w11,w1],[w2,w0,w104,w3,w75,w1],[w2,w0,w111,w3,w1,w61],[w2,w0,w15,w3,w150,w1],[w2,w0,w15,w3,w215,w1],[w119,w4,w5,w0,w3,w10],[w119,w4,w5,w7,w3,w1],[w119,w4,w0,w15,w3,w1],[w119,w4,w0,w3,w1,w25],[w119,w0,w15,w3,w1],[w317,w0,w22,w37,w3,w1],[w561,w4,w0,w3,w1],[w562,w4,w0,w3,w1],[w563,w4,w0,w3,w1],[w4,w139,w19,w6,w0,w1],[w4,w139,w19,w0,w8,w1],[w4,w328,w19,w0,w3,w1],[w4,w330,w19,w0,w3,w1],[w4,w332,w19,w0,w3,w1],[w4,w19,w41,w0,w1],[w4,w19,w624,w0,w3,w1],[w4,w19,w0,w48,w1],[w4,w140,w0,w8,w11],[w4,w46,w29,w0,w11,w1],[w4,w29,w0,w12,w3,w10],[w4,w29,w0,w40,w11,w1],[w4,w29,w12,w7,w3,w1],[w4,w6,w0,w350,w3,w1],[w4,w6,w0,w351,w3,w1],[w4,w6,w0,w355,w3,w1],[w4,w6,w0,w22,w3,w62],[w4,w6,w0,w39,w11],[w4,w6,w59,w22,w3,w1],[w4,w6,w12,w7,w3,w1],[w4,w246,w59,w661,w3,w1],[w4,w141,w0,w22,w3,w1],[w4,w60,w0,w35,w73,w1],[w4,w247,w0,w208,w3,w1],[w4,w5,w0,w121,w3,w10],[w4,w5,w0,w12,w3,w61],[w4,w5,w0,w12,w3,w62],[w4,w5,w0,w12,w3,w115],[w4,w5,w59,w12,w3,w1],[w4,w5,w78,w12,w3,w1],[w4,w5,w128,w12,w3,w1],[w4,w5,w121,w7,w3,w1],[w4,w5,w22,w7,w3,w1],[w4,w5,w39,w12,w7,w3],[w4,w31,w103,w8,w3,w1],[w4,w0,w67,w12,w3,w1],[w4,w0,w253,w12,w3,w1],[w4,w0,w353,w39,w11],[w4,w0,w659,w22,w3,w1],[w4,w0,w121,w15,w3,w1],[w4,w0,w121,w3,w1,w25],[w4,w0,w355,w3,w1],[w4,w0,w22,w184,w3,w1],[w4,w0,w22,w3,w1,w114],[w4,w0,w22,w3,w1,w378],[w4,w0,w162,w3,w1,w377],[w4,w0,w39,w679,w3],[w4,w0,w39,w8,w11],[w4,w0,w39,w3,w115],[w4,w0,w12,w97,w1],[w4,w0,w12,w35,w1],[w4,w0,w12,w8,w3,w10],[w4,w0,w12,w8,w3,w25],[w4,w0,w12,w51,w1],[w4,w0,w40,w74,w11,w1],[w4,w0,w35,w259,w73,w1],[w240,w19,w0,w3,w1],[w139,w594,w19,w0,w3,w1],[w139,w19,w0,w3,w1,w10],[w242,w0,w15,w3,w1],[w331,w0,w3,w1,w10],[w244,w19,w0,w3,w1,w10],[w244,w0,w3,w1,w10],[w19,w6,w0,w1,w10],[w19,w5,w0,w3,w10],[w19,w0,w15,w3,w1],[w19,w0,w8,w1,w10],[w19,w0,w51,w1,w10],[w19,w0,w3,w1,w10],[w245,w0,w3,w1,w10],[w120,w0,w3,w11,w1],[w5,w0,w12,w129,w3],[w5,w12,w7,w3,w10],[w31,w103,w7,w3,w1],[w0,w657,w22,w37,w3,w1],[w0,w121,w15,w3,w1],[w0,w22,w104,w3,w1],[w0,w22,w15,w3,w1],[w0,w22,w677,w3,w1],[w0,w162,w7,w3,w1],[w0,w39,w12,w15,w3],[w0,w39,w12,w129,w3],[w0,w39,w129,w3,w11],[w0,w12,w97,w15,w1],[w0,w12,w260,w3,w1],[w0,w12,w37,w3,w1],[w0,w12,w15,w3,w11,w1],[w0,w12,w15,w3,w215,w1],[w0,w12,w15,w3,w1],[w0,w12,w210,w3,w1],[w0,w12,w129,w3,w1],[w0,w103,w7,w3,w1],[w0,w255,w262,w3,w1],[w0,w97,w15,w363,w1],[w0,w35,w73,w1,w10],[w0,w98,w7,w364,w3,w1],[w0,w15,w363,w3,w1],[w0,w7,w364,w3,w1],[w0,w73,w3,w1,w10],[w0,w129,w3,w11,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 80) (nx := s16_x_4) (decHints s16_P 656 [0xb7b0ab4b34b303f0,0x5f4beb5b5b2b2b4,0xb4b8332b2b884b4b,0xb4b7b70f4b32b882,0xa6a60084b4b8d0f4,0x813faa1c94f81c6a,0xb4f67b00b02b4b4b,0xc8bb07f4b74bb4f6,0xb8d4f1a04f4b8b84,0x84b820e4b22883b3,0xdd4b223b3b0e84b8,0xb31f4b3b8b1e4b88,0x7b4bed64b2c1f3b4,0xaa1faed11f64b44f,0xb6bba1b6bb4c2fa4,0xbbb4b4bbb1b4b4b1,0xb4b0e1b4b4b1b3b3,0x6bb3beb61b6bb4b3,0x4f63ba2eba64b21b,0xb1b6cb1b3c63c7bf,0xb6ab6cb1b6cbab6a,0x1bb2fab6bb6f4f6a,0xb0bab63b60b80f1b,0xc1e4bab43b4b0b4a,0x3b4b3b3b41f4b3b7,0xbbbb0e6bb3b24b3b,0xe6ab66ab60b62eb2,0x1e3bab4463b66ab1,0xe3b41f4b3b7c4b4b,0x40e6ab6ab3b4b4b0,0xe4bab4e4b1e3b6b4,0x26b4b3b7b4b1b1b3,0xbbb4bbb4b112ea4b,0xb67bcb4b4bfa14b4,0xebb66830df61184,0x1fa2caa8b8babb8b,0xe4b88bbbb4b4b666,0x4b4b88bb4bf2fbb2,0x4bbb0e4b8b4bbbbb,0xaabb4bbb4b8b8bbb,0x4b8b8b4b8b4b4b11,0xbb4baa4e88b4b72f,0x84b6aa8a884b8b4b,0xb4b6a11aa84b8b4b,0xea66aa4b4b8b4bb,0xb4b4b6abb4bbb4b6,0xb4b5bcb5b7b5bcb5,0xbabcb0e4bcb7baba,0x290dfe2fedab64fa,0xb0bfc0b0e60b4eab,0xbbbba2f4b3c3c66c,0xb4ba66bbbb4bbb4b,0x667b5b0ebb0b1e6b,0x5bcb5bcb0e4bcb7b,0xb4b4b667b4b5b0e6,0x64b4b66bb4bbb4bc,0xe4b64b6bbbb4b4b,0x4b7b5b4b4bcb4bab,0x5b4b0bcb4bab4bcb,0xcb4b7b5b3c5b4b3c,0x4b667bcb5bcbcb66,0xb1e64b5b66cb4b66,0xc4bcbcb66cb0bcb0,0x4b0ea4bbb4b3c4b3,0xbaabb4bbb4b4ba4b,0x8caa4b0ea4baa4b4,0x664b4baa66aabb4b,0x64c0ea66bb4cbbbb,0xa66bb4bbb4b4c4c6,0xb4bbb4b66aa4b4b6,0x4b4b6a0e60eab]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5 : List (List Nat) := ((s16_d_5_0 ++ s16_d_5_1) ++ (s16_d_5_2 ++ s16_d_5_3))
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append s16_l_5_0 s16_l_5_1) (LevelN_append s16_l_5_2 s16_l_5_3))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 896 = s16_d_5.length := by decide +kernel
def s16_d_6_0:=[[w30,w16,w2,w4,w0,w3,w1],[w30,w84,w4,w6,w0,w3,w1],[w30,w26,w2,w5,w0,w3,w1],[w30,w13,w2,w5,w0,w3,w1],[w30,w133,w2,w0,w3,w1],[w30,w27,w2,w4,w0,w3,w1],[w30,w18,w2,w4,w0,w8,w3],[w30,w17,w2,w4,w0,w3,w1],[w30,w95,w2,w0,w3,w1],[w30,w2,w21,w6,w0,w1],[w30,w2,w21,w0,w8,w1],[w30,w2,w125,w0,w3,w1],[w30,w2,w4,w29,w0,w3,w1],[w30,w2,w4,w70,w0,w3,w1],[w30,w2,w4,w0,w71,w3,w1],[w30,w2,w243,w0,w3,w1],[w30,w2,w46,w6,w0,w3,w1],[w30,w2,w6,w0,w37,w3,w1],[w30,w2,w6,w0,w7,w3,w1],[w30,w2,w0,w47,w3,w1],[w30,w2,w0,w183,w3,w1],[w30,w2,w0,w128,w3,w1],[w30,w2,w0,w35,w3,w1],[w30,w2,w0,w35,w1],[w30,w2,w0,w111,w3,w1],[w30,w4,w6,w0,w22,w3,w1],[w30,w4,w5,w0,w12,w3,w1],[w30,w19,w0,w3,w1],[w190,w4,w19,w0,w3,w1],[w99,w26,w2,w0,w3,w1],[w99,w2,w4,w6,w0,w3,w1],[w99,w2,w4,w5,w0,w3],[w99,w2,w4,w0,w8,w3],[w14,w9,w20,w2,w4,w0,w1],[w14,w9,w2,w4,w6,w0,w1],[w14,w20,w44,w2,w4,w3,w1],[w14,w20,w18,w2,w4,w3,w1],[w14,w20,w32,w2,w4,w0,w1],[w14,w20,w2,w21,w4,w0,w1],[w14,w20,w2,w4,w0,w11,w1],[w14,w168,w2,w4,w0,w3,w1],[w14,w23,w18,w2,w4,w0,w3],[w14,w23,w2,w33,w0,w3,w1],[w14,w23,w2,w4,w0,w8,w3],[w14,w13,w2,w5,w3,w1],[w14,w13,w2,w0,w3,w1],[w14,w28,w2,w0,w3,w1],[w14,w27,w2,w4,w0,w3,w1],[w14,w174,w2,w4,w0,w3,w1],[w14,w18,w2,w4,w5,w3],[w14,w18,w2,w4,w0,w8,w3],[w14,w18,w2,w4,w0,w74,w3],[w14,w18,w2,w4,w0,w3,w112],[w14,w49,w2,w4,w0,w3],[w14,w17,w2,w4,w0,w3],[w14,w17,w2,w4,w0,w3,w1],[w14,w38,w32,w2,w4,w0,w3],[w14,w38,w2,w4,w0,w3,w11],[w14,w95,w2,w4,w0,w3],[w14,w32,w2,w66,w4,w0,w3],[w14,w32,w2,w4,w6,w0,w1],[w14,w32,w4,w0,w3,w11,w1],[w14,w2,w77,w4,w0,w3,w1],[w14,w2,w180,w4,w0,w3,w1],[w14,w2,w66,w4,w0,w3],[w14,w2,w234,w4,w0,w3,w1],[w14,w2,w235,w4,w0,w3],[w14,w2,w21,w4,w6,w0,w1],[w14,w2,w21,w0,w3,w10],[w14,w2,w33,w0,w3,w1],[w14,w2,w4,w19,w0,w3,w1],[w14,w2,w4,w6,w0,w11,w1],[w14,w2,w4,w6,w40,w3,w1],[w14,w2,w4,w6,w3,w52,w1],[w14,w2,w4,w70,w0,w3,w1],[w14,w2,w4,w5,w3,w52,w1],[w14,w2,w4,w0,w71,w3,w1],[w14,w2,w4,w0,w252,w3,w1],[w14,w2,w4,w0,w47,w3],[w14,w2,w4,w0,w354,w3,w1],[w14,w2,w4,w0,w22,w3,w1],[w14,w2,w4,w0,w39,w3],[w14,w2,w4,w0,w3,w185,w1],[w14,w2,w4,w0,w3,w48],[w14,w2,w4,w0,w3,w48,w1],[w14,w2,w4,w0,w3,w213,w1],[w14,w2,w4,w0,w3,w89],[w14,w2,w4,w0,w3,w187,w1],[w14,w2,w4,w0,w3,w75],[w14,w2,w4,w0,w3,w75,w11],[w14,w2,w4,w0,w3,w189,w1],[w14,w2,w4,w0,w3,w373,w1],[w14,w2,w4,w0,w3,w65,w1],[w14,w4,w19,w0,w3,w1],[w14,w4,w5,w12,w3,w1],[w14,w4,w0,w22,w3,w1],[w14,w4,w0,w12,w3,w1],[w14,w4,w0,w40,w3,w11,w1],[w105,w2,w4,w6,w0,w3,w1],[w105,w4,w6,w0,w22,w3,w1],[w105,w4,w0,w22,w3,w1],[w68,w2,w4,w6,w0,w3],[w68,w2,w4,w6,w0,w3,w1],[w68,w2,w4,w5,w0,w3],[w68,w2,w4,w0,w39,w3],[w68,w2,w4,w0,w8,w3],[w68,w2,w4,w0,w263,w3],[w152,w2,w4,w6,w0,w3,w1],[w152,w2,w6,w0,w37,w3,w1],[w153,w20,w2,w4,w0,w3,w1],[w153,w2,w4,w6,w0,w3,w1],[w391,w2,w4,w0,w3],[w42,w23,w2,w33,w0,w1],[w42,w23,w2,w4,w41,w0,w1],[w42,w23,w2,w4,w0,w102,w1],[w42,w13,w2,w0,w3,w1],[w42,w94,w2,w4,w0,w3,w1],[w42,w2,w182,w4,w0,w3,w1],[w42,w2,w33,w0,w3,w1],[w42,w2,w4,w41,w0,w3,w1],[w42,w2,w4,w50,w0,w3,w1],[w42,w2,w4,w60,w0,w3,w1],[w42,w2,w4,w0,w78,w3,w1],[w42,w2,w4,w0,w102,w3,w1],[w42,w2,w4,w0,w47,w3],[w42,w2,w4,w0,w128,w3,w1],[w42,w2,w4,w0,w39,w3],[w42,w4,w0,w12,w3,w1],[w69,w44,w2,w4,w0,w3,w1],[w69,w94,w2,w4,w0,w3,w1],[w69,w2,w4,w6,w0,w3,w1],[w69,w2,w4,w6,w0,w11,w1],[w69,w2,w4,w60,w0,w3,w1],[w69,w2,w4,w5,w0,w3],[w69,w2,w4,w5,w0,w3,w11],[w69,w4,w0,w40,w3,w1],[w165,w26,w2,w0,w3,w1],[w165,w2,w21,w0,w3,w1],[w165,w2,w4,w6,w0,w3,w1],[w392,w2,w4,w0,w3],[w166,w2,w4,w6,w0,w3,w1],[w166,w2,w4,w0,w3,w189,w1],[w393,w2,w4,w0,w3],[w92,w13,w2,w5,w0,w3,w1],[w92,w2,w4,w5,w0,w3,w1],[w86,w18,w2,w4,w0,w3,w1],[w86,w2,w4,w6,w0,w1],[w86,w2,w4,w5,w0,w3,w1],[w86,w2,w4,w0,w8,w1],[w86,w2,w0,w7,w3,w1],[w167,w2,w4,w0,w3,w75,w1],[w167,w2,w4,w0,w3,w11,w1],[w167,w2,w4,w0,w3,w1],[w272,w2,w0,w7,w3,w1],[w401,w2,w4,w0,w3,w1],[w9,w83,w2,w4,w5,w0,w1],[w9,w20,w2,w4,w5,w0,w1],[w9,w20,w2,w0,w7,w1],[w9,w16,w2,w4,w0,w8,w1],[w9,w16,w2,w4,w0,w3,w1],[w9,w16,w2,w4,w0,w1],[w9,w57,w2,w0,w7,w1],[w9,w23,w18,w2,w4,w0,w1],[w9,w23,w2,w4,w5,w0,w1],[w9,w23,w2,w0,w7,w1],[w9,w34,w4,w5,w0,w3,w1],[w9,w196,w4,w50,w0,w3,w1],[w9,w84,w4,w6,w0,w1],[w9,w26,w2,w6,w0,w1],[w9,w26,w2,w5,w0,w3,w1],[w9,w26,w2,w0,w8,w1],[w9,w13,w2,w5,w0,w3,w1],[w9,w28,w2,w6,w0,w1],[w9,w18,w2,w4,w50,w3,w1],[w9,w18,w2,w4,w0,w8,w1],[w9,w18,w2,w7,w3,w1],[w9,w158,w2,w4,w0,w3,w1],[w9,w159,w2,w4,w0,w3,w1],[w9,w17,w2,w4,w6,w0,w1],[w9,w17,w2,w4,w0,w3,w1],[w9,w17,w2,w4,w0,w1],[w9,w2,w4,w29,w5,w0,w1],[w9,w2,w4,w29,w0,w1],[w9,w2,w4,w6,w50,w0,w1],[w9,w2,w4,w6,w5,w0,w1],[w9,w2,w4,w6,w0,w89,w1],[w9,w2,w4,w6,w0,w1],[w9,w2,w4,w6,w0,w1,w61],[w9,w2,w4,w6,w0,w1,w91],[w9,w2,w4,w41,w0,w1],[w9,w2,w4,w70,w0,w1],[w9,w2,w4,w336,w0,w3,w1],[w9,w2,w4,w50,w5,w3,w1],[w9,w2,w4,w50,w0,w8,w1],[w9,w2,w4,w5,w0,w8,w1],[w9,w2,w4,w5,w0,w3,w89],[w9,w2,w4,w5,w0,w3,w1],[w9,w2,w4,w5,w0,w3,w61],[w9,w2,w4,w5,w78,w3,w1],[w9,w2,w4,w249,w0,w3,w1],[w9,w2,w4,w58,w0,w3,w1],[w9,w2,w4,w0,w251,w3,w1],[w9,w2,w4,w0,w67,w3,w1],[w9,w2,w4,w0,w78,w8,w1],[w9,w2,w4,w0,w71,w3,w1],[w9,w2,w4,w0,w35,w1],[w9,w2,w4,w0,w8,w85,w1],[w9,w2,w4,w0,w8,w1],[w9,w2,w4,w0,w74,w1],[w9,w2,w4,w0,w51,w1],[w9,w2,w4,w0,w148,w1],[w9,w2,w4,w0,w48,w1],[w9,w2,w320,w0,w3,w1],[w9,w2,w6,w0,w37,w1],[w9,w2,w6,w0,w7,w3,w1],[w9,w2,w6,w0,w7,w1],[w9,w2,w50,w0,w7,w3,w1],[w9,w2,w5,w0,w15,w3,w1],[w9,w2,w5,w0,w7,w3,w1],[w9,w2,w5,w7,w3,w1],[w9,w2,w0,w35,w7,w3,w1],[w9,w2,w0,w35,w7,w1],[w9,w2,w0,w35,w1],[w9,w2,w0,w98,w7,w3,w1],[w9,w2,w0,w98,w3,w1],[w9,w2,w0,w37,w3,w1],[w9,w2,w0,w37,w1],[w9,w2,w0,w111,w3,w1],[w9,w2,w0,w15,w3,w1],[w9,w2,w0,w7,w8,w3,w1],[w9,w2,w0,w7,w8,w1],[w9,w2,w0,w7,w3,w89,w1],[w9,w2,w0,w7,w3,w1],[w9,w4,w6,w0,w22,w1],[w9,w4,w5,w0,w12,w3,w1],[w106,w16,w2,w4,w0,w3,w1],[w106,w18,w2,w4,w0,w3,w1],[w106,w38,w2,w0,w3,w1],[w106,w2,w4,w5,w0,w3,w1],[w106,w2,w4,w0,w3,w85,w1],[w106,w2,w46,w0,w8,w3,w1],[w106,w2,w0,w7,w8,w3,w1],[w106,w2,w0,w7,w3,w1],[w216,w2,w4,w0,w3,w1],[w403,w2,w4,w0,w3,w1],[w122,w2,w4,w6,w0,w1],[w122,w2,w4,w5,w0,w3,w1],[w122,w2,w4,w0,w8,w1],[w122,w2,w0,w7,w3,w1],[w217,w2,w4,w0,w8,w3,w1],[w217,w2,w4,w0,w3,w1],[w83,w34,w4,w0,w3,w1],[w83,w27,w2,w4,w0,w1],[w83,w2,w4,w5,w0,w3,w10],[w83,w2,w4,w5,w7,w3,w1],[w83,w2,w4,w0,w15,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 3676 [0x130be21df0b106f1,0x1b26b6b1df2dd3d8,0x2b2b000b4b1da60b,0x62b300b1e1df0bc6,0x33113363b6006ec,0xdf2101bc6605b04b,0x312322df022df722,0xdd4b2b89a3fd42df,0xb31672df4af092df,0x665b0e10a2df5b14,0x1e84b870e8118300,0xb84b4b88f0f8eb00,0x84b4b2e8008302b4,0x7c2b86d2df4b0e87,0x4b88382b4b8820f8,0xb64b6335e84b2b3d,0xdf85b84b11330064,0x4b13a60b203df403,0xdf313df521613df1,0xd23df54b13a62413,0x36682e63b3b61300,0x5b33006866181613,0x601453df82b84b5b,0x28953df24bd0f38a,0xb1a53df4b1a5d0b0,0x66001000e14b8a60,0x332b02b011880030,0x1183e104b05b3360,0xf800140df1163600,0x63df4b0e805b00e0,0x64b64b63382b4e85,0x5b330804b114ba8a,0xb08a82ba82b82b5b,0xb8463df2b82b2b02,0x1febaeb00a0e32b2,0x4b2ba2ba4b32fa0,0x81e11e2b02b02b08,0x8004b00801160011,0xf26e83df205b302b,0xdfcba4b65d0bb83d,0xfe1a3c63ccb0b593,0xb1e8f0f89e600f00,0x611e820f84b8b8b4,0xf73df8bbb8b44b16,0x468b44228ba883b2,0x42f3b40f0e44b30f,0xe3880011003b8b8b,0x3df22b52f0066001,0xe01b998d63a42921,0x1f30346b450f4551,0x93b962f8d091e032,0x3352f2b3b3b44797,0xcf0df9911f8d3b2b,0x7df0df41f5807fd7,0xf5b82f7231f02780,0xacf7261f22c72988,0x1b3b7f5f072f71f2,0xdf751b54f5c01df7,0x1df55d31df772e31,0x52b079f560f00b26,0xb0b2b5b0b10e0b8b,0x15b0b2b5b0b0b5b2,0xb80e0b7b660b108b,0x2bbc8b00b2b004b0,0x660b10b8b15b000b,0x20b0b880b20b0b1c,0xb000b8b1c8b8b002,0x995292422df27524,0xb0b95501b0e5005,0x352df50b252df0b0,0xe01b91b955452df9,0xb352df9452df9591,0xd62df0b90e5001b1,0x2f55001b1b220b0b,0xf31f07f70f92f0ba,0xb8b01b08b0b5192d,0xb1b1b225b5b118b2,0x7f981f244558b002,0x2c70f523b2ea2df2,0xf71a2c44981f5274,0x7b44940b9b2fdb2d,0x6b44914f1b2c2df7,0x81f99225b5b4c2df,0x9825517f0e024f6b,0x118b2b44a40df1b2,0xdf556b002b995b5b,0xb07f05591f2827e2,0xc8bfaf112b2b00e2,0x62b4e08b3e08b8bf,0x72b5b5b12b8b17b6,0x8b2b2bfaf2b2b4b7,0x449a44a5b60f2b5b,0xaf8b250df28df2df,0x3df7271b3b934ff,0xf1b3b92f1ba1f1b8,0xf282f274ba2f1ba1,0x51b37f2513df279a,0x282782598b05520b,0x55b10011b661b00b,0xe051b1b4b882b0e,0x23b273b20e55b08b,0x7b4491b440b8b00b,0xb441b944f1b1b23b,0xb3b3b4b0e55b1e01,0xc1f1b9b1f951b004,0x4b0e55b051f0e01b,0xb743df772543df75,0xdf0b770b0b80b0b3,0x71f1b1b61f54f943,0x70b5b43df550041f,0x5b11660b54b7724b,0x55001b1b8b2b775b,0x40dfd43df7791aa4,0x3df6b775b5b6644a,0x291b4474550099f4,0xa1957224b7952595,0x24b4bc73df448b1a,0xbfc1e8b228b0e88b,0x4b72f91f8b64f8b8,0xe0b3c8b8b4bbb8b,0xb0b5b6b0b0b5b0b4,0xbb66b5b5b0b4b0b6,0xb2f93df440e0b60b,0xb1b0b220b0b3b3b0,0x604fc2f4b0e0bbbb,0xb0b7b440e0b60bcb,0xb0bcb6b1b0b4b0b3,0x1bb1f5b0e0b4b0b6,0xba1f40bfa3df3bdb,0x27291b226bc1f0b0,0x21bfb2d2f962b6b4,0x6e2f74f6b62bf23b,0x3b244b0b1b1b0b1e,0x4664422290df1b0e,0xb3b0e44b04f47f6b,0x41b5bf3b9d96bf93,0xf2e01b1b40e1b43b,0xf253b2e53b0e06f2,0x99d601b42729013d,0xb0e5955001b94bf9,0xe051b40e1b403f41,0x3b3b9d59050684f2,0xe51e01e41b41b3bf,0x1b4e454401e3b441,0xe3b1e50662e01b44,0x3b3b41b41b773b91,0x95d1f59d3b2b0606,0xb41b41b993b93b0e,0x1f59d3b2b06063b3,0xb521822993b5bf5d,0xf257f94b8b3aa4f0,0xb8ba13f0b028953d,0xbf957906f74b94f2,0xf98b3a67f5298257,0xe41e91e51e31e4b4,0xb771df72b1e55e39,0x7c4f780e7882b1e3,0x71dfc4f3ba71df5b,0x2b0e62b2b10813bb,0xb4e85b0b000b0c7b,0x2df20e85b4b2b2b4,0x477232df51b45233,0x83b0b00b21d2df2a,0xf3b2b0e63b3b4b9,0xdf2bfd2df2b1881c,0xe873b3b0e75bdd2,0x2f3b0e75b4b2b74b,0x70bd03df0b29af21,0xb3b0b00b2021bf62,0x1b0b21b21b44b926,0x3df51b64b982b20b,0x51b3b7333df252a2,0xb1b27aaf252b23df,0x2b10011b1b2b0e62,0x2b0e85b88823df55,0x252c23df510a4778,0x4b0e43b1b72c33df,0x23df554b60061b1b,0xb3b3b6b5b5b3b3b9,0x4bcb6774b4b3b3b4,0xe43b1b0b1b1b0b6,0x6b3b3b5b5bdb3b4b,0x3b3b5b3b3b4b6b4b,0x5f97229e22df25b,0x6b7132df5459a6f5,0x7291b2274aa0df97,0xb21b1b2ed962b6b4,0xb1b0b51b94f4f3b6,0xe9e4f962b46b470,0xf49955f13df9001b,0xf62b66b8bf46b480,0x45b1b77992b2b6d4,0xb46b440b0b664476,0xf46b66446ba1b1b3,0x3b6b449bf4b46b8b,0x303b33110066000e,0x33111e800aa00803,0x700883300aa0e83b,0x3a3b0b529613df27,0x1e01e31e4fa0df98,0x1e02e301e39e41e7,0xf9801b3b72299af2,0xe71e51e01e455277,0x1df1e51e01e59e41,0x3f5b93f0b2e1df5e,0x83b0df2b0df687f2,0x7f123f2c6599502f,0xdf551b52df17abf8,0x873b71c25f74a242,0x3b2d3b8855503df7,0xf7781c8a0f3b2dbb,0xb50b1f23df115f90,0xe1f1a240dfa45b90,0x9343df7873b7790f,0x835f3b8bf6f3b887,0xfa10b1617733f90f,0x16aa6a612ba1a63d,0x5835faa1ce1f81c1,0x44927a45b5b0b6b4,0x491c0df0b2c0df6b,0x5427720b0b133194,0x101165b0b4b0b45,0xb000e12b01963df,0x120020b0b1331a44,0xf27401df05b0b155,0x97f845f2c3bf7fe7,0x2c3bf7f277a01df5,0x8088081c33a7f80,0x3b05f0df83f0df08,0xb12b1282b0a7f00,0xb2b0e20130bf21df,0xdfdc0df2233fb8f2,0x722cbf33ec0dfac0,0xdfdbfd30dfd30df7,0xaa338c0dfb7f7c0,0x2380082bb51df380,0xd759f002b30a32b8,0x7461df02b9d0df76,0x832b82b2c3be7f27,0xf0e82b82b888c383,0xb3b2b86cf2b0e85c,0x2cda1df0b2b2b883,0xfebfa65b6b0b1b0b,0x6a0e61b2c2d0dffb,0x40df222d2d3ba2d6,0xa2a23b2d2d1b1b2d,0x24d0df23b21c1c22,0xf28f003b80e08eb2,0x55f081ceb1e03f0d,0xfb1df10c1df0b0cf,0x87c22855f1c62b2b,0x1e82b883b82b2b1e,0x1df10b887c0df55f,0xb93f0b2e1df0b15e,0xeb22865febf62b35,0xe20032083b0e0208,0x162df07511c7f280,0xc1c008c0df2b2797,0x112b2b0e0ad0df1,0xf51012b2b1e02b0e,0x4b5bd0df275bf52d,0xfd7f4d0df4cf236a,0x275b772df01012c7,0xdf2215f272df000e,0xfe3f2277332cffd0,0xdf31f1cf0cf3cfe3,0xf02d0df58fabfff2,0xf1cfb7f775f65f85,0xcdc24e0df2290f6a,0xd255f08f3232322d,0x7382002d3b506d2f,0x8f8002d3b57603df,0x73b2cf022b1cf721,0x323232280552022,0xdf2b3b2d4b6d2020,0x8773b6d22b02fd0,0xce0df33b3b83b770,0xfe7f6d27785cf383,0x202225fcb2df9d0d,0x3322e3f05b5b55,0x153213a602f6d202,0x112b6913dfa13df1,0xf2b2b2822bf6f3b7,0x97133dfac0dfbd0d,0x1b7f722b82bf6f3b,0x5f169913df223df1,0x5b90b50b102f1179,0x23df114b722b13a6,0xb1240df65ba13df3,0x223df323df0b1172,0x23df0b102f172b16,0x1333df1022b130b7,0x2022b130ba23df0b,0x135b033df0b102f1,0xdf22b832130b4b72,0xf5b1833df12b2dc0,0x321ea272135b533d,0xa33a2b82b8330550,0x238382e32303022,0x3b79272273bfd2b2,0xdb2df72fd23382b8,0xb2b9922b0b0b228b,0xea72fd223328b2b8,0x3a32b998331e0321,0xeb2df7202380e320,0x3008b0992055228b,0x83b3e78773b72023,0xd2883385f0df3b3b,0x38baa7741ff7ff,0x2b000e3211639933,0x20a0ffb2df2b2b0,0xb02a2aa5f2eb0e20,0x60e0d7f22b202023,0xdf08001c1c2808a,0x3b0eb01c7f0df0be,0x18f003cf08f80808,0xf0b38f81301a6110,0x8f5b2b0b00b23fba,0x3df4b2b45f85f1a6,0xf808f8ba62b0b106,0xfe1f7af4b00a7f18,0x2b002b48f87fc53d,0xbabfbf8f0df95f1e,0xb2b0097f75f2b8b2,0xaa383a6332b2b002,0xa7cf2b2b3f1f3300,0xe2b3802b30e0a33a,0x38f008a8eba32b30,0xa4b2b82b2b80e3,0x4b1e24ba2ba3e2eb,0xf1f331a631e202b0,0xdf6612b313110618,0xf48f8be0df1160d0,0x4f0df3322f1fad0d,0xb82b80e321e01ea8,0x2232002112aa2632,0x3231e01ea82820e3,0x31ea1e31e02b82b8,0x63df22e11e31e01e,0xe204b200e211601d,0xe34b1e01ea82300,0x230011635b2b2b5b,0xf35f8af820e2b332,0x8f883b3b2e2b4f0d,0x95f12b881e2bdbf0,0x2b31310116832b4b,0xb3322302b0011631,0xb3b3b1b1b23b2282,0x3beb7f0df22a5f2b,0x3df64cf23b23b23b,0x93df0b693df0b6c9,0x58fa8f0df668f5b2,0xfd0b031df312b13b,0x2df551262df1212b,0xa2df5b12b285b114,0x100e1225b8b66130,0x2b740df65b00b50b,0xb12b131813df52b1,0x5b0e28740df63b32,0x132b10b1160e22b3,0x5b28220e2b116613,0xb110b1331a44a5b,0xf0df8b2b15512332,0x31a44a2b2bcf0dfd,0x133121120b550b13,0x2273b1e282b83b,0x3830342d43b455,0xb7433df78cf78f07,0x2273b778f2b63a40,0x8f3382b4477972b7,0xb1e3001677ff0df7,0x82b3302b00306682,0x50b1331211297724,0xb3b3b744724420b5,0xbab1df7b0b201df2,0xdfba1df0b0baa0b0,0xb7b5b0b4b0e0bca1,0xbc62df4b0b2c4b4,0xb073df883b3b5b4e,0x23dfa03df9e2df06,0x1b173df4b43f87b0,0x523df423dfae2df0,0x30ba273df43f97f8,0x45f4b043dfbe2df3,0x74b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1:=[[w83,w2,w4,w0,w3,w1,w25],[w83,w2,w0,w15,w3,w1],[w20,w44,w2,w4,w0,w48,w1],[w20,w44,w2,w4,w0,w1,w113],[w20,w27,w2,w4,w0,w1],[w20,w72,w2,w4,w0,w1],[w20,w17,w2,w4,w0,w3,w1],[w20,w176,w2,w4,w0,w3,w1],[w20,w24,w32,w2,w4,w0,w1],[w20,w38,w32,w2,w4,w0,w1],[w20,w32,w2,w4,w5,w0,w1],[w20,w32,w2,w4,w0,w1,w10],[w20,w2,w21,w4,w5,w0,w1],[w20,w2,w21,w0,w1,w10],[w20,w2,w125,w4,w0,w1],[w20,w2,w4,w138,w0,w1],[w20,w2,w4,w161,w0,w3,w1],[w20,w2,w4,w6,w3,w1,w25],[w20,w2,w4,w5,w0,w11,w1],[w20,w2,w4,w5,w7,w3,w1],[w20,w2,w4,w5,w3,w1,w25],[w20,w2,w4,w0,w71,w3,w1],[w20,w2,w4,w0,w35,w1],[w20,w2,w4,w0,w261,w3,w1],[w20,w2,w4,w0,w74,w1],[w20,w2,w4,w0,w51,w1],[w20,w2,w4,w0,w3,w368,w1],[w20,w2,w4,w0,w3,w1,w268],[w20,w2,w4,w0,w3,w1,w114],[w20,w2,w4,w0,w3,w1,w91],[w20,w2,w0,w37,w3,w1],[w20,w2,w0,w15,w3,w1],[w20,w4,w19,w0,w1],[w191,w2,w4,w0,w51,w1],[w191,w2,w4,w0,w3,w1],[w16,w23,w2,w4,w0,w3,w1],[w16,w26,w2,w4,w0,w3,w1],[w16,w18,w2,w4,w0,w3,w1],[w16,w18,w2,w4,w3,w1],[w16,w38,w2,w4,w0,w3,w1],[w16,w36,w2,w4,w0,w3,w1],[w16,w32,w2,w4,w0,w1],[w16,w53,w2,w4,w0,w3,w1],[w16,w2,w309,w4,w0,w3,w1],[w16,w2,w21,w4,w0,w1],[w16,w2,w319,w4,w0,w3,w1],[w16,w2,w96,w4,w0,w3,w1],[w16,w2,w4,w322,w0,w3,w1],[w16,w2,w4,w46,w0,w3,w1],[w16,w2,w4,w5,w3,w1],[w16,w2,w4,w0,w40,w3,w1],[w16,w2,w4,w0,w7,w3,w1],[w16,w2,w4,w0,w8,w11,w1],[w16,w2,w4,w0,w8,w1,w76],[w16,w2,w4,w0,w3,w48,w1],[w16,w2,w4,w0,w3,w188,w1],[w16,w2,w4,w0,w3,w11,w1],[w16,w2,w4,w0,w3,w131,w1],[w16,w2,w4,w0,w3,w79,w1],[w16,w2,w4,w0,w3,w85,w1],[w16,w2,w4,w0,w3,w52,w1],[w16,w2,w4,w0,w3,w1],[w16,w2,w4,w0,w3,w1,w80],[w16,w2,w4,w0,w3,w1,w10],[w16,w2,w4,w0,w3,w1,w25],[w16,w2,w4,w0,w3,w1,w76],[w16,w2,w4,w0,w11,w1],[w405,w2,w4,w0,w3,w1],[w408,w2,w4,w0,w1],[w168,w2,w4,w5,w0,w3,w1],[w274,w2,w4,w0,w8,w3,w1],[w274,w2,w4,w0,w3,w1],[w43,w2,w4,w5,w0,w3,w1],[w43,w2,w4,w5,w0,w1],[w43,w2,w4,w0,w1],[w43,w2,w5,w0,w15,w3,w1],[w43,w2,w5,w0,w15,w1],[w43,w2,w0,w15,w3,w1],[w43,w2,w0,w15,w1],[w57,w2,w4,w6,w0,w1],[w57,w2,w4,w5,w0,w3,w1],[w57,w2,w4,w5,w0,w1],[w57,w2,w4,w0,w35,w1],[w57,w2,w4,w0,w8,w1],[w57,w2,w4,w0,w149,w1],[w57,w2,w4,w0,w1],[w169,w2,w4,w0,w8,w3,w1],[w169,w2,w4,w0,w3,w1],[w412,w2,w4,w0,w1],[w23,w192,w2,w4,w0,w3,w1],[w23,w87,w2,w4,w0,w1],[w23,w27,w2,w4,w0,w1],[w23,w156,w2,w4,w0,w3,w1],[w23,w24,w32,w2,w4,w0,w1],[w23,w32,w2,w4,w0,w7,w1],[w23,w2,w137,w4,w0,w3,w1],[w23,w2,w21,w0,w1,w10],[w23,w2,w33,w0,w3,w1,w25],[w23,w2,w125,w4,w0,w1],[w23,w2,w4,w138,w0,w1],[w23,w2,w4,w70,w0,w1],[w23,w2,w4,w5,w0,w3,w10],[w23,w2,w4,w5,w0,w3,w25],[w23,w2,w4,w58,w0,w3,w1],[w23,w2,w4,w143,w0,w3,w1],[w23,w2,w4,w0,w145,w3,w1],[w23,w2,w4,w0,w183,w3,w1],[w23,w2,w4,w0,w35,w1],[w23,w2,w4,w0,w8,w3,w25],[w23,w2,w4,w0,w51,w1],[w23,w2,w4,w0,w212,w3,w1],[w23,w2,w4,w0,w3,w85,w1],[w23,w2,w0,w37,w3,w1],[w23,w2,w0,w15,w3,w1],[w23,w110,w4,w0,w1],[w23,w4,w19,w0,w1],[w413,w2,w4,w0,w1],[w45,w26,w2,w0,w1],[w45,w63,w4,w0,w1],[w45,w136,w4,w0,w3,w1],[w45,w136,w4,w0,w1],[w45,w2,w21,w0,w1],[w45,w2,w21,w0,w1,w10],[w45,w2,w4,w6,w0,w1],[w45,w2,w4,w127,w0,w1],[w45,w2,w4,w5,w0,w3,w1],[w45,w2,w4,w5,w0,w1],[w45,w2,w4,w0,w8,w1],[w45,w2,w4,w0,w51,w1],[w45,w2,w4,w0,w1],[w45,w2,w101,w0,w1],[w45,w2,w0,w7,w3,w1],[w45,w2,w0,w7,w1],[w415,w2,w4,w0,w1],[w170,w2,w4,w5,w0,w3,w1],[w170,w2,w4,w0,w148,w3,w1],[w416,w2,w4,w0,w1],[w192,w2,w4,w0,w8,w3,w1],[w192,w2,w4,w0,w3,w1],[w87,w2,w4,w0,w8,w1],[w87,w2,w4,w0,w3],[w87,w2,w4,w0,w3,w1],[w87,w2,w4,w0,w1],[w275,w4,w0,w35,w1],[w193,w2,w4,w0,w35,w1],[w193,w2,w4,w0,w3,w1],[w93,w13,w2,w5,w0,w3,w1],[w93,w2,w4,w5,w0,w3,w1],[w93,w4,w5,w0,w12,w3,w1],[w194,w2,w0,w39,w3],[w194,w2,w0,w39,w3,w1],[w194,w2,w0,w3,w1],[w424,w2,w4,w0,w39,w3],[w278,w4,w144,w0,w3,w1],[w123,w4,w31,w0,w3,w1],[w123,w4,w31,w3,w1],[w34,w13,w4,w5,w0,w3,w1],[w34,w13,w4,w0,w3,w1],[w34,w13,w5,w0,w3,w1],[w34,w13,w0,w3,w1],[w34,w27,w4,w0,w3,w1],[w34,w24,w4,w5,w3,w1],[w34,w38,w4,w5,w0,w3],[w34,w202,w4,w0,w3,w1],[w34,w4,w29,w0,w3,w1],[w34,w4,w5,w0,w15,w3,w1],[w34,w4,w5,w0,w3,w79,w1],[w34,w4,w5,w0,w3,w10],[w34,w4,w5,w7,w3,w1],[w34,w4,w0,w3,w65,w1],[w34,w5,w0,w15,w3,w1],[w34,w0,w15,w3,w1],[w196,w4,w50,w0,w3,w1],[w84,w28,w4,w0,w3,w1],[w84,w28,w0,w3,w1],[w84,w17,w4,w0,w3,w1],[w84,w4,w6,w0,w3,w1,w10],[w84,w0,w37,w3,w1],[w218,w2,w4,w6,w0,w3,w1],[w154,w44,w2,w0,w3,w1],[w154,w2,w4,w0,w71,w3,w1],[w154,w2,w0,w71,w3,w1],[w154,w2,w0,w3,w1],[w435,w2,w4,w0,w47,w3],[w26,w13,w2,w5,w0,w3,w1],[w26,w27,w2,w4,w0,w3,w1],[w26,w17,w2,w4,w0,w3,w1],[w26,w24,w2,w0,w8,w3,w1],[w26,w63,w0,w3,w1],[w26,w2,w4,w29,w0,w3,w1],[w26,w2,w4,w58,w0,w3,w1],[w26,w2,w4,w0,w74,w3,w1],[w26,w2,w46,w0,w8,w3,w1],[w26,w2,w50,w0,w3,w1],[w26,w2,w31,w0,w3,w1],[w26,w2,w0,w8,w3,w131,w1],[w26,w2,w0,w8,w3,w1,w10],[w26,w2,w0,w3,w1,w61],[w26,w2,w0,w3,w1,w114],[w26,w2,w0,w3,w1,w115],[w26,w88,w0,w3,w1],[w26,w4,w6,w0,w22,w3,w1],[w26,w4,w5,w0,w12,w3,w1],[w219,w2,w144,w0,w3,w1],[w219,w2,w0,w3,w1],[w220,w2,w142,w0,w3,w1],[w220,w2,w0,w3,w1],[w437,w2,w4,w58,w0,w3,w1],[w13,w44,w2,w0,w3,w1],[w13,w27,w2,w4,w0,w3,w1],[w13,w27,w2,w0,w3,w1],[w13,w18,w2,w5,w0,w3],[w13,w18,w2,w0,w3,w1],[w13,w199,w2,w0,w3,w1],[w13,w24,w2,w5,w3,w1],[w13,w24,w2,w0,w3,w1],[w13,w38,w2,w5,w0,w3],[w13,w38,w2,w0,w3,w1],[w13,w36,w2,w5,w0,w3,w1],[w13,w2,w181,w5,w0,w3,w1],[w13,w2,w4,w29,w0,w3,w1],[w13,w2,w4,w5,w31,w3,w1],[w13,w2,w4,w5,w0,w47,w3],[w13,w2,w4,w5,w0,w3,w1],[w13,w2,w46,w5,w0,w3,w1],[w13,w2,w29,w0,w3,w1],[w13,w2,w6,w0,w3,w1],[w13,w2,w5,w31,w3,w1],[w13,w2,w5,w0,w47,w3],[w13,w2,w5,w0,w40,w3,w1],[w13,w2,w5,w0,w15,w3,w1],[w13,w2,w5,w0,w7,w3,w1],[w13,w2,w5,w0,w3,w150,w1],[w13,w2,w5,w0,w3,w11,w1],[w13,w2,w5,w0,w3,w79,w1],[w13,w2,w5,w0,w3,w52,w1],[w13,w2,w5,w0,w3,w1],[w13,w2,w5,w0,w3,w1,w10],[w13,w2,w5,w0,w3,w1,w25],[w13,w2,w5,w0,w3,w10],[w13,w2,w5,w0,w3,w25],[w13,w2,w5,w7,w3,w1],[w13,w2,w5,w3,w1,w25],[w13,w2,w31,w0,w3,w1],[w13,w2,w31,w3,w1],[w13,w2,w0,w47,w3],[w13,w2,w0,w47,w3,w1],[w13,w2,w0,w15,w3,w1],[w13,w2,w0,w7,w3,w1],[w13,w2,w0,w8,w3,w1],[w13,w2,w0,w3,w1],[w13,w2,w0,w3,w1,w10],[w13,w2,w0,w3,w1,w25],[w13,w2,w0,w3,w10],[w13,w2,w7,w3,w1],[w13,w4,w5,w0,w12,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 4603 [0xbb43df8b01b373df,0xaa0b0b473df7b0b0,0xb763df663df0e0b,0x1df4b4b7b5b0b4b,0xe20b762df7662df3,0xb70e258223b5b0b0,0x7762df7221e01b71,0x72255001b1b662df,0xb22c25575bb6f575,0xb3b22c4b2722c1b3,0xb2c28da2df789cf1,0xdf3be01df4b273b1,0x8080e08052c5f340,0x8f01df8830df004b,0x223320080e081e08,0x802500e23b23b5b8,0x50223b4b0b0e2033,0xb52755b2b5b72b12,0x5f78d01df1b1b3b7,0xa7f8523df2b2b0b,0xf5b7aaf788f5b94b,0xa81ba25805b633d,0x21b4b82b82522033,0x225280202250223b,0xdf05b2b5b72b754b,0x9920b228b0b0b2c2,0x330a87ca258223b,0x250223b4b9982022,0x8b3254b7974b9255,0x4b90b4b197a43df9,0x3022a0b8c0b75757,0x284b0b2b0b2003,0x3c2df0b0200b2202,0x2b0b0e033000ba0b,0xe00b9cfd01df5b0b,0x8083df2e80e25e82,0xdf5e3b0e8f01df7e,0xa7c7cabb72fbbe01,0x1df4b99820220330,0x440b04b220202201,0x97330e203221331a,0xb2202022111df79,0x321df231df755970,0x8f31a02df0b131df,0xb5192df7c0dfe5fd,0xb2255005bb11df0,0xc0df4b5b7b4b7b0b,0xb2ad030b8b3dd5b8,0xdf33f213a410ba15,0x24d23b722aa22d30,0xb1b44b4b22f11df,0xdfa40b5bd11df5b4,0x7223322d1fd5f331,0xd0e2431df2521df8,0x134b4b3d221df22f,0x81001cbffcfd8f0b,0x3bcf2ec0df130b5b,0xf531dfcf2df440b1,0xfff0df2a8f0bd30d,0xb291520011f621d,0xb7b5b4b7b0e0b95,0xb25b821dfb7f4b0b,0xe8f7b40b5b0b20b0,0xdbff33df31d1fc8f,0x8f5b79226b3bbcf2,0x40b6b40b5b20b759,0xb27a44d7b0b26b4,0x33183dcf0b226b44,0x330b13fd2ecf0b28,0xe2fd911df0b743df,0xe21331a440b0e250,0xb22fd22f5f75573,0xb7b7b440b3ba45b,0x11df4d8330b0137b,0x1df0b821df221dfe,0xb725b0b75ccf2a1,0x4d331dfa4b0b4b75,0x4d531df776b6b22a,0xdfd11df4d224de8f,0xb7b7d721df33f421,0x75575e21331a44a7,0x1e51e01e71e27227,0x1e51ea1e51e01e7,0x7601b4276b71e51e,0x3124423b974c31df,0x3b473b2442255213,0xf700e3b7c3b3b744,0xb83a3b5b90b52102,0xdf74b016f77bd4b2,0xdf2b641df0bd7841,0x3b051df3badc0741,0x302bab3baf31dfa,0x1e02b0038141df03,0x72e31e702b2e02b,0x31ea1e0a2e31e71e,0x3fbaf0b1e02e301e,0xa251df5b2b0b00b2,0x301dff41df941df8,0xdf301df4b2b341df,0xdf0941df1b0dfc41,0xdfab41df2b04ba41,0x41dfa351df19fd41,0x2b2babdc0441dfa0,0x1e02b1e080141df0,0xe34b1e01ea0e02b,0x2e032ea35b2b2b5b,0x1ea1e2b0e309f4b3,0x31e01e2b309f31e0,0x1b1e32e02e32ea2e,0x3b1ba800e5755227,0x30301b51ba1ba3b,0xdf2b2b26f5750388,0x527333df7529f651,0x1df7726f83a3b5b9,0x526f7a51df729f55,0xdf1ba1b039f2b29f,0x300e1ba1ba3bc51,0x52b0e0538451df03,0x521e32381ea52b2e,0x9f0ea32b82b83325,0x583384e3531ea3b4,0xb72273b1e2b52b1e,0x38383ba3ba83b792,0x78773b775bcf526f,0x3ba3ba83b772b72b,0x5bcf526f8838380e,0xe71e51e33e72b39f,0xe55e31ea1e5a2e31,0x121331a44a2b7231,0xb73372332b322b21,0xf51df061dfe51df2,0x1e71e51e31e43e2b,0x2979f2b2e55e39e4,0x8772b8773b73b70e,0x71df7b71df7771df,0x25b2277883b3b22a,0x78223b220b0b5b5b,0x5742df357882df52,0xf76b3b22c99842df,0x8b30b0012c28ca2d,0xdf2b82b85d2df0e8,0x2b8836f8830df6d2,0xe2df0882b4b2b82b,0xdf880e38285e2df3,0x2770e23b23b228e2,0x220b0b2880e3885b,0x2df1e5b7b297223b,0x3b225525b9d2df7d,0xad2df02780e23b2,0x4b4b2b87ba03df0,0xf2b261df0b5bd2df,0xb23df0b5aaf7dd2d,0xb507ed2df3720b,0xd03df5fd2df05b0b,0xdf1578b3729af557,0x880e388a8eba8b33,0xe28b03df5581e2df,0x2982b271e23b23b0,0xe388a86ba953e2df,0xc03df0084e2df880,0x9294b987223b0e29,0x2df02955e2df2b22,0x8ca79557f03df56e,0x2b80e3880b000ba8,0x28282280e28563df,0xb5b0b000ba5b7ba2,0xb5b363df2b5b0e35,0xb5b2b2b4b7b5b5b2,0x5e3b0e2be3b5b2b5,0x3dfce85e91e2b1e9,0x3b0e836f7e80e2e7,0xa00fe74b8b8b4b5e,0x9a81ea3e90ea3b3e,0x81e0a88a0e08005e,0xa7e00e30e03b001e,0x3b2e31ea1e0eca2b,0xe91e01e3a31e91e0,0xaa1e01e393301e31,0x699331e032c2e3a6,0x3b61df2c3032ea39,0xdf2e31ea1e93e01e,0x1e0a2e31e91e0b61,0x1e73e02e301e31e9,0x8a83b8a2e70070e3,0xe083ba3ba3b00a0e,0xb8003302b04b2e81,0xdf30ea371df8a382,0x382b8003b3a33b61,0x270273b380330e0,0xba69fa0e3ba80550,0xb0f0700388030303,0x70e070073b46f99,0xba661dfa0e3ba81e,0x700388030303b03,0x700d61df46f99b0f,0x83a3b90b527833df,0x3f961df77b0f4b2b,0xf0b0f7f61df74b05,0xdf3ba6b053f9d61d,0x3096b3ba6ba3b271,0xe02b0038861df030,0x97277273b092e091,0x3b93ba3ba83b7797,0xccf0b0f98383882b,0x382e31ea77953f0,0x83032ea32992331e,0x2e79973e03392e37,0xe0a2e31e71e072e3,0xe71e02e301e31e91,0xe0a2e31e71e03731,0x661e02e301e31ea1,0x2ea312b0e383300,0xe3071df8302b1e03,0x3e31e01ea82b82b1,0x31e02b82b83171df,0xe31e02b03032ea2e,0x9e41e71e01e31e41,0x27aaf71e02e301e3,0xe5471df7801b3b95,0x2e31e71e51e31e70,0x9922e55e31e91e5a,0x255225521331a44a,0xb1e92b2b6b6b2552,0xb226b3b3e27883b3,0x5b9298fe71df2282,0xc71df4b1e81e3b72,0xe3b1e81e2871df4b,0x31a44a5e21e81e21,0x9e2727220b550b13,0x99827723b993b277,0x270e24b994b27728,0x2b2b86b3b3b4b70e,0x7971df4bd71df4b8,0xb6b3b6b82b3b8227,0x5ea5e92b82b81e93,0xa32f1ea3e25ea2a2,0xa4beba1e21e1b1e2,0x581e2df84b0e32b8,0xf71df0e22bb03df5,0x2b2b22b1e2081df2,0x5b1a44a222b22b4b,0xe25b37557115b33,0x2b0e5b2b227b2233,0xf0b0af6e1df225b2,0x656f89f63f5b0e1d,0x3f0c0c45995a0c0c,0x3dfd93df56f89f16,0x981df5b493df0b79,0x1df0c781df881df6,0x2e60e0660604e668,0x5b60c2e60c2e600,0xb5b0550df04b051f,0x4e6003001e64b5b4,0x5b60c5b1e64b665b,0xb885b051f05b08b0,0x2fe15b4b4b5b004,0x8b05b08086e6006,0x1b1b4b0e43b1b1e8,0xb3b923df554b6006,0xb3b4b3b3b9c5b5b3,0xb3b5b3b5b3b0e4b3,0x1da0ba0b4b6b40b3,0xb650df0b091df0b,0x1b0b4b0b1b0b3b1e,0xb6b664660b4b0b3b,0x91df0b60ba66b6b0,0xb6791df0bab60b3,0xdf0b2c0b66ab6b0b,0xb1d0b1b0ba0b691,0x6b6b66b0b6b0b99f,0x6791dfab67e6b1e6,0x6b6ab6ab60b291df,0x1df0b1d0bab6b66b,0x1ba62e6b0b6b0b59,0x66f0b76f0b1b6b0b,0xb0ca0ca5bb91df0b,0xaab0e0b0e0c7b0c7,0x2c2c4b6b0b891dfa,0xb1b991dfaaab1b4b,0xabbc4a1dfbcab0b1,0x5b4bebf1a1df4b0b,0xb5babec3a1dfecab,0xb76f7b5b4b7b60b7,0xb5bb91df0b66fa0,0x5b0b5b0b4b0b4b0e,0xc0b0c7b0c7b0b0b,0xc4b7b0c0c4b0b7b,0xa1dfbc0b5b7b7b5b,0xf0a1df4ba9f0bbc4,0xc3a1dfec5b4b2b0d,0x4b0bbc0be91df5be,0x5b4b4b5b5b0bbc0b,0xdfaa4b4b9c4ba9ca,0xb1b0e0b1b1b0baa1,0xb0b5b5b0b0b1b4b4,0xb0b1b1babab0bab0,0xe0b6b0e0b6b0b0b1,0xb0e1b0babab0bab1,0xe1b5b6b5b4b7b5b7,0xbab0e5b1b1b5b5b0,0x3df0b7b6b5babab5,0x2a1df73f0b4b7b87,0xab5b0b4b0b4b0e0b,0x4b7b3b0b7b5bab0b,0x1df0b6a1dfa0ba0b,0xb0e0b2d0df4b0b7a,0xab0b76f0bcb5b0b4,0xf4b0b1b73f5bab0b,0xb1a1dfa61b6bf31d,0xb0e6b8a1df0ba0ba,0xb6b1b1b6b1b6b6bc,0xeab3a1dfb91df0ea,0x6b5b5b4b4babeaf0,0xb6b6b1b6b9a1df6b,0xb1e1b3c0e1b6b6b1,0xb0b0b4a1df66f0ea,0xfab140df0eabfbfa,0x4b2c1b6b4e1b5a1d,0xe0ba2ca4b4ba2ca,0x1b5b5b0b0b1b0b1b,0xb1d3df0b7b1b4b4b,0xdf76f0e0b7b5b4b7,0xb5b0b4b0b4b0b2a1,0x1df4b0b0b5b0b0ba,0xbbea0baa0b5bab04,0xb4b0beaf0ba0ba0,0x4b4b5b7ea5b0beaf,0xa61bf1bf0b64665b,0x60b60b0b1df0b60b,0xb6b0b1b0ba0b660b,0xca1b1df0b0b3b7b0,0xe2eb6c1c6c1c3ba6,0x6b6b4b1e20baa0b0,0xf4b1e20b1c1c0b4b,0x6c1c6c1c4b1d4b1d,0xb0e26c220b1c1c0b,0x20b1c1c0b4b1c6c4,0x1e24b1d3b1df4b1e,0xba7ba1e24b0b1c0b,0xb1daa4b4b7b27b3,0xb4d0df4e20b1b1b,0x1dfa683df1b6220b,0x69f25b1df2a24b4b,0xa0e2a221ea0baa0b,0xdf0b1e2a0ba0b1e,0xe21ea2a1e24b0bc4,0xf09b1df1b3b25242,0x60e080018158b1d,0x80e05b04b080e07b,0x1df1e01203d23df5,0x65b5b0300cb1dfdb,0xb0e08b05b7b5b67b,0x2fe14b5b004b885,0x8b05b08086e6006,0x1b1b4b0e64b1b1e8,0xb88823df552b1001,0xb0e85b84b84b0e85,0x1bc6035bfd1df2b2,0xb122df2522df212b,0x72df5b1882df1134,0xc9f1a2df0cf135b9,0x31e01c1df832c1df,0xeb1df5e05e6be00e,0xdff33dff40df2b2b,0x2b2b55f13a65b003,0x21743df131823df9,0x3df8b134b92543df,0xf8201df38a62b155,0xe61101963df0b152,0x10b00b2b301160b0,0x60b0e6112b012b0b,0x815b220b0300b811,0xb11688eb1df5b5b1,0x1df1e62b661e1812,0x32b0e82b0b0b2bfb,0x1100661e03311080,0x1e1a133882b1c1df,0x2beaf0603a0e6aa6,0xe31e0118a8aa0b0b,0xb2bc9f5e05e6be00,0xdf1b23a3df040df2,0xf3c3caeb6bb4b983,0x30b8acb6cb5b393d,0xf0bec60b60b880b8,0xb0b80b80e0b6091d,0x2fe10b2b0b84b0b2,0xb2b0b80b80b9e60,0xc0b6e630b61e84b,0xd9f0b80b2e60b0e6,0x2fe10b2b7b0b2b0b,0xb80b80b6e60c1e60,0xf922b31e87b0b2b0,0x8001810b0b1823d,0xb02b00b0e07b060e,0xdf022df310180e05,0x1df83f10014b2622,0x1df83f0196f14b6c,0x4b6c1df4b8c1df5c,0x800e0b000b7b664b,0xdf0b0b450df4b5b8,0xe0ec1df5b5b4b7c1,0xe0b0010b07b00b1,0x9f001fc1df14b0b0,0x4b080e07b060e0e,0x5d1df4b5b5b0e00b,0x661e00b02a2df0,0xdf5b04b080e00c7b,0xb0b3d1df0e00b6d1,0x1e0b2b0b10b10b10,0x6001e13101002bab,0x2b08080110c6006,0x1df1e07d1df00b5b,0x5b1e01015b17b04d,0x1130e1014b5b00e,0xb8800118082e0606,0xaf0b16e1df101b30,0xf0c0c65b0e1df0b0,0xc6cc2dfdc2dfec2d,0x43df21f5b60c00b0,0x1010c65babf20b0,0xb9d1df65f4bad1df,0x1891df6e13df0505,0x1dfcd1df0b2b0b2b,0x991df60e13df504d,0x953003d1dff9f001,0x3000b2b00173f650,0x21f5b00c00b0c600,0xd1df763df0b9e1df,0xb9d1df3b0df4b0ba,0x7b60c0b7b60b60b5,0x5b0b4b0e0b7b5b4b,0xb1863df0b810b0b,0x60b60b80880b80b1,0xb0b4b860c0b7b,0xb2b00b805b0b2b0b,0xd1dfcd1df0b2b2b0,0xb6a9f0bec60b60bb,0xe0b840df840df0b0,0xbe9f0b5c1df0b80,0xd1dff9f0e00b0b2b,0x1df5b7b65b65b00b,0x85b008b5b7b5b6e9,0xc0c0c6005b5b04b8,0xe1df000b084f5b0e,0x1df4b0b2b02b76fe,0x8b2bbc600b30014,0xfe63df00451df4b0,0x8c1df80a1df6d53d,0x7b4b0c6a96f0b00b,0x3d4f5bbc1df660b8,0xf096f000b1a1df60,0x2b300ac1dfbcfe1d,0xf0b7b60b60b5b00b,0xb80e0b7b5b62a1d,0xec600300b5b0e04b,0x2b0fc1df08d1df7b,0xf1df0861df4b0b2b,0xcc2df00b1d1dfbc0,0xb4b4bcd1df3e056f,0x1dfab6ce1df6ab05,0xb000c07b63a1dfb9,0xdf6c1df889d1df02,0xbdd1df00b7e0ec1,0x1df0b00b07b0b00b,0xc2df000d1df00b7c,0xfd53df0b0b0089fd,0x1df6abf9f2b0e087,0xab64a1df66fab6de,0x83f88ad1df2b8b2b,0x5b1e02b2b02b2b00,0x5b005b2b5b5b8b2b,0x11010b0b2d1df2b,0x6391df0b2e61e12b,0x2b0b80b80b112e,0x1e9f0b2b0b80b80b,0x6291df1e67e12b3e,0x9f0b2b0b80b80b6e,0xe60061e109e11e8e,0xe11e8080808b05b6,0xb00b5e611001100,0xa1e8111e808b05b0,0x2b3300a63fec2df,0xb23fe63df4b00b2b,0xbab6007b0e033004,0x4b002b0010010102,0xe105b088007e1df,0x13118012b02e1600,0xb080811600660061,0x88008e1df8002b02,0xb2e81818802b05b0,0xb00b7b5b4b867b65,0x5b2e85b5bae1df00,0xb00b6e600602fe18,0x131161e800b00b00,0xc02e601001e180e,0xe1df02e85e060600,0x101002b01180800b,0x1df1e05b06007b8b,0xde100b8004b2bae,0x12b3e102fe01e62e,0xb08802b86e60067e,0xcb0b3ccb1e802b02,0xbde1df0bee1df65b,0xc5bce1df0]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2:=[[w13,w5,w0,w12,w3,w1],[w13,w0,w12,w3,w1],[w116,w2,w4,w5,w0,w3,w1],[w116,w2,w4,w5,w3,w1],[w116,w2,w4,w0,w3,w1],[w439,w2,w4,w0,w3,w1],[w221,w2,w60,w0,w3,w1],[w221,w2,w0,w3,w1],[w28,w18,w2,w0,w3,w1],[w28,w17,w2,w4,w0,w3,w1],[w28,w17,w2,w0,w3,w1],[w28,w24,w2,w0,w3,w1],[w28,w38,w2,w0,w3,w1],[w28,w2,w542,w6,w0,w3,w1],[w28,w2,w4,w5,w0,w3,w1],[w28,w2,w46,w6,w0,w3,w1],[w28,w2,w6,w0,w40,w3,w1],[w28,w2,w6,w0,w7,w3,w1],[w28,w2,w6,w0,w3,w1,w151],[w28,w2,w6,w0,w3,w1,w80],[w28,w2,w6,w0,w3,w1,w10],[w28,w2,w6,w0,w3,w1,w25],[w28,w2,w6,w0,w11,w1],[w28,w2,w6,w0,w52,w1],[w28,w2,w50,w0,w3,w1],[w28,w2,w5,w0,w3,w1],[w28,w2,w0,w347,w3,w1],[w28,w2,w0,w37,w3,w1],[w28,w2,w0,w7,w3,w1],[w28,w2,w0,w3,w1],[w28,w2,w0,w3,w1,w151],[w28,w2,w0,w3,w1,w10],[w28,w2,w0,w3,w1,w91],[w28,w2,w0,w3,w1,w25],[w28,w0,w22,w3,w1],[w124,w2,w4,w5,w0,w3,w1],[w124,w2,w5,w0,w3,w1],[w124,w2,w0,w3,w1],[w197,w4,w19,w0,w3,w1],[w133,w2,w4,w0,w8,w3,w1],[w133,w4,w0,w3,w11,w1],[w172,w2,w4,w5,w0,w3,w1],[w172,w2,w4,w0,w3,w1],[w173,w2,w4,w6,w0,w3,w1],[w173,w2,w4,w0,w3,w1],[w44,w2,w33,w0,w3,w1],[w44,w2,w4,w41,w0,w3,w1],[w44,w2,w4,w31,w3,w1],[w44,w2,w4,w0,w3,w1,w61],[w44,w2,w4,w0,w3,w1,w113],[w44,w2,w4,w0,w3,w1,w115],[w44,w4,w0,w12,w3,w1],[w222,w2,w4,w142,w0,w3,w1],[w117,w2,w4,w31,w0,w3,w1],[w117,w2,w4,w31,w3,w1],[w442,w2,w4,w0,w3,w1],[w27,w24,w2,w4,w5,w3,w1],[w27,w24,w2,w4,w0,w3,w1],[w27,w36,w2,w4,w0,w3,w1],[w27,w56,w2,w4,w0,w3,w1],[w27,w2,w54,w4,w0,w3,w1],[w27,w2,w4,w46,w0,w3,w1],[w27,w2,w4,w5,w0,w3,w10],[w27,w2,w4,w5,w0,w3,w25],[w27,w2,w4,w5,w7,w3,w1],[w27,w2,w4,w0,w12,w3,w1],[w27,w2,w4,w0,w40,w3,w1],[w27,w2,w4,w0,w15,w3,w1],[w27,w2,w4,w0,w7,w3,w1],[w27,w2,w4,w0,w3,w1,w80],[w27,w2,w4,w0,w3,w1,w10],[w27,w2,w4,w0,w3,w1,w25],[w27,w2,w0,w15,w3,w1],[w27,w4,w0,w12,w3,w1],[w174,w2,w4,w5,w0,w3,w1],[w174,w2,w4,w0,w3,w1],[w94,w2,w4,w0,w8,w3,w1],[w94,w2,w4,w0,w8,w11,w1],[w94,w2,w4,w0,w3,w75,w1],[w100,w2,w4,w5,w0,w3,w1],[w100,w2,w4,w0,w3,w11,w1],[w100,w2,w4,w0,w3,w1],[w282,w2,w4,w0,w8,w3,w1],[w223,w2,w4,w0,w8,w3,w1],[w175,w2,w4,w5,w0,w3,w1],[w175,w2,w4,w0,w3,w1],[w18,w49,w2,w4,w3,w1],[w18,w24,w32,w2,w4,w3,w1],[w18,w24,w2,w4,w3,w11,w1],[w18,w82,w2,w4,w3,w1],[w18,w36,w53,w4,w0,w3,w1],[w18,w108,w2,w4,w0,w3,w1],[w18,w2,w77,w4,w0,w3,w1],[w18,w2,w182,w4,w3,w1],[w18,w2,w33,w4,w0,w3,w1],[w18,w2,w33,w0,w3,w1],[w18,w2,w64,w4,w0,w3,w1],[w18,w2,w4,w19,w0,w3,w1],[w18,w2,w4,w41,w0,w3,w1],[w18,w2,w4,w41,w3,w1],[w18,w2,w4,w50,w3,w1],[w18,w2,w4,w58,w0,w3,w1],[w18,w2,w4,w31,w3,w1],[w18,w2,w4,w0,w8,w76],[w18,w2,w4,w0,w3,w163,w1],[w18,w2,w4,w0,w3,w112,w1],[w18,w2,w4,w0,w3,w187,w1],[w18,w110,w4,w0,w3,w1],[w18,w4,w19,w0,w3,w1],[w18,w4,w5,w0,w12,w3],[w18,w4,w0,w22,w3,w1],[w18,w4,w0,w208,w3,w1],[w18,w4,w0,w12,w3,w1],[w156,w2,w4,w0,w8,w3,w1],[w55,w2,w4,w5,w0,w3],[w55,w2,w4,w5,w0,w3,w1],[w55,w2,w4,w0,w3,w1],[w49,w2,w4,w5,w0,w3],[w49,w2,w4,w5,w0,w3,w1],[w49,w2,w4,w5,w3,w1],[w49,w2,w4,w0,w3],[w49,w2,w4,w0,w3,w1],[w49,w2,w4,w3,w1],[w450,w2,w4,w0,w3,w1],[w157,w2,w4,w60,w0,w3,w1],[w157,w2,w4,w0,w3,w11,w1],[w157,w2,w4,w0,w3,w1],[w454,w2,w4,w0,w3,w1],[w158,w2,w4,w50,w0,w3,w1],[w158,w2,w4,w0,w3,w1],[w159,w2,w4,w0,w3,w1],[w72,w2,w4,w6,w0,w1],[w72,w2,w4,w0,w3,w1],[w72,w2,w4,w0,w1],[w72,w2,w4,w3,w1],[w17,w24,w2,w4,w0,w3,w1],[w17,w36,w2,w4,w0,w3,w1],[w17,w56,w2,w4,w0,w3,w1],[w17,w32,w2,w4,w0,w1],[w17,w2,w557,w4,w0,w3,w1],[w17,w2,w54,w4,w0,w3,w1],[w17,w2,w21,w4,w0,w1],[w17,w2,w4,w584,w0,w3,w1],[w17,w2,w4,w46,w0,w3,w1],[w17,w2,w4,w6,w0,w11,w1],[w17,w2,w4,w6,w0,w52,w1],[w17,w2,w4,w41,w0,w3,w1],[w17,w2,w4,w5,w0,w3],[w17,w2,w4,w0,w22,w3,w1],[w17,w2,w4,w0,w40,w3,w1],[w17,w2,w4,w0,w37,w3,w1],[w17,w2,w4,w0,w7,w3,w1],[w17,w2,w4,w0,w3,w11,w1],[w17,w2,w4,w0,w3,w79,w1],[w17,w2,w4,w0,w3,w52,w1],[w17,w2,w4,w0,w3,w1],[w17,w2,w4,w0,w3,w1,w10],[w17,w2,w4,w0,w3,w1,w25],[w17,w2,w4,w0,w11,w1],[w17,w2,w0,w37,w3,w1],[w17,w4,w0,w22,w3,w1],[w176,w2,w4,w6,w0,w3,w1],[w176,w2,w4,w0,w3,w1],[w198,w2,w4,w6,w0,w3,w1],[w198,w2,w4,w0,w3,w1],[w81,w2,w4,w6,w0,w3,w1],[w81,w2,w4,w0,w3,w1],[w461,w2,w4,w0,w3,w1],[w107,w82,w4,w0,w3,w1],[w107,w95,w4,w0,w3,w1],[w107,w21,w0,w3,w1,w10],[w199,w4,w0,w12,w3,w1],[w24,w32,w2,w4,w6,w0,w1],[w24,w32,w2,w4,w5,w3,w1],[w24,w32,w2,w4,w0,w8,w1],[w24,w232,w2,w4,w0,w3,w1],[w24,w2,w66,w4,w0,w3,w1],[w24,w2,w33,w0,w3,w1],[w24,w2,w204,w0,w3,w1],[w24,w2,w64,w0,w3,w1],[w24,w2,w4,w6,w0,w11,w1],[w24,w2,w4,w5,w12,w3,w1],[w24,w2,w4,w5,w3,w11,w1],[w24,w2,w4,w5,w3,w65,w1],[w24,w2,w4,w0,w8,w11,w1],[w24,w2,w4,w0,w3,w48,w1],[w24,w2,w4,w0,w3,w75,w1],[w24,w2,w4,w47,w3],[w24,w4,w19,w0,w3,w1],[w24,w4,w5,w12,w3,w1],[w24,w4,w0,w22,w3,w1],[w24,w4,w0,w12,w3,w1],[w287,w2,w4,w0,w3,w1],[w470,w2,w4,w0,w3,w1],[w471,w2,w4,w0,w3,w1],[w118,w2,w33,w0,w3,w1],[w118,w2,w4,w0,w3,w1],[w82,w95,w2,w4,w0,w3,w1],[w82,w2,w21,w0,w3,w1,w10],[w82,w2,w4,w324,w0,w3,w1],[w82,w2,w4,w5,w3,w1],[w82,w2,w4,w0,w3,w1],[w82,w2,w4,w0,w3,w1,w735],[w82,w2,w4,w0,w3,w1,w164],[w82,w4,w19,w0,w3,w1],[w472,w2,w4,w0,w3,w1],[w473,w2,w4,w0,w3,w1],[w474,w2,w4,w0,w3,w1],[w475,w2,w4,w0,w3,w1],[w476,w4,w6,w0,w22,w3,w1],[w90,w302,w2,w4,w0,w3,w1],[w90,w4,w0,w12,w3,w1],[w481,w2,w0,w3,w1],[w38,w135,w2,w4,w0,w3,w1],[w38,w2,w33,w0,w3,w1],[w38,w2,w4,w6,w0,w11,w1],[w38,w2,w4,w41,w0,w3,w1],[w38,w2,w4,w60,w0,w3,w1],[w38,w2,w4,w5,w0,w3,w11],[w38,w2,w4,w31,w3],[w38,w4,w19,w0,w3,w1],[w38,w4,w245,w0,w3,w1],[w38,w4,w5,w0,w12,w3],[w38,w4,w0,w22,w3,w1],[w38,w4,w0,w12,w3,w1],[w289,w2,w4,w0,w3],[w289,w2,w0,w3,w1],[w485,w2,w4,w0,w3,w1],[w290,w2,w4,w0,w1],[w290,w2,w0,w3,w1],[w291,w2,w4,w0,w3,w1],[w486,w2,w4,w0,w3,w1],[w95,w2,w33,w0,w3,w1],[w95,w2,w4,w5,w0,w3],[w95,w2,w4,w0,w111,w3,w1],[w95,w2,w4,w0,w3,w1],[w95,w2,w0,w3,w1,w10],[w95,w4,w19,w0,w3,w1],[w177,w2,w21,w0,w3,w1],[w177,w2,w4,w0,w3,w1],[w177,w2,w0,w3,w1,w10],[w487,w2,w4,w0,w3,w1],[w227,w2,w4,w3,w1],[w227,w2,w0,w3,w1],[w493,w2,w4,w0,w3,w1],[w495,w2,w4,w0,w3,w1],[w293,w2,w0,w3,w1,w10],[w178,w2,w66,w0,w3,w1],[w178,w2,w0,w3,w1],[w36,w53,w4,w5,w0,w3,w1],[w36,w53,w0,w7,w3,w1],[w36,w2,w4,w29,w0,w3,w1],[w36,w2,w4,w70,w0,w3,w1],[w36,w2,w4,w58,w0,w3,w1],[w36,w2,w4,w0,w71,w3,w1],[w36,w2,w4,w0,w74,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 4447 [0xe1df1d3df0bee1df,0x7b0e0b5bce1df0bd,0xb5b0b4b0b4b0b0c,0xb06fe67b5b0b0b5b,0xf1df0b4b0bfe1df0,0x5b4b4b5b7e65b0b0,0xb01b4f1df0e5910b,0x1e500b08b0e500b8,0xa1df3f1df8b2b8b9,0xb2b08b2b2b01b1b5,0x4a5502b2f1df2b08,0x2b11551303118ba4,0xe1b0115335127725,0x2b02b0e08b050550,0x223321331a44a0e5,0xb0e82b1187781211,0x66c0b2e630b60e82,0xb0b80b80b0e60b0e,0xe6de10b85f1df0b8,0x8b0b80b80b6e66c1,0x17f1df11e81c0b,0x2082001c0606f1df,0x3f6d31014b0e00b0,0x11af1c7f210015bb,0x664b4b9f1dfc7f20,0xaf1df3e20b000b1c,0x301220b0b2bf1df2,0x2082116c60066001,0xe0606019014b08b0,0x6c63b8c001120821,0xb50b12b18226c028,0x202df01016c65b90,0x8226c0286c60300,0x2f4b208b1dfeb1c6,0xf64b2b82881c603f,0x1df8bff1df6c3b1d,0x626c6a821af2029f,0x6c4b1df603df1df2,0xdf0821af202002df,0x8820e8cf1df1c402,0xb4b226ceb6c2eb22,0x820e0af1df282824,0x28f1df0202eb0220,0x2e611010122bf1df,0x2082110e60b1df0b,0x1df0b0b84b0b8b0b,0x10b12b0b302df16f,0x4b102df0b202df0b,0xc4b66c0b1c60b60b,0xb4b0e020b820b0b1,0xb3e6114b14b100,0xa881120828b4b00b,0x233031e20330a88c,0x10286001c4b82b8,0x608b04b21013e201,0x66012b130101e1,0x2200202df80116,0x6006de108b04b288,0x200b00b1e21e61e2,0xb14b0e18112b161e,0x102df2e66c8b0e64,0x2028b28800b00b8b,0x15b1011316110e8,0x2023e0606006c06,0xb4b1014b8b118082,0x5e200b00e0b68b64,0x1e04b06001c8b101,0x5e61e25e600b8202,0xe24b0b402df0b1e2,0xb50b1311e21e61,0xb1702df16a1df65b,0x15b502df0b602df0,0x2df0b10b130702df,0xb60b5b502df0b60,0xb7b5b67a1df0b7b6,0x5b0b5b0b20b820b0,0x1e61e21e6de10b0b,0x611e25b0b8b0b1e2,0x2bba883b20e4bb16,0xbb6bb464b8b8b4b2,0x2df3bbb30f41b1e4,0xdfa425843df23bb0,0x24466a8f53b63f02,0x40e64b1b44221b1b,0x3bf02df4a1b1b6bb,0xc00c012df0540b0b,0xb1281df1aa0c02b0,0x77204401303110c0,0xc112df0e07b54452,0x2b0e0dc0e02b000,0xc0212df6c3b02422,0x116c213b1226c3b6,0x995b244204401303,0x312df3b3b0e03b5b,0x63bd0f03b0e03b3b,0x2b5b74b7718813b6,0x60722e74b885b2b,0xdf0900b08010016b,0x7008099f512dfd23,0x3df292533df92b17,0x292633df903b1b83,0xdf292733df952aaf,0xe1b61bcb6720a33,0x5b1b4b1b0b0b3b44,0x4b1b3b0b1b0bcb1b,0x2d9f612df3b71b1b,0x91dfa12df100170b,0x666b0e0b2812df86,0xf9900b0b8810016b,0xdf591df912dfd23d,0x12df80b80b0e8812,0x5011303118a44a87,0x80233221121185,0x3e12df022df81e08,0x22df9c922df0b328,0x1421b41312a14b2,0x4bbf2df44213a412,0x1df9ca22df04b62f,0x22dfc12df822df6c,0xd2df0d12df7c1dfb,0x1b822df83fc22df3,0x7b29c4b1b4421b44,0xbc31df26b442a44b,0x3314d2df334b3bf4,0xdf3322b1316f202f,0xb21b442551df2333,0xdf9c833df3320317,0xaf25259961df2f12,0xa4bfc2dfa471df2a,0xb0bbaf334b0b000b,0x1df4b0b0b02b2b00,0x1b0b64bcb65b5b34,0x1b0b0b7b441b0b1b,0xe12dfc22df5b3b3b,0xb22df0b0b4ba22df,0x925b5b9c4b7b1e4b,0x4a5ac1df01bf22df,0x52277252251331a4,0x256b21e5001b1b25,0x77d3b26b26bdcf57,0x1c0df55b6b0b56b5,0x4b9c832df951b40b,0x4a7b7bbc1df632df,0xb44b4aa9c4b0b27,0x7b0e79c294491331,0x32df9c732df54452,0xbb5f432df1e4b9c9,0xf2ecf55b921827b7,0xb911df55b925743d,0x96f08a1dfa32df30,0x13031196fa44a02b,0xbdc0533521120330,0x952e04b002b002ba,0x4b54b505051b51b5,0x8b00b32df1e50095,0xa044a99550b02211,0x528159b2df11b006,0x2df72c4451cf32df,0xe00b0118b0441ccb,0x1155f2df1991b550,0x32df57d2df715b2b,0xd2df17b665b2b2be,0xb0e75b5b2b5b15b8,0x42df5b5b9d2df4b5,0xb5b60f5b5bd32df0,0x71a158f2df14a4b5,0x2dfc32df54bde2df,0xaf2df4451aa44ab3,0x5b5b3b0b5b43df28,0x4b7b0b0b77e03df,0xb01106559d0df4b0,0x1b1df442df0b0078,0x6095979956f1df05,0x13df0809010016b0,0x5e9f056b542df903,0xb995b770e9a3f3e0,0x13df790e5b90e2b4,0xf705b2b613df5724,0x54a55b9af572513d,0xb95bb40dfb13df57,0x3b29962b2b66b444,0x12e94b2b2b94b23b,0x44b114ba1b3dfa4b,0xe84b28b4bb73df4,0xe4bbbbb4b4b224b,0x1bcb0e4bbb4b4bbb,0xb0b7b1b0b1b40b1b,0xbb64b0b1b1e0b1b0,0x1b3b2fb440e1b61b,0xb0b1b0bbb1b0b0b2,0x3df440e1b61bbb64,0xbb1b4b1b21b3b209,0x1b61bcb60e4b0e1b,0xb4b1b3b1b7b440e,0x1b5b0b1b0bcb1b0b,0x11df5925824b5b1b,0xbb81df1b1b191dfa,0xdf550e0505ec1df1,0xdff42dfa42df0c42,0xdf0e0ec1df0e09a1,0xfb42df0904b00e42,0x9510bd81df1bc12d,0xbfc1df06b052df05,0x4c81df4aa6b90902,0x301130311fc1dfa4,0xb050110527721193,0xf93e0904b002b006,0xe5955001b1b9d42d,0xb1b852df0b1b0b0,0xd1df0b2e00b50b1b,0xf0b652df0b590500,0x1b952df0e595d12d,0x91e50059591d1df0,0x5b1ba52df5b6b1b9,0x2b2b5b05b5b95b6b,0x5b4b5b0e02d1df5b,0xdf1e51e01e1b554b,0x152dfbbf552dfb12,0x1e01e51e1b1e51e0,0x92e591331a44a1e5,0x1b1b551b5e527725,0x88f54b2e05501b99,0x99252df5590e5955,0x2b1b6b6b1b261df,0x54b8b0df2af4b2b0,0xb1b6b1b2b001b995,0xe9090902b02b1e94,0x55225521331a44a1,0xdf4b2e92b2b52252,0x274a0b0b5f1dfc52,0x5445e4f5b7b1b445,0x1e0b277245541331,0x11323112a44a4b5b,0x805b995b2112133,0x4b7b062df0191e20,0x15511331a44a0e0b,0xa86f4b5b1e0b2772,0x511331a44e81df4a,0xe3f00b115b233215,0xb59f162df0e04b00,0x62df21b3e25001b1,0x1df20020221b21bb,0x62df2962df25228f,0x25257e21331a44a4,0x721b551b5b995b0e,0x25250e2002055027,0xe1b7272582f54b0e,0x2df362df22551e01,0x1e51e0562df10f86,0xb1b1e51e01e51e1b,0xdf4b1e280081b3b3,0xb1e280084b22fa62,0xe208081e23b1b3b1,0xf7be72df535b8b31,0x2134a1aa10b2b72d,0xb0b41b1b4e3f15f,0x2df27b0e23b7aa22,0xdf4af5b1370f4b17,0xe34b2210014be62,0x72df2472df22874b,0xb07f0e4b226d0e2f,0x46f24bf62df7b135,0x82df9f2df445b13,0x182df3b1b8cf2e3f,0x2df2af1dfd72df7b,0x5b75462dfbf1df28,0x25152001b1b0b0b2,0xb0b4b7b0e0b555b,0xb20b0b1cf4b0b3af,0xf1b44a1b441b20b0,0x3ba4d2f5b7b2182d,0x2f382df013df445b,0x7f833183384bf5ba,0x833851357f5b6d2d,0x4f5b651df23af3cf,0xd5b221b441b274ab,0xdf5b6d613df335be,0x7f5b9af555b27fa0,0x3e275571331a44a7,0xdf31220b0b6d227b,0x46f24b072df7b403,0xb77a4baa4b0b5b75,0x82df7b082df221b1,0x5f372df4b4b227b3,0x4b8caf4f7b92f7b1,0x2953df3380b000ba,0xf20b0b0e2d72df3e,0xb64bbb62294f4bd7,0x4e2fb441b0b1b1b0,0x2df0b0b2282df4cf,0x82df2522e2f4b218,0x31a44a5cf1df01b5,0x1b27722552255213,0x2df7b3b421e5001b,0x243b4227bdf1df78,0x2992244274471331,0x3beb3b4b3b3b7b3b,0x1dfe82df02323b1b,0xf4aab9f04b1af05b,0x1303111afa44f81d,0x211223303200330,0xb82dfd82dfa82df,0x2e04b00c82df4b0e,0x75e275571331a44a,0xb1e23e13e61e2722,0x64b4b22114b6b6b4,0x8b1b1b4b2e14b13e,0x228b4b114b0e11e2,0x1a11eaf6a6600f16,0xaa84b8b4b84ba14b,0xb1d3dfcb0b118a8,0xb0b3b0b873df7b0e,0xb21b2df7b5b5b0b4,0xb2df492df2b651b3,0x233b3a4b6b6b3b22,0x5b32d2df36b466b4,0xc0f62b2e6492df13,0xb2b2b5b87780e12b,0xdf10e06602b2b155,0xe461308b0711963,0x1a8b7711a63df1aa,0x2df8592df156aa61,0xb3b8792dfb32df69,0x6592dfbba6f2df71,0x692dfab61b00eab,0xf76b3b0b82b892df,0xb3b792df7b6b7f2d,0xba43df5b38b34b77,0x5b3153df36b40b55,0x1513e0892df5b6b,0x1a1e85e15e61e15e,0xa2a82110d6a0e466,0x8bb1a11a1614ba8b,0xb60b63c0b84cbb4c,0x60b60b0b6b0e0b60,0x12df0bab0babab0b,0xe60bab992dfcb0be,0xb3b2673df60b0e42,0xb64b0b4a3df0b20,0xb0e42e60bbb0b66,0xb4b0b3b0b773df6,0xcb0b1e60b65b0b6b,0xe1330b446366cb0b,0x110b65b990b37733,0xe40b0bc32df0b80b,0xb110b0e30b1aa0b0,0xa440b5b0b37730b0,0x5b770b3223221331,0xdfc0f6a92df2e622,0x2b2b5b87780e1c92,0x92df8811c92df15b,0x1a60b0e466d32dfb,0x15b330b37734e10b,0xbe32df0b80b110b,0x304b0b015b2b590,0x10b0b984b4bd92df,0xb990b19191050b0,0xb10b1c50df4b0e,0x32233e1644600220,0x90b00b22115b990b,0x4b0950b4b9010b5b,0xe21164461e1200b,0xf1e14b8b8b4b2828,0x4b4b280e2661d92d,0x550b1e23e1644682,0xe164465b0b22115b,0x2e135b995b4e35,0xe35b1a44a82b02b,0xe232230b550b115b,0x550e18332b1a44a1,0x2b2b82b233237731,0xbba6bb23b21b6288,0x1b0b63b0b1b0b383,0x4b4b5b0e64460b1b,0x31e40e64b663b65b,0xb38b31e75e59e49e,0xb8b5b15b1e60b1b0,0x73b1b131187788b5,0x2df70b38b3a3f2df,0x1b1360b38b35b08e,0x5e01011e04f2df06,0xe85e12e6ab1e61e1,0x8ba8ba644600f1a1,0xb4b84b11a0e12a82,0xa6446eb3df6a84b8,0x66a0e62a3b28ba8b,0xcb5b4b4b8b4bbb4b,0xb5b1b1b5b61b65b6,0xb5babab5b65b67b5,0x1b0b64b4b5b7b5bc,0xe623b3b264460b1b,0x1b0b65bbb4b664b0,0x4b5b3b5b64460b1b,0xb5b66cb5b665b0e6,0x1e11e81e01e11e64,0xa66a1e05e11e61e0,0x11332b882b2b002b,0x804b69696a6a600a,0x15b134431e909090,0xb0e137730b550b2e,0x1e11e6888b5b115,0xe11e61e01e11e81e,0x11338008a66a1e05,0xe26a6a1e2600a1e8,0xb164461e202b04b1,0xe137730b330b2e15,0x1a44a888b5b115b0,0x177135532332133,0xb8b5b15b1e60080e,0x5b115b0e187788b5,0x515b005b1b1b888b,0xb15b10e5b555b151,0x8b510222b5b2b2b5,0x4462b5b24b2b550b,0x2230b550b2e15b16,0x66222b5b115b0e13,0xb2b5b2b2b2e13300,0xe100f14b0e10e2b5,0xe28b4b8b4b64461,0xb8266114b2e12828,0x78331368b81e28b4,0x4b12b31100e16117,0x64464a6a84b8b4b8,0x31e14e305501e131,0x82b1e0113131e131,0xb1e300392df68b6a,0x1e0e92df36330e15,0x33f92df34b2b2b03,0x5315511331a44a11,0x13e02b02b0199135,0xe85e15e61e15e01e,0x6a1e55e011331e01,0xb81a2df5e56a6a6a,0x20b550b1e1644682,0x19449220b0b1e11e,0xb155127720b0b133,0x15b1a11000f615b0,0x8aa84b8b4b84b6aa,0xb664b2e635b6118a,0x85b3a2df5b4a2df5,0xe14b5b17f5b664b8,0x85b8b8b5b1e89e6d,0x6b2b6a1b0404a01e,0x66a66aa6363632b,0xea1b2b66a663360,0x490f221a12ba3b3b,0x3a425f221a1dc13a,0xbc23df0b1a1e3f1,0xb733dfa1a12b13a4,0xb138b221a10131b5,8]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3:=[[w36,w2,w4,w0,w148,w3,w1],[w36,w2,w6,w0,w37,w3,w1],[w36,w2,w6,w0,w3,w1,w10],[w36,w2,w5,w0,w15,w3,w1],[w36,w2,w5,w0,w3,w10],[w36,w2,w5,w7,w3,w1],[w36,w2,w0,w7,w8,w3,w1],[w36,w2,w0,w8,w3,w131,w1],[w36,w2,w0,w3,w62],[w36,w2,w59,w3,w1],[w36,w4,w5,w0,w12,w3,w1],[w36,w4,w0,w39,w3],[w36,w4,w0,w39,w3,w1],[w499,w4,w0,w3,w1],[w501,w2,w4,w0,w3,w1],[w179,w32,w2,w4,w0,w3,w1],[w179,w2,w66,w4,w0,w3,w1],[w179,w2,w4,w0,w3,w1],[w134,w2,w4,w5,w0,w3,w10],[w134,w2,w4,w5,w7,w3,w1],[w134,w2,w4,w0,w15,w3,w1],[w134,w2,w0,w15,w3,w1],[w56,w2,w125,w4,w0,w3,w1],[w56,w2,w4,w323,w0,w3,w1],[w56,w2,w4,w138,w0,w3,w1],[w56,w2,w4,w161,w0,w3,w1],[w56,w2,w4,w0,w74,w3,w1],[w56,w2,w4,w0,w51,w3,w1],[w56,w2,w4,w0,w51,w1],[w56,w2,w0,w37,w3,w1],[w56,w2,w0,w15,w3,w1],[w505,w2,w6,w0,w37,w3,w1],[w228,w2,w4,w5,w0,w3,w1],[w228,w2,w5,w0,w15,w3,w1],[w32,w2,w137,w4,w0,w3,w1],[w32,w2,w4,w6,w0,w1,w10],[w32,w2,w4,w41,w0,w1],[w32,w2,w4,w5,w0,w3,w10],[w32,w2,w4,w5,w7,w3,w1],[w32,w2,w4,w143,w0,w3,w1],[w32,w2,w4,w0,w7,w8,w1],[w32,w2,w4,w0,w48,w1],[w32,w2,w120,w0,w3,w1],[w32,w2,w0,w15,w3,w1],[w32,w4,w0,w3,w11,w1,w25],[w296,w2,w4,w0,w3,w1],[w297,w2,w4,w5,w0,w3,w1],[w53,w2,w137,w4,w0,w3,w1],[w53,w2,w316,w4,w0,w3,w1],[w53,w2,w4,w0,w35,w1],[w53,w2,w0,w37,w3,w1],[w53,w2,w0,w15,w3,w1],[w53,w4,w6,w0,w11,w1],[w53,w4,w0,w8,w11,w1],[w508,w4,w0,w3,w1],[w63,w21,w0,w3,w1,w10],[w63,w4,w6,w0,w3,w1],[w63,w4,w5,w0,w3,w1],[w63,w4,w0,w8,w3,w1],[w63,w4,w0,w51,w3,w1],[w63,w4,w0,w51,w1],[w63,w4,w0,w3,w1],[w63,w0,w7,w3,w1],[w511,w4,w0,w3,w1],[w513,w4,w0,w3,w1],[w298,w135,w2,w4,w0,w3,w1],[w298,w2,w4,w0,w3,w1],[w515,w2,w4,w0,w3,w1],[w299,w2,w4,w0,w3,w1],[w516,w2,w4,w0,w3,w1],[w518,w2,w4,w0,w3,w1],[w229,w2,w4,w0,w3,w1],[w519,w2,w4,w0,w3,w1],[w520,w2,w4,w0,w3,w1],[w230,w2,w0,w7,w3,w1],[w108,w2,w4,w6,w0,w1],[w108,w2,w4,w5,w0,w3,w1],[w108,w2,w4,w0,w8,w1],[w108,w2,w0,w7,w3,w1],[w231,w4,w138,w0,w3,w1],[w231,w4,w0,w3,w130,w1],[w301,w2,w0,w3,w1,w10],[w160,w2,w4,w5,w0,w3,w1],[w160,w2,w5,w0,w3,w1],[w160,w2,w0,w3,w1],[w523,w2,w0,w3,w1],[w525,w2,w4,w0,w3,w1],[w526,w2,w4,w0,w3,w1],[w527,w2,w4,w0,w3,w1],[w135,w2,w4,w595,w0,w3,w1],[w135,w2,w4,w0,w3,w1,w738],[w135,w2,w4,w0,w3,w1,w10],[w528,w2,w4,w0,w3,w1],[w305,w2,w4,w0,w3,w1],[w232,w2,w4,w0,w7,w3,w1],[w306,w4,w58,w0,w3,w1],[w136,w21,w0,w3,w1,w10],[w136,w4,w0,w51,w3,w1],[w136,w4,w0,w51,w1],[w2,w307,w0,w7,w3,w1],[w2,w308,w4,w0,w3,w1],[w2,w77,w4,w6,w0,w1],[w2,w77,w4,w5,w0,w3,w1],[w2,w77,w4,w0,w8,w1],[w2,w77,w4,w0,w3,w1,w25],[w2,w77,w0,w7,w3,w1],[w2,w200,w4,w0,w3,w1],[w2,w180,w4,w5,w0,w3,w1],[w2,w66,w4,w120,w0,w3,w1],[w2,w66,w4,w5,w0,w3],[w2,w66,w4,w0,w357,w3,w1],[w2,w66,w4,w0,w7,w3,w1],[w2,w66,w120,w0,w3,w1],[w2,w233,w4,w0,w3,w1],[w2,w537,w4,w0,w3,w1],[w2,w310,w0,w3,w1,w10],[w2,w181,w4,w5,w0,w3,w1],[w2,w311,w4,w0,w3,w1,w10],[w2,w312,w4,w5,w0,w3,w1],[w2,w547,w4,w0,w3,w1],[w2,w182,w4,w5,w3,w1],[w2,w182,w4,w0,w8,w3,w1],[w2,w548,w4,w0,w3,w1],[w2,w550,w4,w0,w3,w1],[w2,w88,w4,w5,w0,w3,w1],[w2,w234,w4,w0,w3,w1,w25],[w2,w314,w4,w5,w0,w3,w1],[w2,w235,w4,w5,w0,w3],[w2,w554,w4,w0,w3,w1],[w2,w555,w4,w0,w3,w1],[w2,w558,w4,w0,w3,w1],[w2,w202,w0,w15,w3,w1],[w2,w54,w4,w0,w74,w3,w1],[w2,w54,w0,w7,w8,w3,w1],[w2,w137,w4,w5,w3,w1],[w2,w137,w4,w0,w8,w3,w1],[w2,w137,w4,w0,w3,w11,w1],[w2,w203,w4,w5,w0,w3,w1],[w2,w318,w0,w3,w1,w10],[w2,w21,w4,w41,w0,w1],[w2,w21,w4,w0,w48,w1],[w2,w21,w101,w0,w1],[w2,w21,w240,w0,w3,w1],[w2,w21,w6,w0,w1,w10],[w2,w21,w5,w0,w3,w10],[w2,w21,w0,w15,w3,w1],[w2,w21,w0,w8,w1,w10],[w2,w21,w0,w51,w1,w10],[w2,w21,w0,w3,w1,w61],[w2,w21,w0,w3,w1,w10],[w2,w33,w4,w5,w0,w3,w1],[w2,w33,w6,w0,w3,w1],[w2,w33,w41,w0,w3,w1],[w2,w33,w5,w0,w3,w1],[w2,w33,w0,w102,w3,w1],[w2,w33,w0,w147,w3,w1],[w2,w33,w0,w7,w3,w1],[w2,w33,w0,w8,w3,w1],[w2,w33,w0,w3,w1],[w2,w33,w0,w3,w1,w10],[w2,w33,w0,w3,w1,w25],[w2,w237,w4,w0,w3,w1],[w2,w125,w0,w3,w1,w10],[w2,w204,w4,w5,w0,w3,w1],[w2,w204,w0,w3,w1,w10],[w2,w126,w4,w5,w0,w3,w1],[w2,w126,w5,w0,w3,w1],[w2,w126,w0,w3,w1],[w2,w64,w4,w6,w0,w1],[w2,w64,w4,w5,w0,w3,w1],[w2,w64,w4,w0,w8,w1],[w2,w64,w0,w3,w1,w10],[w2,w565,w0,w3,w1],[w2,w238,w4,w0,w3,w1],[w2,w567,w0,w3,w1],[w2,w568,w0,w3,w1],[w2,w571,w0,w3,w1],[w2,w4,w324,w0,w3,w1],[w2,w4,w581,w0,w3,w1],[w2,w4,w239,w0,w3,w1],[w2,w4,w161,w5,w0,w3],[w2,w4,w161,w0,w8,w3],[w2,w4,w161,w0,w3,w11,w1],[w2,w4,w139,w0,w3,w1],[w2,w4,w589,w0,w3,w1],[w2,w4,w590,w0,w3,w1],[w2,w4,w241,w0,w8,w3,w1],[w2,w4,w593,w0,w3,w1],[w2,w4,w205,w0,w3,w1],[w2,w4,w19,w6,w0,w1],[w2,w4,w19,w5,w0,w3,w1],[w2,w4,w19,w0,w8,w1],[w2,w4,w19,w0,w3,w1,w25],[w2,w4,w140,w5,w0,w3],[w2,w4,w140,w0,w8,w3],[w2,w4,w46,w29,w0,w3,w1],[w2,w4,w29,w5,w0,w3,w10],[w2,w4,w29,w5,w7,w3,w1],[w2,w4,w29,w0,w40,w3,w1],[w2,w4,w29,w0,w15,w3,w1],[w2,w4,w29,w0,w7,w3,w1],[w2,w4,w29,w0,w3,w1,w10],[w2,w4,w29,w0,w3,w1,w25],[w2,w4,w29,w0,w11,w1],[w2,w4,w29,w0,w65,w1],[w2,w4,w599,w31,w3,w1],[w2,w4,w6,w141,w0,w3,w1],[w2,w4,w6,w5,w0,w11,w1],[w2,w4,w6,w5,w7,w3,w1],[w2,w4,w6,w31,w3,w1],[w2,w4,w6,w0,w47,w3],[w2,w4,w6,w0,w651,w3,w1],[w2,w4,w6,w0,w39,w3],[w2,w4,w6,w0,w184,w3,w1],[w2,w4,w6,w0,w37,w11,w1],[w2,w4,w6,w0,w3,w1,w61],[w2,w4,w6,w0,w3,w1,w113],[w2,w4,w6,w0,w3,w1,w62],[w2,w4,w6,w0,w3,w1,w151],[w2,w4,w6,w0,w3,w1,w114],[w2,w4,w6,w0,w3,w1,w115],[w2,w4,w6,w0,w3,w62],[w2,w4,w6,w0,w112,w1],[w2,w4,w6,w0,w130,w1],[w2,w4,w6,w0,w186,w1],[w2,w4,w6,w0,w75,w11,w1],[w2,w4,w6,w0,w11,w1,w10],[w2,w4,w6,w0,w11,w1,w91],[w2,w4,w6,w0,w65,w1],[w2,w4,w6,w0,w52,w1,w91],[w2,w4,w6,w59,w3,w1],[w2,w4,w127,w0,w3,w1],[w2,w4,w601,w0,w3,w1],[w2,w4,w602,w0,w3,w1],[w2,w4,w41,w5,w3,w1],[w2,w4,w41,w0,w102,w3,w1],[w2,w4,w41,w0,w360,w3,w1],[w2,w4,w41,w0,w7,w3,w1],[w2,w4,w41,w0,w8,w3,w1],[w2,w4,w41,w0,w3,w1],[w2,w4,w41,w0,w3,w1,w10],[w2,w4,w41,w0,w3,w1,w25],[w2,w4,w41,w0,w11,w1],[w2,w4,w246,w59,w3,w1],[w2,w4,w141,w0,w3,w1],[w2,w4,w70,w0,w3,w1,w80],[w2,w4,w70,w0,w11,w1],[w2,w4,w608,w0,w3,w1],[w2,w4,w336,w0,w3,w1],[w2,w4,w206,w0,w8,w3,w1],[w2,w4,w206,w0,w3,w1],[w2,w4,w609,w0,w3,w1],[w2,w4,w50,w5,w3,w1],[w2,w4,w50,w0,w8,w3,w1],[w2,w4,w50,w0,w3,w89,w1],[w2,w4,w50,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 4770 [0x228a28b138b221a1,0x1ba64b1a81a8ca0f,0xb63fa0b8a82df3,0xb1aba7a2df5b2b0b,0xab1e056fab0e0dc1,0x1b006b5af07b4b4b,0x6e0a42df02b001b0,0x2be1fab1bab89fab,0xe1b001b6a2dfab1e,0x1b01b1b001b8b2b1,0x28e51df335f1a02b,0xe61e069e1011810e,0x1b01b08081e61b3,0x3e61e069e10111e8,0x801b01b08081e61b,0x793df0b4d93df41e,0x67a2df5b493df00b,0x5e40440a5af6a2df,0x7e00e43b2e47a3df,0xe4041e3b6e062e06,0xa3df6b0e43b443c0,0x1e06036303000e49,0xe3de41e3b444e066,0x54451e3b5e06e301,0x1e0b277215511331,0x50b2c27496b44b5b,0xb0b3a2df9a2df6b4,0x20b0b133194495b5,0xdf0cb5b0b4554277,0xcab61b0d2df6b6b2,0xb61bbc2df7b2df03,0xc2df8b2df330bcba,0xb1d3df7b0b3b4b8,0x4b0bac2df9c2df0e,0xdf4b7b5b5b0b4b0b,0x841b4a4241b4441,0x241b41b41b1241b1,0x30e02882241b40b2,0x94b27c643df20a03,0x82033000b2e0a4b9,0x4e00b4b0b2b0b20b,0x4b0beaf0b033000b,0x8a22e00b5b0b2b0b,0xb1a403b6a8ca0f22,0x2b63aba41b90b50,0xf5b2b0b00b63fa0b,0x4040dc2b6ababa2d,0x1b6c2df204b0b00b,0x1e3b8877b82df23b,0xe4b22773b3baa,0x4b2df0ab61b7c2df,0xa0b404ab65c2df2b,0xf2aab2df25b2df72,0x3b3b1b1b8877f51d,0x761f4b22883b3baa,0xc006a336fb3df667,0xea1e6a5b62b6a62,0xba0e4b27f4b2c4b,0x2b2b5b0ea33a0b00,0x4baa9cf4baa4ba5b,0x13319449722c454b,0x2c455427720b440b,0xb90b4a42cea2df6b,0x40b4012b63aba45,0x4b0e30ea2b0b00b4,0xb4b21b551b3b2dfa,0x4b0ea2baa4b1ea24,0xa33a0b000ba2b2ba,0x1ea2baa4b1ea2882,0xb5ba33a0b000ba5b,0xea5baa4b1ea4b5b4,0xb3b3b6b4b3b3bbb1,0xbeb4b4b1b1b221b1,0xb3b3b4b4b1b1b0e3,0x29922a3b23b6b3b6,0xf4b4b6b3b8b4b3b2,0xb91e3b4b4b6bd11d,0x1e3b8e62b66de493,0x30036392df1e67e9,0x31e0e92df362b63,0xfa4363b33b332b2b,0x303b3ba43b4a783d,0x3b1e036002df030,0x72df99fa2df0e,0xa4d81df4a6ba403b,0x8d1df030306b96b0,0xfa2df091e02b0036,0xa4092e0f12df3b3b,0x636eb1df2b3b3ba4,0xe11df0fa2df3b2b3,0x2ea4a43b1e93b990,0x2e9669335e05e303,0x1e31e91ea1e01e3,0x1e3de41e95e06e3,0x61e31e01e95e06e3,0x2b2e0303a6a6a6a,0x59e3de41e2b7e31e,0x6e301e3de41e95e,0x3154450b0b91e75e,0x451e0b2552455413,0x5b25524554133154,0xe4634b4b1b1b0b44,0xb23324e10b1330b0,0x32df0b110b15b990,0x4e10b1330b0e463f,0x10b1661b330b2772,0x15b134436b0b80b1,0x661127720b330b2e,0xa4463881b1b115b1,0x5b23321441133133,0xf2c1b2df6aa65b99,0x50b1e134432c2b2d,0x438b5b1e123320b5,0x23320b550b133134,0x4b4b8b4b2c4b1441,0xb11441318a10b116,0xba5baa3b2df8a2b2,0x81c1e283b551e273,0xb1d33df1172df282,0x4b2df1aa45b90b50,0x2df83b991e273b82,0xb11682f11df285b,0xdf81c114412b13a1,0x85b2df2a22a1c4b2,0x2b331e03e3aa60ea,0x3aa60ea2b2b001e,0x13103e2b333e03e3,0x3e040441e015b181,0x1b00b50b130e1808,0xb2df0b18b2df10c4,0x8b2df15b6b2df0b7,0xf0b7b2df0b10b130,0xb7b40b40b5b6b2d,0x4b0b80e0b7b5b40c,0x4de10b0b5b0b5b0b,0x5b0b8b0b80b80b9e,0x8b0b1e29e4de11e8,0xe30b141141e24b0b,0x45b990b200244160,0x1aa0b0e40b0b60b4,0x7720b0b110b0e30b,0xe30b140b2e45b0b2,0x5b990b2772441160,0x5b90b1b213640b44,0xb241b0b2df330b13,0x50b1e24413311e43,0x4435b0b2266445b5,0x233a32a411413313,0x2df1b1b1e65b995b,0xa3b23b3321362cab,0xba2ba2b6b6b3ba6b,0xa2299221e93e22b2,0xb330036aa7b3df8b,0x332b2b32e038b2b2,0xa61ea336b61df32c,0x2e9699337e07e31e,0xbe31e91ea1e0a2e3,0xba6a66a111e97e0,0x4aa2b2b1133866a6,0xe35b1443b446141,0xb4427720b550b116,0x2d3b88773b5bb2f5,0xb1cebfb2df550022,0x40ba4272df6af77e,0xe76af7af1a95b42c,0x3b2b3b22f6f3b880,0x7b8f6af7c8af93b9,0x6a117eb2df4542c7,0x1c112b6336a60ba6,0xe48c8afaa1c7af1c,0xb145b443b44645b2,0x7720b550b1160e35,0xb1b43b5b14f5b442,0x63c2df95b46b40b1,0x5b491b3b2163646b,0x545b0e05b4b4b45b,0x5c2df0e5b555b454,0xa2df0226b5b492df,0x35b136b45b0b55b4,0x5b3b25c2dfaa2df3,0xb4b8a2df7b6a6a6b,0xba9a2df005b11e64,0xb24f5b2c4b66a5b2,0x3a1a3e64343a34b5,0x33a32a0b550b160e,0x2c6c2dfa66a41142,0xb2c45450e6b7c2df,0x9942552455413311,0xb3300a600111b1b4,0xc4113b083e065b64,0xec2df01b4040b0b0,0x3141bcc2dfdc2df1,0x40b4b9c43b23b332,0x43b26fc2df91b49c,0x41e20b550b13313e,0x40b0b400b220b0b4,0xb191910b050b1b1b,0x3b1e00b10b10b990,0x45b92720b053df28,0x11a550b27723e13e,0x90b1e23e13e45b0b,0x4a40b4b0b22115b9,0x395b0b1a40b1b1b0,0xb4ba482521b01b6,0xb5b491b06395b4a4,0x55b151515b005b45,0xb5b2b2b5b15b15b5,0xb550b2e15b13e42,0x228b5b115b0e11e2,0x27720b550b1e13e4,0xb13314a40e0b1e1,0xb5b0b155127720b,0xb0ba0ba4b3df0b7b,0xb4b0b2a2df00b00,0xa2df0b221011e04b,0x153002b5b0b0b101,0x11e030b03095039,0xaa1df60440ba420b,0x4d2df090b53102f1,0x15b3df16823d2df1,0xdf2b15b1811062b1,0xe73df83b1182b0a2,0x2df331e8773b3b88,0xdf83b4b4b227785d,0x38800773b3b88083,0x1f4b220e84b8384b,0xa1e01e30ea8aa777,0xe05e31e81e03731e,0x34b33aa1b3df4ba1,0xe01137335b5b3355,0xb3df4b253df2b2b1,0xb0e030303001e4b8,0xf04b004b4b0804b4,0xf4b353df0800c82d,0xe04b4b001e4b9b3d,0xe4b02b04b004b1,0xe01eaab3df4baa4e,0x5b2b2b5b0e34b1,0x4bfaf2b2b11770e3,0xb2b4b2b4b4bbb3df,0x1df4b2b4b4b2b332,0xb3df4ba4e82b4b22,0x34b2b2b330033aac,0x3873882b1e0f92df,0x11d63df62b660e16,0xe72b2b4b74b1e17,0x31100f16110e732b,0x82b1e0315b131103,0xb101c0f61173733,0x2b2b5b12b15b00b5,0xf4b3b63b63bad2df,0x1563df4b813b76c0,0xb2b5b74b0e71e818,0x3b63b4b74b0e75b2,0xe71e81813b73b3b6,0x75b5b775b2b2b5b4,0xc0f5b7b65b65bc4f,0x5b1002e2df17b5b6,0x2dfb92dfcd2df5b1,0x5b4b775b2b5b5bad,0x60e3b0e5bbd2df5b,0x5b5b1e781818863b,0x616775b2b2b5b1e7,0xc92df1c92df0e11e,0x2dfcd2df880e1018,0x7871e2df80e2df04,0x11e6165b2b2b5b87,0x80e2b0e13182b10b,0x2b2b5b877871e2df,0x13b5b3b763b65b5b,0xdf6e2df5b8878818,0xe75b5b3e2df5b321,0x1e79e19e61e175b2,0x2b6161e75b2b2b5b,0x15b0e131102e6c0f,0x2bed2df2bad2df5b,0xe2df2b0e8742df2b,0xb162b67b11787874,0xe5b2b5bbd2df8b12,0x2b72b74b2b3e2df0,0xb110b13314a4a2b,0x2b2b8b2b15513773,0xf4b62b2bacf7e2df,0x15b13300336aeb3d,0xdf638335b5b1e03,0x105b90b50b12b1a5,0x15b1311360600160,0x31ba1df6117074e0,0x1be2df15b00b50b1,0x5b9e2df0bae2df0b,0x6ca1df0b7b60b60b,0x10b130be2df17b5b,0x5b9e2df0bae2df0b,0x5b0b5b0b4b770e0b,0x1e79e19e61e10b0b,0x282821e75b0b8b0b,0xbbbbc30dfeb0e83b,0x855881b77ebc30df,0xe2df592df88ee2df,0x4b372dfce2df778f,0xb1243df1640dfa4,0x2df692df1a5b90b5,0x83b282827ce2df0f,0xb778b8be30df7c0e,0xf2df792df8899886,0x7421dfce2df88b82,0x644a6aa61100f167,0x8fe2dfa15b131104,0x88ba1f2df8b0f2df,0xe79e19e43e17a77a,0x46431e75b8b8b5b1,0x50b13316aa0e64a3,0xf66a6144137730b5,0x187b8b4f2df83f2d,0xe75e59e15e61e51e,0x1e77e59e19e41e11,0x29e11e61e21e61e1,0x31314a4a1e21e91e,0x4a4a1e0b25521551,0x115b355315513131,0x4343a3664b4b000b,0x3144131316a6aa66,0xf86f2df5b995b377,0x3550b0b1b1b87f2d,0xb550351530030b0,0xb2b334b7b4b0b00b,0xb0b5b775b373732,0x5b7b2b445b4a2b5b,0x140b4410b414142b,0xb277244316130b3,0x11a0ba10b10b5b99,0x7200b1e0310b1303,0xb4410b414140027,0x724466316130b314,0xb020b022b099027,0xb443b415b4141440,0x550e03161303145,0x14463b5b00442772,0x3145b443b415b414,0x20b550b65b36135b,0x8bb3b834f5b44277,0x4b3bbb3bc30df3e2,0x3df22783bc30df3b,0x472df2825522eb25,0x3df1a640df4b4a4a,0x8295b4c02df40b35,0xf3be30df2284c3b8,0xb8b3b4b1e23be30d,0xf299227cfaf22783,0x4ef2df4a4a82521d,0xb45b5b491b008245,0x35b0305b0e04b4,0x5b05b5b0e5045454,0x3b3b45b5b43b2b4b,0x5b35b5b3b3b183df,0x775b474743b2b35b,0xfa43b5b621df5b5b,0xf24412df42dc13ca,0x3df6b193df8d5b78,0xf9d1df502df07b38,0xf82df821df4b653d,0xb893dfb42df103df,0xd1df602df0583df1,0xaf902df653df75fa,0xf60483dfa4303df3,0xba0a3df9d5bbb1d,0xbd2885f4b3702df3,0x26f2a02df08f13a6,0x2df4b13fa2df7ba6,0x8b01b1a3dfb0f209,0xfa2a227bcaf192df,0xdf224b4b227b483d,0xe52df2f5f290fce2,0xb7b5b4b7b0b0b7b2,0xfabf4b0b303df0b0,0x62df4b0e0b5b103d,0xb6b60b60e0b5b0bc,0xb0b01eb80b0b66b0,0xe0b1e80b0b010b12,0xb80b672df090b80,0x53df6b1dfe83df0b,0xb1b3b1b75814b289,0x32df77b728853df1,0xdf0c83df1b993df4,0xf83af2b8018f8202,0xb66b0b6b60b60b29,0xb12b0b01eb80b0,0xb70e170b00880b0b,0x770b672df990b000,0x1b860e1b64b61b0b,0x5800800501810e01,0x4b8581e55b2b4b5b,0x1b007213b28a2a3b,0xb1b1b3b40e1b43b4,0x64b2e01b1ba83df3,0xb4b5b53b004b0050,0xb3b53b554b0e55b4,0x5128f2801b3a3df4,0x2df81b3babbbb522,0xb3b1b6b671ba0fee,0xb00202772df94b12,0x625252b6f982b6b3,0x972df99003df101b,0xb1b6b672882df292,0x20232b3f924b12b3,0x19290b8b3a4a3df0,0xf2921a0a40b482df,0x983df61b8072682d,0x1810e011b860e1b6,0xdf99003df0e580e0,0xb3b8703df5855982,0xb80b0b3b70b0b3b0,0xb0b229970b0e7880,0x7220030b3033b70,0x74b3b22b72df0b0e,0xb5b0e0722383033b,0xb7b1b23b21b6b555,0x2df3b1babb2c0df1,0x6b7903dfd82df2fe,0xb3b70b0b7b23b1b,0x5b0b70b0e780b80b,0x3df61b802962df22,0x10e011b860e1b6b8,0x99203df0e580e018,0x4a0ba40b40b754af,0xe0310b10313b70b0,0x2992200e302071,0xb420b20b4200b07,0x4420e7831313b70b,0x13b74a40b7729922,0xe780b0b30b130b3,0x3b0b3b7720022112,0xb007b5b4b7b0b0b,0x575ba03dfe7f4b0b,0xb0b770b0b950b791,0xf1ce0df30b7275b0,0xb03df85cf317b03d,0x40b0bf03df225927,0xe7831313b70b3b4a,0xf5b0b77255227720,0x330b05d2df133b12,0x42df0ba03df882df,0xa885b0b257c03df8,0x3b12f0e3ba12fa3b,0x77b22e783b12f73b,0x83df61b80777b7b7,0x810e011b860e1b6d,0xf99203df0e580e01,0x53df8113df58554a,0x953df31eb84a4a84,0x874b3e8a53df3813,0x48823322112780e1,0xa221bbb7b27b442a,0xe2df4b1b221b1ba2,0x5b557b21b27225fd,0x13b7420b240b425b,0xb24420700310b103,0xba40b40b705b990,0xb0b310b130b314a,0x2b226b3b5b0b2332,0x460b813df5b92723,0x2e10b11664a0b646,0x85b330b23321e10b,0xa40b40b142df0b0b,0x207310b130314a0b,0x60b0b705b220b233,0x940df940df60b60b,0x91000b10b100b0b5,0xb3b00770b990b191,0xb60b05b9720b0226,0xdf0b05b2b5900b17,0x11604a0b64646913,0x990b23321e102e10,0xb705b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_4:=[[w2,w4,w50,w0,w3,w1,w61],[w2,w4,w50,w0,w3,w1,w377],[w2,w4,w610,w0,w3,w1],[w2,w4,w611,w0,w3,w1],[w2,w4,w614,w0,w3,w1],[w2,w4,w337,w0,w3,w11,w1],[w2,w4,w337,w0,w3,w1],[w2,w4,w615,w0,w3,w1],[w2,w4,w60,w0,w104,w3,w1],[w2,w4,w60,w0,w8,w3,w1],[w2,w4,w60,w0,w8,w11,w1],[w2,w4,w60,w0,w3,w75,w1],[w2,w4,w60,w0,w3,w1,w10],[w2,w4,w60,w0,w3,w1,w378],[w2,w4,w617,w0,w3,w1],[w2,w4,w247,w0,w3,w11,w1],[w2,w4,w247,w0,w3,w1],[w2,w4,w338,w0,w3,w1],[w2,w4,w618,w0,w3,w1],[w2,w4,w619,w0,w8,w3,w1],[w2,w4,w620,w0,w3,w1],[w2,w4,w339,w0,w8,w3,w1],[w2,w4,w5,w31,w3,w1],[w2,w4,w5,w0,w67,w3,w1],[w2,w4,w5,w0,w47,w3],[w2,w4,w5,w0,w253,w3,w1],[w2,w4,w5,w0,w22,w3,w1],[w2,w4,w5,w0,w12,w3,w10],[w2,w4,w5,w0,w97,w1],[w2,w4,w5,w0,w35,w1],[w2,w4,w5,w0,w8,w3,w10],[w2,w4,w5,w0,w8,w3,w25],[w2,w4,w5,w0,w51,w1],[w2,w4,w5,w0,w3,w163,w1],[w2,w4,w5,w0,w3,w112,w1],[w2,w4,w5,w0,w3,w185,w1],[w2,w4,w5,w0,w3,w150,w1],[w2,w4,w5,w0,w3,w48],[w2,w4,w5,w0,w3,w130,w1],[w2,w4,w5,w0,w3,w89],[w2,w4,w5,w0,w3,w187,w1],[w2,w4,w5,w0,w3,w75],[w2,w4,w5,w0,w3,w75,w11],[w2,w4,w5,w0,w3,w11,w10],[w2,w4,w5,w0,w3,w65,w10],[w2,w4,w5,w0,w3,w65,w25],[w2,w4,w5,w0,w3,w215,w1],[w2,w4,w5,w0,w3,w61],[w2,w4,w5,w0,w3,w113],[w2,w4,w5,w0,w3,w62],[w2,w4,w5,w0,w3,w114],[w2,w4,w5,w0,w3,w115],[w2,w4,w5,w0,w3,w269],[w2,w4,w5,w0,w3,w164],[w2,w4,w5,w0,w3,w91],[w2,w4,w5,w59,w3,w1],[w2,w4,w5,w78,w3,w1],[w2,w4,w5,w102,w3,w1],[w2,w4,w5,w183,w3,w1],[w2,w4,w5,w128,w3,w1],[w2,w4,w5,w12,w7,w3,w1],[w2,w4,w5,w111,w3,w1],[w2,w4,w5,w7,w3,w11,w1],[w2,w4,w5,w7,w3,w65,w1],[w2,w4,w5,w3,w85,w1],[w2,w4,w622,w0,w3,w1],[w2,w4,w248,w0,w3,w11,w1],[w2,w4,w248,w0,w3,w1],[w2,w4,w249,w0,w3,w1],[w2,w4,w58,w0,w145,w3,w1],[w2,w4,w58,w0,w664,w3,w1],[w2,w4,w58,w0,w40,w3,w1],[w2,w4,w58,w0,w3,w11,w1],[w2,w4,w58,w0,w3,w52,w1],[w2,w4,w58,w0,w3,w1],[w2,w4,w623,w0,w3,w1],[w2,w4,w625,w0,w3,w1],[w2,w4,w31,w0,w8,w3,w1],[w2,w4,w31,w0,w3,w1],[w2,w4,w31,w59,w3,w1],[w2,w4,w31,w8,w3,w1],[w2,w4,w31,w3,w1],[w2,w4,w31,w3,w10],[w2,w4,w340,w0,w3,w1],[w2,w4,w340,w3,w1],[w2,w4,w626,w0,w3,w1],[w2,w4,w627,w0,w3,w1],[w2,w4,w628,w0,w3,w1],[w2,w4,w341,w0,w3,w1],[w2,w4,w341,w3,w1],[w2,w4,w629,w0,w3,w1],[w2,w4,w143,w0,w8,w3,w1],[w2,w4,w143,w0,w3,w11,w1],[w2,w4,w144,w0,w3,w1],[w2,w4,w342,w0,w3,w1],[w2,w4,w342,w3,w1],[w2,w4,w630,w0,w3,w1],[w2,w4,w0,w59,w8,w3,w1],[w2,w4,w0,w634,w3,w1],[w2,w4,w0,w636,w3,w1],[w2,w4,w0,w250,w3,w11,w1],[w2,w4,w0,w250,w3,w1],[w2,w4,w0,w251,w3,w1],[w2,w4,w0,w67,w3,w1],[w2,w4,w0,w78,w8,w3,w1],[w2,w4,w0,w78,w3,w89,w1],[w2,w4,w0,w78,w3,w1,w61],[w2,w4,w0,w344,w8,w3,w1],[w2,w4,w0,w71,w3,w11,w1],[w2,w4,w0,w71,w3,w1],[w2,w4,w0,w641,w3,w1],[w2,w4,w0,w642,w3,w1],[w2,w4,w0,w102,w8,w3,w1],[w2,w4,w0,w643,w3,w1],[w2,w4,w0,w645,w47,w3],[w2,w4,w0,w347,w3,w1],[w2,w4,w0,w647,w3,w1],[w2,w4,w0,w648,w3,w1],[w2,w4,w0,w47,w8,w3],[w2,w4,w0,w47,w3],[w2,w4,w0,w47,w3,w1],[w2,w4,w0,w47,w3,w62],[w2,w4,w0,w183,w8,w3,w1],[w2,w4,w0,w348,w3],[w2,w4,w0,w348,w3,w1],[w2,w4,w0,w349,w1],[w2,w4,w0,w652,w3,w1],[w2,w4,w0,w128,w8,w3,w1],[w2,w4,w0,w655,w3,w1],[w2,w4,w0,w656,w3,w1],[w2,w4,w0,w353,w39,w3],[w2,w4,w0,w207,w3,w1],[w2,w4,w0,w22,w37,w3,w1],[w2,w4,w0,w22,w3,w1,w91],[w2,w4,w0,w39,w8,w3],[w2,w4,w0,w662,w3,w1],[w2,w4,w0,w12,w15,w3,w1],[w2,w4,w0,w40,w74,w3,w1],[w2,w4,w0,w356,w3],[w2,w4,w0,w356,w3,w1],[w2,w4,w0,w358,w3],[w2,w4,w0,w358,w3,w1],[w2,w4,w0,w97,w1],[w2,w4,w0,w35,w73,w1],[w2,w4,w0,w35,w11,w1],[w2,w4,w0,w35,w1],[w2,w4,w0,w257,w3,w1],[w2,w4,w0,w667,w1],[w2,w4,w0,w184,w3,w1],[w2,w4,w0,w98,w3,w1],[w2,w4,w0,w259,w3,w1],[w2,w4,w0,w671,w3,w1],[w2,w4,w0,w361,w3,w1],[w2,w4,w0,w111,w3,w1,w164],[w2,w4,w0,w261,w3,w11,w1],[w2,w4,w0,w15,w3,w65,w1],[w2,w4,w0,w7,w8,w11,w1],[w2,w4,w0,w7,w3,w48,w1],[w2,w4,w0,w7,w3,w75,w1],[w2,w4,w0,w676,w1],[w2,w4,w0,w678,w3],[w2,w4,w0,w8,w211,w3,w1],[w2,w4,w0,w8,w212,w3,w1],[w2,w4,w0,w8,w3,w264,w1],[w2,w4,w0,w8,w3,w266,w1],[w2,w4,w0,w8,w3,w703,w1],[w2,w4,w0,w8,w3,w706,w1],[w2,w4,w0,w8,w3,w716,w1],[w2,w4,w0,w8,w3,w62],[w2,w4,w0,w8,w3,w114],[w2,w4,w0,w8,w213,w1],[w2,w4,w0,w8,w130,w1],[w2,w4,w0,w8,w186,w1],[w2,w4,w0,w8,w11,w131,w1],[w2,w4,w0,w8,w11,w85,w1],[w2,w4,w0,w8,w85,w1,w76],[w2,w4,w0,w8,w65,w1],[w2,w4,w0,w365,w3,w62],[w2,w4,w0,w74,w3,w112,w1],[w2,w4,w0,w74,w11,w1],[w2,w4,w0,w683,w1],[w2,w4,w0,w51,w371,w1],[w2,w4,w0,w51,w11,w1],[w2,w4,w0,w51,w1],[w2,w4,w0,w211,w3,w1],[w2,w4,w0,w685,w1],[w2,w4,w0,w686,w1],[w2,w4,w0,w148,w11,w1],[w2,w4,w0,w212,w3,w1],[w2,w4,w0,w687,w1],[w2,w4,w0,w3,w149,w1],[w2,w4,w0,w3,w690,w1],[w2,w4,w0,w3,w693,w1],[w2,w4,w0,w3,w264,w1],[w2,w4,w0,w3,w48,w721,w1],[w2,w4,w0,w3,w48,w1],[w2,w4,w0,w3,w48,w1,w113],[w2,w4,w0,w3,w48,w1,w10],[w2,w4,w0,w3,w48,w1,w25],[w2,w4,w0,w3,w366,w1],[w2,w4,w0,w3,w368,w1],[w2,w4,w0,w3,w696,w1],[w2,w4,w0,w3,w697,w1],[w2,w4,w0,w3,w266,w1],[w2,w4,w0,w3,w89,w1],[w2,w4,w0,w3,w698,w1],[w2,w4,w0,w3,w699,w1],[w2,w4,w0,w3,w700,w1],[w2,w4,w0,w3,w370,w1],[w2,w4,w0,w3,w187,w1,w25],[w2,w4,w0,w3,w705,w1],[w2,w4,w0,w3,w75,w723,w1],[w2,w4,w0,w3,w75,w727,w1],[w2,w4,w0,w3,w214,w11,w1],[w2,w4,w0,w3,w214,w1],[w2,w4,w0,w3,w188,w131,w1],[w2,w4,w0,w3,w188,w85,w1],[w2,w4,w0,w3,w267,w1],[w2,w4,w0,w3,w372,w11,w1],[w2,w4,w0,w3,w372,w1],[w2,w4,w0,w3,w711,w1],[w2,w4,w0,w3,w714,w1],[w2,w4,w0,w3,w715,w1],[w2,w4,w0,w3,w720],[w2,w4,w0,w3,w722],[w2,w4,w0,w3,w189,w1],[w2,w4,w0,w3,w725,w1],[w2,w4,w0,w3,w373,w1],[w2,w4,w0,w3,w85,w1,w76],[w2,w4,w0,w3,w65,w1,w25],[w2,w4,w0,w3,w52,w1,w91],[w2,w4,w0,w3,w374],[w2,w4,w0,w3,w374,w1],[w2,w4,w0,w3,w375],[w2,w4,w0,w3,w375,w1],[w2,w4,w0,w3,w730],[w2,w4,w0,w3,w731],[w2,w4,w0,w3,w732],[w2,w4,w0,w3,w733],[w2,w4,w0,w3,w734],[w2,w4,w0,w3,w62],[w2,w4,w0,w688,w1],[w2,w4,w0,w689,w1],[w2,w4,w0,w48,w11,w1],[w2,w4,w631,w3,w1],[w2,w4,w632,w3,w1],[w2,w4,w633,w3,w1],[w2,w4,w59,w8,w3,w1],[w2,w4,w59,w3,w1],[w2,w4,w47,w7,w3],[w2,w575,w0,w3,w1],[w2,w577,w0,w3,w1],[w2,w578,w0,w3,w1],[w2,w321,w5,w0,w3,w1],[w2,w321,w0,w3,w1],[w2,w101,w6,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_4 : LevelN true s16_T 6 s16_d_6_4 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 4997 [0xf52df912b61bf6b6,0xdf000ba13df0950b,0xb5b90b8b2b6b6a3,0xb27725e166464601,0x20b425b0b775b550,0x130b31a70b0b420b,0x21120e7a0e0ba30b,0xb240b42775b990b,0x8310b130b313b742,0x771b220b2442770b,0x40ba6f726aa40b4b,0xb130b314a0ba40b,0xe45b0b27720b0b31,0x6130b3140b0e40b2,0xe65b990b27724431,0x20b1b282b271b130,0x3df3b6b20b1b5b97,0x4721df7b6b6b28b6,0x5b6b591b0b6c63df,0xdf330b1341b60b1b,0x6b5a3df7d13dfd52,0x31313e45b90b8b2b,0xb775b550b277244,0x54093df45572a45b,0x55431314b0e1b41b,0xb1b1b5b440b27724,0x1140b0e40b2e47b7,0xb27721e10b2e10b,0x40b242df0b775b99,0x30312b5b4a0ba40b,0x211200b3e0310b1,0x40b40b0b0210221e,0x8310b130b314a0ba,0x77022021120e780b,0xb60b60b0b020b022,0xb0196b0b0b66b0b6,0x2e00b0b5010b12b0,0x9900022df0b80b,0x1dfbafda1dfc93df,0xdfff2df10c53df5e,0x1b65b61b59095401,0x15b10e011b1b60e,0x885b0e55b05b0e05,0xb0bad93df55b554b,0xb951ab0ab6e1dfaa,0x1b1b41b40b59f8f4,0xb95b6b440b6163df,0x6f0ab61b1b6b5afc,0xa3df4be33dfa01b5,0x30302b1e4ba4baa,0xe04b0e037e1df4b,0xb0e024b4b202b02b,0xf4b1ba4b2b02b004,0xe1b4b1ba1baba3d,0x538e1df4b03030,0x284b252b02b0e04b,0xdf4b2b52b554b0e5,0x2df804b02b87bca3,0xda3df53f821df0d4,0x252df443df5ae1df,0xa4baea3df4b6ba0b,0xe1df4b0303094b4b,0xb0e0284b2091e03b,0x2b12b6b64b909004,0x6b3b0702322df75b,0x60b5722422df782b,0x62b772522df7101b,0x70bd53df1e63df2c,0xb3b0b3b0732622df,0x80b0b1b1b4b7b0b0,0xf7f4b0b523df80b,0x5571750b0e70e0b0,0xb70b2b83a3b50b5b,0x5b65b60bd22df170,0x2b2b15b15b11b1b6,0x5b550e15772b5b00,0xf770bab1aaba455b,0xb691b45b45b4032d,0xb00892dfc6f65b65,0x55b5b550e45776b5,0xab61bbb90e4761b4,0x50df0123df00f2df,0xb103df04be53df81,0xf63df4b2c4652df0,0xdf66b2b95a6f77b6,0xb1991b91b66b6293,0xbfb1df0e2b193f12,0x642df7799002b4b2,0xb0b3b0b3b9959959,0xb2b80b80b0b91b0,0x1b1b05590b779900,0x191b60e1b6393df6,0x90e0501fd1df10e0,0x1e5122df88003df5,0xb30391b0b00b0b59,0x222df0b09551e030,0x46b4493df4055900,0x12b10e91b6be40df,0x2beaf0e2b10e1df,0x49959959942df990,0xb2b4b2b91b44b44b,0x4b995594b2299002,0x2b2b14b12b191b4b,0xb99599594b229900,0xb2b0b0b91b0b0,0xf61b1b05590b2299,0xe0191b60e1b6593d,0xf590e05011e1df10,0x591e5722df88203d,0xb1b61b6693df61b0,0x8b0e0512e1df1011,0x1b3b5b1b593e5775,0xe57755b0e055b01b,0x535b3030e1b5b90,0x93df493e55b05b0e,0x10af1011b1b41b47,0x8b0140df0e0dc005,0xe1b6a2df3c594e5,0xe1b4b1b5ab89f06,0x4b0e04b00514b101,0x61b4c593e52254b0,0x87f082bc6fabe1f0,0xb01b5b303dfe53df,0x40b91e55b220e055,0xb103196b4a0ba40b,0x2772091e02b00310,0xa4090e00b500e305,0x132df0ba6f440b72,0x310b0b4a0ba0b40b,0x54452772990b2b31,0x30b130b314a40b99,0x51152002990e0b2b,0xb9923dfa40b0e299,0xb72a49923df6b40,0x5232df0b2332df44,0xb2b31314a40b0e2,0xb40b992257753e2,0x10b103100b4a0ba4,0x452772091e02b003,0x14a0ba40b40b9054,0x772091e0310b1303,0xb86b3b900b053352,0x900b00b92720b022,0x60064a0b64646a3f,0x27724e12b03e1011,0x10090900b00b5335,0x1011600661b6b2e6,0x81100e101e12b03e,0xdf0909080850051e,0x6b6b866b66b6bb93,0xdf0b8988010182b9,0xa3f9712df800be23,0x66b1e61e181e9899,0x980b80bae12b116e,0xb1e60e10111e9009,0x1105e10113e02e66,0xe11e646467e01e80,0xe11e91e259951e27,0x1e29e11e61e21e61,0x4a0ba0b40b1e21e9,0xba30b130b310b0b,0xb9951152772990e,0xb130b314a0ba40b4,0x4452772990b2b310,0xe2446631313e4995,0xe40b2e4992259951,0xb0b3e10b1146b0b2,0xb80b599527722e12,0x6e46b1e41e11e980,0x5e980b80b8e12b11,0x30b314a0ba40b40b,0x52772990b2b310b1,0x40b020b025b99511,0xb0440b7231f2dfaa,0x130b314a0ba40b40,0x2252772770b8310b,0xe64a0b6464699775,0x22e12b0b3e10b111,0x1e11e91e75995277,0x78e12b116e66b1e6,0xe40b2e41e71e91e,0x4466316130b3140b,0x3df997759952772,0x72206f525e21df52,0x312b2b4a4ba44b4a,0x5225277299272731,0x3031051b1b4a4a99,0x77255353500315b1,0xb726a1ba42b5b552,0x40baa0df5ba6f440,0x130311b1b4a1ba5b,0x277255454500315b,0xb130311b1b4a4a55,0x5277255151500315,0xdf063df4a4adcdc5,0xb4b34b13baf310c1,0xfa01df603df19194,0x15233841df32ff2d,0x1df5461df133df51,0x223df8b5722b52f2,0xb161b2b5b52b50b7,0xdf75723df323df12,0x31df5059502f9033,0x726a1ba47222b320,0xa05f5b2e22df445b,0x315b130311b1b4a4,0x42421b1b5e23e500,0x42545431313b0e1b,0x134b314a4a299224,0x131df59e25757318,0x1ba5b40b00722952,0x5b1031050e1b4b4a,0x7255454505b0e031,0x1884b861b61b5527,0x55b0e85b018105b0,0x6465b1e85b885e5f,0xb115b2e15b11664,0x881123328b5b30b3,0x4b0314b10314a4a,0xa4a1221233200303,0xe03181031051b1b4,0x8552772553535080,0x185b884b861b61b8,0x5e5f55b8808105b0,0x185b5b7781781718,0x54e105e15e61e51e,0x1e11e646461e85e,0x21e535350e1003e1,0xe15e6101e811277,0xe1000e101e10115,0x528b31e8111e85e5,0x1e61e51e181931df,0x5e21e54e103e11e2,0x1003e10111e64646,0x1e01e2111e25e50e,0x3e21e51ea3e21e5,0xb1e21e51e20e0f1e,0xb13031aa40ea5b40,0x77255151505b0035,0x22b31df523b10552,0xe1b4b4a1ba5b40b7,0x7725545450031310,0xb4b4a4ba4b40b552,0x24b2c4b494931314,0x7b4b4b5445274b72,0xb41b5b1b45b41b3b,0x3b3be93df3b3b5b5,0x4b5b5b065b605b06,0xb3b0e5b5c8f55b3b,0xb445b3e465b5b3b5,0x6316135b3145b443,0x277244f5b50b50b6,0xb8cbbbbf3f5b3b44,0x21348eb383841b41,0x7b4941b94b41b41b,0x5b1b45b41b5b5b3b,0x3b3b8a3df3b3b41b,0xf55b3b4b06065b5b,0x775b475b4745b5c8,0xb23b6b3b6b3b5b5b,0x231316b1e3b42426,0x473b7443b2442525,0xb7a2df7bcb7b3b3b,0x1b363f37bab41b41,0x3dfa43be33df0134,0xd31df24e31df42fa,0x61e01e542de494b,0x1e422e45e21e51e2,0xe25e51e031613031,0x3e19e41e11e2441,0x10115e41e85e54e1,0x1127725e50e1003e,0x31ea3e21e01e31e8,0x21e01e232b2e325e,0x2a2a221ba1b2ea1e,0xba3a3a224baeba0e,0x71df2a25851b1b2e,0x22a1baa4b2b2b4bf,0x8a3a3a224ba22a2a,0xb84b7b2a25851b72,0xe31ea3e21e51e382,0xe21e51e232b2e325,0xb8ca2df84a4a82b1,0xb6cf1e82b3131812,0x3787330e2b171782,0x3e21e51e32b82332,0x21e51e232b9e31ea,0x31551b84a4a801e,0x803f0df80e030b13,0x95b3151330e51212,0x1314aa64646315b9,0xb002e131131e131e,0xe682b5b995b4e302,0x1a66a664a34643a2,0x1b14146a6a3613a3,0xdf5b995b37a733a8,0x1b4a1ba45b4a8143,0x505b0035b130311b,0x44b4a55277255151,0x4b34b134b314a4ba,0x7334bc5f4b19191e,0x21014b4b5115374b,0x225954b94b254b4b,0x2b5b2b445b720ea4,0xc3134b74b323f34b,0xdf061df235f6b3b4,0x3df58135f0df7143,0xbf5b306f35b74b52,0xdf35b74bc6f6137,0xe32e429e46b5b33c,0x1e21e51e2362e325,0xe52e365e34ade434,0x14b75b83b5b3b5b5,0x7927379812952729,0xb861b61b82b14721,0xd8f5003df8801016,0x1df2b6b6b7798995,0xf1e90b0b2b2b331c,0x3b75b3b79979571d,0x3b7220e75b5570e8,0x2e72b0b0b223382b,0x75bad5b22333b779,0xb2f2df3b6b4c220e,0x71df5bf5f23b6b76,0xb88783b5b3b779e,0x221e75b5b443df0b,0x1016b861b61b82b7,0x3df5d8f5003df880,0xb4c95981e9899870,0x4b0e2a226bfa3df6,0xb20b0bf5f28b8b4b,0xea1e91e25ea99726,0x1e21e91e21e91e21,0x3a4ba0e2a22abbaa,0x7c0c13df011df23a,0xabbaa8994b3b2a20,0xdf23a3a4ba0e2a22,0xb72a2080d13df111,0x1e91e21e01e38994,0xa82b1e21e01e29e3,0xb31318182b6b84a4,0xb50b99886d2df885,0x3992112319133950,0xe29e31e91e21e01e,0x1e29e3de41e21e01,0x2a220e1bbb1e21e0,0xb255728b8b4b1b0e,0x1316b6b4a4a99721,0x227729927272b2b3,0xe91e21e51e399255,0x3b71e21e51e29e31,0x883131785b3b4a4a,0x35b237322b5b5252,0x17842423b1e75b77,0x3b2e742425252313,0x1252523131784a4a,0x4a7c88553df1e712,0x121232323131884a,0x84b3b7b780e18788,0xb4a4a3b787174b83,0xb5252883131785b3,0x3b7b722e752520b0,0xb25b58874b314b,0x131004a4ada2df88,0x5353030032321e03,0x1004a4a1b1b71170,0x752520e525255313,0xb313142423b7722,0x14a4a1e7424250b5,0x1e7323220b20b313,0x131312c1df2b4a4a,0x6733732322b2b212,0x5b50b50b3e166464,0xe14646117732322b,0x182b4e3005050e05,0x51513131004a4a1e,0x64619913232002b0,0xb0b50b50b3e1664,0xea4242a711770202,0xdf50b50baa313170,0xdf4a1e712125bc43,0x21b7755e43df9c43,0x20b8831311b1b424,0x6b1e742421b1b20b,0xb5b55b64174b6364,0x13149499724a6b40,0xb40bc01df803df3,0x3846b4c455472724,0x4546b57b46b13482,0xa64343a366a6a2e6,0x50b8903df6631316,0x7373a36b123df50b,0xb1b5724a411486ba,0xb1b5454313145451,0x631314e499472721,0xe72720b0b50b50b6,0xb5b50b50b3e15e40,0xb5b4a4a110e72728,0x2002020e03131003,0x1e71e01e30077121,0x3de41e75e0be31ea,0x1b1b4a4a1e75e09e,0x7272552525003131,0x59e231314a4a550e,0x31311b1b4a4a577,0x2257272552520e50,0x43df95754b7254b5,0x94b2277254b574b4,0xe15e61e51e15954b,0xe11e646461e75e59,0x5de4112e72725e55,0x315e41e75e55e01e,0x442e72725e51e031,0x59e15e61e50e1011,0xe91e71e01e31e75e,0xe11e75e06e301e31,0xde41e95e59e19e41,0x21e51e21e01e21e5,0xe11e61e21e51e11e,0xe10111e21e51e29,0x31e95e59e15e61e5,0x301e31e91e71e01e,0xe71e51e31e75e06e,0xb881e75e59e31ea1,0x3b4b73b3ba4ba7b3,0x754f7bf5f288781e,0xe15e61e50e10113e,0x9e19e41e11e75e59,0x61e21e51e11e95e5,0x2b1e21e51e29e11e,0x8801016b861b61b8,0x13df5831df5203df,0x50e101181e989981,0x111e95e59e15e61e,0x111e61e51e60e10,0x1e81e50e101152e1,0x31e91e21e01e33e5,0xe51e31e21e01e29e,0x1e75e59e31ea1e71,0x3b0b1e75e09e3de4,0x302b5b0ba0ba3b0b,0x70b00b3e0310b030,0x71e01e300b1e04b7,0xba1e75e0be31ea1e,0x30303b73ba4ba0e3,0x2b2b5b0e07003880,0x7005b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_5:=[[w2,w101,w41,w0,w3,w1],[w2,w101,w5,w0,w3,w1],[w2,w101,w0,w8,w3,w1],[w2,w101,w0,w3,w1],[w2,w585,w0,w3,w1],[w2,w326,w5,w0,w3,w1],[w2,w326,w0,w3,w1],[w2,w243,w0,w3,w1,w10],[w2,w19,w0,w3,w1,w10],[w2,w46,w0,w3,w62],[w2,w46,w59,w3,w1],[w2,w120,w0,w3,w1],[w2,w29,w0,w15,w3,w1],[w2,w6,w0,w37,w3,w1,w80],[w2,w6,w0,w37,w11,w1],[w2,w6,w0,w15,w3,w1],[w2,w50,w0,w7,w3,w1],[w2,w60,w0,w104,w3,w11,w1],[w2,w60,w0,w104,w3,w1],[w2,w5,w0,w97,w15,w1],[w2,w5,w0,w260,w3,w1],[w2,w5,w0,w37,w3,w1],[w2,w5,w0,w15,w3,w11,w1],[w2,w5,w0,w15,w3,w1],[w2,w5,w7,w3,w10],[w2,w31,w0,w7,w3,w1],[w2,w31,w7,w3,w1],[w2,w142,w0,w210,w3,w1],[w2,w144,w0,w262,w3,w1],[w2,w0,w71,w362,w3,w1],[w2,w0,w252,w3,w1,w10],[w2,w0,w47,w3,w1,w10],[w2,w0,w47,w3,w10],[w2,w0,w22,w37,w3,w1],[w2,w0,w39,w129,w3],[w2,w0,w39,w129,w3,w1],[w2,w0,w12,w15,w3,w1],[w2,w0,w97,w15,w3,w1],[w2,w0,w97,w15,w1],[w2,w0,w35,w37,w1],[w2,w0,w35,w3,w1,w10],[w2,w0,w35,w1,w10],[w2,w0,w98,w7,w3,w1],[w2,w0,w260,w3,w1],[w2,w0,w37,w3,w11,w1],[w2,w0,w37,w3,w1],[w2,w0,w104,w3,w11,w1],[w2,w0,w104,w3,w1],[w2,w0,w15,w8,w3,w1],[w2,w0,w15,w3,w11,w1],[w2,w0,w15,w3,w65,w1],[w2,w0,w15,w3,w1],[w2,w0,w210,w3,w1],[w2,w0,w262,w3,w1],[w2,w0,w7,w3,w163,w1],[w2,w0,w7,w3,w130,w1],[w2,w0,w362,w3,w1],[w2,w0,w129,w3,w1],[w530,w4,w0,w3,w1],[w531,w4,w0,w3,w1],[w532,w4,w0,w3,w1],[w533,w4,w0,w3,w1],[w534,w4,w0,w3,w1],[w110,w4,w5,w0,w3,w1],[w110,w4,w58,w0,w3,w1],[w110,w4,w0,w145,w3,w1],[w110,w4,w0,w8,w1],[w110,w4,w0,w3,w1],[w536,w4,w0,w3,w1],[w119,w4,w5,w0,w3,w1],[w119,w4,w0,w3,w1],[w66,w4,w0,w3,w11,w1],[w541,w4,w0,w3,w1],[w551,w4,w0,w3,w1],[w313,w4,w5,w0,w3,w1],[w313,w4,w0,w3,w1],[w88,w4,w138,w0,w3,w1],[w88,w4,w6,w0,w3,w1],[w88,w4,w5,w0,w3,w1],[w88,w4,w0,w8,w3,w1],[w88,w4,w0,w3,w1],[w88,w0,w7,w3,w1],[w317,w4,w6,w0,w22,w3,w1],[w21,w19,w0,w3,w1,w10],[w4,w139,w19,w0,w3,w1],[w4,w592,w0,w3,w1],[w4,w242,w5,w0,w3,w1],[w4,w242,w0,w3,w1],[w4,w205,w19,w0,w3,w1],[w4,w331,w0,w3,w1],[w4,w19,w6,w0,w1],[w4,w19,w5,w0,w3,w1],[w4,w19,w0,w111,w3,w1],[w4,w19,w0,w7,w3,w1],[w4,w19,w0,w8,w1],[w4,w19,w0,w3,w1],[w4,w19,w0,w3,w1,w164],[w4,w19,w0,w3,w1,w10],[w4,w19,w0,w3,w1,w25],[w4,w245,w0,w3,w1],[w4,w140,w0,w3,w11,w1],[w4,w46,w6,w0,w11,w1],[w4,w46,w5,w0,w12,w3,w1],[w4,w46,w5,w0,w3,w11,w1],[w4,w46,w0,w8,w11,w1],[w4,w29,w0,w12,w3,w1],[w4,w6,w0,w22,w7,w3,w1],[w4,w6,w0,w22,w3,w1,w10],[w4,w6,w0,w22,w3,w1,w25],[w4,w6,w0,w22,w11,w1],[w4,w6,w0,w22,w52,w1],[w4,w6,w0,w12,w3,w1],[w4,w6,w0,w40,w11,w1],[w4,w50,w0,w162,w3,w1],[w4,w60,w0,w22,w3,w1],[w4,w60,w0,w40,w3,w1],[w4,w5,w0,w121,w3,w1],[w4,w5,w0,w22,w3,w1],[w4,w5,w0,w39,w12,w3],[w4,w5,w0,w12,w40,w3,w1],[w4,w5,w0,w12,w15,w3,w1],[w4,w5,w0,w12,w7,w3,w1],[w4,w5,w0,w12,w680,w3,w1],[w4,w5,w0,w12,w3,w11,w1],[w4,w5,w0,w12,w3,w79,w1],[w4,w5,w0,w12,w3,w52,w1],[w4,w5,w0,w12,w3,w215,w1],[w4,w5,w0,w12,w3,w1],[w4,w5,w0,w12,w3,w1,w10],[w4,w5,w0,w12,w3,w1,w25],[w4,w5,w0,w12,w3,w10],[w4,w5,w0,w12,w3,w25],[w4,w5,w0,w40,w3,w11,w1],[w4,w5,w0,w40,w3,w1,w80],[w4,w5,w12,w7,w3,w1],[w4,w5,w12,w3,w1,w25],[w4,w31,w0,w103,w3,w1],[w4,w31,w103,w3,w1],[w4,w142,w0,w12,w3,w1],[w4,w142,w0,w40,w3,w1],[w4,w144,w0,w255,w3,w1],[w4,w0,w254,w3,w11,w1],[w4,w0,w352,w3,w11,w1],[w4,w0,w207,w22,w3,w1],[w4,w0,w121,w3,w1],[w4,w0,w22,w37,w3,w1],[w4,w0,w22,w7,w3,w1],[w4,w0,w22,w3,w1],[w4,w0,w22,w3,w1,w10],[w4,w0,w22,w3,w1,w91],[w4,w0,w22,w3,w1,w25],[w4,w0,w208,w3,w1],[w4,w0,w162,w3,w1],[w4,w0,w39,w12,w3],[w4,w0,w39,w12,w3,w1],[w4,w0,w39,w3,w11],[w4,w0,w39,w3,w11,w1],[w4,w0,w39,w3,w1,w80],[w4,w0,w12,w15,w3,w1],[w4,w0,w12,w7,w3,w1],[w4,w0,w12,w8,w3,w1],[w4,w0,w12,w3,w1],[w4,w0,w12,w3,w1,w10],[w4,w0,w12,w3,w1,w25],[w4,w0,w103,w3,w1],[w4,w0,w255,w3,w1],[w4,w0,w40,w8,w11,w1],[w4,w0,w40,w3,w1,w115],[w4,w0,w35,w7,w73,w3,w1],[w4,w0,w35,w7,w73,w1],[w4,w0,w35,w73,w1],[w4,w0,w7,w73,w3,w1],[w4,w0,w73,w3,w1],[w19,w0,w3,w1,w10],[w46,w0,w7,w3,w11,w1],[w46,w0,w3,w11,w1,w10],[w5,w0,w12,w15,w3,w1],[w0,w22,w37,w3,w1],[w0,w12,w15,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_5 : LevelN true s16_T 6 s16_d_6_5 := levelStep_fast (nl := 896) (nx := s16_x_5) (decHints s16_P 4197 [0x838383b70e3ba3ba,0x75b005b07700e70e,0xba3b5b3ba775b5b7,0x85b030302b5b5ba5,0x1e04b775b05b3e03,0x3b75ba3ba2b5b05b,0xf05b887838385b3b,0x5b2e75b2b5b0231d,0xbe31ea1e71e01e37,0x1e29e3de41e75e0,0x4a0ba40b40b1e21e,0x1e0310b030302b5b,0xb1e04b0b3b0b00b,0x3b3b5b5e09e3de40,0x336a861a00f4b65b,0x1e033b335b5b3300,0x6a11363b38332b2b,0x6a6a6a6a6a6a6a,0x30df253df6a65b33,0x30dffaffaf353df8,0x1e61e02e13ba8aa8,0x182b82b02fe02e68,0x2fe02e681e61e00e,0xf6a1e03e382b82b0,0xe0be36a6a6aafb3d,0xf0b7b0b5b2b2b5b7,0xb4b7b0ba0ba4c3d,0x5b0b4b0b8802df0e,0xf22b26a8c941df4b,0xb221ebba2a22782d,0xdf2c40df282824b4,0xf0ba0f753df00d72,0xba0ba6c3df0b163d,0xe30e00b4b853df0,0x5b0b2b0b00800b,0x60b8c3df0b60e00b,0xb0110b2b332e160,0x680af3f66a60e00b,0xb660b05c3df0b606,0x2b0b00ba012e60b0,0xfb53df0b8c52df0b,0xc3df4b263dfaef0d,0x4b02b2b1e4ba4bac,0x1e04b0e07e1df02e,0x2b0e04b2b04b02b,0xba0badc3df0b7b0b,0xb0e30e00b2b5b0,0xb2e00b3e020b4b21,0xba0baec3df0b8c0,0xf00b0e30e00b2b4b,0xb2e020b821f1d,0x7b64bafc3df2e00b,0x632df0bf63df0b7b,0xa1d3df0b7b0b2b5b,0x100b00b2b5b0ba0b,0x2e00b3e04b0b4b0b,0x1e00eab1c3dfabab,0x3df02f1df4e01eab,0x822df43fe53df65,0x4d3df0b6ee0e42df,0x330b82e16000b60b,0xe00b00b00b00b11,0x6791dfab2c3df60b,0x62b62b686ab6002b,0xb0b812df0b80b0e1,0xb02b02b802b2b002,0xd3df0b6082b82b02,0x62b7b60b0b660b02,0xa0612df0b8c0b11e,0xb2b2b0b2b62b00b,0xe0ba0ba5d3df0b8c,0x2b00b2b000b80181,0x7ba2b2b0b2b0b80b,0x5b105b3e07b5b5ba,0x1e64b5b3e04b5b2b,0x80085b111e03300,0x62b65b661108008,0x85b2e14b5b1e0330,0x67b65b1e0110082b,0x4b885b00fe06864b,0x220bbbbb0b3e00e1,0x8c4b1e28cbbbbf3f,0x33f3f00b00b4bf3f,0xeb24b2b2b4b1e28,0x60bf7bac3df65b1e,0xbf7bbc3df64b3e0,0xe04b5b4b5b06ce06,0x65ba3d3df5b6a3,0xbf5b7b5b65b4b4b,0x4b5b4b5b1065e06,0x7bcb0b5b4b4b5b5e,0xbba2df7bcb7b0e0b,0x7b5b7b4b7bfc3df4,0x37b00b00b5b0bf0e,0xb4b7bf63df4b63f3,0x1df263df0a7ba007,0xe05ea9d3df4baad4,0xe35b2b2b5b0e34b5,0xa1e02e2b3309f4b0,0x1ea1e30ea6d3dfa,0xe2b309f31e01e31e,0x1e33e21e032b1e31,0x23231e01e31e21ea,0xbd3df4b632b1e31e,0x5b333e010331ea6a,0x381e31e2b34b335b,0xd3dfaa1e038071df,0xe2b1e37e03e34ea7,0xf632b33181df3e31,0xe103a6aad3df8d3d,0x32b2b1e31102b000,0x1e00e2b3b51df80e,0x1e21e31ea1e21e3,0xa220eabb1e27e31e,0xa200b00b824ba0e2,0xe082b84b82a23a3a,0x1e21e31ea1e21e31,0x6a6a6a61e27e31e0,0xea0600b8f3f6a1e,0xc63df8b63df6a363,0x6a6a6a1e31e062b6,0x2b82b7e35e01e36a,0xb00b4b7b5ba7ba8,0xb2b5b2b2b32b35b0,0x4b3eabb0e5b2b5b5,0xd01df853df4ba4ba,0x7baa3a30ea00b00b,0xf63dfa5b2b2b5b7b,0x1df4b00b00e0b4ba,0xb5b0b0b323f34bf4,0x35ea1e32e02b2b05,0x5b2b2b5b7e35e01e,0xe36a6a6a6a1e31e0,0xe31e01e2b7e35e01,0x82b7e35e01e35ea1,0xe2b0b0b113e682b,0x81188563df82b0e8,0x302b10e03066332b,0xe31e02b882b3310e,0xb5b7e35e01e35ea1,0x3df6a3e31e05b2b2,0x37e01e36a6a6aacd,0x1e5de45b2b2b5b9e,0x41e21e51e21e01e2,0x41e95e06e301e3de,0xe11e21e01e29e3de,0x2e21e91e29e19e41,0x1e21e61e21e6de49,0x4b6b44b44b1e21e9,0xb64b60e2b694b46b,0x4b23b3b2992b90e2,0xb6b46b46b994b1e9,0x21e93e20e2b62b66,0xb2b46b40e6b92992,0x91e2991e22b62b62,0x3b6b3b2b3b2b921e,0xe21e2b1e91e23b6b,0xde49221e91e21e91,0x21e91e21e61e21e6,0x5e06e301e3de492e,0xb4a0b7b40b40b1e7,0x473df0b273df67b5,0x3df0b173df0b60b6,0x5b0b4b770e0b5b07,0xe79e6de40b0b5b0b,0xb1e75b0b373df0b1,0xb221b1b66fb3df64,0x24281f4b3b21e423,0x7e19e41e1443b1e,0xe41e21e5251e20e1,0x40b1e21e01e29e3d,0x30302b5b4a0ba40b,0xb3b0b00b1e0360b0,0x9e3de400b1e04b0,0xaa4a4a5b3b3b5b5e,0x1e2b331e03302e3,0x4a0ba40b40b2b2b0,0x1e0360b030303b3b,0xe72df0b2b0b0e00b,0x4a0ba40b40b00b00,0x360b030302bab00b,0xb3b0b00b1e02b00,0xb4a4a00b2e0922df,0x3b2b3636c9f2b3b3,0x3b2b2e3b2b00b00b,0xe3b5e06e301e3de4,0x36a6a6a6a1e31e01,0xe2b7e31e02b2e030,0x3df23b0bfb26fb21,0xd92df1bb1611d657,0x4b68b8b14b14b1a1,0xe11e84b84b8b4b8,0xb3df61610d2b3df6,0xb8b4b2a820e4bb63,0xf3b973df4bb444b8,0xb1e29e4de13ba73d,0xf0bcb11e24b0b8b0,0xcb0b3c0b10b14b3d,0x5b4a0b7b40b40b5b,0xb5b0b4b0b80e0b7b,0x80b9e4de10b0b5b0,0x611e85b0b8b0b80b,0x44b64b4661610d4b,0x42a82292df4bbb4b,0xf4b3b4b44b443b0e,0xe15b3dfbe13b4b64,0x25b8b8b5b1e29e40,0xb8bb83e2bb83b81e,0x24bf0f88b3dfbb8b,0xb4b3bbb3b973df3e,0x72df2e28223b40f3,0xdf4ba14b91fbb4bf,0x4bbb4c4ca14b1ab3,0x2df44b40e4b9b3df,0xb42f4b4e02df4bd0,0xe4b2884b8224b8b4,0x23e12e4bbbe01df0,0x80e2114640e61bb1,0x8b4b28281e24b4b2,0xa1aa1a1e16824b8b,0x2abb4c8bb1146461,0x884ca8ba4b288aa2,0xb83e24c84c84c83b,0x73df4b20f8bb3df8,0xb4b1e23bb02df3ba,0x4b2431df1e23b8b3,0x100fbe18224b8b8b,0x8b8b4b281e29e40e,0x4b2e14b11282e24b,0x4b824640e60e100f,0xe281e24b8b8b4b8b,0x1a1a1a16160e1883,0x464640da6a1a2e1a,0x88bbbaabb8bbb8bb,0xa18b8b118a82a2a2,0xb0ebb48b4d73dfa1,0x828b28b8b0e4b8b4,0x21e61e48b8b88b82,0x29e40e6eb3df661e,0x2e24b8b8b4b23b1e,0x664b640e69b4b63b,0xb4b1e423b24b1b1b,0x183df4b3b4a4c4b3,0xe81b8bb1b8443b3b,0x2df212df0e3b8bb2,0x3b4b28223b1b1b31,0x6cb082dfcaf81b88,0xb0b4012df40bcb3c,0x12df4bb4c6aa50f5,0x8732df48caf4b4b1,0xf3b86b2e84c84c3b,0x28223b23b23bf02d,0xcaf3b3b183df4b3b,0xf0bcb60e86b531df,0xb583df0b60b6dc3d,0xe0b5b383df58f4b0,0x5b0b4b0bab1df7b0,0x7b5b4b7b0b0b5b0b,0xb2040dfa7f0df6bb,0xe82df2bb2a4b6bb3,0x2dfbb3b23b883df,0xebbb3b22582df1b4,0xf21b1b2a1b23b23b,0x223b4b221e1b182d,0x2df1b21b20b21bbb,0xb63b1b22282df2b6,0xdf0b60b6ec3df0bc,0xe41e0b3b4b0bc83,0xb0b1b0b7b1df3b0b,0xb4b0b0b3b0b5b0b4,0xbbb1bebbb1b0e3b0,0x9b1df1b3b3bbbbb1,0x2df483df1b1bac1b,0x2a1f1b1b3b1b1b38,0x661b1ba83df4b1b2,0xb1e60b2e68c3df0b,0x3df0b3b0b3b0ba60,0xb0b3b66062df0b6a,0x65c3df0b66442df0,0xf0b20b3b240b441e,0xb3b0b0e44b0b5a3d,0x1bac40b440e60b60,0xb1b0b1b40b0b6b0b,0x4c3df0b0a3df6440,0x3df0b893df0b60b6,0xa7b0b0e41e0b5b19,0xb5b0b5b0b20b3b2,0x6c3df0bbb67b5b0b,0xbbb0b993df0b60b6,0xbea1df0b0e41e0b4,0xb4b0b1b0b20b3b26,0x3df5bcb647f4b0b0,0x992dfdaf5b65b69c,0xf7b5b5b0c3df5bcb,0xb5b2e1bb1f5b681d,0xe1b5bdb5b1b4b5b3,0xb1b1b6ba6cb4b4b0,0xb3c0bee1df0b03f5,0x1df4b0b3c6a5bcb0,0xdfacb0b6cb1bcb05,0x1bc51df4b1b1b4f1,0xb012dfacb3c6cb1b,0xfc3df50f5b161df4,0xb832df440b3b7ba6,0xba3c6cb80f5b4b0,0xfe1dfcba32df0b3b,0xb2c60d3dff22df1b,0x680f5b4b832df3b7,0xc0b60b61d3df0bcb,0xba1b0e0b5bcb0b3,0xb5b0b1b0b4b0b3b,0xdfa5b3c6cb1b5b0b,0xd81df7b0b0e6b052,0x1b0f1dfcb271df4b,0x1df6cb61b0b952df,0xabcb1c3dfcbab6ce,0xb5b5b4b4b781dfcb,0x2dfa22df383df1e6,0xcb7b1b6b6b1bcbf4,0xb1b0b0b0ecb1bdb,0x22df0b1b0e0bcb1b,0xb0b1b852df1b0bb,0x483df6b6bb1b7b1b,0xbf4b0b1b932df43b,0xc61b0b1b1b6b6cb8,0xb881df3c6de1df63,0xdf3cab8f0df3c0b0,0x3f1df1b1bab3c1c3,0x1b1bc22df583df3c,0xb6b6b1b3c3c1bdaf,0xb1b3c6b5b6b5b5b1,0x2df6b5b1b1b4b5b1,0xdf0b660b0b1b6ba5,0x4e62c3df0b3e64d3,0xba12df0b3b0ba60b,0x40df0b1e6cb0b6b0,0xdf0b6b0b512df0b0,0xfe62c3df1e6542,0x12df0b040df0b66b,0xf7e6542df0b6b0b9,0xb66040df6b6bb93d,0xb40b443e62d3df0,0xe41b0b6b0b3b0b3b,0x40e60b6440b6b0b0,0xb0b1b0b3b6b40b4,0xd3df0b3c6440b1b4,0xa3b1e0b3c0b60b65,0x4b0b4b0b3b0b3b0b,0x44663b3b0b4b0b3b,0xb4421b0e24421b22,0x1b0e40e63b2421b4,0xb4421b221b1b4b1b,0x4b666b43b6b41ba9,0xb1b0b6642e67c3df,0x1b3b244bc2f4b1b0,0x63b3b44b443b0e42,0xe21e41e61e21e41e,0x25e45b0b1a3df0b1,0xb573df0bbbbb0b1e,0xb2a5f2bb2e2bb8cb,0x4fb60b60b4b5dbb4,0x4fbb4b22bb1e241b,0x6bb0b0e60b0e64ba,0x46461b993df0e6bb,0xb4b23b3b1b1b221b,0x61e21e41e61b67f1,0x1b0b1b0b1e21e41e,0xe64b1e6bb1e25e4,0xb0b1b0bbbbb4b64b,0xb2464642a3dfbb61,0xbb0e63bbb3b23b2b,0xf4b1b0b1b0e0b4b6,0xb61b65e241b44b74,0x1b4fb0e1b0b4b0bb,0xe41e60b0b3b21b24,0xb4b1e21e41e61e21,0x663b2e25e41b37f1,0xe45e61e40e68c3df,0xb0bbb0b3b0b3b0b1,0xac3df3e61e3b5e4b,0xf1b5b1e61e4640e6,0x41b3b1b3b1e41bb1,0x3b1e43b5b3b5b41b,0xe642e63d3df5b664,0xb1f1b5b1b0b1b0b1,0xe43b5b3b5b41b1b,0x3b3b5b41b1b0e43b,0x4644e6bc3df3e65b,0x3df3b1bc1f1b4b1e,0xf3b1e41b3b3b1ba8,0xa81df2e41e3be93d,0x40e6cd3df4b641b4,0x1f1b4b3b4ba1b1e6,0xe44b4423b24b1bc,0x2e3b8a3df4b3b41b,0xb41e65b49bf4b1e4,0xb3b1b41b441b1ba1,0xbcbcb0b1b41b3b45,0xb0b7b981dfcb7b0,0xb3ccb5b4b68fcb4b,0xbcb41b47b60b60b5,0x3bcb3baa3df4bcba,0x60b0e61b665b4b3b,0x83df2e6cb6cb0b0e,0xb1b6646461b3c1bc,0x1b3b3b1b1bba3df4,0x4b5b6cb61b6b1b5b,0xb0b1b0b5bca3df3b,0x3b43b45b5bda3df1,0x3b5b5b3b5b3b5b3b,0x1e45e61e41e60e5b,0x1b0b1b0b1b0b1b0b,0x1e6cb5b3b3b5b7e4,0xb6bcb5b65b0e64b,0x464db6b0e61b0b1b,0x3df6b4b6bca3df46,0xb0e63b6b3b4b3bea,0x5b0b1b4b1b6bcb61,0xa3df41b47b2e1b0b,0x60b0b3b1b1b4b6bd,0x45e61e40e64d3df6,0xb6b0b3b0b3b0b3e,0x61e41e61e3b7e4cb,0xb0b3b0b3b0b1e45e,0x7c4c2e3b7e44b0b6,0x3be8f483df3b6b3b,0xa3df4b3b0e23b20e,0xe6a6b1e3b6b3b3b8,0xb40b0b6be40df4a2,0x3baa44a0e49a3df6,0xfaa3b7cfa6a443ba,0xf0ea7cf0ea1ba249,0x1b4ca0e1b4ca0c0d,0xb3df4c4caa3ba49f,0x1babba4ca4baeba0,0x3dfa4baebaeb3e2a,0xdf23b1e2a01feb7d,0xb4c1b4b1beb1bf83,0xeb4b081df2e2a221,0x6a6a66a6a0e64b4c,0x2a64461b4c1b1b0e,0x66a4ca4b23b3baa2,0xf661e21e41e64c4c,0x23b1e21e40e6bd3d,0x3b2e27e41b4c1b4b,0x4b6a64b6bb63b3df,0xa67b3df6b3df68b6,0xf888b3df4b392df6,0xb8b9b3df4b4bf01d,0x3df4bbbaabb4bfc8,0xcb3df4b36f84b8bb,0x614e60e1371df8aa,0xba0e60ea1b4c81b6,0xf1e686bb684c6a6,0xbb669ba0e64b6610,0x6aa86b6a1ba6bbb8,0x1df0ba7b0e0b1e6a,0xc5b0b4b0b4b0b6ee,0xb7b5b0b0b5b0b0b3,0xbb0bbb0b5bcb19f4,0xbbb0b1e2bb0bbb0b,0xe28cbbbb3c3df4b0,0xa5f1e24b2bf8c4b1,0xb0b1e24b13fbb4b2,0xb0bcb0bcb0b7b0bc,0xb7b5b0bcb0b4b0bc,0xb0d3df4b981df7bc,0xbf7b7b9c3df5b4b7,0x51dfcbcc3df4b5b0,0x5b3ccb5b4b351df2,0x5b4b4b5b]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ (s16_d_6_1 ++ s16_d_6_2)) ++ (s16_d_6_3 ++ (s16_d_6_4 ++ s16_d_6_5)))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append s16_l_6_0 (LevelN_append s16_l_6_1 s16_l_6_2)) (LevelN_append s16_l_6_3 (LevelN_append s16_l_6_4 s16_l_6_5)))
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1459 = s16_d_6.length := by decide +kernel
def s16_d_7_0:=[[w379,w2,w4,w0,w3,w1],[w380,w2,w4,w0,w3,w1],[w381,w2,w4,w0,w3,w1],[w382,w2,w4,w0,w3,w1],[w383,w2,w4,w0,w3,w1],[w384,w2,w4,w0,w3,w1],[w385,w2,w4,w0,w3,w1],[w386,w2,w4,w0,w3,w1],[w387,w2,w4,w0,w3,w1],[w388,w2,w4,w0,w3,w1],[w389,w2,w4,w0,w3,w1],[w30,w26,w2,w0,w3,w1],[w30,w44,w2,w4,w0,w3,w1],[w30,w18,w2,w4,w0,w3,w1],[w30,w90,w2,w0,w3,w1],[w30,w38,w2,w4,w0,w3],[w30,w38,w2,w0,w3,w1],[w30,w36,w2,w0,w3,w1],[w30,w2,w21,w0,w3,w1],[w30,w2,w96,w0,w3,w1],[w30,w2,w4,w6,w0,w3,w1],[w30,w2,w4,w5,w0,w3,w1],[w30,w2,w4,w31,w0,w3,w1],[w30,w2,w4,w31,w3,w1],[w30,w2,w4,w0,w59,w3,w1],[w30,w2,w4,w0,w8,w3,w1],[w30,w2,w4,w0,w3,w1],[w30,w2,w4,w0,w3,w10],[w30,w2,w4,w59,w3,w1],[w30,w2,w46,w0,w3,w1],[w30,w2,w0,w7,w3,w1],[w99,w2,w4,w0,w3,w1],[w390,w2,w4,w0,w3,w1],[w14,w9,w2,w4,w0,w3,w1],[w14,w20,w2,w4,w0,w3,w1],[w14,w23,w2,w4,w0,w3,w1],[w14,w26,w2,w4,w0,w3,w1],[w14,w44,w2,w4,w0,w3,w1],[w14,w18,w2,w4,w0,w3],[w14,w18,w2,w4,w0,w3,w1],[w14,w18,w2,w4,w3,w1],[w14,w38,w2,w4,w0,w3],[w14,w36,w2,w4,w0,w3,w1],[w14,w56,w2,w4,w0,w3,w1],[w14,w32,w2,w4,w0,w3,w1],[w14,w2,w54,w4,w0,w3,w1],[w14,w2,w21,w4,w0,w3,w1],[w14,w2,w4,w6,w0,w3,w1],[w14,w2,w4,w5,w0,w3,w1],[w14,w2,w4,w5,w3,w1],[w14,w2,w4,w0,w40,w3,w1],[w14,w2,w4,w0,w8,w3,w1],[w14,w2,w4,w0,w74,w3,w1],[w14,w2,w4,w0,w3,w112,w1],[w14,w2,w4,w0,w3,w11,w1],[w14,w2,w4,w0,w3,w52,w1],[w14,w2,w4,w0,w3,w1],[w14,w2,w4,w0,w3,w10],[w14,w2,w4,w0,w3,w25],[w68,w2,w4,w0,w40,w3],[w68,w2,w4,w0,w40,w3,w1],[w68,w2,w4,w0,w3],[w68,w2,w4,w0,w3,w1],[w153,w2,w4,w0,w3,w1],[w42,w9,w2,w4,w0,w3,w1],[w42,w20,w2,w4,w0,w3,w1],[w42,w23,w2,w4,w0,w3],[w42,w23,w2,w4,w0,w3,w1],[w42,w23,w2,w4,w0,w1],[w42,w26,w2,w4,w0,w3,w1],[w42,w18,w2,w4,w0,w3,w1],[w42,w36,w2,w4,w0,w3,w1],[w42,w56,w2,w4,w0,w3,w1],[w42,w306,w4,w0,w3,w1],[w42,w2,w54,w4,w0,w3,w1],[w42,w2,w4,w5,w0,w3,w1],[w42,w2,w4,w58,w0,w3,w1],[w42,w2,w4,w0,w145,w3,w1],[w42,w2,w4,w0,w40,w3,w1],[w42,w2,w4,w0,w8,w1],[w42,w2,w4,w0,w3,w11,w1],[w42,w2,w4,w0,w3,w52,w1],[w42,w2,w4,w0,w3,w1],[w42,w2,w4,w0,w3,w76],[w42,w110,w4,w0,w3,w1],[w69,w2,w4,w0,w3,w11,w1],[w69,w2,w4,w0,w3,w1],[w165,w2,w4,w0,w3,w1],[w166,w2,w4,w0,w3,w52,w1],[w166,w2,w4,w0,w3,w1],[w394,w2,w4,w0,w3,w1],[w395,w2,w4,w0,w3,w1],[w396,w2,w4,w0,w3,w1],[w397,w2,w4,w0,w3,w1],[w86,w2,w4,w0,w3,w1],[w398,w2,w4,w0,w3,w1],[w400,w2,w4,w0,w3,w1],[w272,w2,w4,w0,w3,w1],[w402,w2,w4,w0,w3,w1],[w9,w20,w2,w4,w0,w1],[w9,w23,w2,w4,w0,w1],[w9,w26,w2,w0,w3,w1],[w9,w44,w2,w4,w0,w3,w1],[w9,w18,w2,w4,w0,w3,w1],[w9,w24,w2,w4,w0,w3,w1],[w9,w90,w2,w4,w0,w1],[w9,w90,w2,w0,w3,w1],[w9,w38,w2,w4,w0,w3,w1],[w9,w2,w21,w0,w3,w1],[w9,w2,w4,w6,w0,w3,w1],[w9,w2,w4,w6,w0,w1],[w9,w2,w4,w50,w0,w3,w1],[w9,w2,w4,w5,w0,w3,w1],[w9,w2,w4,w0,w78,w3,w1],[w9,w2,w4,w0,w7,w3,w1],[w9,w2,w4,w0,w8,w3,w1],[w9,w2,w4,w0,w8,w1],[w9,w2,w4,w0,w3,w89,w1],[w9,w2,w4,w0,w3,w1],[w9,w2,w4,w0,w3,w1,w61],[w9,w2,w4,w0,w3,w1,w10],[w9,w2,w4,w0,w3,w1,w25],[w9,w2,w4,w0,w79,w1],[w9,w2,w0,w7,w3,w1],[w106,w2,w4,w0,w8,w3,w1],[w106,w2,w4,w0,w3,w1],[w122,w2,w4,w0,w3,w1],[w83,w2,w4,w5,w0,w3,w1],[w83,w2,w4,w0,w3,w1],[w20,w44,w2,w4,w0,w3,w1],[w20,w44,w2,w4,w0,w1],[w20,w44,w2,w4,w3,w1],[w20,w18,w2,w4,w0,w3,w1],[w20,w24,w2,w4,w0,w3,w1],[w20,w38,w2,w4,w0,w3,w1],[w20,w32,w2,w4,w0,w1],[w20,w2,w21,w4,w0,w1],[w20,w2,w4,w6,w0,w3,w1],[w20,w2,w4,w6,w3,w1],[w20,w2,w4,w5,w0,w3,w1],[w20,w2,w4,w0,w7,w3,w1],[w20,w2,w4,w0,w8,w3,w1],[w20,w2,w4,w0,w3,w48,w1],[w20,w2,w4,w0,w3,w1],[w20,w2,w4,w0,w3,w1,w113],[w20,w2,w4,w0,w3,w1,w10],[w20,w2,w4,w0,w3,w1,w25],[w20,w2,w4,w0,w11,w1],[w20,w2,w4,w0,w52,w1],[w16,w2,w4,w0,w8,w3,w1],[w16,w2,w4,w0,w3,w1],[w168,w2,w4,w0,w3,w1],[w57,w2,w4,w0,w7,w3,w1],[w57,w2,w4,w0,w7,w1],[w57,w2,w4,w0,w3,w1],[w57,w2,w4,w0,w1],[w23,w44,w2,w4,w0,w3,w1],[w23,w18,w2,w4,w0,w3,w1],[w23,w24,w2,w4,w0,w3,w1],[w23,w38,w2,w4,w0,w3,w1],[w23,w32,w2,w4,w0,w1],[w23,w2,w21,w4,w0,w1],[w23,w2,w33,w0,w3,w1],[w23,w2,w4,w6,w0,w3,w1],[w23,w2,w4,w41,w0,w3,w1],[w23,w2,w4,w5,w0,w3,w1],[w23,w2,w4,w0,w102,w3,w1],[w23,w2,w4,w0,w7,w3,w1],[w23,w2,w4,w0,w8,w3],[w23,w2,w4,w0,w8,w3,w1],[w23,w2,w4,w0,w3,w1],[w23,w2,w4,w0,w3,w1,w10],[w23,w2,w4,w0,w3,w1,w25],[w23,w2,w4,w0,w11,w1],[w23,w2,w4,w0,w1,w76],[w23,w2,w101,w0,w3,w1],[w414,w2,w4,w0,w3,w1],[w45,w2,w4,w0,w3,w1],[w45,w2,w4,w0,w3,w1,w10],[w45,w2,w4,w0,w1],[w45,w2,w4,w0,w1,w10],[w170,w2,w4,w0,w3,w1],[w170,w2,w4,w0,w3,w1,w25],[w420,w2,w4,w0,w3,w1],[w421,w2,w4,w0,w3,w1],[w422,w2,w4,w0,w3,w1],[w423,w2,w4,w0,w3,w1],[w426,w2,w4,w0,w3,w1],[w34,w4,w5,w0,w3,w1],[w84,w4,w6,w0,w3,w1],[w434,w2,w4,w0,w3,w1],[w436,w2,w4,w0,w3,w1],[w26,w24,w2,w4,w3,w1],[w26,w24,w2,w0,w3,w1],[w26,w36,w2,w0,w3,w1],[w26,w2,w54,w0,w3,w1],[w26,w2,w4,w6,w0,w3,w1],[w26,w2,w4,w5,w0,w3,w1],[w26,w2,w4,w0,w47,w3],[w26,w2,w4,w0,w47,w3,w1],[w26,w2,w4,w0,w8,w3,w1],[w26,w2,w4,w0,w3,w1],[w26,w2,w4,w0,w3,w1,w62],[w26,w2,w4,w0,w3,w62],[w26,w2,w4,w7,w3,w1],[w26,w2,w46,w0,w3,w1],[w26,w2,w0,w3,w79,w1],[w26,w2,w0,w3,w1,w10],[w13,w2,w4,w5,w0,w3,w1],[w13,w2,w4,w0,w3,w1],[w13,w2,w5,w0,w3,w1],[w13,w2,w0,w3,w1],[w28,w2,w4,w6,w0,w3,w1],[w28,w2,w4,w0,w3,w1],[w28,w2,w6,w0,w3,w1],[w28,w2,w0,w3,w1],[w133,w2,w4,w0,w3,w1],[w441,w2,w4,w0,w3,w1],[w44,w36,w2,w4,w0,w3,w1],[w44,w53,w2,w4,w0,w3,w1],[w44,w2,w96,w4,w0,w3,w1],[w44,w2,w4,w6,w0,w1],[w44,w2,w4,w5,w0,w3,w1],[w44,w2,w4,w0,w71,w3,w1],[w44,w2,w4,w0,w3,w11,w1],[w44,w2,w4,w0,w3,w1],[w44,w2,w4,w0,w3,w1,w268],[w44,w2,w4,w0,w3,w1,w80],[w44,w2,w4,w0,w3,w1,w76],[w44,w2,w4,w3,w52,w1],[w27,w2,w4,w5,w0,w3,w1],[w27,w2,w4,w0,w3,w1],[w94,w2,w4,w0,w3,w11,w1],[w94,w2,w4,w0,w3,w1],[w223,w2,w4,w0,w3,w1],[w18,w24,w2,w4,w3,w1],[w18,w36,w2,w4,w0,w3,w1],[w18,w32,w2,w4,w0,w3,w1],[w18,w53,w2,w4,w0,w3,w1],[w18,w2,w21,w4,w0,w3,w1],[w18,w2,w96,w4,w0,w3,w1],[w18,w2,w4,w6,w0,w3,w1],[w18,w2,w4,w70,w0,w3,w1],[w18,w2,w4,w5,w0,w3],[w18,w2,w4,w5,w0,w3,w1],[w18,w2,w4,w0,w8,w3,w1],[w18,w2,w4,w0,w3,w213,w1],[w18,w2,w4,w0,w3,w11,w1],[w18,w2,w4,w0,w3,w1],[w18,w2,w4,w0,w3,w1,w80],[w18,w2,w4,w0,w3,w1,w76],[w18,w2,w4,w7,w3,w1],[w18,w2,w4,w3,w1,w25],[w283,w2,w4,w0,w3,w1],[w283,w2,w4,w0,w3,w1,w80],[w156,w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7_0 : LevelN true s16_T 7 s16_d_7_0 := levelStep_fast (nl := 1459) (nx := s16_x_6) (decHints s16_P 13365 [0x55df54e160e140e1,0x11cb4dfbb4df1e11,0xb119e60e16119117,0x971e91e71e175e12,0x17373717a74744e7,0xb1e892e7ab4df77,0x880b1e91e70b3b3b,0xe71e91e71e91e70b,0x5df52e160e140e11,0x5df91120e170e155,0xe15e61e50e1011d4,0x795df41e21e95e59,0x2123232129ba2242,0x91e21e51e092e252,0xe51e21e01e21e51e,0x343895df41e31e21,0x45df71e302e39ba3,0x1e3933615df21e3e,0x6e301e31e91ea1e0,0xdf41e31e91e092e0,0xe353e39ba3343995,0x1e3933415df23300,0x1e29e31e91e21e0,0x55df54e14111e21e,0xe16b4df5b4df1e12,0xb1e41e191120e170,0x88e12b111e493e46,0x410e43411e45e91e,0xe494420e470e4db4,0xb0b1b0b9e68e46b5,0x34140a5df0e45e91,0x4b4df0e450e410e4,0x61e21e6de4944244,0x40e192e21e91e21e,0xa4dfba4df2e160e1,0x61e101120e170e1e,0xb00bae12b116e600,0x5df41e11e9090900,0x55df54e19b61e1a9,0x111b4df0b4df1e13,0x1e61e21e61e19112,0x1e192e21e91e29e1,0x1f12df7e163e12af,0xe12b2e161102e181,0x86e600650f4e182,0x81211e802b0dd08,0xb83b8220101492df,0x2c82df080e50e081,0xb303110a060e0277,0x8011f09080e012,0xb91d2df0983e0808,0x2df090e50e091b96,0x60e04b95c2df93c,0xf080e012b303110a,0x4b002b006b09042,0x61610e89e0f93e09,0x61e3871781881801,0xb30e102b3803a636,0xa6a6a6a600a88382,0x111e802b02b08086,0x1833df0be1e33df3,0xe01e15e31311e31e,0xdf2b991e05e11e61,0x1919919016161f33,0xb304f03a63661e39,0xa0e130f2b382b302,0x804b69696a6a600,0x68e19b1e11e90909,0xe183e1663df1b0e1,0xe185e131f11611a2,0x1e66b3e66b1e66b4,0xe11e86b2b2b6b1e8,0xc3f3e17ae1bf3df5,0xf119e61e170f1611,0x85d820f4e182e151,0xe801f84b2b2b4b1e,0xe161199e19b4e11,0xe891185e12b119e6,0x8121881b83b85e91,0x228181154dfb24df,0x4df0b85344df580b,0xf6a821f002772e2,0x2f31eb866b22fa66,0xe85d0e88d31812b6,0xf9940f00884b000,0xe05b91b96b90880f,0x4df0b95494df5990,0x2b0e04b9e74df937,0x6b66b6ba682f6a6b,0xe2b313d12b2b319,0xf0e90092b4b2bdd,0x61610990e0d0f884,0xe1ca4df01e1500e1,0x6b6b2e6160018181,0x2b2b3e12b2b112e6,0x3991e81190e182e1,0x160e160e11e91e80,0x80e1555dfca4df2e,0x1611fa4df91180e1,0xe12b116e66b1e60e,0x61615e91e893e185,0xba4df01ca4df06e1,0x6006600610018181,0x102e12b03e12b011,0x808090908081100e,0xf99896b93b909390,0xaa4df99455dfeb4d,0x515dfef4df9da4df,0xa6a82b9929797229,0x31318182b96b6b86,0xf98998801f882b5b,0xe9899e0f9010f040,0xdf54e160e140e181,0xea4dfba4df1e1555,0xe161131120e170e1,0x185e12b116e60060,0xe11e90909080893e,0x3119b33e1fa4df0b,0x13113e31e61e00e1,0x60e17e31e031135e,0xa4dfca4df2e160e1,0x161101180e180e1e,0x85e12b116e60060e,0x11e90909080893e1,0x1765df06012e6166,0xe10e36613b61660,0x2f06302e682e6006,0x3632b6636352f633,0x82b02b02b08021f6,0xb162b10c3df6182b,0xdf675df2b2b12b02,0xb1395df810e2b775,0xa66363a600a0e382,0xb0808d0e16a6a6a6,0x2f41f0e2b02b02b2,0x2b32b30e2b32b837,0x16a910e49982b82b,0xa4df9505099161e3,0x43460e4297979298,0x304494494a4a404a,0x363363636392f02b,0x99017f903b0a2f3,0xb95df41e21e961f9,0x55df322129ba2242,0x4df22d04df122327,0x6b6b0b1e2b92e27a,0xb2b2b0b1e91e20b,0x91e21e91e21e91e2,0xb92b9051df8b2b11,0x131df32b1a66a112,0xe72b2d5f2b112b3,0xb8b5bf1b00f5f22b,0xb2b000b550b2b8b1,0xb2b3b0df2b8b0e92,0x8b8b2b2bb50df8,0x2b002b27fb2f002b,0xb22973f0b0b7790e,0x8000b1b0b3b0b770,0x1df20b0e70b20b0b,0xb1b0b6bf0b5557,0xe90b0b550b0b8b0,0x71f44f77f1b0df0b,0x550b0027f34f1b1b,0x6b1df924f550b14f,0x892b96b93b97e1df,0xb6b6b1b9927725b9,0x4f2b64f02b02b2b1,0xe6b991f990b550bb,0xf981f992b92b2b90,0x66a162df52b0e991,0x82b52b10303110ba,0x51b51b0e5c12df8,0x55aa0df5fa0df0e5,0x550e1b005f2b5599,0xe52b02b0e08b050,0x1e01e1b8a2df5c1f,0x51b51b0e5277254b,0xb5f4f5950b0e5050,0x1e54b14f0e5000e1,0xb91b95d2df5290df,0xe2f947f95fc51e01,0xe51e07e50551b2e5,0x591e51e01e51e1b1,0x591e01b91b96d2df,0xb51b0e54b96c2df9,0x4f52b0df0e505051,0x1b991b1b551b95e,0xfc95524f54b2e055,0x2df9981f99d2f0e5,0x2e91e02e97d2df3b,0x54b505051b51b1e5,0x6b1b2b001b9fc94b,0x90902b02b1e94b1b,0x102b92b902b01e90,0xe02b92b902b010e0,0x4f6bae05052e01b2,0xaa2b1199e0d1f6b8,0xa2b0e42ba112b9a9,0xbdb2b112b3a32b1a,0xb1b1b1e0c53df882,0xb57f8babf8b0b550,0x1b94f2b8b0e92b2,0x2b1be6f2b1b0e01b,0x2b6b2b08b2b1b1b,0x91b0b0b4492b002b,0xb0e40b0b440b90b,0xf0b3b0e0b60061ba,0xe0b1b000b1e5773d,0xb0e90b0b1b0b1b0,0x1b1b51b50b1b1b,0xc6b4491b550b1b0b,0x4a446b96b9a83df2,0x3b76b24b4b6aa6a4,0x8b6b9d1b1b226b7,0xb6b1b1b0b550b8b0,0x9d1b03f6b3bf0e96,0x4bfd1f6b1b1b6b1b,0xb6b6b4b1b1b4b71f,0xe10b331e0119a660,0xb80b00b110b30300,0x1b0b000b551e3df0,0xe00b00b00b00551b,0xa0550b0e0551e090,0x9ef3df8b2b119a66,0x24b2b1330e12b92b,0x7bf1b00222b7872b,0xdf8b6b8b1b15f8b,0xb550b2b8b2b25,0xb0f2f2b8b0e92b2b,0xa4f02b13f2b008b2,0xb3b0b0e2b002b34f,0xf0b0b2298000b1b0,0x20b0b220b779c44d,0xb55220b7b34df70b,0xb6b0b1b25f0b8bf0,0x1b1b4bf67f0bc4f0,0xf037f0b8b2b0b00b,0xb0b550b0b00b2fa4,0xd4f574f2bf0b0e90,0x91b96b94b550b50b,0xe54b9f74df92b00,0xb6b0b1ba0f0b6b0b,0xb00b91b0b6b6b0b0,0xb2b0b0c2f0b2b2b0,0x5b1f0b33f0b000b2,0xc959954b0bed0b0e,0x4e99bdb2e92b3e9f,0xb6b6b90f6b0b1e2b,0xb1e96b94b6b6b4b0,0xe91e2b0ba1f0e2b0,0xe9fc94b0b4b0b2b2,0xb1e0a440b41ba0b2,0x4df3b3b6bdb56b56,0x1f50b0e51b00556e,0xe05500e1b6b1b1be,0x580f0e56b5c4f550,0x9599559bf6b5554f,0xdf95b9892b96b93b,0x1b992772915dfff4,0xb02b02b91e6b1b6b,0x2f9950b50b2b92b2,0x6b991f1e991f0e9d,0x5df94b92b92b96b9,0x1b2e9f05df2297f0,0xb02b02b91e6b1b6b,0xb0b50b50b2b92b2,0xb93b1e952e9e2f99,0x71e9f74df9892b96,0xb992f05df9f05df7,0x2b96b6b1b6b1b6b6,0xb50e0b2b902b00e,0x46ba9953e947f995,0x2db6b6aa69ba6b0e,0x6b9015df26b0e76b,0xf235df6b449446b9,0xbe1f6b4c1b1b335d,0xb1b9d6b9d1b6b1b6,0x6b08b08b6b1be6f6,0xb50b50b44f67f84f,0xf6b6b1b1b6b1b1b6,0x1b6b996b987f6b23,0xb0df27725ed1e01e,0xe1b551b55045df58,0xed1e5d4f50e05500,0x40e9595bbf50b0e5,0xdb9919303019a949,0xb001b0e529797929,0x96b1b6b1b0b550b2,0x902b02b05501e91b,0x1e59950b50b00900,0x1e9090191e0106e9,0x2e0d45df09005010,0xe6f01b01e6b1e06b,0x4e05005be013f9e0,0xb5951e95951e01e9,0xe51b51e1b1e51e09,0xe41b48e502e51e05,0x3bdb445f41e51e01,0xe541b8e453e4041e,0x41e54542e02e4041,0xe41b41b443b0e43b,0x1e3bdb46b1e51e02,0x1b2e41b2e4544044,0x3b1e5452e044041b,0xe3b3e445f6b443b4,0x97f55960061b4491,0x41b40467c0df93b9,0x606055041b41b45,0xa91e49953b52c0df,0xdb91e59916303016,0xb40460e429797929,0x9441b941b41b4541,0x6006606060550449,0x97f953b53c0df006,0x93b2e9a7f9559955,0x99191e319a94940e,0x29db9915555df595,0xba32b3a0e3297979,0xe9a96ba6ba1b55a6,0x3933932b32b35301,0x955995ac0df5b7f3,0x22662219f722e955,0x2521df2021331cda,0x5f7223b73b772ad2,0xb83b2b797270cf76,0xdf7270e270e27282,0x2ac1b223b3b220a1,0x73b770e20b252820,0x74b797272287873b,0xe1df72272e272722,0xe3b1e8272be7ee29,0xae1df76e21e81e21,0x8282cc3b223b3b22,0xb770e2d9f26c1df2,0x7fbf8772b8773b73,0x2771e274d0df7c7f,0x72899827723b993b,0xf99771e24b994b27,0xdf3b992be1df7b1d,0x2928929920e92fc1,0xf872b873b73b1e79,0xe2ec0df7dbf7dc0d,0x93b6b3b6b82b3b80,0x2b1125e92b82b81e,0x62ba118282262df8,0x1183032b11ba2b0e,0x3b1e82bb12df552b,0xe98827722b0e86b8,0x2b1e82b9d0df2b80,0x2df4b90e82b82b88,0xb1b998c2df6b998d,0xb92c2df5592b0091,0x2b2b86b3b3b4b995,0xe2b4b994b2772998,0xa2b11294b2e94b90,0xa2b0e43ba1182a2a,0xdf002b1183a32b1a,0xdf0e83b1e82ba53,0xb99827722d0df8ad,0x2b3b2b6b3b83b882,0x6b4420e82b82b0e8,0x43ba443b21b21b1b,0xb550b60061ba6b0e,0xb3b83b2b82e3b6b0,0xb0e3b4b993b27726,0xa5df6b220e3b6b6,0xe21b0e22b0e2a0e2,0x6b1e2b92e2cb3df0,0x91e21e2b1e91e21e,0x62ba93e21e91e21e,0x2002b112d6fa2b0e,0xb0b550b1330e1820,0x7722b1e86b3b1e82,0xe82b882b82b9982,0x9db1b99c95df6b99,0xb559fb4df4b92b00,0xb1cf4b3b4b995b90,0x80e2b894b3b6b4b6,0x992b90e2b0d0df4b,0x94b994b1e94b2772,0x3df6b22d95df6b22,0x252a4df22b22b2cb,0xb3b6b93e22a4df0e,0x993e20e2b82b83b6,0xdf6b2290e2992297,0xe22b2021b1b22e95,0xa4df2a4df22a4df3,0xb2b3b6b3b6b90e27,0x91e2991e22b82b82,0xa6b0e43ba90e2997,0x24a4df556b60061b,0xdf3b6b442443b23b,0xb3b3b6b0e3b6b4e4,0xb6b2b83b86b4e3b6,0xb9bd0df4b3b27723,0x6b0e20e3b6b3b993,0x29b4e22b6e2f95df,0x1e91e21e6b1e2b92,0x1e91e21e91e21e2b,0x62a29ba20e422922,0xc725c225a4df21b2,0xb0e27226b3b88725,0xbf7755f7287783b4,0x3b227974b70e272e,0xf25282021b1b223b,0xb72f35df70e26a4d,0x71e272287783b773,0x5df41e27974b70e2,0x23232129ba22420a,0x2e27a4df0e250e21,0x23b6b3b6b82b3b87,0xe91e22b82b81e91e,0x1fe293e21e91e21,0x1e71e21e3b1e89b7,0x21e71e21e71e21e8,0xe22b0e29b6b2272,0x95df0e2e95df0e26,0x3b2b922f95df0e2d,0x91e23b6b3b6b3b2b,0x91e21e91e21e2b1e,0xe69b46b2e493e21e,0x1e72f94df1b1b6b1,0xb460e45c46b5c26b,0xe64461e46b1e4746,0xbe7f6d443cf7d7f0,0x4993e46b1e76b476,0x3916a99440a5df49,0xa4df95950e91639,0x60e4299779b79729,0x46b6b4e0df46b464,0x2b6944944994743b,0xdf96696686762b6,0x773e94cf92cf77fd,0x1e319a94941e9779,0x29e94df950509919,0xba33b3a0e32910e7,0x1e9a93b77a3b00a3,0x37375f83f7f02b30,0x907085f3393392b,0xe01e1b7797790090,0x5df528f277252551,0x5500e1b551b55e3,0xe528f77573e5750e,0x9303019a94940e93,0x91e729db920e5991,0x1b1b551b80080e52,0x805501e91b93b77,0x5957518f00900907,0xe140e17797795595,0x5df91e171152e160,0x1445df545df1e184,0xe59e15e61e50e101,0x5515a54540e51e77,0xb04df15535855df3,0xe51e0e35df5572e5,0xe55e01e51e1b1e71,0x3431a5df41e31e75,0xf91e373302e39ba3,0xe3c35df2b1e3945d,0xe301e31ea1e71e01,0x3a34340e31e75e08,0x300e350e3065df0e,0xa1e71e01e32b3373,0xe14111e75e0be31e,0xe1711e64df0e153,0xd1e43e1a35df0e19,0xe16cf111e4cd3e4c,0xf8b8b95f1e748f78,0x43411e41e7f1f738,0xe490e4744fb4410e,0xe66e4ac5e4935df0,0x41e71b0b1b0b1e79,0xf11e4955df34411e,0xb64df0e450e4904d,0x1e79e6de45c44744,0x140e11e75b6b6b5b,0xe1011c54df2e160e,0x61e1c25df0e190,0xb07078e158f116e6,0x60e140e11e700b00,0xf0e150e1bf3df0e1,0xe1925df11711f54d,0x2b2b5b1e79e19e61,0x3b773050b9f5e75b,0x3708e750570782e7,0x8031df2e77d1e730,0x2e3b003b8803b0,0x7f0a5f080808068f,0x3b7730e793f1e702,0xe73738e794e782e7,0xe83b88ad77a11df4,0x8cf4e878f885e3b0,0x1b3f1e1ff0df2b2b,0x11011e12df7e163e,0xe1bd2e162e1222df,0x43f86e60063e124,0xe888f808b0b5f088,0x221b73b7cd2df271,0x24b7d82df7200550,0xd220212323112a26,0xe2020080e5f22b27,0xdf0e01df15172201,0x9b2df1b550101fd2,0x1df0e50e04b1b38f,0x605b995b008af0a0,0xf2007702001331a0,0xdf00e3f0d5f0b11d,0xfc5f2b5e04b00c01,0x16161b23df31ff0d,0x6332b12b1310150e,0x70e311bd13cd6336,0xe131132b32b320e3,0x3df31182b02b0032,0x302e31311e3ce114,0x5e11e61e01e182e,0x16161243df2721e,0x36237712b710e371,0xa23230e122382322,0x4b1e26a6a1e2600,0x161c43df311e202b,0x635b191310100e16,0x20e370e303031363,0x1e0113131e131311,0xdf1123e19b4e182b,0x1e21e62e162e11f3,0xe122e1041df111e6,0xe24b8b8b4b271e21,0x557020221b73b772,0x83b4b7434df7200b,0x23127722cd2a6262,0x28331df3121e31df,0x1df22b0e270e200e,0xf3b7727227272001,0xe00e23b48f72c3d,0xdcf7ecf798f50507,0x641df3b23b803b08,0x2d3b002d2401df2d,0xdf231df3023b2d3b,0x431df0032acf8f31,0xccf20e70808043f0,0x111dff01df2911df,0xe161610b2f0a8f,0x1d54df101e100e15,0xd301df2e616b54df,0x2e1bd531df110e6c,0xd298f1173e1531df,0x1df2b2bfcf233077,0x1dfd11df1e798fd0,0xf3c3df1b7e11dfa0,0x21df10b14b4b1b95,0x15cf14c4df474df7,0x21df0b554df0bfcf,0xf0bd11df5594df53,0xdf9221df5b00954d,0xdc484df5bb8f9c84,0x201dfa6741df6adc,0xf31240df240df6cd,0xf2b319cf1141dfe8,0x4b2bb5f831df06,0x7ccf2bcf2b2b004b,0xa5fa8f002778f0df,0x618cff11df02b2b0,0x101c54df0105e161,0x660106c4df17c4df,0x104e1bd02e101600,0x7d200321df770e01,0xdf02b0621df27703,0x310150e161617821,0x3312b12b1312f4df,0x133113132e163361,0x8f2302b001131313,0x782b32b32b37733c,0xdf75c4df7223b73b,0x3b5b797272b27a54,0x131816f27722a628,0x22cf0df00e270e23,0xf3b0e7227271e277,0xdf70e23bf1f74c3d,0x2b70e2be11df7821,0xf3b82b3b3b88b979,0x2f6f3b23bf6f3bf6,0x41df2b83b2b3bf6f,0xb832832b22b88f83,0xdf7cfd8fccf22b82,0xc5f2b2bf11df2df0,0x16c4df0e161610e7,0x2b0e192b171b54df,0x1e1441df3e6160e1,0xf08b0fcf7dcf3e17,0x8b37327ad8b28bb8,0x153e160e142e11e7,0xe190e1311c54df0e,0x60060e1611925df0,0x126e1bd111e62662,0x2b0d5f27707d21e,0x3df1161617727ad2,0x71d54df17c4df11f,0x616925df2b12b3e1,0x171e12b2e6cd2b0e,0x1df2b221df7ecf3e,0xad2b21e72b02b042,0xc3f116160e10e723,0x5df312b191310101,0xe1363633cd3613a2,0x2b0332e03130e131,0xb1173733e21df328,0x55008b1b8b5c3df1,0x15501012b992b0e0,0xa8b0b25df08b15,0xb0e031310e08b006,0xf21df022b2b1e02,0x3e19b3ae102b7072,0x3111e61e31e00e13,0x31e01e3031e132e1,0x6cf16c3df611e32b,0x65df531df1058f16,0x785dfd31dfc31dfd,0x441df2b12b2b10e3,0x6a6a6a66363a600a,0x431df331df0e16a,0x2b0831df06f068f8,0xf2f8f931dfc01df0,0x32b23ef0df83b31d,0xf82b8341df16f32b,0x8c4df8226b83b878,0xad281e2328654df8,0xdf628d41df5b9972,0xe28121809f282740,0x41dfc41df25b8283,0xe140e1228281e28,0xe1754df0e153e16,0x25df0e130e120e13,0xe626621e60e16119,0xf2e125e1f41df111,0xb2bb41df2882a41d,0x10e4778282941df2,0x7505077161e31627,0xf0e790e70e4454df,0x7447404a4346625d,0x380551df304a4a44,0x251df73636336336,0xdf702b0351df0770,0xa5df7b0b0b1e7451,0xdf00b0bdb1b0b0b2,0x304df204df0b0a55,0xb744df0b0b20b0b,0xb3b0b284df5b0b4b,0x4b7b0b29f0b7b3b0,0x1df0bc51df0b7b5b,0xb0bb51df0b80b8e5,0xe0b5ba51df8f0df4,0xb5b0b39f4b0b771,0x73a5df41e70b0b5b,0xb55df377179ba774,0x44df77404df17737,0x3b0b1e8025df2e7c,0xb3b3b5b3b2e70b3b,0x71e81e7870b880b5,0xf22e75b0b49f0b1e,0x5221e01b71b71e2d,0x1b21b24b7e82df72,0xf2871df0e2520202,0x5027721b551b271d,0x4f54b5251e200205,0x2df5261df5727251,0xf70e21e01b71b72e,0x521b52f51df7061d,0xe052520e50525525,0xe51e01e51e1b1e51,0x27002e73e2df2721,0xb1e28008ce21e725,0xe208081e23b1b3b1,0x1e1bff2df5461df1,0xb55b995b0e54b1e0,0xb525725505051b51,0x4f3e54b0e051b1b0,0x332117c6f00b3302,0x3df10b0e301a660b,0x3df0b2b0b5500bf0,0x55ac1b003b3b0061,0x1df0b0f200770200,0x505036f8d61df097,0xf0833000b0550b00,0x31a66a330707443d,0xb03b05b9980e0813,0xdf20077020550e01,0x882e0661df880b61,0x7a1b73ba70e1b2e0,0xdf3b73b3b70e2878,0x1b28823b820e7683,0x1b3b83b23b23b525,0xf81b83b1b3b2e1b8,0x9f661df8861df836,0x70e087871b71f1b6,0x3df878870e283030,0x8288d71df83b829e,0xdf3b00340df8008,0x20e73b340df3b34,0x46f081e082828525,0x3b7034f0961df088,0x534df752580071b7,0xb2ac21b3b23b24b7,0x71df202270b3b3b0,0x522720b880b2828b,0xe272559f2a71df2,0xb2725e74b0b53f0b,0xe275e21e81e72729,0x8e21e8277e21e3b0,0xf000b1b0b8c3df0b,0xa4df0b0b70b7004d,0xb550b0b20b27977,0x4df5b0b9d84df90b,0xac0b1b3b0b3b0b28,0xb1b1b69ff61df0b,0x1df080b8c71df0b0,0xb00a5f961df0b07,0x161df20b0e70b20b,0xb171df54b550b55,0x1330358f10ba66a5,0xf82b8551f4df5858,0x1b81b551b80af4d,0x558068f80e0500e5,0x71df255071df0e58,0xc0df5471df277553,0x272287873b73b75a,0xb3b25b79727f35df,0x220b527228022721,0x73b73b7227272e27,0x79125df0e74b7878,0x3b1b3b1e7125df0e,0x77880808780e3b1b,0x20b0b50b527f51df,0x3017a74744e7527,0xe790e70e50e2173,0x20b550b8008025df,0x503b1b3b1b3b20e7,0x5522080827708205,0x3b7727250b50b252,0x5e7534df787873b7,0x25df125df7125df,0x8783b1b3b1b0e3b7,0xe0b7061df770800e,0xa66a0e7252775250,0xe08104df180e301,0x30330707225df998,0x861df880425df083,0x80e03b03b00ac01b,0x53e081e080e046f,0xe1b087072079f025,0xf9949f0e553f1e01,0xb525df5771df325d,0x53f0550e01b550e1,0xb72521e5171df1e5,0x750e7fb3e7a4e750,0xb3e8055df2e79b1e,0xb73b71bac1b3b1b1,0x871e83b3b1b3bac1,0xdf757750e71e81e7,0x1e05e71b44f1bf61,0xe51e01e79b575575,0x51e01e502e52e1b6,0x82b2b86b3b3b6b8e,0xb9971e252891df22,0xf22191df24d99f25,0xe27cf22841df691d,0xe25b5b2e2891df0,0xa0b22291df2081df,0xf10ba4d40b4881df,0xe21a81df30b3c81d,0xf70b2270b5991df2,0x25df391df90b5a9,0xdf0b63f4dd81df4d,0x76f591df20b4df81,0xdb91df4d681df24d,0x1df091df0b781df4,0xf791df981df20b18,0xfb81df2df0dfcf0d,0xb991df2289f10f66,0xf0ba9fe81df0b220,0xdf2e91df256f281d,0x303016271e477081,0x90e70e4271e57716,0x541b4046c15df0e7,0x55041b41b4474474,0x5755706060660660,0x6a1e7554f52a1df5,0x38515511e3bd18a6,0xea33aa32b82b8332,0x5833ef0df86e3532,0xb3e386f8352b1e53,0xf31ea82b82b32b32,0xf386f31e51e3ef0d,0xe5a2e32b82b8ee4d,0xb8e35332ea2e3a31,0xe32b31e52b535332,0x317a74740e7332b0,0x70e32710e577171e,0x33b3ab15df0e790e,0xba3b2e7a71b55a8a,0x3377338735303ba3,0x557755ca1df73838,0x70b1df752b5da1df,0x78337a73b0e72b0e,0x1b1df72b7ca1df55,0x3ba1b55a3ba33b3a,0xea1df383835303ba,0xb73b7403df2752b5,0x557a82df870e0771,0x823b23b1e27b82df,0x272275b290e27282,0xdf5b5b5572272272,0x5b7b1b25275b78f2,0xdf6af5b0e05b5b1b,0xb2df5b0e55b5bcb2,0x6b5b3b0e5b997aff,0x5b0e75b29985b2b8,0x2b4b7b5b5b1c1df2,0x981f95bff0df4b2b,0x23df2b833794b95b,0xe381a66a338787d,0xe80b550be03df18,0x2bcc6b2b0e3b0e2b,0xc1df22b0e7820e8,0x82b8ab1df85b995b,0xb83372b0e82b2b1e,0xa66a332117843df5,0xf008333df180e381,0xb5b3b5b5b899533d,0xb1df5b7c1df5b996,0xe8fb1df25b0e782c,0x8982b5b9890e84b0,0xb87a3b73ba70e3b9,0x3df3b73b3b73b873,0x28823b820e70e218,0x3b83b9293b23b23b,0xdf8bb1df85e3b83b,0xb6b6b4b4b86b8ab1,0xae3df38871e87874,0xe28e3df878878837,0x2e82880d1df83b81,0x4b3b350df3b350df,0x98282820e73b2b3b,0xb4b0e8db1df4e892,0x773b76760e74b2b2,0xe77f3df0e7065df8,0xe8af3df2e75f3df0,0x3b3b5b3b2e71e3b1,0x1e71e81e7871e85b,0xf3e75b64feb1df5b,0x5df0771b73b7dc0d,0xc4df274f3df870c5,0xb3b23b1e270b557c,0x828e9f282272cc23,0x1e275b290e272722,0x55df8773b73b7227,0x5844df75f3df877d,0xb44df3e7844df0e7,0x7720e72e83b73e3b,0xf0e75b5b775b9922,0x5b5b1b5b7b1bec0d,0xdf3f3df5b0e55df0,0xac4df5b5b70b76f3,0x94df55b0b20b2557,0xe5b99744df0b5b56,0xb5bcc5b6b3b5b3b0,0xc1df5b2b87b5b4b7,0x8cf4b2b2b5b85b8e,0xb0e75b2995b2c1df,0x99c9f5b5b8b1df25,0x771b73b794b95b5b,0xf551e77f3df870e0,0x7c44df844df7844d,0xe83b73e3bdc4df0e,0x995b27725b5b2e72,0xe381a66adbf0e72,0x7a44df5589f3df18,0xfe4df2b833733878,0x3b2b3b6b82b2b0e8,0xe82b82b0e8bb1df8,0xdf20e2b0e82b78f1,0xe85b995b277878c1,0xe82729b272be72b0,0x21e80e273e21e3b1,0xf8773b73b79e275e,0x4df7af3df877f55d,0x3b3b2927b44df7dc,0x228825b3b3b5b272,0x5b2081df96f21e87,0xe27729225b91f83f,0xdf37717a74740e70,0xe7bf3df17737065,0x80e20e7c44df7575,0x95b3b20e721e3b1e,0x899820e7821e85b9,0x2277225b995b2772,0xf3df180e381a66a9,0xf989899d44df008c,0x9cc96b6b882b515d,0xdb1df0e82b3b93b9,0xdf92c1df980e90e8,0x920e989b1df995c1,0x6b1b9979727ac1df,0xeb1df0e02b2b1b6b,0x44df5549fdf3df2b,0x5df9bc1df983f99e,0x982b2b3b990e6b91,0x983f95b0e9c9f2b9,0xf8e7a4e79972720e,0x3e85c779b5e7f44d,0xcc3b73b73bcc1e3b,0x71e81e7871e81e3b,0xe793e77b6b6b7b1e,0xe91e3b1e89b0e79e,0xe7871e91e83b2e71,0xe73b1e792e71e91,0x70700e7bf3df877a,0x1e8f55df2e7d55df,0xb3b3b5b3b2e71e3b,0xb1e71e81e7871e85,0xe4772b3e75b2b2b5,0x750e716373716271,0xe790e70e4544df75,0x4cc3b3b43b464620,0x63b494cc3b447447,0x1e78696766766868,0x4741e791e77b997b,0x7733065df37317a7,0xe3444df75050771,0xa8a33b3a271790e7,0x3b99a3b2e7a73b00,0x1df7873800e1df30,0xdf7393873377336d,0x90ad1df0077008d1,0x66a7790e7cd1df70,0x9331e0c3f181e31a,0x4d1df33ea3238919,0x37d1df83033b3a33,0x81e90334e01e393e,0xa73b7393e3dd1df3,0x76d1df83fd1df37,0x3acd1df7979d1df0,0x3b99a3b00a3ba33b,0x3832d1df01e1df30,0x2e31ea090bd1df39,0xd1df31e91e07d1df,0xe91e0a2e3415df3d,0xdf3a2e35d1df3a31,0xe04e390e301e33d1,0x4740e739302e3033,0x71e57717303017a7,0x800820e790e70e52,0xb991b3b2e71b551b,0x7090807708705503,0x791e7595f9f55755,0xaf1e93e51e01e1b,0x550e01b550e1b25,0x93e50af991e590e5,0x23352e3a34340e35,0xe32b0e390e3ee4df,0xe325e31ea1e21e51,0xe31e21e51e232b2,0x5df71e352e3a3434,0x32b330f4df21e3f4,0xe532b9e35ea1e51e,0x52e14115b2b2b5b7,0x45df91e120e170e1,0xe19e4dfae4df1e1a,0x50e102e103e19e41,0x410e43411e41e85e,0xe4b45df91e424454,0x429e47e4df8e4df1,0x251e21e01e21e52e,0x10e43411e41e21e5,0xbdb4420e470e4544,0xe541b2e41b9e404d,0xb5b3b3b5b5e55e01,0xcd5dfdb7bdb1bdb1,0xb1b0b1b1b0bef5df,0xb6b1b1bdb4b1bdbd,0x2df002df0b5b1b1,0xf1df802df702dfa2,0xcf1dfbf1dfaf1df9,0xb1b502df1b0ba0b,0xb201df302df4b1af,0xdf5b6b402df6b5b4,0x102df0b6b6b0bff1,0xdf4b29f0b602df4b,0xe1b0b1b0b0e1bdf1,0xb4b5b1b1b6b0b6b0,0xf2fb2fb1bfb1b5b4,0xfb220b1b1b0b0f5d,0x2a0e24b1bfb1b0e2,0x2df2a02df2e02df,0xdf1e20b1b1b0b22b,0x4b22fd02df4b2401,0x2df0e26b3e2ac22,0x21b0b1b0b2e21b2c,0xb61e15a5df41e11e,0x45df91e121152e19,0xe18d4df9d4df1e1c,0xe123e11e61e21e51,0x1e21e5251e20e102,0x70e152e160e140e1,0x4d4df5d4df1120e1,0xe109e15e61e51e1,0xe1f43df3111e85e5,0x1313e3813df2b00f,0x51e85e15e61e15e3,0x510e35151053df05,0x22df600355155151,0x30038030e10e035,0xa6a6a1e5003322df,0x182b8812df5e56a6,0xe1811a1168e19b1e,0xb4e103e1563df6b3,0x60e1422df2e18111,0xb08081e61b3e61e0,0x5119b4e11e801b01,0x5115e61e50e109e1,0x1e85e50e102e1011,0xdf234df5051b51b5,0xf5520e57220e51f4,0x4df4b55a34df634d,0xb1ba6622df6a80f2,0x55318100311b861,0xdf0e588043f80e05,0x5855712df2b2ba12,0xb552b2b5051b51b5,0x4df9554b5084df52,0x6a1b0574df5b55e8,0x1b1b61b1ba6722df,0x505531512df10031,0x2df52b0dd0e0b5f0,0x152b1e5612df88a1,0x655df52e160e160e,0x80e1d45df6d4df11,0x5e61e50e101180e1,0xe50e102e101153e1,0xb12b50e161611e85,0x6d4df2b1e1818192,0x1150e15e6100e1,0x30e51e1000e101e1,0x6b83b2e8111e81e5,0xdf005df81212b0e8,0x9882770e28181e15,0xdf3d4df5b89505df,0xdf0e87c86a6a8d12,0x831810022df31812,0xa12df8122df88f1e,0x182b2e82b5181df5,0x170e132e160e140e,0xf1e1d45df91e120e,0x50e10114d4df5d4d,0x2e101153e15e61e,0xe161611e85e50e1,0x16d4df2b4e181815,0x50e15e6105d4df2b,0xe51e1003e1000e10,0x160e162e15e85532,0x4df1180e180e152e,0x1e50e10114d4df6d,0xe102e101153e15e6,0x8e19b36e11e85e50,0x1e30e1311655df2b,0xe132e13113115e6,0x30e06010011e87e3,0xdf2b0010013b010e,0x1e61e00e10e01665,0x3800300303002e68,0xd12df5e0392f0030,0x210e30013b0182b8,0x6a3e010010e02010,0x33e06a6a6030306a,0x7f00301e80e13e03,0x10e30010d3df013f,0x10e01b75df0100,0xa6a4e0d75dfc75df,0x2df060303006a6a6,0xb8122df00339e091,0x12d1df0803030082,0x1b0f1df1d3df1b0e,0xdf52b52b93000b0b,0x84df4b374df0ba32,0xb32df90e054b5cf1,0x7bd32df7b574df5b,0xc6c52df60c732df,0x10c0c6af1df9f1df,0xf0b0452dfa3f010b,0x2df442df2b0b232d,0x332df0b2b512dfe4,0xf05b4b9cf742df4b,0x6f5b03dc42dfa42d,0x22df88932df2b2ba,0xe140e102b2b0e0e,0x4dfba4df1e134e16,0xe131e120e170e1ea,0x160e14d4df5d4df1,0x52df1e16e6006116,0xe1432df1e1b52df5,0xdf852df1e180e180,0xf0808632df1e1a52,0x2df7b1e802b0c32d,0x52dfa3f7bfe1df83,0x2df0b095df475df4,0xdf0b512dfe42df44,0xbce0df542df4b042,0xb3dc42dfa42df5b4,0x2df67b0c0b142df5,0xbf1df0c7be52dfd5,0xb242df0b60bcf1df,0x5b4b7b642df4b0b7,0xfa1f0b5b0c7b7b0c,0xb80b84be32df0bc2,0x2df032df5bf22df4,0x2df4b0b842df0b13,0x1f0bf42dfd42dfb4,0x5b4b4b5b032df5ba,0x1b52df552df16161,0xf18181152df052df,0xf352df1a52df852d,0xc6860c60c60c252d,0x22df88f32df60c60,0xdfc2f952df942dfd,0x880d0df8652df132,0x20b557320221b83b,0x4b8734df827d281e,0x26c626286cc62df8,0xb6f20121282a02df,0x1e20b8e62df0b0e2,0x24b8172df82acf28,0xe20662df28b0e28,0xf0e133e160e140e1,0x90e120e130e1c54d,0x116160e10d4df0e1,0xdf0e11e626626006,0x180e1862df0e1972,0x62df0e14af0e120e,0x8208b0b62df28029,0x2b6f26c8a62df882,0x20b8e62df0ba85df,0x24b8f62df82acf1e,0x2df26c2f72df260e,0x20b6cd62df0b22b0,0x72df4b0e2372df2,0x2d72df3e28224b6c,0x2e2472df2762df0e,0x611e24b0b272df0b,0x21813af1972df161,0xc66c772df1b72df1,0x288266c66c286266,0x2df37fe72df672df,0x15a510e455828256,0x20e575250e4151e3,0x3400ec4df0e590e5,0xa582df4a44544504,0x303353354a4a41b,0xf5e5332f003033b0,0x4240e23b2b3b482d,0x2e252212323212a2,0x1b1e21e51e0ac4df,0xe51e21e01e21e51e,0x110202aa0112e21,0x80e01103a301a44,0x5500800b53df02b,0xe084b8f82df82772,0x280e08080e03b1b2,0x441b21b26b3b1b44,0xb6aa69ba1b0e41ba,0x81b3b5b991b3b0e1,0xe1b27721b551b800,0xb2e1b3b1b1b3b3b0,0x2022b80112a0603,0x85b09080e01330e1,0x277205500881b3b,0x205e21b2281e081e,0x3e21e01e25229b0e,0x1e01e53e21e1b1e5,0x51b51b2e51e2522,0x50b0e5045df4b505,0xb092df4b1b1b5b59,0x50d22df4b2e03e1,0x554b2e5277254b0e,0x25202021b21b254b,0x3e1b0e24b2e294b,0x21e50e0012df4b2e,0x2a2a44248e255252,0xf26b2fb72fb22726,0xe27221b1b889c4d,0x751b272207083b1b,0x40e272cf74b72725,0x252212323212a242,0xe51e0ac4df0e293e,0xe01e21e51e1b1e21,0xb21b2e21e5252e21,0xf4b24b5e25202021,0x525223e03e1bac4d,0xe1b6aa6a44a5e23e,0x41b21b27b991b3b0,0xe1bbc4df3b1b4424,0xb0e1b08083b1b3b2,0x21b1b727251b51b3,0x290e27282823b23b,0x83b771bcc4df724b,0x71e25754b2722070,0xe21e01e29b5ce272,0xe01e51e21e1b1e51,0xd3df1b1e51e25221,0x4b6e3df004b1b4b3,0xb5b9950e0b55974b,0xb9c6a2df4be92df4,0xdf4b9c4b4bdf1df4,0xf4be22df5af4b0a2,0x592dfd92df4bf22d,0x220bb1f4b4bb92df,0xb0b4b4b39f4b0b4b,0xe25b5b0e4bc92df0,0xe212323212a24240,0xe273e27a4df0e250,0xf9ca92df9cac4df0,0x2df9cf92df9c792d,0x4b9c2a2df4b1e289,0xf612df1a2df992df,0xf3a2df4b1e2692d,0xdf4b2161df1e24bd,0x8b1df2e24bb1f4a2,0xe72441e62e49b41b,0xb6b1bfb41bfb21b1,0x7441b0e4641c4df1,0xb1e71b044641b1e4,0xa2df7aa2df473e41,0x3515a51e45546d4b,0xe59b755250e41535,0x402c4df0e590e521,0x41b4741b44544540,0x2e573e55e01e541b,0x4540e57ebf79a2df,0x75250e3151e315a5,0xc4df0e590e52515,0xa1b77a1e51b03030,0x30303353351ba1b,0x70b2df2e571e5303,0x10501505050e072b,0xe00e53e02b0e0505,0xdf1b5b2df1b4e093,0x2b5e02b1b2b1b4b2,0xe0110505aa01151e,0xe01103a301a44040,0x1b00db0953df080,0xab2df0b40df0e50e,0x995b4b38f7c2df4b,0x7b2df1b2e01b5b,0x2b0e06b0e3f0e01b,0x51b50a3df4b1b445,0x1b1b6aa6a44a441b,0xb4b1b221b73b71b2,0x551b8b2df004b1b4,0x1b4b1b5b995b0e1b,0x50e4b2e1b4b2df0e,0xa441b5a59b5b1b44,0x996aa69ba1b0e41b,0x5b995b1b4b1b3b1b,0xb1b5b0e51b1b6b00,0x2df0e1b4b5b4b5b6,0x2b1b91b91b1b4b7b,0x15a0604b5b91b91b,0xe10505f04df4b01,0x702001103be3df30,0xbeb2df1b4b022008,0x4b4b1b4b1b9c2df4,0x6b2df04b0e50e0,0x4b004b1e05b995b,0x115a0604b4b2b2e,0x32b300e103352b5b,0xb1b5b04b080e0110,0xb05b0e50e095b1b2,0x1e093e02b5b2b5b2,0x505051b51b52b5b9,0xb5257255525df4b,0x3e1bbc2df4b1b1b,0x4b0e050562df4b2e,0x1e54b555b995b0e5,0x74b505051b51b54b,0x1b1b4b1e54b220e5,0x51e03e1bcc2df4b,0x4b2e55b995b3e50e,0xb2e50551b2e55b5b,0x2df1b0b1e04e59bd,0x1e1b1e50b1b1bac,0xc52e02e50032df1e,0x51b2e54b0b4b0b5f,0xb4b54b595505051b,0xe05e1bdc2df5b1b1,0x9592e050132df5b2,0x5bfc91e54b5b4b5b,0xb86b5b3b5b5b4b4b,0x5df5b5b2259985b2,0x5df75b0e25b57502,0xb7b1b5b5b225b770,0xb2b2b5b7b4b7b5b1,0xf5bc5f4b0941df05,0xf5b281df55b55be0,0x5b5b0e9d2f95b556,0xb51b55b94c2df94b,0xb524b54b5e505051,0x554b6e54e053e1b4,0x1b49ba1b5b990e5b,0xe71b21b1b6aa6a44,0x41b51b5354df21b0,0xd64dfc64df1b4454,0x4b1b4b3e1bbbdb1b,0xdb2df5b2df1b4b1b,0xe1b51b50e1b038f0,0xb995b7b7b1b1b6b0,0x5353515a54540e55,0xdb5520e57521e51,0x2e51b992e1b1e51e,0xa1b5b995b97e56e0,0x1b996aa6a441b49b,0xb91b91b254df1b3b,0xb2b1b91b0e90e1bd,0x7b5951b0e91b0902,0xb3b3b4b997b994b9,0x94b27729982b2b86,0x2b4b991bfb4df94b,0xb5954b0e94b0900e,0xe50e95b994c2df94,0x555df3e51512e512,0xe1b1e51b2e02b3e5,0xb2e0c01df1e05055,0x59be51e2b599e502,0xe51e91e1b1e09b0e,0x592e51e902e55e01,0x415353515a51e40e,0xe590e520e575250e,0x41b4454454040db0,0xe56e02e54941b41b,0xe49b41b3b997b595,0xe93b1b3b1b441e62,0xe49441b0e4db41b1,0x3b3e41b990440e61,0x15a54540e5493b44,0x20e575250e3151e3,0xdb5515d45df91e5,0xa1ba1ba1e51b0303,0x3030303353351b99,0xdf99ec2df597e530,0x9b1]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_1:=[[w284,w2,w4,w0,w3,w1],[w284,w2,w4,w0,w3,w1,w76],[w17,w2,w4,w6,w0,w3,w1],[w17,w2,w4,w0,w3,w1],[w462,w2,w4,w0,w3,w1],[w464,w2,w4,w0,w3,w1],[w465,w2,w4,w0,w3,w1],[w107,w21,w4,w0,w3,w1],[w468,w2,w4,w0,w3,w1],[w199,w2,w4,w5,w0,w3,w1],[w199,w2,w4,w0,w3,w1],[w24,w56,w2,w4,w0,w3,w1],[w24,w32,w2,w4,w0,w3,w1],[w24,w53,w2,w4,w0,w3,w1],[w24,w231,w4,w0,w3,w1],[w24,w2,w54,w4,w3,w1],[w24,w2,w21,w4,w0,w3,w1],[w24,w2,w4,w138,w0,w3,w1],[w24,w2,w4,w6,w0,w3,w1],[w24,w2,w4,w5,w0,w3,w1],[w24,w2,w4,w5,w3,w1],[w24,w2,w4,w0,w8,w3,w1],[w24,w2,w4,w0,w3,w130,w1],[w24,w2,w4,w0,w3,w11,w1],[w24,w2,w4,w0,w3,w1],[w24,w2,w0,w7,w3,w1],[w24,w88,w4,w0,w3,w1],[w469,w2,w4,w0,w3,w1],[w82,w2,w21,w4,w0,w3,w1],[w82,w2,w4,w0,w3,w1],[w288,w2,w4,w0,w3,w1],[w477,w2,w4,w0,w3,w1],[w90,w56,w2,w4,w0,w3,w1],[w90,w53,w2,w4,w0,w3,w1],[w90,w2,w21,w4,w0,w1],[w90,w2,w4,w5,w0,w3,w1],[w90,w2,w4,w0,w3,w1],[w90,w2,w0,w3,w79,w1],[w90,w2,w0,w3,w1,w10],[w478,w2,w4,w0,w3,w1],[w479,w2,w4,w0,w3,w1],[w480,w2,w4,w0,w3,w1],[w38,w56,w2,w4,w0,w3,w1],[w38,w32,w2,w4,w0,w3,w1],[w38,w53,w2,w4,w0,w3,w1],[w38,w2,w21,w4,w0,w3,w1],[w38,w2,w125,w4,w0,w3,w1],[w38,w2,w96,w4,w0,w3],[w38,w2,w4,w6,w0,w3,w1],[w38,w2,w4,w5,w0,w3],[w38,w2,w4,w5,w0,w3,w1],[w38,w2,w4,w0,w8,w3,w1],[w38,w2,w4,w0,w3,w186,w1],[w38,w2,w4,w0,w3,w11,w1],[w38,w2,w4,w0,w3,w1],[w38,w2,w0,w3,w1,w10],[w482,w2,w4,w0,w3,w1],[w483,w2,w4,w0,w3,w1],[w484,w2,w4,w0,w3,w1],[w95,w2,w21,w4,w0,w3,w1],[w95,w2,w4,w0,w3,w1],[w490,w2,w4,w0,w3,w1],[w491,w2,w4,w0,w3,w1],[w494,w2,w4,w0,w3,w1],[w293,w2,w4,w0,w3,w1],[w496,w2,w4,w0,w3,w1],[w36,w53,w4,w0,w3,w1],[w36,w2,w4,w6,w0,w3,w1],[w36,w2,w4,w5,w0,w3,w1],[w36,w2,w4,w0,w8,w3,w1],[w36,w2,w4,w0,w3,w1,w25],[w36,w2,w0,w7,w3,w1],[w36,w2,w0,w3,w1,w10],[w36,w4,w46,w0,w3,w1],[w36,w4,w0,w40,w3,w1],[w502,w2,w4,w0,w3,w1],[w134,w2,w4,w5,w0,w3,w1],[w134,w2,w4,w0,w3,w1],[w56,w2,w4,w6,w0,w3,w1],[w56,w2,w4,w5,w0,w3,w1],[w56,w2,w4,w0,w8,w3,w1],[w56,w2,w4,w0,w3,w1,w10],[w56,w4,w0,w40,w3,w1],[w295,w2,w4,w0,w3,w1],[w506,w2,w4,w0,w3,w1],[w32,w135,w2,w4,w0,w3,w1],[w32,w2,w66,w4,w0,w3,w1],[w32,w2,w4,w6,w0,w1],[w32,w2,w4,w5,w0,w3,w1],[w32,w2,w4,w0,w254,w3,w1],[w32,w2,w4,w0,w7,w3,w1],[w32,w2,w4,w0,w8,w1],[w32,w2,w4,w0,w3,w1,w269],[w32,w2,w4,w0,w3,w1,w10],[w32,w2,w4,w0,w3,w1,w25],[w32,w4,w0,w3,w11,w1],[w297,w2,w4,w0,w3,w1],[w507,w2,w4,w0,w3,w1],[w53,w2,w4,w6,w0,w3,w1],[w53,w2,w4,w5,w0,w3,w1],[w53,w2,w4,w0,w7,w3,w1],[w53,w2,w4,w0,w8,w3,w1],[w53,w4,w0,w3,w11,w1],[w53,w4,w0,w3,w1,w80],[w63,w2,w4,w0,w3,w1],[w63,w4,w0,w3,w1],[w63,w4,w0,w3,w1,w10],[w510,w2,w4,w0,w3,w1],[w512,w2,w4,w0,w3,w1],[w230,w2,w4,w0,w3,w1],[w108,w2,w4,w0,w3,w1],[w301,w2,w4,w0,w3,w1],[w302,w2,w4,w0,w3,w1],[w135,w2,w4,w0,w3,w1],[w232,w2,w4,w0,w3,w1],[w136,w4,w0,w3,w1,w10],[w2,w307,w4,w0,w3,w1],[w2,w535,w4,w0,w3,w1],[w2,w110,w4,w0,w3,w1],[w2,w77,w4,w0,w3,w1],[w2,w180,w4,w0,w3,w1],[w2,w66,w4,w0,w3,w1],[w2,w538,w4,w0,w3,w1],[w2,w310,w4,w0,w3,w1],[w2,w311,w4,w0,w3,w1],[w2,w543,w4,w0,w3,w1],[w2,w544,w4,w0,w3,w1],[w2,w545,w4,w0,w3,w1],[w2,w182,w4,w0,w3,w1],[w2,w88,w4,w0,w3,w1],[w2,w234,w4,w0,w3,w1],[w2,w314,w4,w0,w3,w1],[w2,w235,w4,w0,w3,w1],[w2,w553,w4,w0,w3,w1],[w2,w556,w4,w0,w3,w1],[w2,w202,w4,w5,w0,w3,w1],[w2,w202,w4,w0,w3,w1],[w2,w54,w4,w6,w0,w3,w1],[w2,w54,w4,w5,w0,w3,w1],[w2,w54,w4,w0,w8,w3,w1],[w2,w54,w4,w0,w3,w1],[w2,w54,w4,w7,w3,w1],[w2,w54,w0,w7,w3,w1],[w2,w559,w4,w0,w3,w1],[w2,w137,w4,w0,w3,w1],[w2,w315,w4,w0,w3,w1],[w2,w316,w4,w0,w3,w1],[w2,w560,w4,w0,w3,w1],[w2,w318,w4,w0,w3,w1],[w2,w21,w4,w6,w0,w1],[w2,w21,w4,w5,w0,w3,w1],[w2,w21,w4,w0,w111,w3,w1],[w2,w21,w4,w0,w7,w3,w1],[w2,w21,w4,w0,w8,w1],[w2,w21,w4,w0,w3,w1],[w2,w21,w4,w0,w3,w1,w164],[w2,w21,w4,w0,w3,w1,w10],[w2,w21,w4,w0,w3,w1,w25],[w2,w21,w4,w0,w79,w1],[w2,w21,w0,w3,w79,w1],[w2,w21,w0,w3,w1,w10],[w2,w33,w4,w0,w3,w1],[w2,w33,w0,w3,w1],[w2,w125,w4,w0,w3,w1],[w2,w204,w4,w0,w3,w1],[w2,w64,w4,w0,w3,w1],[w2,w566,w4,w0,w3,w1],[w2,w96,w4,w6,w0,w3,w1],[w2,w96,w4,w5,w0,w3,w1],[w2,w96,w4,w0,w8,w3,w1],[w2,w96,w4,w0,w3,w1],[w2,w96,w4,w0,w3,w10],[w2,w96,w0,w3,w1,w10],[w2,w569,w4,w0,w3,w1],[w2,w570,w4,w0,w3,w1],[w2,w572,w4,w0,w3,w1],[w2,w573,w4,w0,w3,w1],[w2,w574,w4,w0,w3,w1],[w2,w4,w320,w0,w3,w1],[w2,w4,w576,w0,w3,w1],[w2,w4,w579,w0,w3,w1],[w2,w4,w323,w0,w3,w1],[w2,w4,w101,w0,w3,w1],[w2,w4,w138,w0,w3,w1],[w2,w4,w583,w0,w3,w1],[w2,w4,w161,w0,w3,w1],[w2,w4,w240,w0,w3,w1],[w2,w4,w327,w0,w3,w1],[w2,w4,w586,w0,w3,w1],[w2,w4,w587,w0,w3,w1],[w2,w4,w241,w0,w3,w1],[w2,w4,w329,w0,w3,w1],[w2,w4,w243,w0,w3,w1],[w2,w4,w19,w0,w3,w1],[w2,w4,w140,w0,w3,w1],[w2,w4,w597,w0,w3,w1],[w2,w4,w46,w6,w0,w3,w1],[w2,w4,w46,w5,w0,w3,w1],[w2,w4,w46,w0,w8,w3,w1],[w2,w4,w29,w5,w0,w3,w1],[w2,w4,w29,w0,w3,w1],[w2,w4,w6,w5,w0,w3,w1],[w2,w4,w6,w0,w22,w3,w1],[w2,w4,w6,w0,w40,w3,w1],[w2,w4,w6,w0,w37,w3,w1],[w2,w4,w6,w0,w7,w3,w1],[w2,w4,w6,w0,w3,w11,w1],[w2,w4,w6,w0,w3,w79,w1],[w2,w4,w6,w0,w3,w52,w1],[w2,w4,w6,w0,w3,w1],[w2,w4,w6,w0,w3,w1,w80],[w2,w4,w6,w0,w3,w1,w10],[w2,w4,w6,w0,w3,w1,w91],[w2,w4,w6,w0,w3,w1,w25],[w2,w4,w6,w0,w3,w1,w76],[w2,w4,w6,w0,w11,w1],[w2,w4,w6,w0,w52,w1],[w2,w4,w6,w3,w52,w1],[w2,w4,w41,w0,w3,w1],[w2,w4,w70,w0,w3,w1],[w2,w4,w50,w0,w3,w1],[w2,w4,w60,w0,w3,w11,w1],[w2,w4,w60,w0,w3,w1],[w2,w4,w339,w0,w3,w1],[w2,w4,w5,w0,w12,w3,w1],[w2,w4,w5,w0,w40,w3,w1],[w2,w4,w5,w0,w15,w3,w1],[w2,w4,w5,w0,w7,w3,w1],[w2,w4,w5,w0,w8,w3,w1],[w2,w4,w5,w0,w3,w11,w1],[w2,w4,w5,w0,w3,w79,w1],[w2,w4,w5,w0,w3,w65,w1],[w2,w4,w5,w0,w3,w52,w1],[w2,w4,w5,w0,w3,w1],[w2,w4,w5,w0,w3,w1,w80],[w2,w4,w5,w0,w3,w1,w10],[w2,w4,w5,w0,w3,w1,w25],[w2,w4,w5,w0,w3,w1,w76],[w2,w4,w5,w0,w3,w10],[w2,w4,w5,w0,w3,w25],[w2,w4,w5,w7,w3,w1],[w2,w4,w5,w3,w1,w25],[w2,w4,w58,w0,w3,w1],[w2,w4,w31,w0,w3,w1],[w2,w4,w31,w3,w1],[w2,w4,w142,w0,w3,w1],[w2,w4,w142,w0,w3,w1,w80],[w2,w4,w143,w0,w3,w1],[w2,w4,w144,w0,w3,w1],[w2,w4,w144,w0,w3,w1,w76],[w2,w4,w0,w59,w3,w1],[w2,w4,w0,w145,w3,w1],[w2,w4,w0,w78,w3,w1],[w2,w4,w0,w71,w3,w1],[w2,w4,w0,w102,w3,w1],[w2,w4,w0,w252,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7_1 : LevelN true s16_T 7 s16_d_7_1 := levelStep_fast (nl := 1459) (nx := s16_x_6) (decHints s16_P 15318 [0x15353515a54540e5,0x2590e520e57521e5,0xb1b771b1e51e0db5,0x571e56e02e51b991,0x1e81e3b7974b592e,0x4df74b9299277277,0x770700e83b771bab,0x791e791e75754b99,0x924b80081b3b3b1b,0xdf21f2df4e20b557,0xe2df2c02df27bdf2,0xdfcf2df23f2df22d,0xf01df22762df2662,0xe2df0e24b2e259f2,0x47ba5b220b0b0e2e,0xb3be2df15ba7b45b,0xaf2df75b18e2df35,0x22c44dffe2df55b5,0xce2df7b2e275b74b,0x7b2f2df7b5e2df7b,0xbf2df5f2df26e2df,0x5b7b7b5b7e2df27b,0xf712df4f2df9e2df,0xf6f2dfae2df24e2d,0xf2df5b2111df011d,0x259f7f2df25bf0f9,0xf2bfaf2df0f2df5b,0xf0e45b224b225b74,0xe470e4044344da5d,0xe3de42b0e490e420,0x32e41e3b5e06e301,0x490e424400e450e4,0x325e32e429e42b0e,0x2e41e21e01e2362e,0xe470e400e450e43,0xe32e4a9e4342b442,0x615b3b3b5b5e0369,0x61e21e61e1cb5df1,0x1503df0e11b3e11e,0x1603df0e16b0e121,0xe20e1703df3e123e,0x382e24b8b8b4b281,0x39ba33436a5df41e,0xe3233033a85df0e,0xa1e21e01e32b0e39,0x1e21e01e2be31e,0xf00db1b007a5df7b,0x3e3df0010b0475d,0xb0b114df5b04b04b,0x5b0ba0ba803df0b7,0xe0232df0b030302b,0xb1e04b0b4b0b00b1,0xa33438a5df41e300,0xe3033095df0e39b,0xa1e01e32b3320e37,0x5b2b2b5b5e09e35e,0x4001413031b60443,0xdf03b0e0551b600e,0x155673df06b0573,0xb61b686061b160e3,0xb00b505050561b61,0x63634a3df6a44300,0x20e6a9b6a0e46644,0x61331664ba6ba277,0x6d03df62b6a60b55,0xf36f903df66a6a0e,0xdfb03df4b2dfa03d,0x4463636b6a443ab1,0x3ba0e6a9b6a0e466,0x561331665b99a4ba,0xe6a6c03df6860b5,0xa332b2b66a6a0e6a,0xa3df0e302e3da5df,0xe32b0e3ca3df0e3d,0x3e35ea1e01e32b0,0x31e2b1e02b2e05e3,0x5e15e31319b1313e,0x6331e85e109e15e6,0xe132f4df130d6336,0x12b32b320e370e30,0xe1311a16913df16,0xe1312b12b131015,0xa3382b02b0013113,0xe3ca3dfa339a5df,0x2b32b1e380e30378,0x5513301e31316a6a,0x2b2b02b001e2b330,0x5fb1b00aa5df3b00,0x1303c54df0b03235,0x2200c34df7020012,0xdf0b60b4b0834df0,0x113df0b06a0bab13,0x62df0b13031903df,0xb0b5500b00505038,0xb50b054e2df0b2,0x1b00ba5df9d3df0e,0x3ba4df0b030355db,0xb0384df0e010b130,0x4df5b00f84df9004,0xa0bac13df0b60b11,0x130311b1b0b000b6,0x502b5003432df0b,0x55692df0b80b00b0,0xb0e050b00500b00b,0xb02b2b02b2b02b2,0xb90ea4df374df2b,0xb9092b2b02b02b01,0xdf213df0b2b000e2,0x13dfab0b1afaba13,0x1e2bab2ba03dfab3,0xb0332df12b2b010b,0xf0b002b002b02b02,0x2b0e0592df0b413d,0xc6b2b3bca5df3b3e,0x5df2b323882b2b5,0xb0e22b32b3825df1,0x2b5b222b7805df72,0x214df5b2b9605df9,0xb8b03df513df6a6a,0xb2b2b3131812df82,0x2b2b0e81e2b50b50,0x33da3dfa333ba338,0xb328383e303495df,0x313300e36a6a2b32,0x82b3302b5150e031,0xa9b6a0e46682b82b,0x44344636327720e6,0x314dfa6ba014df6a,0x166a66a1e6a6a0e6,0x113df36313013df6,0x5b2df313df5650b8,0x362b69af8513df6a,0x39ba3343da5df41e,0xe320e370e30e10e,0x6a055013312b0e39,0x13151133116a6a6a,0x5052b0505031313,0x3ea5dfa0e382b82b,0x3495df339b0e353e,0x5ea1e31e50e32b2e,0x2b7e31e52b2e5353,0x3ea5df0e39ba331e,0x39a5df0e33b0e303,0xa1e01e32b0e32b0e,0xe05e303e36a6a6a6,0x646a0b1e2b1e02b2,0x20b2e1303011a2b4,0xb90b503022b70b78,0x50df6000b10012b2,0x1101162b62b6869,0xb00b0010010101,0x82b82b2b00b02b0b,0x82823323e15101e6,0x23df1614b2b2b4b2,0x21e103e1503df169,0x20e1223df1823df1,0xb4b280e21323df11,0xa540df4646a0b824,0x70b50322e1303011,0xb9723dfe13df0b22,0x1001e04df423df90,0xf6540df28626000b,0x121010110116540d,0x23df0b220b022010,0x3382826b2df00b05,0xe413344da5df434,0x20e360e310e350e3,0x3443443360e360e3,0xe346464a66464540,0x505050505e363351,0xa34340e33b2b3b2b,0xe383323300e353e3,0x32bbe31ea1e21e01,0x38604431e21e01e2,0x550e0644044030,0x133100473df06b06,0x3e064b62b6267206,0x644636386a443606,0xdfa1ba6a9b6a0e46,0xe361665b99a66d83,0x2672f23df0068160,0x6a66a6a0e6a0e6a6,0x302e31319b1311e3,0x3ee11e61e07e182e,0x1b0bd3df2e00e1,0x5080b030384b0303,0xdf4b6a5b0904b005,0x30312b4b6a4ba033,0x2b0e04b2e0384b1,0xe302b1e0277202b,0xe100e353e3a3434,0x21e0133180e390e3,0x11331131316a6a1e,0x1e21e01e23813312,0x9b0e322e302e3a33,0x21ea1e31e21e01e3,0xe31e23231e01e31e,0x3f2e302e3a0e32b1,0xe0065df5e32b4e3c,0x82b1e37e03e35ea1,0x240e2383373e382b,0x250e211323211a24,0x6180e272320e180e,0xe26050df6050df16,0x11211818162b62b1,0x21e2b1e28812b812,0xe30e4131e43382e,0xe310e360e300e35,0x6404044344360e36,0x2e365e3034646464,0x34340e378785e036,0xe370e310e353e3a,0x501e3a380e390e31,0x72e351e32ea77a05,0x87850505050382e3,0x404403031b604437,0x73df03b00550e064,0x4b68606133100603,0xa4430063e065b696,0x64464463636a3df6,0x62772f73dfa1ba6a,0x96a602f00613311e,0x1df4b66a6a0e65b6,0x6a4434b4bd1f4b66,0xb6a0e4661413639b,0xa3bac83dfa1ba699,0x66b160e3611e64b,0xe6a0e6a64b6866b0,0x632b5b2b5b669690,0x3c3f13a25df1363,0xf160e120e370e303,0x191310101e1a16aa,0x82b1e01130e1315b,0x3ff3df33783a3a3,0xdf4b6a81e380e303,0x331e0133160eaa33,0xb5b1e02b2e35b991,0x15e31319b1311e35,0x9e105e11e61e05e,0xf4b0323001b03b2e,0x205502203031d4d,0x4b6a802200d34df7,0xb433df6a4bac33df,0xe03962df4b130314,0x8005b995b0e084b2,0x4df574df3e01b5e0,0xb7e05050e010504d,0xbff1df7bb33df7b5,0x4b7b733df4b1e05,0x5b02b9e0a6f10e01,0x1b07b2e04b5b4b,0xb13535d4df5b0303,0x3df005794df50010,0xf5b6a5b04b04b03e,0xb2b2b5b6a5bad33d,0xe03632df5b130315,0x2b93e04b885b0994,0xb5b3b5b5b2b2b5b0,0xe3df5b7d4df5b996,0x373925df5b5b3234,0x25b7905df75b2121,0x15b2b4b7b6a6a882,0xb2b3a41df5b135b3,0x2b5b089f05b98982,0xe3a3a38990e899,0x36a6a8328383e303,0x85b335e081e31313,0x6a644649b6a1995b,0x36327725e3dfa1ba,0x2e6a04df6a443446,0x66a631316a1e6a6a,0xdf060633df8433df,0x6965b87b6a84f733,0xe353e3a34340e3,0xe01331e120e370e3,0x1313131696a6a6a1,0x8995b7e091133113,0x3ff3df5e302e3a33,0x1e91ea1e09b0e393,0x94e31e91e37e03e3,0x350e30e4131e40e3,0x360e320e360e300e,0x646404044344310e,0x92b5e0369e346464,0x353e3a34340e33b9,0x390e320e370e310e,0xa992ea05501e310e,0xb005050396e351e3,0x40e32b992b050052,0x70e300e353e3a343,0x1e310e390e310e3,0xe375e3a99aa77a1e,0x12b1e679785e0392,0xb004b1e1c3f14b19,0xdf160e1282823328,0x3df1e1603df16a43,0x12b0e121223df174,0xb4b820e14b0e121e,0x1a7b4646a5b81e28,0x3df135b3943df2b1,0xbe13df5bbf3df154,0x7832fd3df8b55b58,0x67b67b1661e12278,0x2b12b162b65b2862,0xf11943df2b112181,0xb643df5b28825b20,0xe28228225bf2f2b2,0x3211323211a24240,0xe290e20e100e252,0xdf64b1e21e010018,0x121121101016850,0xe01e21e0201e201,0x3011303011a0404,0x1e120e07020e0505,0x2b65b6864b1e0100,0x1101101010010016,0xa2e141182b85b8e0,0xf0e190e120e170e1,0x116e401e41e1ed3d,0xb00b00b00b8e11b,0x53e1cb5df4111e80,0x190e12118d3df0e1,0x3e19e41e1dd3df0e,0x81e20e1353df2e12,0x41182e24b8b8b4b2,0x70e17d3df0e153e1,0x7e19e41e1a1120e1,0x5b2b2b5b1e80e16b,0x3e463e4daf1e41e8,0xe403e434e493e43b,0xe63b2e6753df66a6,0xb653df1e3b0e66b2,0x88001e3b7b2df2b2,0x22a181a034dfa121,0x248f7872280b550b,0x4a01b084b8934df8,0xbfb3b8004afba43b,0x81b3181ae53df313,0x53df000e8baf3b2e,0xe08805e2df2b2b8,0x1a674dfa10b11b1b,0xf5ab0ba0ba10f1df,0x4b5d3df0bab5894d,0xf9ab5b4b95f584df,0x1bcd3df5bab9094d,0xadba4763df4a01b0,0x653df1bdbdb1b004,0x31732df1a063df31,0xcdc2b1b263df1b2b,0x2b2b06b163df6b0d,0xb0e0792df88853df,0x8cd4df0e83b802b2,0x1a205dfa1216d3df,0x82f1f78722822a18,0xa4a5c3b83b885b99,0x318363df3b5c3b84,0xb3b1e83181a463df,0xe82b063f0853df86,0xf8b055001b0082b2,0xb992bad3df8be25d,0x1ba0a1515501012,0xe040404a0a2b1b2e,0xb03101a0312b08b0,0x302b800d53df1e02,0xcf1aa12ea101b10e,0xaa61e0aa2b1aa1a6,0xf6a6aa6a6a63a0e3,0xdf1b0801b0e1753d,0x80ea3aa1b01b0263,0x8363df36baa3a33b,0x3df1a010010e382b,0xe03ea1a6b1aa1a35,0xea6b6a6aa6a6a61,0xf6b080bafa6a339b,0xb03a3006b2b0163d,0xba8a3a3aa82b86b1,0x146e1a3e19b45e13,0x1e40e132e132e131,0x41e85e01e42b3e40,0x44da5df5e404e404,0x3e00e4406df2e43b,0x4062e061e0433e4,0x63df963df3e45e04,0xf5df0e41e3b2e48,0xdf11e4165df34414,0xe490e4244ac442b3,0x61e21e6de44d3df0,0x1e21b0b1b0b1e21e,0xdf00b0bcd5df7b0b,0xb3dffa3df0b0265,0xb4b0b6b0b0ba0b0b,0xb40b40b1b1b0b4b0,0xb173df61b1bdb0b1,0x73df0b60b6273df0,0x3b0e0b5bf63df0b0,0xb0b5b0b1b0b4b0b,0x5df34414ef5df0e4,0x46b441b3df11e436,0xfe41b4420e470e,0xb1b0b1b0b1b0b9e6,0xb555b3b3b5b1b0,0xb4741b0b0b42480,0x20b71b70b20b0b22,0xa40b40b1b0b1b0b2,0x61b1b51b50b41b0b,0xb1b060b6a73df0b0,0xb6b0b550b0b3beb0,0xb1b50b1b56e2df0,0xb0b40b41b000b55,0x1b0e0ba0b0b4941b,0x1b0b91b90b0b1b0b,0xb41b0ba40b40b1b,0x73df0b061b1b51b5,0xe0b000b1b060b6b,0x1b1b0e5892df0b3b,0xb3b83b2b83b3b50b,0x3b41b305df1b4246,0xb5b995b2770e21b4,0x6063b3b4a4a5c0e3,0xe3b6b50b50b3b7c0,0xdf160e301003b6b2,0x6962d3df68606ea3,0x1b064343304046b,0x404041b060e066,0x873df5054e06006,0xe4063b03b00973df,0xe41b449b0e454402,0x45e01e41e50e41b2,0x11e41e3b7e45e545,0xe4a41450e410e434,0xe4a0e490e420e470,0x5301e4a3e452e431,0x51b366a36366a363,0x1e41e3b51b51b51b,0xdf0e450e410e4341,0xe429e4cc442449b3,0xb5b1e21e61e21e62,0x60e451b41e25b6b6,0xc42c421e41b0e464,0xb23b1e2441e61e42,0x1e22e44b6b6b4b23,0x4b44a5df443b223b,0xe4242c42c464649,0x83df64b64427e44b,0x2c63df1b1b4b1e67,0xf4b3b24423b23b1e,0xdf2e2fb223b1e23b,0xb5e254e29b1e28a3,0xe1b22a2e23b1b3b1,0x1b1beb3e23b1b3b2,0x4beb083df4b903df,0x1b4b7e2df2e23b22,0x3df004bdb4b1b4bf,0x4ed4df4b4b40b49a,0x550b4b3df0b4b44b,0x194df94b5b1b1b0b,0xa44b4aac3df5b4b9,0xb1b4b1b4b1b49b4b,0xfa64b6883df4ba61,0x4b4bcafa03df383d,0xb1b23b74b7224b6b,0x4b1b4b4b1b69f4b1,0x3e46404ae5df444b,0x42c42c424ac1b41b,0x2e21b0e2441e626e,0xb21b6b1b4b23b21b,0x6ba3df160e361663,0xfa64343364641b55,0x6cc3df62b6a6ab3d,0xaa6a0e6a0e64640e,0x1b383df1b1b0e6a6,0xfa6ba4b23b7a722a,0x2e25c22bb1df583d,0xe294e29b5e2aa3df,0xb6b3b6b3b6b3b6b1,0xc3b6b3b4b22a2e23,0x1e2b03df7c583df7,0x681df1e24b6b6b4b,0xe43b224b6b6b4b2,0x4b3e4242c42c4646,0x21e63e420e4cc4b4,0xe21b6b1b4b6b4b3b,0x10e6443b3b3e23b1,0x3df00613363353df,0x43364646b696a68b,0xba6a2e6ec3dfa643,0xa6a0e6a66a464649,0xf6bcaf861df083df,0x72a26b6b1baa483d,0x8b1b983df663ba72,0x996b0e1b551b8b00,0xb2c454551b41b46b,0xb1b983df1bfc3df1,0xb4b0e1ba6a64a4a1,0x1b72721b26b6b1e1,0xe5df2e46441b6b3b,0x5df2e49b0e422e4a,0xe21e61e41e21e64a,0xb9d983df4b1e4271,0xe43415e472e24244,0x1470e4a0e450e410,0xe431e4a0e490e424,0xa301e4a4472e402,0xf0703b3636363636,0xe473b73b02b0b83d,0xa0e450e410e43411,0xb0e490e420e470e4,0x5502e472e455e41,0x1b751b1b06060606,0xb3b73b73b51b51b5,0xb46b4b3b42480083,0x27720b550b223b43,0x4ba43b4a3bfb1b1b,0x3b3b193df3b3b49b,0x83df4ba64b1b3b1b,0x1b1b0e3b4ba64b6f,0x991b3b3b1b5b995b,0x9b5b5b40b46b005b,0xb56b55b0ba0ba454,0xe1b4b5b4b5b6b0b5,0x5ba45b4a653df6b0,0xba691b91b4b4b49b,0xb2b2ba65b6093df5,0xe1b4b5b3b5b995b6,0x160e361661b96b90,0x3364641b5567a3df,0x6bb3df6866ba6434,0x4649ba6753df1e6a,0x6aa6a0e6a0e6a646,0xe83df4ba1b2b0e6a,0xb899a995ba3b3baa,0xb4246b5b6b5b85b2,0xb75b0e2a4749b5b5,0x4a3b6b5b5b225b76,0x3df3b3b49b5ba45b,0xa6a693b95b3b3b29,0x81df1b5b5b6b3b4b,0x93b5b5b995b6b1b7,0xe4be5df2e46445b9,0xe69b440a5df5e427,0x193df3b1e61e4645,0x44b6b6b4b1e41e3b,0xe41e3b293df3b43b,0x9b0e496e46b4e493,0x41e91e3b1e4649e6,0x12e4943b2e41e91e,0xe4a0e450e410e434,0x64a41490e420e470,0xa0e400e4a0e430e4,0x304490e4a0e4a0e4,0xb03b36363636360a,0x4343b993b0906b03,0xf30a494a4a4a4046,0x636363912df0b93d,0x93df03b0593df363,0x3a33b99793df0906,0x3a39696a6a61e01e,0x3e3493df3301e39b,0x1e902e3037e04e39,0xb2e3993df3893df3,0x3411e43633d1df33,0x70e4a0e450e410e4,0xe464a0e490e420e4,0x550492e41b2e455,0x1b51b51b06060606,0x43411e43b993b595,0x70e46b0e450e410e,0xe464a0e490e420e4,0x3b773b9e6492e479,0x13b7976b3b4b994b,0xdf0e153e130e140e,0x130e120e170e12a3,0x4646460e14119b0e,0x5e17a3df11464646,0xb2b2b6b1e86b2e18,0x53e130e140e11e86,0x20e130e11a3df0e1,0x14115a3df0e190e1,0x114646464246460e,0x3df21e125e1ba3df,0xf8b8b9a3df20e88a,0xe18828aa3df28b2d,0x11b0e133e130e140,0xdf0e190e120e170e,0x640e0460e14113a3,0x18111b2e14646464,0x1b08080e1ea3df2e,0x51b1e4a0b1e801b0,0x20b0e41630b36b16,0xb51ba0b26b70b73b,0x1b440b46469b6b90,0xb1b41b1b41b41b44,0x23df63b60b61b641,0xb1b0b1b0b6b66b6f,0xb3b6b6b1b0b1b6b0,0xdf1651b1e4a0b3b6,0x1b220e41630b36b3,0x3df4b3df0b2270b5,0xf93dfe93df90b97b,0x1b42441b440b4646,0x3b20b61b641b41b4,0x1b2202f68b3df626,0x23b21b0b1b0b220b,0x22440a5df424223b,0xe250e2123232127,0x463b0e270e20e43b,0x440e244243b43b46,0x3df6bb3df643b43b,0x4b1e24b66b61e2c0,0xa2e33b2e24b6b6b,0xe3daf3a31e91ea1e,0xe04e393e300f3301,0xeb3df31e902e3037,0xf34d1df2e3fb3df3,0xe411442e13935d1d,0x41130e411492e485,0xe470e420e450e46b,0x10c3df614490e4a0,0x3b883b6161616166,0x461e48993b6b996b,0x14494e43b5e46b2e,0xe450e46b41430e4,0xe6f91e4a1e470e42,0x96b1b3b1b3b9e644,0xe461e43b993b1b9,0x420e46b0e46b0e46,0xe490e46b0e43b0e,0xe450e46b41430e41,0x4490e4a0e470e420,0x23b3b21e626621e6,0x13b3b296b26b996b,0x4112e475e411442e,0x450e43b3df41130e,0x41c3df0e470e420e,0x16616c3df614490e,0x772c3df3b6161616,0xbf5c3df3c3df3b3b,0x3b74c3df3b9b2df5,0x75e4ac2e461e43b7,0xc41430e4144ac2e4,0xe470e420e450e4a,0x3b9e64490e47c3df,0x1b6bf1b8c3df1b77,0x4496b44a5b73b73b,0xa5df4246b46b4646,0x16446b445b4cc3b4,0x865df3dc3df9c3df,0xb553df1453df635b,0xf55b5bc3df4b3df5,0x5b73b22e63dfd63d,0x3df6cc3df60e4227,0x3b25b66b6263b2d0,0x3f6b6bac3df5b23b,0xcc8e45b223b225b0,0x30e412e4cc4472e4,0x20e450e45b3df414,0x64490e4cc0e470e4,0x7b6b6b7b3b773b9e,0x1e411442e173b73b,0x1130e4112e482e45,0xe470e420e450e4a4,0xb0101514490e41b0,0x1b0610d3df010613,0x283b83b51b51b585,0x1b41b46464472442,0x21241b41b4424424,0xe41b0e250e212323,0x1b61b63b0e290e20,0xb1e24b62d3df61e2,0x2e404e41e21e1b21,0xe412e41b2e42445,0xe420e450e4a4143,0x5504490e41b0e47,0x1b1b51b206062602,0xa1b3b23b251b51b2,0x1b41b46464491b44,0x6441b441b41b41b4,0xb51ba1b1631b31b1,0x21b71b71b20e1b51,0x64b63b61b61b60e4,0xb4b3b5b7e1b5b66b,0xe412e41b3e458e45,0xe420e450e4a41430,0x5504490e41b0e470,0xb51b51b060606060,0xfa44a0b1e3b51b51,0x40b104144050da5d,0x114a4a4a4a440e04,0x20b0e19b1a1303a0,0xa90b9aa0b2a70b7a,0x101b11a011b63df,0xdf0b00b00b010101,0xd3dfab2df00b05d3,0x30e461e482d0df86,0xa0e4a0e400e4a0e4,0x30e410e4a0e4a0e4,0x70e4241450e4a414,0x360a304490e4a0e4,0xdf03b03b36363636,0x244221e3b02b09d3,0x424424a4a1641447,0xb12132322114a4a4,0x90e20e180e250e23,0x22112211a1a180e2,0xad3df4b1e2a81aa1,0x2e434e41e24b57f,0x430e412e4a2e4244,0x470e420e450e4a41,0xa3230304490e4a41,0x3df2802366a36366,0x9a44aa828202b0bd,0x4a4a4a4a4a164144,0x9b1a13a3aa1144a4,0x7a2a253dfa5a50ea,0x11a1a1a1a1e12a7a,0xf5b4b884ba6b11aa,0x85b5b94f2b2bcd3d,0x4a3e402e434e482b,0x450e4a41430e412e,0x490e4a0e470e420e,0xb366a36363630301,0x11e3b02b07b03b03,0xe19b1612b5df140e,0x3f0e11e61e260063,0xe190e1211c6f11b,0xb00b1e29e1153df,0xb3b5df0b7b0b1e20,0xb7b60b60b0bdb0b1,0x2df0b7b5b6002df0,0x2b0b0b300942dfc3,0x3df0b1e04b0b4b0b,0xe0b000b2b010b10e,0xe100b5b0e04b0b80,0x3e19b1614b5df140,0x2b112af0e16e6006,0xbde101120e170e1,0xb1e800b00b00b0,0x6d6f0ba60b60b0b0,0x231710e012155eb8,0xb00b22070e02003,0xe0550310b100310,0x9e2df0b2b0b5500b,0xb60b0b000b50b05,0xb1551b1b6d6f0ba6,0xb2b003031910e010,0x310e090e00b00b00,0xb0e0550310b100,0xb00e5992df0b80b,0xe87c86a6a86b3b85,0x1810405df01212b0,0x3df85b9982770e20,0x50b50b883131882e,0xe10140e182b2e82b,0xe132e15e605503,0x151100e100e120e1,0x5e11e8505050509e,0x1f43df32e15e61e3,0x11e87e35e131106e,0x6a6a5332e51b10e0,0x1053df5050e36a6a,0xe102b1001058f100,0xe3df353535537e50,0x101e10140e182b82,0x5df54e15e605500e,0xe120e100e131e155,0xe106e150e100e130,0xa01e85050505002,0xe3dfa2e033040e04,0xc83dfa2baf73dfa5,0x70e0200e3101e310,0x330330e090501020,0x3e3df2e030303030,0xb1df2b2b4e3df1e0,0x500e101e10140e1c,0xe153e11e6266205,0xe100e120e130e13,0x5021e125e15110,0xe040a0828250502,0xfa2ba2a822e03304,0x120e3101e310d83d,0x30e090e080227050,0x2230303003023303,0x140e182821e02200,0x464645400e141e13,0xe130e153e14646,0x151100e100e120e1,0xe8505050501e105e,0x9b1616b5df140e11,0x53e11e61e21e63e1,0x3df11211a23df0e1,0x1e20e17e3df7e184,0xa14df3e25b2b2b5b,0x3e280081e27b5df2,0xdfeb4beb00c30df,0xee4df1e27d224bc3,0x31e237e250e230e2,0x2205d8ce3df081e0,0xa4f04bae2df2e28,0x1b8b5df4bb14df1b,0xd4ba64b6a4bdb4b,0xb1d5f4b640df4b6,0x4b14b15f4df4b4b1,0x94df54b0be13df0b,0xb5b00523df0b4b5a,0x43df5b4b9294df94,0xb314b1ee3df4b316,0xe3df4b004b4b02b2,0x74b7224b2b2b04bd,0x2b2b0961df4b0028,0xb169b5df1614b4b0,0x3e1041df11600611,0xf16f4df121c6f010,0xe20e101124e1743d,0x4b38201e204b200,0xa16ab5df1618202b,0x10151bd116336131,0xe12b12b131b23df3,0x2b000e1311313130,0xb32b32b387332230,0x2bb5df2c14df2282,0xf7ce30df82b2b81e,0xb2b2b4b1e27ce30d,0xe2415df5e2ad224,0x222b82b81e290e23,0x1f8fe3df2b831e23,0x2b4b2981df1e22b0,0xb5df140e18224b2b,0x1e260063e19b161c,0x311c6f0e153e11e6,0x23e1843df0e190e1,0x4b281e20e1c3f3e1,0xdb5df16182e202b0,0x6f4df0e11e616b16,0x2b12b3e121823df1,0xb2e12b0e121843df,0x4b2b4b821e1c3f2,0xe188231e281e202b,0x13311a16eb5df160,0x10100e1636330d36,0x131c43df312b1913,0x2e03132e13311313,0x118373323282b033,0x1bfb5df8bd14df1b,0x55008b600a8b1b8b,0x15501012b992b0e0,0x8b00e43df08b15,0x2b1e02b0e031312b,0x7e102b807202022b,0x3df36e11e61e31e0,0xe01e3031e137e114,0x210e23b211e32b31,0x16a6a63371e2600a,0x243df7220e322102,0x2b04b03302e2121,0x61375f77371e20e1,0x6a06df0b5df565df,0xa600a353df1703df,0xdf63300fa6a6a6a6,0xe3323df01001493,0x943df4b12b7e3df1,0xdf4bd43dfb43df8b,0xde3df4b046f80ce3,0x3df4b0330013f2b0,0x3df4bdb1df82b8fe,0xd1df7d1df783730f,0x6116162e16143e16,0xe1123df0e153e19e,0x3df0e130e130e170,0x3df0e19f3df0e184,0x3df0e180e170e1e0,0xdf8778333df0e1cf,0x6178786af2b2b3f3,0xf6763b6c0f6c0f16,0xdf18f3df16c0f6c0,0xdf1cf3df18171023,0xfa82df774f3df543,0xb2dfb4fdf3df6f3d,0x240e27fbf7af3dfc,0xa33a429b2a20c5df,0xba2ba1e2373df00a,0xf0e250e2121e3124,0xdf0e272120e3f13d,0xf383323323030843,0x61df1e2330f8ff3d,0xfb1df2e202b04b2b,0x60e161e16140e1,0xe1c6f0e133e16e6,0x43df0e190e130e17,0xf2e1711f03df2e13,0x4df07080e1104d,0x5df140e1787808b0,0xd66462e142e131cb,0x3e164640d6464640,0xe170e1d13df0e15,0x2e1043df0e190e13,0x804df2e1711013df,0x4df8877504df80e1,0x4df8db2df8b8b60,0x103e10140e187877,0x130e153e15e60550,0x100e100e130e100e,0x5000e102e102e151,0x1b3b878785050500,0x4b86d3f4ba64b6a8,0x2281812b4b812188,0x4b310027720b550b,0x88084b08831812b,0xb2b1b08805b995b0,0xb6d3f5ba65b6a5b1,0x12b5b5b10b1992b5,0xb5b52b55b0b30315,0x310e02b5b2b5b2b0,0x9902b2b315b12b5b,0x80990e04b885b990,0x2b5b4b86a6a82b3b,0x2b5b81212b82b899,0x822872b782323171,0x90e831812b5b315b,0x95b2b0b81df05b89,0x3e16140e18990e89,0x12b0e153e16e6006,0xe197e131120e170e,0xe189980905b08081,0xe105e13e31e61e05,0xe31e037e1e33df33,0xa6a600a6b162b617,0x100196339969696,0xe32b8187e3df12b,0x90804bf33df92b9,0x3e199333e9033009,0x6621e60e161e1614,0xe12b0e153e11e62,0xb1130e190e120e13,0xb28820e191125e12,0x40e188292b22b992,0x16e60060e161e161,0x20e170e12b0e133e,0x2e131e1d45df91e1,0x8081e193e18112b,0x13140e189980902b,0x464d3f66460e141e,0xe153e164642b646,0xe190e120e170e12b,0x992b1e80e197e130,0x3e10140e189982b,0xe130e153e15e6055,0x1130e100e120e100,0x505050500e106e15,0x9e63e16140e18998,0xe170e12b0e153e1,0x2e173e130e190e13,0xb82b992b87780e19,0xe343a3a2e387972,0xe301e3a992ea1e04,0xe303392e3131df5,0xe310e370e320e31,0xb992b1e02b2e0339,0x1e040e343a3a2e32,0x323304e3a99a2aa2,0xe320e350e303395e,0x20023390e310e310,0x343a3a2e382921e0,0x1e32ea77a1e040e,0x310e303382e377e3,0xe380e3b9f71e311e,0xea33a78785e03390,0x2473df00a48aa480,0xdf833185ba2ba2a8,0x8382303033818065,0x508833882b33838,0x20e3227878122b85,0x382282202b05b280,0x1e040e343a3a2e3a,0xe300e301e32ea77a,0x380e371e3ae3df81,0x311e350e300e380e,0x3310e380e393f71e,0x240e2a33a78785e0,0xba1e2573df00a42a,0x3030331233124ba2,0xe252123838332332,0xdf0e290e20e3c6f0,0x2b04b2b0f1e2c23,0x43a3a2e30c1df2e2,0x31ea2aa2055040e3,0xe350e316e323354e,0x390e32b0e310e320,0x33a8282505020523,0xdf00a45baa42b0ea,0xa2ba4ba314dfa673,0x30303312b3315b5b,0x5b332b335b32b32b,0xb72b25b2b2b50501,0xd61df04b0e322b75,0x5b02b2b0114df5b0,0x3a2e35b0e2b214df,0xa63df340e3439b3a,0x3df3354e35ea0550,0x350e312e32b2e3be,0x10e32b0e370e320e,0x1e2b500500505033,0x4044334413443443,0xe3031e4646464640,0xe310e303362e365,0x3360e360e360e32,0x4434433b2b3b2b5e,0x6642404044334413,0x323301e31e46464a,0x310e320e350e306e,0x1e020023360e360e,0x4313344344338282,0x6464040daf344334,0x63301e31e46464a6,0x20e350e302e362e3,0xe03310e360e360e3,0x4a043403b2b3b2b5,0xa4a4a44044014504,0x330109b033104a4,0x430303030330e033,0x514df02070e0200e,0x2b3b714df7e090e0,0x485e4042e144113b,0x1341144114d6f2e,0xe404010101010010,0x4df0e470e420e450,0x3b83b5e04490e481,0x2cb5df2442243468,0x440e2442404a1427,0x332123b233124a4a,0xdf36330e23323030,0xb0e250e2352f6465,0x1e23b0e290e20e43,0x113b2e202b04b23b,0x40d0e40d42e160e4,0xd0e40d0e480e420e,0x1616134114411440,0x661565df612613b6,0xe420e450e4414df4,0x4490e4914df0e470,0xb14df23b88a14df2,0xdf2eb2df7bfd14df,0x2b4342b63b828c14,0xdf4a404a149a44aa,0x1644a44a4d3fa1c5,0x3030332b169b2b33,0x5b332b62b3363636,0x25b2b2b5050514df,0xb04b0e422b75b73b,0xb02b2b0e14df5b03,0x115b2b2b3bf14df5,0x482e4d3f1e42e144,0x61341144111e42b4,0xdf46612b61616161,0x470e420e450e4614,0x3b883b4490e42b0e,0x80e01b83b83b1e2b,0xdf83b4afba43b4a0,0x2df13031003b82c5,0x21f03b3b2e036c6,0x982df882df040422,0x1df7002200550424,0xdf0e080a2f04b225,0x800ce2df2b2b024,0x43c5df4a0db0e01b,0x1b1bdb4c5df4adba,0x36d32df1303100,0xb002b0e0dc0e02b,0xdf682df0404514df,0x1df04b0550404782,0x7f900e14df5b0035,0x92df88024df02b01,0xa0e83b83b02b1e0a,0xc5df83b4a5ca43b4,0x1d12df2b3b2b3b85,0x3b2b36d41df132b3,0x2df3b714df2b2b1e,0xdf3b43b4223b3b48,0x3b7223b42426f651,0xf14df5b3b2451df7,0xf0024df5b61f93b9,0x2b3b0e83b2b0d81d,0xb1b1d5df0b7b0b8,0xb6c5df0b7b0b0bdb,0x5b4b7b0b102df0b7,0x82df175df0b00b7b,0x424df0b0182df0b0,0xdf0b932df965df0b,0xcf4b0b224df0be32,0xb0b70b0b5b124dfb,0xdf5b0b4b0be81df0,0xb924df4b0e0b0f2,0xb0b5b0b5b0b220b,0xe2853df7b024df7b,0xb429b2a2de5df240,0x24df220b7b324df0,0x32125b7b7b5b0e28,0x32282df212885df2,0xe20ba12df524df0b,0xb40f624df5b2ccf1,0xe28f2df2e273f225,0xb1e25b0b724df0b1,0xb1b2d5df0b774df0,0xcc5df0b3b0b0bdb0,0xb4bc24df0bfb0b1b,0x2df275df0b00b1b1,0xf0b00b0672df0bb6,0x4df0f32df0b8c65d,0xb20b200a8f4b0bd2,0xb70b7292ab4df0b0,0x9394df90b0b550b0,0xb20b0b0f2df5b0b,0x4b0e5220b7144df7,0xbfb3bfb50b4b550b,0x3b0b424fb21b0e23,0x2ac5df23b0e20bfb,0x1e4df23bfb3b4b1e,0xb208082626e75df2,0x2e4df0e2a1b23b23,0x1e21b5750b1f2df2,0xb35f3b4b1e2fb23b,0x1b41b1ba43b4a003,0xbdc5df3b1b50b0e5,0x6d62df2e01b3b1b1,0x2df53b0e0550050,0xf6b6b324df55ac5f,0x52c4f553b1e52f2d,0x55134df4b522570e,0xf3f52c0df3c0df,0xe5df21e4df2e53df,0x334df3b001b2a2ae,0xe21e0323b6f201e2,0x62f04b2231df203,0x3f2df22b0e210202,0x4b27d204e205050,0x7c5df6a1b008c0df,0x51b1b56a1bafe5df,0xfe62df130310e1b5,0xdf0e0500e503972d,0x858588d0431df331,0x4f2df2b2b524df55,0x552255d24df581e5,0x885b7f54b2ca1df7,0x722fb3b49b2a4242,0x6985df2a23b4b2e2,0xe27207082772262,0x27275f2df26b21b7,0x74b7272725750b27,0xa2a3b262807fd0df,0x82132313b001b272,0xdf00e201e2022003,0xe206f2df22b2cd2,0x2085f04b7d025050,0xb551b21b21b3b21b,0x2021b551b27721,0x2055020020550282,0x345df21e2df50e25,0xf54b2e27257f2df2,0x518f54b7272525d4,0xa20f5df240e28008,0x2fb220b550b429b2,0xf232123b1b3b1b0e,0x55032b3f212a85d,0x3e2722080827d1e2,0xb2e2528f2df0e29,0xbfba43b4a1e250b5,0x1b4b1b3b3bfb3b49,0xdf62ba65dfa60e3b,0xb3b08083beba6072,0xb23b27b997b1b1b3,0x3df3b003df442443,0x50b50b1b3b3b1b10,0xdf6abaf01b1b7272,0x6ad02dfa1f5df8c5,0xfb01b083dff34df,0xdf13031593df03b0,0xe3df4b0e034af172,0x4df0e081e04b0e0c,0x23302029f2df9962,0x800303df0203df33,0x1df07202025051e0,0x2f5df22e4df2088d,0x3b1b2044df26b26b,0x2df28b2b22b23b1b,0xdf20808911df22d7,0x8f2df4b24b5e2a71,0x25750e0b0e2244df,0x3f5df9c5df1b1b5e,0x2e01b551e1b51e1b,0x551e0e72df272df,0x2df99724df0e553f,0xf55ff2df5ef2dfaf,0x50b72521e54b5553,0x1b2726b23b3b23b2,0x87228282b2823b77,0xdf724b290e272070,0x70e25750b0e27403,0xfb1b2c5df3b82272,0xbfba1bac5df3ba28,0xbfb1bdc5df1b1b29,0xdf3b1b3bfb1b0e21,0xf8b65df334df2193,0xf8113df81b82372d,0xf34df8848f77504d,0xdf20e1b0e7433df8,0xdfde2df2044df824,0xc24df51b757fbbf2,0xd7f7e34df1b67f1b,0x1b1bbc5df1b21e07,0x72df0e022e1b6e52,0x55751e01e502e524,0x44df22e2df50e2df,0x85e50e2ee2df22,0x3b1b3b1b75577e28,0xf72e2080805507e2,0x857571e273e23e2d,0xa12f43ba0b812f3b,0x3b0b12f3b3b0b40b,0x183df3b7f44df73b,0x4df10b3b12f3b12f,0x8a44df0b30b18394,0x8a11df778e3df80b,0xb0e7533df8d44df8,0xdf20b2b82df1e720,0xf2dffe2df90b5e44,0x4df0bb82df1e70b8,0xaffb2df0be44df74,0x1b74d0df7b44df7,0x4f5df240e2953df0,0xf221b551b429b2a2,0x1b254df1b0e2354d,0xe20550321232124b,0xe2042f04b2b11df1,0x2df0e273e270e250,0x25e4f54b0e25228f,0x46a0b10011c1df2e,0xdfa1bf5f5dfec5df,0x3b660600b469b902,0xf301161bf61bf676,0x1130b3f3af11d65d,0x10e12df11d65df0,0x307720b0e1010101,0xb9e54df554df0b20,0x700bed2dfdd2df90,0xaf00b0954df0b00e,0x2e46470cf7a54df8,0xb1e4744fb1e49bfb,0xe6b85dfe65df664f,0xb21e7fb2fb446442,0xd2df6b6b264df541,0x4df471b3e41e7fba,0x64643cf4864df776,0xf5dffc5df44a0b4,0xd5df440b44fb51b,0x1b41b4741b44fb1b,0xdff65df3564df164,0xb462df362df16c85,0x4df686760b61b630,0xe720b0e4633df696,0xa64df364df0b21b1,0xbbd2df9d2df90b9,0x4df1b0b1b0b1b1e7,0x40a00330755f766,0xba3ba3b77a1e040e,0x33010a85df033103,0x30300300330e0330,0x4df02010e0201e30,0x4df2e073e090e0f6,0xf7b3c5df7b72b727,0xdb7b1bdb0b1b763d,0xe0b7b4d5df0b40b4,0x5b1b4b7b8d5df4b0,0x4df65bdb7b1b7bdb,0xf7b67b6185df7b5e,0xf1df07b213df994d,0xb1b6b6b7b874df00,0xb1be92df3b3b7ba1,0x4b1b6b6b1b5950b1,0x9db5b7b4b7bb84df,0x44d5df4a0051b91b,0xdf50b0e51b41b1ba,0xe1b2e5df1b1b1e5,0x5500506242df2e0,0xb324df6b56b56b0e,0x4b56b4e5f92df3b3,0xf955db5b552a1df5,0x4dfa063df007b597,0x2dfabf5df5d5df5e,0x73df001b173dfa20,0x3f00e3df0b02babd,0xe02b0e0303452dfa,0xe05b0e8f04b002b0,0x10c32df02b0e02b0,0xfc51df8f4df424df,0x59002b050e00a2d,0xdf00974df4b002b0,0x90e05b06a1df5a1,0xf5df6d5df6a1b055,0x551b1b551b6a1bac,0xdf442df130310e1b,0x6f0502b505503552,0x5f52df52b02b0e00,0xa2df88524df162df,0x5071df5d24df1e51,0x55a74df4b1e52b1e,0xe55b5ea1dfda1df,0xbdf5df5b3b5b0e59,0xb5b1b7b1b5b5c5b6,0x85df5b2b87b5b4b7,0xb2b2b5b652df5b8d,0xff11df4b0b41df05,0x5b5b220b995bb74d,0x75b0e25770be35df,0xb5b5b225b7d05df,0x81df5b0bd94df5b5,0xb5b995b99c74df5e,0x4adb4c5df5b994b5,0xe5df49bdba48d5df,0xb1b0e4b1b4b1bdb1,0xdf375dfa64b1bdb4,0xb94dfa6642df6e85,0xf095f0604df313df,0x27b6b6b733df884d,0x4df0b2777b7824df,0xb44b84df364df26,0xa2dfda2dfca2df44,0xbf61dfc24df1b1be,0xb0e1b6b6b1b50b50,0x9684df5b784df7b7,0xdf6adc05b4cf9e7f,0x1b6a302dfa3b9d5,0xf130312babb83df0,0x4b0e02b0038742d,0x64df00b277202b3e,0x2df01b2df330330f,0xd5f02b005050e02b,0x2c3b4b3b4b0905b0,0xb84df1b3b602df4b,0xf4df8150df4b4b1b,0xdf4b84b8f85df4b8,0xf05cf04b413dfc94,0xf4b0b33f4b4b984d,0xb4b20e4b770b924d,0xe4ba84df5950e0b4,0x1b1b5990e5b0b0b0,0xe1b552e1b3bad5df,0x5500508842df2e00,0x57a2df27725ed0e0,0x5ed3e54b0e58a2df,0xbdb001b5955b50b,0x1bef5dfcd5df47ba,0x1b0b550b40b9bdba,0x5b1b991b1b4b1bdb,0xf095df475df3010b,0x302af942df1c32d,0x5b0d5f04b2b052b5,0xb74b20b0e900900,0x90e50b50b0e524b7,0xa47b4a5b995b550e,0xe91b6b2e5df49b6b,0xba67b62b2ba695b0,0xb7b990902b2b92b2,0x1b91b91b2a2df3b3,0x7b994b5950b1b1e9,0xdfdd5df6a6b01b99,0x1b6b996b6a6baff5,0x31693df06b00db0,0xb003852dfa42df13,0x4df093e09004b002,0xd2df003a2df8862,0x90500991e01d2df0,0x2c1df99b74df5900,0xad1df00d74df04b,0xed5df1b1b09bd1df,0x91b1b552e1b006df,0x42df2e01b551b1b9,0x553e05500952dfb,0xf49f245df724df59,0xd2df53d2df554a2d,0x2e59955171df54b6,0x9f554bc9f99c74df,0xb4b6b3b4b3b4b59f,0xe2b84b991b94b3b6,0x902b2b90e2b84b80,0x2df94b94b2772990,0xe94b5950b4b0e98d,0x6b163df2e00e95b0,0x2df6bfd5df874df,0x884df6b1e0f63df4,0x13e0db01b0caf6b,0x2e0a52dfc42df10e,0x5e0de3df2e0575df,0x51df984df124df09,0x54e0fc2df0b92dfa,0xe5df1b0b7e051e0,0x1b52e1b2e50b1b1b,0x2e50d42df1e01e5,0xa84df0b59502e52e,0xdf52d2df5c92df0b,0xdf2b02b01b8e55d2,0xb3e5df994df1b263,0xb551b073df502df1,0xb383df1bb94df1b1,0xb012b2b1b1b2b1b1,0xb52dfe42df12b2,0xb0831df2b2b00e2b,0x2b2b575df2b002,0xdf224df2b062df2b,0xe5d92dfb51dfc94,0xb9552b52b2b52b2b,0x1b2b001b1e2b5592,0xb1b5b6b1b4e5df6b,0x5b95596b2e94b1b6,0x2b02b0f42df2b2b0,0x5b2b05950e090090,0x94d2df90e54b5b4b,0xb6b1e9552e97d2df,0x3a4dfa0ba53df2b2,0x6b4a4df0b40ba6b4,0xb996b26b5a4df20b,0x30b1c22df32b10b6,0x22b0bb12df2b2b0b,0xe22b992b2521df2b,0xdb0b2270b56a4df2,0xa4df2252c2df70e9,0x22c2df1e90b220b6,0xdf46a0b1001d9f29,0x7f1dfa6b106df5e5,0xb666b0606b0b469b,0x5df30116966b6866,0x11302af052df1167,0xf11775df675df2b0,0x100101012b0f12d,0x92df70b7820b0e10,0xdf0b503099db0b22,0xbc82df080b80e24,0xf3c2df00e90374df,0xdf66b1661899aa4d,0x6866b68f1df6b6e5,0xdf1775df2b16966b,0xfa4df9181812b152,0xf88a24df833df2b1,0x3c2df99374df392d,0x4a0b4646899da4df,0xdb51bef5df7e5df4,0x4db1b8e5df440b44,0x41b941b1b41b41b4,0x6195df875df32b16,0xb630bb22dfa22df1,0x962b63b62b0b62b1,0xf70b73b20b0e42b6,0xb51b1e9db0b2192d,0x7b1b1e90b1b0b1b0,0x6b1e49b6b2e43b99,0x44e62b2b661e4944,0x9541b1e91e3b4464,0x1b493b443b1b3e49,0xa1e040e040a00330,0x6b99a483dfa9b4df,0x33010095df03310,0xe30303030330e033,0x10e0db02070e0201,0xdf998b4df095e050,0xf43ba0b82b3b85c1,0xf1dfa6b206df9e5d,0x3b0b6b3b0b40b9b6,0x32b10b3b994b3b77,0x22df18295df975df,0x82b2b0b30b922df8,0xe72b99887782b0b,0xe9db0b24b1e720b,0x1e90b4b1e70b54b2,0xb6b4b2e3b7974b4b,0x4e82b2b883b773b3,0x74b9299277277877,0x91e7974b3e799775,0x562e51b51b10e017,0x961b6861b40e545a,0x5113511051155116,0x4df50e1010101013,0xe5494df0e580e534,0x5db52570e520e590,0x1e0899eb4df55953,0x21b1b240e545a2e5,0x15351502e51b991b,0x22552e21e0200235,0xdb52270e522591e5,0x16c1df2925590e5,0xe545a562e51b10e,0x151161b61b6761b4,0x101013511351151,0x594df5573e50e101,0xf525b9f7553523e5,0x75c4df5590e53c4d,0x51bb53df001b765f,0x245ba1b47ba1b1b5,0x1b7b1b1b21b9c4df,0x5df3015b05505b1b,0x2df1112df595dfa7,0xb2e5f0230312df21,0x4f55db5b0011f005,0x555b2271df52559f,0x4e275b74b2255f4f,0xa51b2e51e05b224b,0xe52e1b771b40e545,0x574e55e035153512,0x2570e522e5694df5,0xc4df2590e5ac4df5,0x26551b10017c7f7d,0x61b0e262242a240e,0xf21123211015161b,0xdf012211221132b3,0x22327250e2081b75,0xe15aa0df54b0e25,0x1e280e290e2]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7_2:=[[w2,w4,w0,w649,w3,w1],[w2,w4,w0,w47,w3],[w2,w4,w0,w47,w3,w1],[w2,w4,w0,w183,w3,w1],[w2,w4,w0,w128,w3,w1],[w2,w4,w0,w254,w3,w1],[w2,w4,w0,w352,w3,w1],[w2,w4,w0,w354,w3,w1],[w2,w4,w0,w22,w3,w1],[w2,w4,w0,w39,w40,w3],[w2,w4,w0,w39,w40,w3,w1],[w2,w4,w0,w39,w3],[w2,w4,w0,w39,w3,w1],[w2,w4,w0,w12,w3,w1],[w2,w4,w0,w40,w8,w3,w1],[w2,w4,w0,w35,w7,w3,w1],[w2,w4,w0,w35,w7,w1],[w2,w4,w0,w35,w3,w1],[w2,w4,w0,w35,w1],[w2,w4,w0,w37,w3,w1],[w2,w4,w0,w111,w3,w1],[w2,w4,w0,w261,w3,w1],[w2,w4,w0,w15,w3,w1],[w2,w4,w0,w675,w3,w1],[w2,w4,w0,w7,w8,w3,w1],[w2,w4,w0,w7,w3,w11,w1],[w2,w4,w0,w7,w3,w1],[w2,w4,w0,w681,w3,w1],[w2,w4,w0,w8,w3,w188,w1],[w2,w4,w0,w8,w3,w11,w1],[w2,w4,w0,w8,w3,w131,w1],[w2,w4,w0,w8,w3,w79,w1],[w2,w4,w0,w8,w3,w85,w1],[w2,w4,w0,w8,w3,w52,w1],[w2,w4,w0,w8,w3,w1],[w2,w4,w0,w8,w3,w1,w80],[w2,w4,w0,w8,w3,w1,w10],[w2,w4,w0,w8,w3,w1,w25],[w2,w4,w0,w8,w3,w1,w76],[w2,w4,w0,w8,w3,w76],[w2,w4,w0,w8,w11,w1],[w2,w4,w0,w8,w1,w76],[w2,w4,w0,w74,w3,w1],[w2,w4,w0,w682,w3,w1],[w2,w4,w0,w684,w3,w1],[w2,w4,w0,w51,w3,w1],[w2,w4,w0,w51,w3,w1,w10],[w2,w4,w0,w51,w1],[w2,w4,w0,w51,w1,w10],[w2,w4,w0,w148,w3,w1],[w2,w4,w0,w148,w3,w1,w25],[w2,w4,w0,w3,w163,w1],[w2,w4,w0,w3,w112,w1],[w2,w4,w0,w3,w185,w1],[w2,w4,w0,w3,w48,w1],[w2,w4,w0,w3,w213,w1],[w2,w4,w0,w3,w130,w1],[w2,w4,w0,w3,w89,w1],[w2,w4,w0,w3,w186,w1],[w2,w4,w0,w3,w187,w1],[w2,w4,w0,w3,w708,w1],[w2,w4,w0,w3,w709,w1],[w2,w4,w0,w3,w75,w11,w1],[w2,w4,w0,w3,w75,w1],[w2,w4,w0,w3,w188,w1],[w2,w4,w0,w3,w11,w1,w10],[w2,w4,w0,w3,w11,w1,w25],[w2,w4,w0,w3,w717,w1],[w2,w4,w0,w3,w718,w1],[w2,w4,w0,w3,w131,w1],[w2,w4,w0,w3,w719,w1],[w2,w4,w0,w3,w79,w1],[w2,w4,w0,w3,w724,w1],[w2,w4,w0,w3,w189,w52,w1],[w2,w4,w0,w3,w189,w1],[w2,w4,w0,w3,w85,w1],[w2,w4,w0,w3,w65,w1],[w2,w4,w0,w3,w52,w1],[w2,w4,w0,w3,w728,w1],[w2,w4,w0,w3,w729,w1],[w2,w4,w0,w3,w1,w61],[w2,w4,w0,w3,w1,w113],[w2,w4,w0,w3,w1,w62],[w2,w4,w0,w3,w1,w268],[w2,w4,w0,w3,w1,w114],[w2,w4,w0,w3,w1,w736],[w2,w4,w0,w3,w1,w115],[w2,w4,w0,w3,w1,w737],[w2,w4,w0,w3,w1,w269],[w2,w4,w0,w3,w1,w739],[w2,w4,w0,w3,w1,w164],[w2,w4,w0,w3,w1,w10],[w2,w4,w0,w3,w1,w740],[w2,w4,w0,w3,w1,w91],[w2,w4,w0,w3,w1,w25],[w2,w4,w0,w3,w1,w741],[w2,w4,w0,w3,w1,w742],[w2,w4,w0,w3,w1,w76],[w2,w4,w0,w3,w1,w743],[w2,w4,w0,w3,w1,w744],[w2,w4,w0,w3,w1,w745],[w2,w4,w0,w3,w62],[w2,w4,w59,w3,w1],[w2,w101,w0,w3,w1],[w2,w46,w0,w7,w3,w1],[w2,w46,w0,w3,w1,w10],[w2,w6,w0,w37,w3,w1],[w2,w5,w0,w15,w3,w1],[w2,w0,w37,w3,w1],[w2,w0,w15,w3,w1],[w2,w0,w7,w3,w79,w1],[w2,w0,w7,w3,w1,w10],[w110,w4,w0,w3,w1],[w88,w4,w0,w3,w1],[w21,w4,w19,w0,w3,w1],[w4,w19,w0,w3,w1],[w4,w46,w0,w3,w11,w1],[w4,w6,w0,w22,w3,w1],[w4,w5,w0,w12,w3,w1],[w4,w0,w22,w3,w1],[w4,w0,w12,w3,w1],[w4,w0,w40,w3,w11,w1],[w4,w0,w40,w3,w1,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7_2 : LevelN true s16_T 7 s16_d_7_2 := levelStep_fast (nl := 1459) (nx := s16_x_6) (decHints s16_P 7432 [0x8240e545a2e50330,0x153353351ba1ba2a,0x30380032331533,0x5221e52255221e38,0x590e52d4df51270e,0x1b6551b100182825,0x655df516861b61b6,0xf1d75df01813df01,0xf5574df01010252d,0xfc4df585f24df505,0x6551b1001412df88,0xb6861b46a1b46a1b,0x12b51661b1b661b1,0xdf11c75df30112b0,0x110101302af352,0x50f11d75dfc75df,0x854b3592b55db5b0,0x505f2b55574df5b5,0x5b0e124b787825b5,0x889d0df2b883d4df,0xba40e545a2e50330,0x3353351ba1ba1ba1,0x30303033153315,0xe5794df3e51e304f,0xf5d4df552570e523,0xb7d4df1591e54d4d,0x544510417c1df2b2,0x4a4a4a445544a544,0x351135115115114a,0x1031f100103b1001,0xdf23e5894df2e50e,0xf5251a1df71e5ad4,0x8cd4df5590e5bd4d,0x44544540408ad0df,0xbae5df42445544a5,0x3512e541b41b41b1,0x520e41e020023515,0xe59b2521e5220e52,0x5590e5dd4df52271,0x54450404003b23b2,0x5df41b445544a544,0x1b1b6b41b41b1bbe,0xe45e035153512e54,0x2570e522e56b2e50,0xb6b3b6b5590e59b5,0xf244224541b40463,0x40e2442442720f5d,0x23212055041b41b4,0x6261e2323b2123b,0xb0e251e27250e206,0xe290e20e4580f54,0xfb0e460e4641e23b,0xe43b0e423e4fb0e4,0x4141e644fb0e4fb0,0x4fb41e626623410e,0x1b774df23b1b252e,0xdf0e470e4241b8bf,0x43b23b24490e40e4,0x41b5e41b5e453e40,0x2e02e404061e01e5,0x6f445f41e54541e5,0x443b0e43b41e3be,0x41b1e41b1b4e4544,0x4400662e041b1b2e,0x3b946b1e542e52e0,0x5f6b2e43b43b441e,0xdf404db61e3b0e44,0x6f5df41b4541b863,0xb1b8f5df41b4db1b,0xdf6f75df0605504d,0xf59bf5db060602f1,0xb3bfd4df53b5134d,0x63df404db65f1df3,0x7f5df44a1b4541b9,0xf41b44db91bef5df,0xf441b1b4db1b9f5d,0x5044dbdb1b1baf5d,0x695df085df301605,0x6304f1df3f1df16,0x55db5b0066006606,0x5db5b53b54b5596b,0x5b73b25b559bf6b5,0x3b3e4df5b0e424b7,0x4643b5bbd0df4b3b,0x3e4db0e4db0e460e,0xb1e4db1e43b0e43b,0x3410e4141e644dbd,0x3b1b3b52e4db45e6,0x70e4241b6b1b7b1b,0xe3b4491e4dbdb1e4,0xb4a1e3b5c3b3b5c1,0x6df3b3b41b5ca43,0x6062b83b85c0e3b3,0xf5324df3b6b3b7c0,0xf3b43b4223b5f81d,0x27724244a1df3a1d,0xa7f93b93e4df5b3b,0x6aa33b6b2e3b6b5b,0x3a60ea806df506df,0x1df10e3133532ea3,0x3f8f931df5e3bd93,0x852b1e53510e52b3,0x386f81e31e2b3373,0xa2e31e2b32b32b0e,0x3a30ea606dfaa1e5,0xe3f8f5e35332ea2e,0x1e52b53531e532b5,0x32b31e2bb9f386f3,0x21b55aa33a332b0e,0x429b2a2906df240e,0xa2ba22a2de4df0e2,0xa85df2331235304b,0xf2c8f22332233212,0x1f8585df3833b31d,0xf250e2127250e234,0x20e352b54b22371d,0x2b0e2ee1df0e290e,0xb55aa33a8c1df0e2,0x1dfa706dfce4df21,0x3530e83dfa2ba2ce,0x3b31dfc8f485df32,0x52372f2b685df32b,0x252b5a74df2371df,0xe0a2e3a3de1df22b,0x1ea2aa240e343a31,0x1df1e324e300e303,0xb0e32b0e3f31dfe3,0x1e0200212e300e32,0xb0e311e3ee4df233,0x5100182823390e32,0x61b286240e545a2e,0x511351151151161b,0xf10012041df10013,0xf5220e52520e1051,0x5ee4df2521e5a94d,0x590e54f4df53271e,0xaa1b55aa33a82825,0xba7f4dfa45baa42b,0x15b35305baa2baa4,0x332b12b095df2b33,0x330e2b335b32b32b,0xdf54b1592b55db5b,0xb25b552b555b5471,0xb2b5b0e322b75b72,0x43a31e0a2e3a35b2,0x3e300e3035ea40e3,0xe3141df0e3ee3df,0x12e300e32b0e32b,0xdf71e3be4df2335e,0x2b3310e32b0e37a1,0x40e545a2e510011e,0x1151161b61b6861b,0x10101351135115,0x22e52b2e50e102b1,0xb3590e52b52570e5,0x3b6b363df2b82b82,0x3df9f4df6a6a3b2b,0xb310e2b82e3df858,0xe2b3f41df09f132,0xdf882b2b341df16f,0x220e2b5091df5524,0x4b1df3b1df2b32b3,0xb1df72b7222b323,0x2b0e82b2b5b995b2,0x46a0e6b06df6682b,0x1e6a1e6a649ba646,0xa36cf6136316aa6a,0xb94df5651b81b0e6,0x6a277a7de4df2a1b,0xdf3634464433f4df,0xf89f4df6aa6ba7f4,0xe5a10e3162b6bf4d,0xa6a6a6a40e343a31,0x3bd13312e3115116,0x52b2e50e132b1331,0x9f71e3ee4df2331e,0xb82b3390e32b0e3b,0x341e32e4ace43482,0x5e5454362e361e34,0xb1df71e4cf4df244,0xd91e4df4df2b1e45,0xe27b3b7b2e3b44f,0x25b5b2e23b24243b,0x2b83b83b226435df,0x3b3b7b299f535df2,0xc3b223b2a3b0e27b,0xb887995b223b2e25,0x270e2424a40e25c3,0x78277226a23b4b2e,0xf27722591df1b287,0xb70e29a2df77664d,0x7975b77227272726,0xf2a435df2463df2b,0xf2b3b2b3b6b2a05d,0x2b0e232380e2022d,0xf2691df025b5b0e2,0xe2fa2df2b2b074d,0x222b2ad2b3e28218,0x3b272a6283b7995b,0xe2722313182b3b77,0xf77274df2791df01,0xd727219f70e20b2d,0x535df27975b2272a,0xb6b3b6b2b05df21b,0x2b8d8f22c41df023,0x5b4e2891df0e22b8,0x6f273f891df0e25b,0x7995b22c05df2e29,0x23b773b2721b3b2,0x2991df5287787228,0x72720a1df73e270e,0x82b3b87975b22772,0x42a240e23b6b3b6b,0x2b85b995b0e25c22,0xad1e2321232122b8,0xe273f250e25b9982,0xe292272e25b995b3,0xe90e3b4a4a6b3b1,0x982b93b2ba6a695b,0xb91bb91df1b7b2b9,0xc97b93b997b997b7,0x99729299723b0e9c,0xb6b96b6b6a6a6b2b,0x2b793df93b995c96,0x3137e3df5b1122df,0x2b2bfe3df4b2b35b,0x66f0624df95b0e98,0xdf998b4df9b74df0,0x9280e98989899ec2,0x6b1b99cd1df97272,0xb3b996b6b90e6b1b,0xf2b99890e2b02b02,0xe9c74df5a9f5724d,0x96e1df983f0e95b0,0x9727283f1e97e1df,0xb993b277223b3b29,0x8277228823b773b3,0x1df145df28778899,0x74b4b994b27722e9,0xe2ae1df7270e24b7,0xe21e3b1e82272771,0x3e21e75e21e81e75,0x9e1df72e21e70e27,0x85c6b5c5df3b8722,0x23b5c6b306df3b6b,0x3b5c6b2e2a6b3b2a,0x89f4df8293df3b6b,0xdf828a05df2513df,0x27b86b88f1f77704,0xf191dfb05df824df,0xbaa2df77764df276,0x7b0e70e6b7b6b6b7,0x3b6b82b3b8796b97,0x7972e926b3b23b6b,0xe9282b22b82b86b9,0x1dfc05df299772b2,0x797794c2df2e9229,0xe2be1df98e1df90e,0xdf6bc53df2b2b6b0,0xa240e2773df6b6e4,0x994b0e2015df2242,0x2bc12df2b1e3df4b,0xb2f5f1e232123212,0x3e273f250e22b992,0x93e24b994b2571df,0x6b16610e292270e2,0x262242a240e266b6,0x1321181816964b0e,0xe28191211211321,0x20e14b994b3e2825,0x6460e2922723290e,0x24472442243b43b4,0x2b62b64943b44244,0x696261e232123212,0x994b3e23b250e22b,0x92270e290e20e44b,0x2873df00aa33a0e2,0x2315df0e242a240e,0x331230304b99a22a,0x33e21df233223312,0xe2f71df250e23938,0xe30904b2279f202,0xf0e290e2721290e2,0xdf32ea6a6aa3ac1d,0xb103893df3a33eb3,0xf3df4b1e313c3f4,0x9330338e01e393e3,0xdf383e31e9738919,0x73df00aa33a39dd1,0x306b99a2a215df29,0x23932b3e21df3230,0x2090d74df2e71df0,0xea1e0a2e3ac1df29,0xa2e3fb3df3a31e91,0xf3df3301e3993df3,0x2e3037e04e393e30,0x9393f3dd1df31e90,0x1b551bd53df001b3,0x2815df2242a240e2,0x321205504b991b0e,0x2b2f21df1e23212,0xb0e251e27250e209,0x292270e293e25954,0x554e01b554e1b0e,0x9750af1e93e594e5,0x3b61590af2520e59,0x766766763b63b816,0xdf816963b467746a,0x1177117711881395,0x1917371137bf3df7,0xf50e757644df2e78,0xe70e15c2df99e74d,0x3b1e877973727791,0xb40e747a73b2e71e,0x3712e7871e83b993,0xe7b34df789983717,0x74df20e757c44df2,0x727794e76c2df99f,0x551b8103b0177975,0xb467746a76676676,0x1011011015161b61,0x5755701013011301,0xf5084df557735275,0xd15df2e70e15fa0d,0x3b7b87b3b87790e7,0xf3b7055df73b3b7b,0x45ba7b43ba5b683d,0x4df83b5b7b3b3b5b,0x779e3df8613df8af,0x183f15df188031df,0x4b5b88225df8835b,0x1df5325df25b4b77,0xf284df5b55b73f39,0x5b5b77f1b0df325d,0xe74b775b5724b772,0x3b2e71b551b80082,0x3b1b3b1b40e747a7,0x1730170770870550,0x5527557557080830,0x71e52b0df54b5577,0xe7025df2e7705df,0xa2e73b00aa33a772,0xdf303ba3ba40e747,0x3317337337380495,0x70c34df738383317,0xdf201750c54df707,0x805df70e302b0384,0x617790e7725df2e7,0xa5b6763b67b67b16,0x1662b665b46a7b46,0x1132b1181712b12b,0xb774b5b112b1135b,0xdf8b58b554df5b4,0x2b2b484df5b55b7f,0x722b7725b5b3b0df,0xa33a0e1772b775b3,0xa40e747a2e73b00a,0x733733730303ba3b,0x34df738383317331,0x7750854df70770d,0x905df70e302b04b5,0x411720e7925df2e7,0x474474aa3b4a1a6a,0x3b4a4aa447744274,0x3711711711a81aa1,0x64df2e7a1a13711,0xe25df584df50e757,0xdf2e70e17c2dfabf,0x41b46467790e7d25,0x7442744744740e1b,0x676868641b41b447,0x1b78686371637167,0x41e1b20e7571b2e7,0x7790e7f25df2e70e,0x44744743b43b4646,0x8643b43b44774427,0x8637163716767686,0x50e757164df2e786,0xe76b70e44b6b6b4b,0x745c4647720e79b2,0x61e44b4e49b4b0e4,0x4df7e34df0e6442e,0x864df1b4f0df1b26,0x223f784dfba2df44,0xb1e77b41e7275c7b,0xb46460e46b2e4946,0xb44a5b4743b46b46,0x4df6446b445b4496,0x35df1686769af6bf,0xb5b666b6635b1630,0x35df364df5b4b774,0xb55b5f0df3f0df51,0xb5b87f6b6b684df5,0x74b775b7724b7725,0x5e42445c2e464e47,0xe41426621e61e45c,0xdf423b3b21e63410,0x47b6b6b7b52e4464,0xe45c43b23b272e42,0x6a0e6c06df664490,0xa464649ba66a1e6a,0x636313804df61a66,0x964df8f34dfa6a0e,0xa9b4df6b884df060,0x7315dfa286b6a1ba,0x635dfa66966b7a72,0xe1bbb66464336434,0xb1b983df1b983df3,0xb08b41b4a49b1ba6,0x1b51b50e1ba6a608,0x5df1b26b6b3e1b6b,0xdf6b996b71b72781,0x51b454835df1b735,0x1e010011b6b41b45,0xb63b40e040a06767,0x1101101100100163,0x3057e0101301130,0xb35df01e70e11e02,0xa3b00aa33a0090e0,0xaa45baa43baa3b77,0xb732b830305baa3b,0x3383383318331832,0x2b50f64df5b0704b,0x725b002b005b502b,0xe3772b775b1722b7,0xe343a32aa21e0a5,0xb6e320e301e31ea4,0xe052e30320021e32,0x82312e3415df3231,0xb16613310e32b382,0x67746a7676763b63,0x11711818163b63b4,0x2e78181371137117,0x11e2b50e757174df,0x3720e72b2e72b70e,0x3a327621e0a10e31,0x13013316a6a40e34,0x3200231312e31121,0x372720e11e052e30,0x1e301fe43390e32b,0x4041e01e34342e30,0x2b441e74741e052e,0x1b4408f91e4d35df,0xe0552e00e1b552e,0x75772721e522e575,0x80e528f2e59528f7,0xb3b771b1b551b800,0xb1b1b45ba1b43ba1,0x8070805505b1b1b3,0x54b0080083018301,0x5b259bbf55db5b57,0x724b7725b55bbf55,0x51e00e5774b775b7,0x40e545a521b1b21e,0x5351520021e51e1b,0xdf52e255221e0351,0xf2752255221e5d94,0xe5e35df596f2145d,0x7a2e71e3b1e85590,0x12e71e81e3b40e74,0x7144df71e8371737,0xf4b20e757ab4df2e,0x5df1e74b33f245d,0x5720e7e35df2e7d,0xe545a527721e51e,0x351520021e51e1b4,0x52e2552521e03515,0xe5e35df57272572e,0x41e01e501fe45590,0xdf43410e4c04df41,0x41e54543e51e0133,0x45df745df441e747,0xa2e344be0df91e46,0xea40e343a31e71e5,0x3731e53531e5ce31,0x13390e32b31e7b9f,0x63b66b66b3b163b6,0x9469b9a966966967,0xf12b2b1393df9469,0xb8171f3df12b222d,0xf391139119119112,0x84df9d82df77434d,0x950e9591a4df2e9c,0x7729379299779779,0xb6b82b3b80e193f9,0x3b2e93b773b3b6b3,0x782b82b840e949a9,0xdf39193912e98987,0xd84df9e82df77534,0x795929597a4df2e9,0xb012e72957297797,0x96861b6551b6b102,0x469946a96699661b,0x11001101010151,0x585634df30113011,0x5db9559955e84df9,0x982e9505df955993,0x2b001b0e17929792,0x91b921b6b21b551b,0xb02055040e949a2e,0x3019301900900922,0xb95595592871df52,0x922922922559955d,0xb00aa33a0e279227,0xe949a2e96ba6ba6,0xb32b3322df02b304,0x3319331933933932,0x4df90971df0834df,0xf9ba4df9909909f8,0x5df99501950ea4d,0x3a0e379297922e96,0x9a2e92a826b00aa3,0x3393832303040e94,0x9280233193319339,0x25099509a4df9090,0xe37912792292292,0x4a4aa406df4a1641,0x9449a9944944994a,0x422df1aa1daf9449,0x13911911911a1a1a,0x9f82df88934df391,0x9592b4df2e9094df,0x979115df922e950e,0x46460e11d1df9792,0x4941b41b40e1b41b,0x61b6449944a94494,0x391696962b63b61b,0x1b2e91b91e1b3916,0x79297922e950e959,0xb4246b46b46460e4,0x449944a944944943,0x69696263b22b62b6,0xdf923b3b23916391,0xe9593b4df2e9194,0x799b922992299225,0xb1e010010e497922,0x40e040a069696866,0x110110101001001,0x50305ae030113011,0x661e17020e0201e9,0x96969286266b66b1,0x1812b12b1469946a,0x2391139119119112,0xb4df2e9294df9288,0x29922992250e9597,0xe19793279415df92,0x9696a6a1e0a10e31,0xdaf340e3439b3a36,0x113313c3f1301331,0x952e3037e02e3119,0xf372e3415df3231e,0x1e3daf01fe40e193,0x52e4045e04346e30,0x472e4715df4241e9,0x1e6b1e2b4942e1df,0x40e949a2e926b6b2,0x3912e922b2b21e2b,0x2a71df345df23919,0x59ab4df2e9394df9,0x2279229229225979,0x91e1b1e51e00e279,0x5e01e540e545a51e,0x94e593e535153515,0xfe45957520e5251e,0x3410e4145e01e501,0x472e4241e94545e5,0x91ea1e5a2e3e6f49,0xdf340e3439b3a31e,0x3532e593e5ce3c93,0x372e3a15df3231e9,0x21e3b1e83935e1df,0xe840e747a71e9277,0x371737171e927721,0x757ab4df71e92772,0xe40e22e72292250e,0x4149e64e493e46b5,0xb4df41e91e73410e,0x4944741e79752e4d,0x3a31e91e71e0a2e3,0xe3d93df340e3439b,0x2e3035e08e373301,0x1e039393f3731e75,0xe545a51e91e71e5,0x5351535155e01e54,0x5df015955751e78e,0x1b6551b563df1066,0x10101516961b686,0x84df585a34df0101,0xdf01899e05df595e,0xb6551b663df10765,0x10101516961b6861,0x4df585054df01010,0x33a899455df59549,0xba3ba3b77a3b00aa,0x1df73ae3df830303,0xf070c55df38383fd,0x2b7f55df02b0e55d,0xdf6a3e3a31e03a37,0x5e30336a6a6aab06,0x32b2e3551df6e39b,0x3b3e31e02b2e0303,0x3a31e2b32b2e33b,0x6a6a6aac06df6a1e,0x3e3465df3307e3a3,0x2e37e02e39b5e32b,0x3633b33b3e31e2b0,0xa2e06df2e75df0e2,0x3f0b000b22e02df2,0x2b65df22c73df00f,0x224bf3fa65df4b0e,0x3e2b3fb6f22b71df,0x2021e0cf2df0e22b,0x231df1e200b00b2e,0x7ba0b1e20cbf04b2,0xbf06dfd06df185df,0xdf0b802df702dfa7,0x3df007b0b000b273,0xf5b4b7b375df4be7,0xb2b0b5b0bf2b2b0b,0xaf452df942dfa3f2,0xbf85df4b965df0b2,0x2b2e05af4be51df0,0xb2b0e00b00b02b0,0xa1df0075df4b002b,0xb002b005b09a1df8,0xaa73df00a5b2b2b5,0xfa2ba2a985df2a33,0x2b71df020330f83d,0x3485df202b0275df,0x2b32b3f31dfe31df,0xb73df00ae9f22b23,0x883dfae85dfaa33a,0x5df0330093dfa2ba,0xb0475df0c71df0c6,0x1df3385df285df02,0xdf32b32b3ba1dfaa,0x31e0ec1df2b2bd85,0xe03032ea2e32ea2e,0x32331e02b03e3031,0x82b3bd7e3a85df5e,0xa2e31e032b1e382b,0x303b93df3a3e36e,0xe3032e0575df2b3e,0x2b4e3685df585df5,0x31e2b2e3095df5e3,0x2b31e1df30e1df3e,0x43b4246b46b46463,0x263b22b62b64946b,0xc95df23b3b22b696,0xb29f95df28c2df99,0x4a404a4346fc1df3,0xdf0ea5df304a4a4a,0xa5df363636363522,0xdf02b0ba5df03b0a,0x19b62e13b2b3bca5,0x1923df0e19b5df0e,0x3df0e1db5df0e121,0xe10b5df3e127e1a4,0xb281e21e61e21e60,0x1614182e24b8b8b4,0x12181913df1ab5df,0xaf70f1a06dfeb5df,0x8424382df41b5dfa,0xb5df2407f45b5df4,0xdf8b5df2d71df887,0xb5df29c2df15ffb5,0xdf664640d1df828b,0x664410e4144e6b06,0x582df1e40e6c06df,0x4144cb5df5e420e4,0x2c5df81e41c5df0e,0xb4cbb4c5df1e41e8,0x1e41e85c5df84a4b,0x62e06df2ee5df0e2,0xf7c5df0b22f72df2,0xf3b3bfa5df0b622d,0xf4b2641df1e2e23d,0xb223b224b60f8c5d,0xdf0e22f5df3e29bf,0xc5df2fb0b3b0bdf2,0x24b0b9c5df0b2e2b,0xdf3b4b0e2ac5df2,0xf5d5df60b1e23b0c,0xdff06dfd06dfbf5d,0xbe52dfd52df6c52,0xe5df6d5df0b803df,0xf7ba13df0b722df3,0x5df4b7b1f1df7d5d,0xdd5df5b4b741df9d,0xbb33df5b82ffd5df,0xb9bdbdb7ba0f90f0,0x4b3b0b3b4b6c5df0,0xc2dfac2df5b6a2df,0xdf0b7b0b4d5df0bd,0xe5dfed5df4b0bad5,0x2df5b90f0b4e5df0,0xf5b4b7bbd5df4bac,0x4b5b5bdb7b7b3d5d,0xb13df6fe5df65b4b,0x61f5df6263b26446,0xb2fb44fc5dfc33df,0x5f3f5df2d5df23b3,0xce5df43b42bc2df2,0xdf63b23b241c0df4,0x3b66446c13df6cf5,0x3df6ff5df6033df6,0xcc5dfdb447e5dfd3,0xdfcd5df092df3b3b,0x3b43bdc2dfa0f006,0xdbdb46f5df7f5df4,0x1e63b1cf3bdf5df4,0xb41e61e4642e62e4,0xb3b3b1bdc5df3b49,0xb1e5df3e40d5df41,0xf5df5e42441be1f1,0xe48f5df9f5df4e40,0x41e3b306df3b41b3,0xe61e41e644e0df1e,0xb3b1b3b49b2e4645,0x5df41b6b1b2e5df1,0x5df5e4af5df9e48e,0xb43b2e41e3b2e4ef,65]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_d_7 : List (List Nat) := (s16_d_7_0 ++ (s16_d_7_1 ++ s16_d_7_2))
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := (LevelN_append s16_l_7_0 (LevelN_append s16_l_7_1 s16_l_7_2))
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 635 = s16_d_7.length := by decide +kernel
def s16_d_8:=[[w30,w2,w4,w0,w3,w1],[w14,w2,w4,w0,w3,w1],[w42,w2,w4,w0,w3,w1],[w9,w2,w4,w0,w3,w1],[w20,w2,w4,w0,w3,w1],[w23,w2,w4,w0,w3,w1],[w26,w2,w4,w0,w3,w1],[w44,w2,w4,w0,w3,w1],[w18,w2,w4,w0,w3,w1],[w24,w2,w4,w0,w3,w1],[w90,w2,w4,w0,w3,w1],[w38,w2,w4,w0,w3,w1],[w36,w2,w4,w0,w3,w1],[w56,w2,w4,w0,w3,w1],[w32,w2,w4,w0,w3,w1],[w53,w2,w4,w0,w3,w1],[w2,w54,w4,w0,w3,w1],[w2,w21,w4,w0,w3,w1],[w2,w96,w4,w0,w3,w1],[w2,w4,w46,w0,w3,w1],[w2,w4,w6,w0,w3,w1],[w2,w4,w5,w0,w3,w1],[w2,w4,w0,w40,w3,w1],[w2,w4,w0,w7,w3,w1],[w2,w4,w0,w8,w3,w1],[w2,w4,w0,w3,w11,w1],[w2,w4,w0,w3,w79,w1],[w2,w4,w0,w3,w52,w1],[w2,w4,w0,w3,w1,w80],[w2,w4,w0,w3,w1,w10],[w2,w4,w0,w3,w1,w25],[w2,w4,w0,w3,w1,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 635) (nx := s16_x_7) (decHints s16_P 2512 [0x9b6e0f11d1df69b1,0xf51f5d1702df50f1,0x41fdd13c2df2af07,0x1f1152df052df72f,0x82df810f1092df80,0x692f618b2df70f98,0xb6866b66b66b62f1,0x2b30f1a2f2b16966,0xf950f111f8188d1,0xf8804f21f52f2b7,0x989960f42f9931f4,0xb6bf0f92d1df6b9b,0xb32f9f02df2b5d99,0x642dffcc1fb02df2,0xf9192df290df61f9,0xaff2f9782df47f22,0xbd2f6b64f2b2b6b6,0x6ba1f6b74f6b91f6,0xf2bc2f6be6f99e6f,0x2b2b27f2b37f2b24,0x2bfb1f81f2b984f9,0xff2f9fcc1f71fb2f,0x14f99e2f54f34f44,0xf3d1df1b0df6b9b2,0xb9bd4f6b20f2dc2d,0xd0f2012df2b01f29,0xaa0df61f2a02df2b,0xf42dff4f3d2852df,0x2df77f9f72df80f2,0x5f6b67f2b2b6beb,0x996b26b8bf2c4f6b,0xf2b22bb4f2be4f6b,0x57f9bf22b992b203,0x77f980f27bf99ed2,0x1df69b113f94fa4f,0x1dfcbf19b690f14d,0x952dfec0dfe1f17f,0xf65f7932dffdbbf1,0x2df4d0df35f14a2d,0x692df2d0df10f1da,0x3b6cd6cd3b163b61,0xc7fdbf16cd6cd676,0x5f7cbf145f2c0df1,0xf10cf17c0dfa7f86,0xdf77b7fac0df8c0d,0x55fdc0df3c0df0c0,0xf7ebf0d0df97f27f,0x1df3b9b71c0df703,0xf8e1f79b3b25f75d,0x5f102df833f7112d,0x2dff1f7e22df85f7,0xf7ea2df5cf2cf7aa,0xc3b8392dfbe0df22,0x95f73b3bac3bac8a,0x3bac3bac4e0df3b7,0xdf77f7f84cf818f8,0xf75fe7f838f880c0,0xd7ffd0df6df1f785,0x728f3cfb2f48f08f,0xf77d1df3b9b7757f,0xc01df835f79b3ba0,0xf815f74c2df312df,0x2cf7ff1df1afff0d,0x8b0df7b52df301df,0xb2dfc5f7732df78f,0xc3b8f72df43fb5fe,0x1df73b3bcc3bcc8c,0xcc3bccdf0df3b7a0,0xdf87cf8401df83b,0xf89cf881c0df77ef,0x1dfa5f778cfcf0d,0x43fb5f68f14facf2,0x9b113f94fa4fc5f7,0x8f19b6dcf18d1df6,0x1772dfe5f59e1dfb,0x8bbf1292df8b11df,0xdf721dffcf1c52df,0xdd12c2dffa2df821,0xff52df321df421df,0xf11df10c8f01e52d,0x61b61b6861b6551b,0xdfd11df0e5f5b8f1,0x102c0df1d8f01e11,0xdf585d5f030f1ad0,0x4f8521df524f5221,0xb7d2ad1df1b9b28b,0x2512df0b11df29b1,0x2df16f5ee1df098f,0xfe8f2e22dff8f2aa,0x31df3d20b2dff31d,0x51b06f001ba52dfc,0xdf1b21bd31df21b5,0x20550831df1b041,0x40f0931df23c0df,0xffd0df6d16f5f8f2,0x1df2571f5b31dfd7,0xcd1df1b9b5a5f214,0x2df0fcf59b1becf5,0x39f5ce1df0a8f571,0x92df351dfe8f56af,0x32dff41df8b0df54,0x1b642df051df19f8,0xf1b1b551b941df00,0x1df1ba41df1b451d,0x529f50b41df1b65,0xf097f0c41df841df,0x3cf509f042f0d41d,0x44f39f5051df19f5,0xbf26f251df54f34f,0x93f771dfa9b368f7,0x61dfa161df3ec2df,0xf0772df79f39b9bb,0x371df36f39e1dfb0,0x12df53f33f3592df,0x32f31b2df2b69f34,0xdf00aa33a612df2b,0xa961dfa471dfa861,0xf079f3b0f046fa2b,0xf3d61dfe11dfd11d,0xf0f61df32b32b345,0x2b0171df071df04c,0xf2b2b271df841df0,0x61df30e1dfa9b37c,0x34a2df281df39ba2,0xdf098f3d52df036f,0xf37f1dff71df2fe1,0xf8d0f32b2df8c71d,0xd71df00aa33a212d,0x30e71dfa2ba2a82,0x7f8281df3f71df23,0x311f856f387c0dfa,0x28202b0081df2802,0xba59f32e1dfa9b38,0xf069f38b2df99f39,0xf3de1df0a8f3062d,0xf3792df191dfc71d,0xdf2b002dfb81df15,0xf00aa33a702dfc81,0x881dfa291dfa781d,0x1df3030981dfa2ba,0xc81df2b38c0df3a8,0x81df21f52f2b99f3,0xe81dff81df0e7f0d,0x2b2b091df081f2b0,0x9b19b6a1df4cf0df,0xdcf1162dfa66f19b,0x892dfaa9f1dd1dfa,0xe91df1fd1dfa90f1,0x1e1dfae0f13b2dfa,0x4a9b9b66a1df49b1,0x9ba4a4a49ba7a1df,0xdf14a1dfa176f4a4,0xdfa1a3b13ba1af11,0xf880a1dfa62f15a1,0xf64f3a1df1a1df06,0xf4867f82a1df941d,0xf4812df666f49b86,0xf49b9b1b96f6161d,0xb25f4992df1b8a1d,0xdf1baa1df49d1df1,0x46bd1df1bf0f44b2,0x9b9b1b86f49b1b46,0x61b641b41b41b41b,0xf6d71df63b6861df,0xbba1df781df6ea1d,0xb91f1bca1df1b3b1,0xdf43bc4f3bda1df1,0x4912df6a9f49bcb1,0xa1df4bc1df6261df,0x9f7d4262df6b1df8,0xb1df49b9b2ec1dfb,0xf20f45b2df9b1df1,0x49b46466d1df3b1d,0x9b3bcb1df49b249b,0x1df67b1df649b40e,0xdf6ab1df6263b296,0xdf3b3b4b1df2881,0xa1fbb1df5b1df24e,0x3b23b8b1df2a41df,0x91df49bd9f4df0df,0xc1df659f4a12df6e,0xf4362df6baa1df4a,0xf3b1b1df4e9f6bec,0xbfc1df3ba0f4a92d,0xb49b76f4649b60e9,0xb9b49b3bc9f43b49,0x61c1df60e9bd9f49,0x66b6e71df63b646f,0xdf3b3bfb1df981df,0x41df6b6b0c1df831,0x9b13b6b3b2c1dfb,0x100166f19b0c12df,0x6d6f686d6f600d6f,0xf0621dfb8f16d6f,0xa2df0f9f1571dfb,0xf05e1df173f0e1f1,0xdf0b91df05d16b2d,0xb0f0b8f1be1dfae1,0x806e1df01010101,0x88e1df0c2f07e1df,0x2dfe12df69b18e4f,0xb461df9b60d2dffc,0x260d60d1661a9f19,0xfbfcbf160d60d286,0xf1172df4f1dff9f1,0xf2a71df971dfb11d,0xf1f1df1181dff71d,0x1df01f17b2df8f1d,0xdf15f1df1991df89,0xf1cf1dfbf1df8d61,0xdf9f1df1f71df2cb,0xf1df2a81df8d1df1,0xf1df3f1df2f7f882,0x86f1df2c41df37fa,0x22df69b1ef0df82,0xd3f1661e91df19b6,0xb6d3f686d3f6d3f6,0xb5e1df182f50f162,0x71df2bfcf1472df2,0x5f13a2df81f1df18,0x91dfc81df2b89f83,0x2df2b81812b12b13,0x1df2b50f1902df80,0xdf931df88402dfc8,0x2dfd41df2b2b502,0xdf49b39b9b682b86,0xa404a6a1df9b46a1,0xb34a4a49ba1d2df4,0x63c8f05c2df309b9,0xf66c2df3633b63b3,0xdf0b6f4b12df0392,0xd12df3b161df4531,0x61df4bd0df3b5af4,0x2b9b2df4f12df2b2,0x3b0122df59f417f,0x3b322df02b0222df,0x1dffb122dffb3b2b,0xf562df722df9b20a,0x1df9bfb4d2df2d2d,0x22dffb8a1df29ba1,0xdfb22df2ba1dffb8,0x2dffb4b1df2fb432,0x2dff9f2fb1dffbf2,0xc2df7c2df072df92,0x331df231df131df9,0xdf6e1df36f2431df,0xf1df2f61dfd5fa22,0xf2b7fac0dfc22df2,0x81df04f032df402d,0xf8f2ce0df85f75fd,0x132df522df2e31df,0xdff51df61f2ab2df,0x632dfa6fd22df061,0xf622dff8f285f75f,0x332df209fb1f232d,0x1dfdb222dfdb8cf2,0xa62dfd32df9bdb1a,0xdf9bdb5d2df3d2df,0xbaa1df9a1df9b911,0xfdbca1dfdbe32dfd,0xfdbdb5b1dfdb242d,0xaf0c1dfdbdb742d,0xf372dff32df5e1df,0x21dff5fac2df8c2d,0x661df031dff21dfe,0x2df042df7e1df69f,0x71df071df221dfd4,0xdfdc0dfa3f3f1df1,0x2df842df502df081,0xfe81dff81df31fb4,0x22df422dfd1ffcc1,0xcf1cf9a2df442df5,0xdf19f441df341df2,0x2df622df551df051,0xf942dfb31df08f54,0x9ffcc1fe42dfc42d,0xa42df142df051df1,0x1df4049b6201dfed,0x486f49b59b9b1b7a,0xb1b6d2df41b86f9b,0x49b1b7d2df41b49,0xcf4b6f40f1df0055,0x506060606b71df0d,0x2df53b5822df9b9b,0xf4462df3b5d2f5e3,0xdf7d44f0df3bba2d,0x2df962df662df762,0xbf3bf4bfcb2df486,0x5f3bb62dfecf49d5,0xa1dfa35c2df3a3b0,0x9b3b6f39ba1b55a4,0x1dfa672dfa0b1dfa,0xe1df01c1dfa2ba7b,0xf379f3e5f5be1dfa,0x2df35f1df79f571d,0xc2df32b3c7fdbfbc,0xe5f621df53a2f2bc,0xf042df518f5a22df,0xc62df29f52b5d42d,0x3f62dfe62dfd62df,0xdf58f5f0dfca2df,0x2df2b98f38f0df7f,0x8f36bf2bdb2df327,0xf5c401df2b2b3afa,0x2df5c2a1df5c322d,0x72df9b2da1df5cb6,0x1b1df29b5cd92df9,0xb1df25c582dfb3f2,0xf2c1df5c082df5c8,0x71df521df3af8e1d,0xa2dfb72df1f1df22,0x71df2ad0df9d0df2,0xf0d0df4af6f1df2c,0x60f182df602df2eb,0xd72df522df2091df,0x8f23f0df6cf8a2df,0x142df228fe72df2e,0xf2251dfe2f282df,0xf88f43fb5ffa0df8,0xf2682df482df382d,0x61d2df4643fb5f80,0x49b9b6d2df49b49b,0x4cb1df49b79b9b3b,0xf49b49b9bcb1df9b,0x76471df6672df6c9,0x90f45af4202df686,0x291df6e92df663f6,0xf95f77432dfb22df,0xf4b32dfa32dfd31d,0xf641dfbd25f4ba2d,0x51df74ff92df242d,0xf7582dfb3f9b9b74,0x2dfb92dfa01df78b,0xdf2b0dffb2df4c9,0xa3ba33b3aa0f43b,0x35af39ba3b77a3b0,0x303ba3badb1dfa9b,0xbf1df83d8f0bc2df,0x3281df365f7cf1df,0xdf3838281df181df,0x2df3c32df0070c22,0xa3f741df033f3ca,0x2b74af65ffbf702b,0xbf2b7af31a2df2b7,0xb1b551b800815f3a,0x5ba2df59b1b3b771,0xb1b3b1beb1df1b9b,0x5302df0070805503,0x8681df0bbf5ca2df,0x632dfa6fd22df080,0x6fe31df516f5f1f7,0xe0df752bf5542df1,0xdf79bf7e72dff1fc,0xf87f8af57a2df6a2,0xf49b46468b0df523,0xb43b43b49b9b7d2d,0xd9f9b4d9f49b90e9,0xb6962b63b62b62b6,0xf49b2df4c02df62,0x3b3bf22df591df6e,0x51df99742df041df,0xb2df4252df352df6,0xfa51dfb51dff0f4c,0x4982df3b3b99082d,0xd01df3b20f4fb2df,0xdfa36c2df3a9b9b9,0x92dfaea1df00a5a1,0xf9ba6b99aab1dfae,0xa9b39b2df39b0d1d,0x6c1df7c1df5c1df,0xf9f1df3ad0cc2df3,0xdf2b56f30cf3df1d,0x99f370f9902df802,0xf0032df99f391df3,0xf90b42df842df038,0x3db2df3452df0084,0x99182dfc51df032f,0x2dfa82dfb82df9cf,0xfd0f37af3c82dfd8,0xdf111dfe01dff01d,0xdf001b70f82f9011,0xf92df1b1b551b3a1,0xb1b6b991bbb1df1b,0xc1df1b9b5cb2df59,0xb055f0af1df05508,0xdb2df5d02df00902,0xf5232df691df0dd5,0x2dfc42df942df548,0x551df539f5f2f9e4,0x2dfacf99282df39f,0xcf3d58af5e82dff8,0x2b3b8f2fd1f9bcfc,0xb3b773b3b6b3b6b8,0x7fb2df79b3b3b996,0x7782b82b883f3b9b,0x7af7e02df82b9988,0x7332df791df810f7,0x26f99a42df141df7,0xf78af7552df652df,0xf382df49fe51df22,0x5f777f9682df482d,0x7ffa0df9c5f88f7c,7]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_x_8 := toC16 s16_d_8
theorem s16_n_8 : 32 = s16_d_8.length := rfl
def s16_d_9:=[[w2,w4,w0,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_9 : LevelN true s16_T 9 s16_d_9 := levelStep_fast (nl := 32) (nx := s16_x_8) (decHints s16_P 40 [0xb41f9b40f9b50f9b,0x9b11f9b60f9b42f9,0xf72f21f52f9b07f,0x8d01f3d82f62f5de,0xf70f04f30f10f92f,0xf22fa2f31ff0f32,0xd0fdd17f51f2]) s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 10 := lowSearch s16_B s16_l_9 (by decide +kernel)

def stop_T : Nat := 1080018373153716920
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,44,60),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (18446462603027742720,10,[0,1,2,5,3],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
def stop_Z : List SliceD := [(18446462603027742720,10,[0,1,2,5,3],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[59],[63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [576460752303423488]
def stop_QM : List Nat := [9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w2,w4,w0,w3,w1,w746]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17366725700555834695
def wit : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [2, 10]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [11, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127210__k13

theorem PEqualNP.Outside.V_meta_127210__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366725700555834695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17366725700555834695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127210__k13.upper, PEqualNP.Outside.V_meta_127210__k13.lower⟩
