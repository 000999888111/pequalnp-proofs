import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127237__k13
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 9838263505978427528
def w4 : Nat := 2459565876494606882
def w5 : Nat := 15914838024376868060
def w6 : Nat := 18085043209519168250
def w7 : Nat := 3472328296227680304
def w8 : Nat := 17216961135462248174
def w9 : Nat := 4919131752989213764
def w10 : Nat := 5787213827046133840
def w11 : Nat := 18378344610675883788
def w12 : Nat := 18229723555195321596
def w13 : Nat := 18374966859414961920
def w14 : Nat := 57421771435671756
def w15 : Nat := 18442521884633399280
def w16 : Nat := 868082074056920076
def w17 : Nat := 5497853135693827148
def w18 : Nat := 13808247154648596384
def w19 : Nat := 13889313184910721216
def w20 : Nat := 11574427654092267680
def w21 : Nat := 18429010879589711808
def w22 : Nat := 4539697694678990592
def w23 : Nat := 17348130476094714048
def w24 : Nat := 17307597460963651632
def w25 : Nat := 18432388630850633676
def w26 : Nat := 67555025218437360
def w27 : Nat := 54044020174749888
def w28 : Nat := 18388477864458649392
def w29 : Nat := 14703351238792891404
def w30 : Nat := 16927600444109941482
def w31 : Nat := 13599952493558414524
def w32 : Nat := 3038287259199220266
def w33 : Nat := 4340410370284600380
def w34 : Nat := 723401728380766730
def w35 : Nat := 17072280789786094828
def w36 : Nat := 17940362863843014904
def w37 : Nat := 578721382704613384
def w38 : Nat := 12153149036796881064
def w39 : Nat := 15046755950319947984
def w40 : Nat := 9259542123273814144
def w41 : Nat := 18374403900871474942
def w42 : Nat := 1012762419733073422
def w43 : Nat := 144680345676153346
def w44 : Nat := 12587190073825341102
def w45 : Nat := 9982943851654580874
def w46 : Nat := 14178673876263027908
def w47 : Nat := 6076574518398440532
def w48 : Nat := 3674993371882992384
def w49 : Nat := 14699973487531969536
def w50 : Nat := 17294086455919964160
def w51 : Nat := 14916149568230969088
def w52 : Nat := 18446727516610621680
def w53 : Nat := 8608472841084956784
def w54 : Nat := 18446462603027742720
def w55 : Nat := 1080880403494997760
def w56 : Nat := 18158790778715962368
def w57 : Nat := 18446515585744318512
def w58 : Nat := 18446518678120772352
def w59 : Nat := 18446726485818470400
def w60 : Nat := 18446463633819894000
def w61 : Nat := 12297818344407081120
def w62 : Nat := 14757382013288497344
def w63 : Nat := 3689345503322124336
def w64 : Nat := 10127624197330734220
def w65 : Nat := 11574426966897500160
def w66 : Nat := 17361640450346250240
def w67 : Nat := 13889382454143287232
def w68 : Nat := 17294087486712115440
def w69 : Nat := 13889102078678139072
def w70 : Nat := 17361377598347673840
def w71 : Nat := 18374686483949813760
def w72 : Nat := 18446742978492890880
def w73 : Nat := 280375465148160
def w74 : Nat := 71776119077928960
def w75 : Nat := 1030792151280
def w76 : Nat := 18378908608601456640
def w77 : Nat := 18442520853841248000
def w78 : Nat := 18374967890207113200
def w79 : Nat := 67818908009165040
def w80 : Nat := 17361376567555522560
def w81 : Nat := 264913582878960
def w82 : Nat := 17721934948970067440
def w83 : Nat := 12249977906276641280
def w84 : Nat := 18422818335611355050
def w85 : Nat := 47851476196393130
def w86 : Nat := 6124988953138320640
def w87 : Nat := 225176545447116
def w88 : Nat := 1085086035472220160
def w89 : Nat := 17506321826814554866
def w90 : Nat := 12297791999077681322
def w91 : Nat := 18446687779573189836
def w92 : Nat := 17207390840222969548
def w93 : Nat := 18373840942327987964
def w94 : Nat := 18446740762289765628
def w95 : Nat := 18446725162968542924
def w96 : Nat := 17361643688751592178
def w97 : Nat := 56075093029632
def w98 : Nat := 14902075604643794638
def w99 : Nat := 18446689987186380494
def w100 : Nat := 37529424241186
def w101 : Nat := 18446550907555369040
def w102 : Nat := 9847833801217706154
def w103 : Nat := 17050888365133589664
def w104 : Nat := 16186184042337591456
def w105 : Nat := 1220494122279768304
def w106 : Nat := 3526372316402430192
def w107 : Nat := 6872299862518354000
def w108 : Nat := 12655308057587265440
def w109 : Nat := 18379172491392184320
def w110 : Nat := 18446516410378039536
def w111 : Nat := 18420003542893920160
def w112 : Nat := 2233819500556328704
def w113 : Nat := 18446709580827189408
def w114 : Nat := 2260525538489597952
def w115 : Nat := 17197820544983690922
def w116 : Nat := 2350914877601620128
def w117 : Nat := 16204198715729174752
def w118 : Nat := 18446709855705096416
def w119 : Nat := 17149969068787297792
def w120 : Nat := 17216945682169913568
def w121 : Nat := 1085102528146640640
def w122 : Nat := 14974399220382941376
def w123 : Nat := 14920144093975609344
def w124 : Nat := 13902824189954408688
def w125 : Nat := 14771737443262513392
def w126 : Nat := 1148435428713435120
def w127 : Nat := 1152641060690657520
def w128 : Nat := 3675006566022528768
def w129 : Nat := 6148909172203540560
def w130 : Nat := 18374950366740541440
def w131 : Nat := 71777149870080240
def w132 : Nat := 17361657973812822000
def w133 : Nat := 12288259379291531980
def w134 : Nat := 13816972921878331306
def w135 : Nat := 1229782865232859392
def w136 : Nat := 18085042865921784490
def w137 : Nat := 1519143539405296896
def w138 : Nat := 18446743708637331370
def w139 : Nat := 4557430618215890688
def w140 : Nat := 6148914326164296960
def w141 : Nat := 12649678747030302668
def w142 : Nat := 65866149587976426
def w143 : Nat := 6144129543616877892
def w144 : Nat := 4557430798604517162
def w145 : Nat := 3689348741727466274
def w146 : Nat := 17361641137541017760
def w147 : Nat := 868082348934827084
def w148 : Nat := 16927599439087593984
def w149 : Nat := 5835064959645143210
def w150 : Nat := 14766965262149143722
def w151 : Nat := 6148914618222073156
def w152 : Nat := 18446650250148948650
def w153 : Nat := 9838263798036203724
def w154 : Nat := 17216960843404471978
def w155 : Nat := 13527612247705893802
def w156 : Nat := 5787213483448750080
def w157 : Nat := 3689348595698578176
def w158 : Nat := 868082898690641100
def w159 : Nat := 15987178124200500684
def w160 : Nat := 10127624472208641228
def w161 : Nat := 66992066674950382
def w162 : Nat := 17216960113260031488
def w163 : Nat := 1012763381805747950
def w164 : Nat := 13527611517561453312
def w165 : Nat := 8319119382457578240
def w166 : Nat := 12649678472152395660
def w167 : Nat := 12659529495044140800
def w168 : Nat := 14757394966909865096
def w169 : Nat := 14766965554206919918
def w170 : Nat := 13898320521606512864
def w171 : Nat := 18446463333172183210
def w172 : Nat := 13901135314323947754
def w173 : Nat := 6196765802360690090
def w174 : Nat := 14757394382794312704
def w175 : Nat := 876173328588
def w176 : Nat := 18446743854666219468
def w177 : Nat := 12297829674530810606
def w178 : Nat := 18440833009002938346
def w179 : Nat := 71776849222369450
def w180 : Nat := 5782710158698238016
def w181 : Nat := 18441958926089912302
def w182 : Nat := 18080539541171272426
def w183 : Nat := 4919131460931437568
def w184 : Nat := 13889313391069151472
def w185 : Nat := 12587190348703248110
def w186 : Nat := 17357137812790505696
def w187 : Nat := 18446500132451983906
def w188 : Nat := 4629771061636907072
def w189 : Nat := 18394107449893519172
def w190 : Nat := 18446720893771049706
def w191 : Nat := 18446725308997431022
def w192 : Nat := 17361623820232876256
def w193 : Nat := 71777141280145646
def w194 : Nat := 18374967151472738116
def w195 : Nat := 18446508962904746538
def w196 : Nat := 8102099357864587376
def w197 : Nat := 18413248040372076424
def w198 : Nat := 18446612720724707464
def w199 : Nat := 17316604797659443280
def w200 : Nat := 75058848482372
def w201 : Nat := 12316969972951591662
def w202 : Nat := 6147507297168711132
def w203 : Nat := 14757320217298993152
def w204 : Nat := 6195358771074192890
def w205 : Nat := 9839389423065401484
def w206 : Nat := 14757170082422194176
def w207 : Nat := 18446744069414584320
def w208 : Nat := 12299236775968112640
def w209 : Nat := 14754017507706719424
def w210 : Nat := 15986896715652289872
def w211 : Nat := 18442240478376099840
def w212 : Nat := 6147507294877799760
def w213 : Nat := 14757395255531667456
def w214 : Nat := 14765839637119945962
def w215 : Nat := 4918005838193151180
def w216 : Nat := 14757395256676729920
def w217 : Nat := 6159329424291026298
def w218 : Nat := 6147413495082909696
def w219 : Nat := 93802085801436
def w220 : Nat := 12289385004320729740
def w221 : Nat := 18397485201154441040
def w222 : Nat := 18432388630837264128
def w223 : Nat := 18436892299189354320
def w224 : Nat := 3602876266761420
def w225 : Nat := 14754017559246326988
def w226 : Nat := 15983518964392154448
def w227 : Nat := 2459565878785256106
def w228 : Nat := 6148633211964511568
def w229 : Nat := 15995341096095505914
def w230 : Nat := 6151035129475126608
def w231 : Nat := 8606510212828919664
def w232 : Nat := 3689292494835744762
def w233 : Nat := 18446744070845912400
def w234 : Nat := 12299236778831424170
def w235 : Nat := 14758014571776835584
def w236 : Nat := 18445336677350834170
def w237 : Nat := 3435973836
def w238 : Nat := 12295014589755599520
def w239 : Nat := 11822129413226538
def w240 : Nat := 14765614331725479936
def w241 : Nat := 225305394466026
def w242 : Nat := 3602876265922560
def w243 : Nat := 838860
def w244 : Nat := 12288259087233755784
def w245 : Nat := 12289385001459384320
def w246 : Nat := 2861345420
def w247 : Nat := 8596376959046154060
def w248 : Nat := 13514382794948393868
def w249 : Nat := 3688729501932519408
def w250 : Nat := 18398892597507587840
def w251 : Nat := 4222124651642880
def w252 : Nat := 1229501460120622416
def w253 : Nat := 9839389420774490112
def w254 : Nat := 3688504380361867248
def w255 : Nat := 17215835218375274218
def w256 : Nat := 2461817710668554794
def w257 : Nat := 18445899635893534704
def w258 : Nat := 12288259087224842752
def w259 : Nat := 8597502876133128016
def w260 : Nat := 7379823546570794602
def w261 : Nat := 6147507297740455920
def w262 : Nat := 13528738234657406976
def w263 : Nat := 281406257299440
def w264 : Nat := 18446744071418443632
def w265 : Nat := 9840233858589523968
def w266 : Nat := 14719114078010526788
def w267 : Nat := 18442521880339415040
def w268 : Nat := 4222189075169280
def w269 : Nat := 14756269341880667336
def w270 : Nat := 3377751260921868
def w271 : Nat := 12298955299560008366
def w272 : Nat := 9836011671804479616
def w273 : Nat := 4918005835902239808
def w274 : Nat := 3678371123143914252
def w275 : Nat := 14757733075325419530
def w276 : Nat := 12297829379609722880
def w277 : Nat := 6148914689804861440
def w278 : Nat := 17216398175772912288
def w279 : Nat := 14755143424793693380
def w280 : Nat := 17216961134316923562
def w281 : Nat := 18442296759627559728
def w282 : Nat := 18445111517985256242
def w283 : Nat := 3039934903143630
def w284 : Nat := 18446650271623741440
def w285 : Nat := 6147413495655628800
def w286 : Nat := 17215835217802087616
def w287 : Nat := 4918005838192364736
def w288 : Nat := 4919131755279862988
def w289 : Nat := 18445242875264368640
def w290 : Nat := 9838263507123752140
def w291 : Nat := 7378697629483820646
def w292 : Nat := 13524516048731159472
def w293 : Nat := 2814792717434890
def w294 : Nat := 4921383587163161676
def w295 : Nat := 14754017504271532032
def w296 : Nat := 3692726565143052288
def w297 : Nat := 38281180957114504
def w298 : Nat := 19140590478557252
def w299 : Nat := 14738254668489084040

def s0_T : Nat := 15625477333024561368
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16,128]
def s0_QM : List Nat := [2,4,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 8680820740569200760
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64]
def s1_QM : List Nat := [2,4,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w3,w0,w2],[w3,w2],[w4,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8536140394893047414
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,32,64]
def s2_QM : List Nat := [1,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,1,3]]
def s2_d_1 : List (List Nat) := [[w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w0,w1,w6],[w7,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1446803456761533460
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16]
def s3_QM : List Nat := [1,8,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w8,w6],[w9,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w0,w1,w6],[w9,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12306]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8391460049216894068
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 537062450486577012
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(12297829382473034410,4,[1,2,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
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
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,1,2)]),(3,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[2]],[2,4,5,6,8,9,10],[0,1,3,7,11,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,64,256,512,1024]
def s5_QM : List Nat := [1,2,8,128,2048,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 7 7 127 7 7 128 4432676798593 562949953421311 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[2,4,6,3,8,0,1,5,7,11,10,9]]
def s5_d_3 : List (List Nat) := [[w0,w1,w2,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [5]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 1 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w12,w13],[w14,w0,w1,w2,w13],[w0,w1,w2,w13,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 1) (nx := s5_x_3) (decHints s5_P 7 [24199942]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
theorem s5_n_4 : 3 = s5_d_4.length := rfl
def s5_d_5 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 17 [1317902778045051616,8459]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 6221254864074593878
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16]
def s6_QM : List Nat := [1,8,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,5]]
def s6_d_1 : List (List Nat) := [[w0,w12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w1,w12],[w0,w12],[w16,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 13599952493558414524
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128]
def s7_QM : List Nat := [1,2,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 7 5 3 8 4681 32767 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_1 : List (List Nat) := [[w17,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w3,w1,w2],[w9,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 2 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 2) (nx := s7_x_2) (decHints s7_P 4 [12321]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 8317149521476612972
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (14757395258967641292,3,[2,0,3],true) := mkSlice (w := 2) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(71777214294589695,4,[0,2,1],false),(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[2,1,3],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[2,0,3],true)]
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
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(0,0,1)]),(3,[]),(3,[(1,1,2)]),(2,[]),(1,[(2,1,2)]),(0,[(3,0,1)]),(0,[]),(4,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,6,8,9,12,13,14],[1,4,7,10,11,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,8,32,64,256,512,4096,8192,16384]
def s8_QM : List Nat := [2,16,128,1024,2048,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 63 9 6 64 285942833483841 18014398509481983 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[3,5,1,8,9,0,4,10,2,11,12,13,7,14,15,19],[6,16,21,17,18,20,22,23,24,25]]
def s8_d_2 : List (List Nat) := [[w18,w19,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 1 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w20,w19,w1,w21],[w22,w20,w19,w1],[w20,w1,w23,w13],[w20,w1,w24,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 1) (nx := s8_x_2) (decHints s8_P 2 [117]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w20,w19,w1,w13],[w20,w1,w2,w13,w25],[w14,w20,w1,w2,w13],[w10,w1,w2,w13,w25],[w14,w10,w1,w2,w13],[w26,w10,w1,w13],[w0,w19,w1,w2,w21],[w0,w1,w2,w13,w21],[w0,w1,w2,w21],[w27,w0,w1,w2,w13],[w22,w0,w19,w1,w2],[w26,w0,w19,w1,w13],[w0,w1,w2,w13,w28],[w0,w1,w23,w2,w13],[w0,w1,w24,w2,w13],[w0,w29,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 32 [46537479527983138,2189718868988073483,748089]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 16 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w20,w1,w2,w13],[w10,w1,w2,w13],[w0,w19,w1,w2,w13],[w7,w0,w1,w2,w13],[w0,w1,w2,w13,w25],[w14,w0,w1,w2,w13],[w26,w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (decHints s8_P 135 [6527156250422092769,16149381671200874576,1169561520874500529,10046176453276500498,1706934628384459675,288288354724741410,7148130915897620736,5418694710724398259,2455363614324087552,4253002099315721393,12411]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 7 = s8_d_5.length := rfl
def s8_d_6 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 7) (nx := s8_x_5) (decHints s8_P 26 [729901525869076769,1882583942770864]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 1591483802437686806
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[],[1,0],[1],[0,1],[0],[0,1,0]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16]
def s9_QM : List Nat := [1,8,32,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[3,0,12,2,8,20,9,10,14,4,5,40,24,1,50,6],[11,35,36,53,29,15,16,51,75,76,110,62,87,17,13,71],[57,59,28,30,22,27,83,42,49,101,79,32,33,34,88,63],[114,43,69,120,18,96,72,23,149,7]]
def s9_d_1 : List (List Nat) := [[w30,w12],[w0,w31],[w32,w33]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 3 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w8,w2],[w34,w35,w2],[w32,w1,w2],[w3,w8,w36],[w0,w30,w12],[w0,w35,w6],[w30,w12],[w0,w1,w36],[w37,w8,w2],[w32,w19,w12],[w33,w0,w1],[w33,w0,w19],[w33,w0,w12],[w8,w6,w12],[w38,w1,w6],[w34,w1,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 3) (nx := s9_x_1) (decHints s9_P 13 [16923825565372448]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 17 = s9_d_2.length := rfl
def s9_d_3_0 : List (List Nat) := [[w34,w20,w1,w2],[w34,w0,w1,w2],[w40,w0,w1,w2],[w3,w0,w1,w36],[w0,w1,w30,w2],[w0,w1,w36],[w37,w0,w1,w2],[w32,w19,w1,w2],[w32,w0,w1,w2],[w32,w1,w2],[w3,w0,w8,w2],[w3,w8,w2],[w34,w0,w1,w6],[w0,w1,w6,w12],[w34,w1,w8,w2],[w38,w0,w1,w2],[w0,w1,w2,w41],[w42,w0,w1,w2],[w43,w0,w1,w2],[w3,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_0 : LevelN true s9_T 3 s9_d_3_0 := levelStep_fast (nl := 17) (nx := s9_x_2) (decHints s9_P 43 [13444805624403605169,8968573723576743360,7758683708630801163,5385677111547440001,693]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_d_3_1 : List (List Nat) := [[w0,w44,w1,w2],[w45,w0,w1,w2],[w0,w1,w8,w2],[w34,w4,w1,w2],[w34,w10,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3_1 : LevelN true s9_T 3 s9_d_3_1 := levelStep_fast (nl := 17) (nx := s9_x_2) (decHints s9_P 7 [277881079119557]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
def s9_d_3 : List (List Nat) := (s9_d_3_0 ++ s9_d_3_1)
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := (LevelN_append s9_l_3_0 s9_l_3_1)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 25 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[w3,w0,w1,w2],[w0,w1,w8,w2],[w34,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 25) (nx := s9_x_3) (decHints s9_P 48 [15328734722853161787,13248247995087114704,14664795497324135871,15090767108249570572,2078619219772626103,905650]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 3 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 12 [9755575166776853169,10]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 1538565699349910874
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,6,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,6,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,3,4,6,8,10,12],[0,2,5,9,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,64,256,1024,4096]
def s10_QM : List Nat := [1,4,32,512,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 7 5 32 1108378657 34359738367 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [53216]) s10_cfg (LevelN_nil true s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 8608199088459380598
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s11_QM : List Nat := [1,8,128,2048]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 15 8 4 16 286331153 4294967295 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2784]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 6149759129051747672
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,4,6,8,10],[0,1,2,5,7,11])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,256,1024]
def s12_QM : List Nat := [1,2,4,32,128,2048]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 5 6 64 17043521 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2272]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 3761688987579986996
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,16,32]
def s13_QM : List Nat := [1,2,8,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3]]
def s13_d_1 : List (List Nat) := [[w1,w36],[w46,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 2 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w3,w1,w2],[w9,w1,w2],[w1,w2,w6],[w34,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 2) (nx := s13_x_1) (decHints s13_P 2 [16]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 4 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 4) (nx := s13_x_2) (decHints s13_P 4 [12816]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 1392759436586783572
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,6,8,9,12],[0,1,3,5,10,11,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,16,64,256,512,4096]
def s14_QM : List Nat := [1,2,8,32,1024,2048,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 255 6 8 256 1103823438081 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[3,2,1,5,0,4,6]]
def s14_d_3 : List (List Nat) := [[w47,w1,w12,w13],[w48,w0,w12,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w1,w12,w13],[w0,w1,w2,w13,w25],[w48,w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 9 [13724898340]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 3 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 3) (nx := s14_x_4) (decHints s14_P 14 [2167958895556893152]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 5724162470175592304
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (17361641481138401520,3,[1,0,3],true) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[1,0,3],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[(0,0,1),(3,3,2)]),(1,[]),(0,[]),(1,[(0,0,1)]),(0,[(0,0,1)]),(2,[]),(3,[]),(1,[(0,0,2)]),(0,[(2,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,9,10,11,14],[0,2,7,12,13,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,512,1024,2048,16384]
def s15_QM : List Nat := [1,4,128,4096,8192,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 10 10 63 7 6 64 69810262081 4398046511103 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[2,6,7,3,0,1,4,5,10,11,12,13,8,9,14,15],[16]]
def s15_d_3 : List (List Nat) := [[w0,w1,w2,w21],[w22,w0,w1,w2],[w0,w19,w2,w21],[w22,w0,w19,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 4 [21588]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w19,w1,w2,w13],[w0,w19,w2,w13],[w7,w0,w2,w13],[w0,w49,w1,w2,w13],[w14,w0,w1,w2,w13],[w0,w1,w50,w2,w13],[w26,w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 23 [837970966018029104,185138815249]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 7 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 7) (nx := s15_x_4) (decHints s15_P 22 [1304216367026680544,663163103809722]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 5149672042575384432
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s16_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s16_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (281470681808895,6,[0,1,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (3689348814741910323,4,[2,3,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (17361376567555522560,3,[1,0,3],true) := mkSlice (w := 20) s16_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_7 : SliceProp true s16_R s16_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s16_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_8 : SliceProp true s16_R s16_T (18374686483949813760,3,[1,0,2],true) := mkSlice (w := 24) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(93823560602965,4,[1,2,3],false),(868082074056920076,3,[0,4,3],false),(12297829382473034410,6,[1,2,4,3],false),(281470681808895,6,[0,1,2,3],false),(3689348814741910323,4,[2,3,4],false),(2459565876494606882,4,[2,3,4],false),(17361376567555522560,3,[1,0,3],true),(1229782938247303441,4,[2,3,4],false),(18374686483949813760,3,[1,0,2],true)]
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
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[(1,1,2),(1,0,1)]),(3,[(0,0,1),(0,1,2)]),(4,[(1,0,2)]),(5,[]),(3,[(3,1,2),(0,0,1)]),(3,[(3,1,3),(0,0,1)]),(3,[(0,0,1)]),(6,[]),(5,[(1,0,2)]),(3,[]),(3,[(0,1,2)]),(7,[(1,0,2)]),(8,[]),(2,[(3,1,3),(1,1,2)]),(2,[]),(0,[]),(3,[(3,1,2)]),(3,[(3,1,3)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(2,[(1,1,2)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,9,10,11,14,16,17,18,20,24,25,26,30],[1,2,3,7,12,13,15,19,27,28])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,512,1024,2048,16384,65536,131072,262144,1048576,16777216,33554432,67108864,1073741824]
def s16_QM : List Nat := [2,4,8,128,4096,8192,32768,524288,134217728,268435456]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 23 23 1023 14 10 1024 (ofL [1127000493261825,1127000493261825,1025]) (ofL [1152921504606846975,1152921504606846975,1048575]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[1,5,14,11,16,10,2,9,4,0,23,24,8,22,25,27],[28,26,17,3,6,32,7,13,29,30,31,19,35,37,12,15],[18,33,34,20,36,21,38,39,40]]
def s16_d_3 : List (List Nat) := [[w3,w51,w13,w52],[w7,w53,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [9]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
theorem s16_n_3 : 2 = s16_d_3.length := rfl
def s16_d_4 : List (List Nat) := [[w3,w51,w2,w13,w54],[w7,w3,w13,w52],[w55,w3,w1,w13,w52],[w53,w1,w2,w13,w52],[w0,w1,w56,w13,w52],[w0,w1,w51,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 2) (nx := s16_x_3) (decHints s16_P 14 [9272912425362523658,10]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 6 = s16_d_4.length := rfl
def s16_d_5 : List (List Nat) := [[w7,w3,w2,w13,w54],[w48,w3,w2,w13,w54],[w3,w1,w2,w13,w15,w54],[w55,w3,w1,w2,w13,w54],[w3,w1,w2,w13,w52],[w0,w1,w12,w13,w52],[w0,w1,w2,w56,w13,w54],[w0,w1,w51,w2,w13,w54],[w0,w1,w2,w13,w57],[w7,w0,w1,w13,w52],[w0,w1,w2,w13,w58],[w0,w1,w2,w13,w59],[w0,w1,w50,w13,w52],[w0,w1,w2,w13,w60],[w55,w0,w1,w13,w52],[w61,w1,w2,w13,w52],[w0,w62,w2,w13,w52],[w63,w0,w2,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 6) (nx := s16_x_4) (decHints s16_P 151 [204165575872784,4710012500905985,801085171196902145,464398643226478600,12683748757700128848,794106904474301193,153125912967498496,230246540109807648,9359043122937148190,2918941215041484392,3315257049425642213,2600600101]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5 := toC16 s16_d_5
theorem s16_n_5 : 18 = s16_d_5.length := rfl
def s16_d_6 : List (List Nat) := [[w3,w1,w2,w13,w54],[w0,w1,w2,w12,w13,w54],[w7,w0,w1,w2,w13,w54],[w0,w1,w2,w13,w25,w54],[w48,w0,w1,w2,w13,w54],[w0,w1,w50,w2,w13,w54],[w0,w1,w2,w13,w15,w54],[w26,w0,w1,w2,w13,w54],[w55,w0,w1,w2,w13,w54],[w0,w1,w2,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 18) (nx := s16_x_5) (decHints s16_P 312 [135401756446037060,1432619993102987323,72358040980402193,2319389933071724561,2310646204557705491,1878338598896418480,1225167510271234065,16145423442057132801,1172133353423511830,30434692610134139,13970184740381856051,8205576201637462208,13979175456071991811,1154210788353208321,2463476840694677520,2319916762345849859,5269774663767228572,7724274794372268436,3130613237530230956,13126588519654228043,6557288760424016738,15854092103560047360,8482951997170112]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 10 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 10) (nx := s16_x_6) (decHints s16_P 25 [12784333618337932452,12916251978328380180,20026]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 8970181431921507452
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,64]
def s17_QM : List Nat := [1,2,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,2,3,1]]
def s17_d_1 : List (List Nat) := [[w64,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 1 = s17_d_1.length := rfl
def s17_d_2 : List (List Nat) := [[w3,w1,w2],[w9,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 1) (nx := s17_x_1) (decHints s17_P 1 [0]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 4 [12321]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 8629028554568398784
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [64,128,512,1024,4096,16384]
def s18_QM : List Nat := [2,4,8,16,2048,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 6 6 64 1090785345 68719476735 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 8601723944222815834
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (281470681808895,7,[1,0,3,2],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
def s19_Z : List SliceD := [(281470681808895,7,[1,0,3,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,4,6,10,12,13,16,17,18,20,24,29],[0,2,5,8,11,15,21,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,16,64,1024,4096,8192,65536,131072,262144,1048576,16777216,536870912]
def s19_QM : List Nat := [1,4,32,256,2048,32768,2097152,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [118752]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 17285079119224172512
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,3,[2,1,3],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,3,[2,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[5,6,8,9],[0,1,3,4])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,256,512]
def s20_QM : List Nat := [1,2,8,16]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1397263104934679396
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,6,[0,1,3],false) := mkSlice (w := 4) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(17361641481138401520,6,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,5,6,8,9,12],[0,1,3,4,7,10,13])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,32,64,256,512,4096]
def s21_QM : List Nat := [1,2,8,16,128,1024,8192]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 6 7 128 34630287489 4398046511103 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [45024]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 1170759706650566592
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (9838263505978427528,6,[2,3,4],false) := mkSlice (w := 3) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (3674993371882992384,3,[2,0,4],true) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,7,[4,0,2,3],false) := mkSlice (w := 2) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,6,[0,3,1,4],false) := mkSlice (w := 4) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s22_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (12297829382473034410,7,[2,3,1,4],false) := mkSlice (w := 1) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (6148914691236517205,7,[1,4,2,3],false) := mkSlice (w := 0) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (6148820867675914240,3,[2,1,3],true) := mkSlice (w := 16) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(9838263505978427528,6,[2,3,4],false),(3674993371882992384,3,[2,0,4],true),(14757395258967641292,7,[4,0,2,3],false),(17361641481138401520,6,[0,3,1,4],false),(47851476196393130,4,[1,2,4],false),(264913582878960,3,[0,3,1],false),(23925738098196565,4,[1,2,4],false),(12297829382473034410,7,[2,3,1,4],false),(6148914691236517205,7,[1,4,2,3],false),(3689348814741910323,6,[0,2,3,4],false),(281470681808895,5,[0,2,1,3],false),(6148820867675914240,3,[2,1,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[]),(2,[]),(3,[]),(3,[(2,1,3),(1,4,2)]),(4,[(0,0,1)]),(5,[]),(6,[(0,0,1)]),(4,[(3,0,1)]),(7,[(0,0,1),(0,0,2)]),(8,[(0,0,2),(0,2,3)]),(2,[(0,2,3)]),(9,[(0,1,2)]),(8,[(0,0,2),(0,1,3)]),(8,[(0,0,2)]),(7,[(0,0,2)]),(2,[(0,0,3)]),(9,[]),(9,[(0,2,3)]),(3,[(0,1,3)]),(7,[(0,0,2),(3,1,3)]),(10,[(0,1,2)]),(8,[(0,0,2),(1,1,3)]),(7,[(0,0,2),(1,1,3)]),(2,[(1,0,3)]),(9,[(1,2,3)]),(3,[(1,1,3)]),(9,[(2,2,3)]),(3,[(2,1,3)]),(3,[(3,1,3)]),(4,[]),(8,[]),(8,[(0,2,3),(1,4,1)]),(7,[]),(2,[(0,2,3),(1,4,0)]),(7,[(2,0,1),(1,4,3)]),(8,[(2,2,3),(1,4,1)]),(2,[(2,2,3)]),(11,[]),(7,[(2,0,1),(3,4,3)]),(8,[(2,2,3),(3,4,1)]),(7,[(0,0,3),(1,4,1)]),(8,[(0,1,2),(1,4,3)]),(2,[(0,0,3),(3,4,2)]),(8,[(1,1,3),(0,4,2)]),(8,[(3,1,3),(3,4,2)]),(2,[(3,0,3),(3,4,2)]),(8,[(2,1,3),(3,4,2)]),(7,[(3,1,3),(3,4,0)]),(8,[(0,2,3)]),(7,[(0,0,1)]),(10,[]),(7,[(2,0,1)]),(8,[(2,2,3)]),(7,[(0,0,3)]),(8,[(0,1,2)]),(2,[(0,0,2)]),(7,[(2,0,3)]),(8,[(3,1,2)]),(2,[(3,0,2)]),(8,[(0,1,3)]),(8,[(1,1,3)]),(7,[(1,1,3)]),(8,[(3,1,3)]),(2,[(3,0,3)]),(7,[(3,1,3)]),(8,[(2,1,3)]),(2,[(2,0,3)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[6,7,9,11,12,14,17,18,19,20,21,28],[1,2,3,4,13,15,22,23,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,128,512,2048,4096,16384,131072,262144,524288,1048576,2097152,268435456]
def s22_QM : List Nat := [2,4,8,16,8192,32768,4194304,8388608,16777216,33554432,67108864,536870912,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 68 68 8191 12 13 8192 (ofL [4504149450301441,144132782409646112,8389632]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[3,5,1,30,2,33,17,21,31,26,51,9,28,15,38,6],[24,22,11,16,20,29,23,19,14,10,12,27,54,13,68,52],[70,57,0,25,69,71,76,56,59,65,37,44,72,61,62,34],[35,36,43,49,50,73,53,74,75,64,66,67,4,7,8,18],[32,39,40,41,42,45,46,47,48,77,55,78,79,58,60,80],[81,82,83,63,84]]
def s22_d_4 : List (List Nat) := [[w65,w19,w66,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5 : List (List Nat) := [[w0,w19,w66,w13,w54],[w0,w67,w2,w13,w54],[w0,w19,w68,w13,w54],[w0,w69,w70,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 29 [1229201370467433532,19178005193638929,51331599]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 4 = s22_d_5.length := rfl
def s22_d_6 : List (List Nat) := [[w0,w19,w50,w13,w54],[w0,w19,w2,w71,w13,w54],[w0,w19,w2,w13,w54,w72],[w73,w0,w19,w2,w13,w54],[w74,w0,w19,w2,w13,w54],[w0,w1,w2,w13,w54,w59],[w26,w0,w1,w2,w13,w54,w60],[w0,w1,w2,w13,w54,w60],[w75,w0,w1,w2,w13,w54],[w26,w0,w1,w2,w13,w76,w54],[w0,w1,w2,w13,w77,w54],[w0,w1,w2,w13,w78,w54],[w79,w0,w1,w2,w13,w54],[w0,w1,w66,w2,w13,w54,w72],[w0,w1,w66,w2,w13,w54],[w0,w1,w70,w2,w13,w54],[w0,w1,w68,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 467 [6776768647310028299,7997121111415618427,13669196387674099712,12687031642623619346,13526193243627381004,12879647037233937334,14306925327768990395,8174324732976599320,13937992902537975707,12759008906506738112,8349968494427705782,8245455086699650011,1255226434666891126,8174334225490811819,6005647207881061273,651220148237979033,2480741299947745297,9621332375065576139,12987051217910870453,2893845339939340513,12835982847337047381,8194034956202289553,6352365280345258386,691661284820210264,2498278440885675785,12998631738616338472,12682500637476301610,8142526913620497801,13597268647231605504,13505111594192648156,14232923863263640589,4364628257418352983,13342197089175638681,3580847752780023171,1953237392370871395,12804033433501171985,18066952190359522179,12852335609400594368,536534186841999226]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 17 = s22_d_6.length := rfl
def s22_d_7 : List (List Nat) := [[w0,w19,w2,w13,w54],[w0,w1,w50,w2,w13,w54],[w26,w0,w1,w2,w13,w54],[w0,w1,w80,w2,w13,w54],[w81,w0,w1,w2,w13,w54],[w0,w1,w2,w71,w13,w54],[w0,w1,w2,w13,w54,w72],[w73,w0,w1,w2,w13,w54],[w74,w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 17) (nx := s22_x_6) (decHints s22_P 576 [5035795908573273643,14252140062661011012,10200284539096314330,4469151175260459192,858952828457815531,5167453170388634603,217834912449562544,224628246024761630,14205853798289715518,217901369651661780,3089746158739628574,14178214247906944195,18171957298422041652,12137730694922559536,16271240592686938277,4468827179797949041,2279789670934453964,13234513645616212592,5432388209205398403,17632501880326931380,7798827193877674769,4281834676301098043,14114363949949086828,733528959168590317,1351410064815770414,9318371152199098156,10021284516398707025,4713215520766069660,12739329978200012977,5461583478598484468,12930707764198715851,13167314570889837494,12960153269964288987,6609082509864385462,16552353387679299691,12189331433607945066,11223543537689662393,9309849324885353264,883061989411213649,3562895965875803747,1738162067918762891,870060254475399451,13910548246994623404,4259175107414508464,11193039058688160027,13435966619586693797,12931446590845683466,12365756394545912616,13253138407058828443,67570670456970153,13454410575235412450,43815942004]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 9 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 9) (nx := s22_x_7) (decHints s22_P 24 [16446096791296115429,15767134227438242249,773596]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 8608480881263736768
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[6,7,9,10,12,14,17,18,20],[1,2,3,4,11,15,19])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [64,128,512,1024,4096,16384,131072,262144,1048576]
def s23_QM : List Nat := [2,4,8,16,2048,32768,524288]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_5 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2784]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 6294439474727901018
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s24_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s24_B s17_B s17_L (by decide +kernel)
def s24_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(0,[(3,0,2)])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,8,9,10,12],[0,5,7,11,13])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,256,512,1024,4096]
def s24_QM : List Nat := [1,32,128,2048,8192]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 6 6 31 7 5 32 1108378657 34359738367 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s24_d_3 : List (List Nat) := [[w0,w1,w82,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [4]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w83,w0,w1,w2,w13],[w0,w1,w2,w13,w84],[w85,w0,w1,w2,w13],[w86,w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 12 [106859325424928]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 4 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 4) (nx := s24_x_4) (decHints s24_P 18 [144282808268890592,4067934]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 6293876516184414040
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[3,6,9,10,12],[1,2,11,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,512,1024,4096]
def s25_QM : List Nat := [2,4,2048,8192]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 15 5 4 16 69905 1048575 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2]]
def s25_d_5 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 9 [1093112430468064]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 6295882334631589792
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s26_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (281470681808895,5,[1,0,2,3],false) := mkSlice (w := 0) s26_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (17361641481138401520,6,[0,1,4,3],false) := mkSlice (w := 4) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
def s26_Z : List SliceD := [(57421771435671756,4,[0,2,4],false),(12297829382473034410,6,[1,3,2,4],false),(281470681808895,5,[1,0,2,3],false),(17361641481138401520,6,[0,1,4,3],false),(14757395258967641292,6,[0,2,3,4],false),(14355442858917939,4,[0,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,1,3),(0,0,1)]),(2,[(3,0,3)]),(3,[(0,1,3),(1,2,3)]),(1,[(0,0,1)]),(4,[]),(3,[(0,1,3)]),(1,[(1,1,3)]),(2,[]),(1,[]),(5,[]),(3,[(1,2,3)]),(3,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,7,9,10,12,13,17,19,20,25],[1,4,11,15,21,23,27,29])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,128,512,1024,4096,8192,131072,524288,1048576,33554432]
def s26_QM : List Nat := [2,16,2048,32768,2097152,8388608,134217728,536870912]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 13 13 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,5,9,4,8,12,7,1,6,3,13,11,10,2,14]]
def s26_d_5 : List (List Nat) := [[w0,w49,w2,w54,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 10 [10525670911600]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 1 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w0,w49,w2,w13,w54],[w0,w1,w2,w13,w54,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 1) (nx := s26_x_5) (decHints s26_P 66 [16149400152982958560,2814880895734035,720617886713931270,4652500994311783424,8514911457315595]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 2 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 2) (nx := s26_x_6) (decHints s26_P 17 [6188406453425004833,67351646]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 8609887964089841532
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s27_B s17_B s17_L (by decide +kernel)
def s27_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,3,4,5,6,8,9,10],[0,7,11])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,32,64,256,512,1024]
def s27_QM : List Nat := [1,128,2048]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 7 8 3 8 2396745 16777215 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1248]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 1519425108871353622
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (71777214294589695,6,[0,1,2],false) := mkSlice (w := 0) s28_B s9_B s9_L (by decide +kernel)
def s28_Z : List SliceD := [(71777214294589695,6,[0,1,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,2,4,8,10,12],[0,3,5,6,9,14])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,16,256,1024,4096]
def s28_QM : List Nat := [1,8,32,64,512,16384]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 6 6 64 1090785345 68719476735 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [45024]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 18140776105324379072
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [64,128,256,2048,4096]
def s29_QM : List Nat := [4,8,16,32,1024]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 31 5 5 32 1082401 33554431 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 18433216236689027200
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,3,2,4],false) := mkSlice (w := 1) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (2459565876494606882,3,[2,3,4],false) := mkSlice (w := 1) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (47851476196393130,3,[2,1,4],false) := mkSlice (w := 1) s30_B s0_B s0_L (by decide +kernel)
def s30_Z : List SliceD := [(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,3,2,4],false),(2459565876494606882,3,[2,3,4],false),(47851476196393130,3,[2,1,4],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[7,13,14,16,19,22,26,28],[0,3,5,6,10,20])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [128,8192,16384,65536,524288,4194304,67108864,268435456]
def s30_QM : List Nat := [1,8,32,64,1024,1048576]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 63 8 6 64 4467856773185 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4,5]]
def s30_d_4 : List (List Nat) := [[w7,w0,w2,w13,w54],[w26,w0,w1,w2,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 14 [23401189458645008]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 15564677810327967744
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := fun _ h => by cases h
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide)) (by decide +kernel)
def s31_PM : List Nat := [2048,4096,16384]
def s31_QM : List Nat := [8,64,256,512,1024,8192]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 63 3 6 64 4161 262143 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := []
def s31_d_3 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 17872807838624577544
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,2048,8192,16384]
def s32_QM : List Nat := [2,4,128,256]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 15 4 4 16 4369 65535 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_3 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 18068717411758045888
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide +kernel)
def s33_PM : List Nat := [64,128,2048,4096]
def s33_QM : List Nat := [4,8,16,32,256]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 31 4 5 32 33825 1048575 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_3 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 18082176808474692608
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,16,20),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (1085102592571150095,4,[4,0,1,3],false) := mkSlice (w := 0) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (6148914691236517205,4,[1,3,4,2],false) := mkSlice (w := 0) s34_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,2,4,1],false) := mkSlice (w := 8) s34_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,4,3],false) := mkSlice (w := 1) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (14757395258967641292,4,[0,4,2,3],false) := mkSlice (w := 2) s34_B s29_B s29_L (by decide +kernel)
def s34_Z : List SliceD := [(1085102592571150095,4,[4,0,1,3],false),(6148914691236517205,4,[1,3,4,2],false),(18374966859414961920,4,[0,2,4,1],false),(12297829382473034410,4,[1,2,4,3],false),(14757395258967641292,4,[0,4,2,3],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[10,11,14,23,25,27,28,30],[2,6,7,8,9,12,17,19,24,26])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [1024,2048,16384,8388608,33554432,134217728,268435456,1073741824]
def s34_QM : List Nat := [4,64,128,256,512,4096,131072,524288,16777216,67108864]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 5 5 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,2,1,3,4,5,6]]
def s34_d_4 : List (List Nat) := [[w87,w0,w2,w13,w54],[w88,w0,w1,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 2 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 2) (nx := s34_x_4) (decHints s34_P 12 [105914182013440]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 3996723960442468164
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s35_B s17_B s17_L (by decide +kernel)
def s35_Z : List SliceD := [(93823560602965,4,[2,1,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[2,6,8,9,10,12,16,17,18,20,22,26],[0,1,3,4,7,11,14,19,30])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [4,64,256,512,1024,4096,65536,131072,262144,1048576,4194304,67108864]
def s35_QM : List Nat := [1,2,8,16,128,2048,16384,524288,1073741824]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 511 12 9 512 (ofL [18049651735527937,550831656968]) (ofL [1152921504606846975,281474976710655]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2528]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 6365935209750747224
def s36_R : List Nat := [0,1,2]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
def s36_Z : List SliceD := []
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := fun _ h => by cases h
def s36_C : List (Nat × List (Nat × Nat × Nat)) := []
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide +kernel)
def s36_PM : List Nat := [8,16,64]
def s36_QM : List Nat := [1,2,4,32,128]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 0 0 31 3 5 32 1057 32767 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0,1,2,3]]
def s36_d_1 : List (List Nat) := [[w0,w89],[w38,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_1 : LevelN true s36_T 1 s36_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 0) rfl rfl (by decide +kernel)
def s36_x_1 := toC16 s36_d_1
theorem s36_n_1 : 2 = s36_d_1.length := rfl
def s36_d_2 : List (List Nat) := [[w3,w0,w2],[w4,w0,w2],[w0,w2,w12],[w16,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_2 : LevelN true s36_T 2 s36_d_2 := levelStep_fast (nl := 2) (nx := s36_x_1) (decHints s36_P 2 [16]) s36_cfg s36_l_1 s36_n_1 rfl (by decide +kernel)
def s36_x_2 := toC16 s36_d_2
theorem s36_n_2 : 4 = s36_d_2.length := rfl
def s36_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 4) (nx := s36_x_2) (decHints s36_P 4 [12816]) s36_cfg s36_l_2 s36_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 76562361914229008
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[],[4,8],[0,5,6,9,10,12])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [16,256]
def s37_QM : List Nat := [1,32,64,512,1024,4096]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 1 1 63 2 6 64 65 4095 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[0]]
def s37_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 2 [2784]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T : Nat := 1519144862255224372
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (14355442858917939,3,[0,4,2],false) := mkSlice (w := 0) s38_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s38_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s38_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (6148914691236517205,4,[1,2,4],false) := mkSlice (w := 0) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (12297829382473034410,5,[1,4,2,3],false) := mkSlice (w := 1) s38_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (281470681808895,7,[0,1,3,2],false) := mkSlice (w := 0) s38_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (280375465148160,6,[0,1,2],false) := mkSlice (w := 8) s38_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_9 : SliceProp true s38_R s38_T (18374966859414961920,7,[0,1,2,4],false) := mkSlice (w := 8) s38_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_10 : SliceProp true s38_R s38_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s38_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_11 : SliceProp true s38_R s38_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s38_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_12 : SliceProp true s38_R s38_T (71777214294589695,6,[0,1,4,2],false) := mkSlice (w := 0) s38_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_13 : SliceProp true s38_R s38_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_14 : SliceProp true s38_R s38_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
def s38_Z : List SliceD := [(14355442858917939,3,[0,4,2],false),(217020518514230019,4,[0,3,4],false),(56294136361779,4,[0,3,2],false),(6148914691236517205,4,[1,2,4],false),(12297829382473034410,5,[1,4,2,3],false),(281470681808895,7,[0,1,3,2],false),(280375465148160,6,[0,1,2],false),(23925738098196565,4,[1,2,4],false),(187647121205930,4,[1,2,3],false),(18374966859414961920,7,[0,1,2,4],false),(16557098929935,4,[0,3,1],false),(3689348814741910323,6,[0,3,4,2],false),(71777214294589695,6,[0,1,4,2],false),(1095216660735,4,[0,1,2],false),(2459565876494606882,4,[4,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_14
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[(0,0,1)]),(3,[(1,0,2)]),(4,[(1,0,3),(1,0,1)]),(5,[(0,0,2),(1,4,1)]),(4,[(1,0,1)]),(6,[(2,0,2),(1,0,1)]),(7,[(1,0,2)]),(8,[(1,0,1)]),(1,[]),(6,[(1,0,1),(1,1,2)]),(6,[(1,0,1)]),(9,[(1,1,3),(1,0,1)]),(8,[(3,0,2)]),(10,[(2,1,2)]),(11,[]),(4,[(3,0,2),(1,0,1)]),(5,[]),(6,[(2,0,2),(1,3,1)]),(5,[(2,0,1),(2,4,3)]),(4,[(1,0,3),(1,0,2)]),(3,[]),(12,[]),(11,[(0,0,1)]),(12,[(3,1,3)]),(12,[(1,1,2),(3,1,3)]),(5,[(0,0,2)]),(9,[(3,1,2),(1,1,3)]),(13,[]),(5,[(0,0,2),(3,1,3)]),(5,[(1,0,3),(2,4,1)]),(2,[]),(14,[(3,0,2)]),(4,[]),(7,[]),(14,[]),(9,[]),(5,[(1,0,1),(2,4,3)]),(4,[(3,0,2)]),(9,[(2,0,2),(1,1,3)]),(10,[]),(4,[(1,0,3)]),(12,[(1,1,3)]),(5,[(1,1,3),(0,0,2)]),(4,[(1,0,2)]),(12,[(1,1,2)]),(5,[(3,1,2),(3,4,0)]),(14,[(1,0,1)]),(6,[(1,1,2)]),(5,[(2,0,1)]),(9,[(1,0,2)]),(5,[(1,0,3)]),(5,[(2,0,3)]),(9,[(2,0,2)]),(9,[(3,1,2)]),(5,[(3,1,2)]),(9,[(1,1,3)])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,4,5,9,10,12,16,18,20,24,28],[0,1,3,7,8,11,13,14,17,19,21,22,25])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,16,32,512,1024,4096,65536,262144,1048576,16777216,268435456]
def s38_QM : List Nat := [1,2,8,128,256,2048,8192,16384,131072,524288,2097152,4194304,33554432]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 58 58 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[34,16,1,35,36,24,10,23,2,13,22,37,18,6,0,3],[11,32,12,41,27,28,4,5,8,46,26,25,14,58,29,30],[43,59,49,7,60,61,62,63,64,33,66,19,38,68,56,42],[65,67,52,53,17,39,69,70,47,72,51,15,31,44,71,50],[57,9,20,21,40,45,48,73,54,55]]
def s38_d_4 : List (List Nat) := [[w90,w8,w2,w91],[w0,w92,w2,w93,w91],[w0,w92,w2,w91,w94],[w7,w0,w2,w91,w95],[w0,w1,w2,w95,w94],[w7,w0,w96,w13,w91],[w7,w90,w0,w2,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_4 : LevelN true s38_T 4 s38_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 11 [5442824154963393339,8]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide +kernel)
def s38_x_4 := toC16 s38_d_4
theorem s38_n_4 : 7 = s38_d_4.length := rfl
def s38_d_5 : List (List Nat) := [[w34,w8,w2,w13,w91],[w0,w8,w2,w13,w91,w94],[w97,w0,w8,w2,w91],[w0,w98,w2,w13,w91],[w0,w1,w2,w13,w91,w99],[w0,w92,w2,w12,w54],[w0,w92,w2,w91],[w0,w1,w92,w2,w93,w54],[w7,w83,w0,w2,w91],[w0,w1,w2,w91,w95],[w83,w0,w1,w2,w91,w94],[w100,w7,w0,w2,w13,w91],[w97,w7,w0,w2,w91],[w0,w1,w2,w96,w13,w91],[w100,w0,w1,w2,w13,w94],[w90,w0,w1,w2,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 7) (nx := s38_x_4) (decHints s38_P 199 [10100214016631356194,13536513623294611419,6578400385027492699,9861506849786367611,13022679289601048591,15812417227571966228,2717174104618313743,13526644101947218261,4308760822760508340,12896944567339303627,14050012559648183595,9563529609281658810,10141185831396218955,10072797218256731196,18099054380577205067,18148656968727489451,17043937914844392206,6598812557493436431,13238248313586102962,14174150528375297204,4139506386110]) s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 16 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w34,w1,w8,w2,w13,w54],[w0,w8,w2,w13,w91],[w42,w0,w1,w2,w13,w54],[w0,w1,w98,w2,w13,w54],[w34,w0,w1,w2,w13,w91],[w0,w1,w2,w13,w101],[w0,w1,w92,w2,w54],[w83,w0,w1,w2,w12,w54],[w7,w83,w0,w1,w2,w54],[w83,w0,w1,w2,w91],[w7,w0,w2,w13,w91],[w102,w0,w1,w2,w54],[w100,w0,w1,w2,w13,w91],[w0,w1,w2,w13,w91,w94],[w97,w0,w1,w2,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 16) (nx := s38_x_5) (decHints s38_P 543 [4812311929513050641,13525067318471688228,12876329183134007986,3151220884068547510,13482417319774333883,10859986719229066027,8070788151322975262,2162204810839264011,1302440917380223972,4842287993147010477,8120191407517641741,15785718183082396955,13372228199137954500,2500672358178339971,10107280724629531435,2612899227718498575,7089336937624126020,816736912828959516,15730410330987498405,6758974940333307220,6582994691274691102,17471089294492616028,2690067391195339808,898945455335007525,12847814627741928050,12469425171915780297,6456286082913096274,12843117293199974069,6137092988611255987,9820991261338446629,4792442610635490021,3436997624151061035,14966629535724217883,12332189791208663743,12370257240134135730,837874750531030523,13971448779819046122,9497491090794366019,5417182804468809144,12818005099095386939,12989715342902920372,3272726488212225750,7506334185362910076,2934295660723595371,13093855030706473000,12951999257361595283,16950277394696749310,13166773460809673531,7740437398886921907,8902726630757544888,2260121723]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 15 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w0,w1,w8,w2,w13,w54],[w4,w0,w1,w2,w13,w54],[w20,w0,w1,w2,w13,w54],[w0,w1,w2,w6,w13,w54],[w34,w0,w1,w2,w13,w54],[w10,w0,w1,w2,w13,w54],[w83,w0,w1,w2,w54],[w0,w1,w2,w12,w13,w54],[w7,w0,w1,w2,w13,w54],[w48,w0,w1,w2,w54],[w0,w1,w2,w13,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 15) (nx := s38_x_6) (decHints s38_P 653 [1792481159102398945,27054680953250049,12731676904489093568,8870692343533733632,13356369705806035865,3761403997934040503,795909027731747891,76872575374963571,3504656137158930705,7738326972838580272,1311218272010768179,1956586104366243840,3891113385629264051,3323709510451343363,2531909619574583907,18542384085415462,4616189687819591776,3962376231185499203,12715632195266926774,14988009276779311104,16365092859249105671,12930678960265282321,12912819801204919088,11772937410624798769,1095329515091200560,16396916075445629757,16155318768149891937,12684110174315626513,12682612050800345264,16170139394120748232,4910104761986073127,12927064543152448578,15885618701505607864,11934635183749100919,11195884203263242400,4784021401124844909,6582957930087580722,1602742396407995516,6567978623249998177,7039818638014765938,6592244401422688892,16240321113562962812,1956545805049050913,7224369813651859638,13893059130483805250,15616760989902211908,14178002381311188498,13631968055755586224,3594285316978446513,8898575974851392564,14150610660022238525,5097710906833234763,11435120907600663757,5834953638691172025,650731]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
def s38_x_7 := toC16 s38_d_7
theorem s38_n_7 : 11 = s38_d_7.length := rfl
def s38_d_8 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_8 : LevelN true s38_T 8 s38_d_8 := levelStep_fast (nl := 11) (nx := s38_x_7) (decHints s38_P 38 [850261879205315265,18164654599302941660,1356060044710424753,2164857147698649883,2843]) s38_cfg s38_l_7 s38_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 9 := lowSearch s38_B s38_l_8 (by decide +kernel)

def s39_T : Nat := 1519143797103334716
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (71777214294589695,6,[0,4,1,2],false) := mkSlice (w := 0) s39_B s5_B s5_L (by decide +kernel)
def s39_Z : List SliceD := [(71777214294589695,6,[0,4,1,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[2,3,4,5,8,10,12,16,18,20],[0,1,6,9,11,13,14,17,19,21,22])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [4,8,16,32,256,1024,4096,65536,262144,1048576]
def s39_QM : List Nat := [1,2,64,512,2048,8192,16384,131072,524288,2097152,4194304]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 2047 10 11 2048 (ofL [36046397799139329,550024380480]) (ofL [1152921504606846975,1125899906842623]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_6 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [114656]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 1179696056126873424
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (12297829382473034410,4,[2,3,4],false) := mkSlice (w := 1) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s40_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s40_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (6124988953138320640,3,[2,1,4],true) := mkSlice (w := 8) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s40_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_7 : SliceProp true s40_R s40_T (3674993371882992384,3,[2,0,4],true) := mkSlice (w := 8) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_8 : SliceProp true s40_R s40_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s40_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_9 : SliceProp true s40_R s40_T (3689292520605548544,3,[2,0,3],true) := mkSlice (w := 16) s40_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_10 : SliceProp true s40_R s40_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s40_B s4_B s4_L (by decide +kernel)
def s40_Z : List SliceD := [(4919131752989213764,4,[3,2,4],false),(2459565876494606882,4,[2,3,4],false),(12297829382473034410,4,[2,3,4],false),(9838263505978427528,4,[2,3,4],false),(93823560602965,4,[1,2,3],false),(6124988953138320640,3,[2,1,4],true),(225176545447116,4,[0,2,3],false),(3674993371882992384,3,[2,0,4],true),(14355442858917939,3,[0,2,4],false),(3689292520605548544,3,[2,0,3],true),(57421771435671756,3,[0,2,4],false)]
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_10
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(1,0,2),(1,0,1)]),(1,[(3,0,1),(3,0,2)]),(0,[]),(1,[(3,0,1)]),(1,[(3,0,2)]),(2,[(1,0,2)]),(3,[]),(4,[(3,0,1)]),(5,[]),(4,[(0,0,2)]),(1,[(1,0,1)]),(6,[]),(1,[(1,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(7,[]),(8,[]),(9,[]),(1,[]),(4,[(0,0,1)]),(4,[]),(10,[])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[4,6,8,9,10,12,17,18,19,22,28],[0,1,2,5,7,13,14,15,21,23,24,25,26,27,30,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [16,64,256,512,1024,4096,131072,262144,524288,4194304,268435456]
def s40_QM : List Nat := [1,2,4,32,128,8192,16384,32768,2097152,8388608,16777216,33554432,67108864,134217728,1073741824,2147483648]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 23 23 65535 11 16 65536 (ofL [281479271743489,4503668347895824,1099528405248]) (ofL [1152921504606846975,1152921504606846975,72057594037927935]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[21,7,17,19,0,16,13,5,18,6,3,12,14,9,15,20],[10,8,32,22,24,25,29,35,1,2,23,26,27,28,31,33],[49,4,11,30,34,37,40,43,44,45,46,47,36,39,41,42],[48,50,38,52,57,59,67,76,53,54,55,62,63,65,74,75],[77,51,56,58,60,61,64,66,68,69,70,71,72,73,78,80],[79,81,82,83]]
def s40_d_2 : List (List Nat) := [[w55,w103,w52],[w88,w104,w15],[w55,w104,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_2 : LevelN true s40_T 2 s40_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 5 [3947806132]) s40_cfg (LevelN_nil true s40_T 1) rfl rfl (by decide +kernel)
def s40_x_2 := toC16 s40_d_2
theorem s40_n_2 : 3 = s40_d_2.length := rfl
def s40_d_3_0 : List (List Nat) := [[w105,w0,w13,w52],[w55,w103,w2,w54],[w103,w2,w13,w52],[w106,w20,w13,w52],[w55,w20,w49,w52],[w107,w1,w50,w13],[w108,w1,w13,w52],[w55,w107,w1,w13],[w10,w1,w13,w109],[w0,w51,w15,w52],[w0,w51,w2,w60],[w0,w51,w2,w110],[w106,w0,w51,w52],[w104,w2,w111,w54],[w112,w104,w2,w54],[w104,w2,w13,w113],[w114,w104,w2,w13],[w104,w2,w15,w54],[w55,w104,w2,w54],[w104,w2,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_3_0 : LevelN true s40_T 3 s40_d_3_0 := levelStep_fast (nl := 3) (nx := s40_x_2) (decHints s40_P 19 [13672576302237859770,772274606521470398]) s40_cfg s40_l_2 s40_n_2 rfl (by decide +kernel)
def s40_d_3_1 : List (List Nat) := [[w88,w104,w2,w13],[w115,w2,w15,w52],[w88,w115,w2,w15],[w55,w115,w2,w52],[w55,w88,w115,w2],[w116,w106,w13,w52],[w106,w0,w15,w52],[w55,w88,w106,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_3_1 : LevelN true s40_T 3 s40_d_3_1 := levelStep_fast (nl := 3) (nx := s40_x_2) (decHints s40_P 10 [13669690109421533625,14]) s40_cfg s40_l_2 s40_n_2 rfl (by decide +kernel)
def s40_d_3 : List (List Nat) := (s40_d_3_0 ++ s40_d_3_1)
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := (LevelN_append s40_l_3_0 s40_l_3_1)
def s40_x_3 := toC16 s40_d_3
theorem s40_n_3 : 28 = s40_d_3.length := rfl
def s40_d_4_0 : List (List Nat) := [[w0,w117,w2,w13,w118],[w0,w117,w2,w13,w52],[w105,w0,w2,w13,w54],[w0,w119,w2,w13,w52],[w0,w120,w2,w13,w52],[w22,w20,w2,w13,w54],[w20,w19,w2,w13,w52],[w103,w2,w13,w54],[w106,w20,w2,w13,w54],[w55,w20,w49,w2,w54],[w20,w49,w2,w13,w52],[w20,w1,w2,w13,w59],[w20,w1,w50,w13,w52],[w108,w1,w2,w13,w54],[w55,w20,w1,w13,w52],[w107,w1,w2,w13,w52],[w107,w1,w2,w13],[w20,w62,w2,w13,w52],[w10,w1,w2,w13,w59],[w88,w10,w1,w50,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4_0 : LevelN true s40_T 4 s40_d_4_0 := levelStep_fast (nl := 28) (nx := s40_x_3) (decHints s40_P 54 [1636066686265268121,13889406617510918817,4810337840810203927,5136146230589242236,16937184408651591]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_d_4_1 : List (List Nat) := [[w10,w1,w13,w15,w52],[w10,w1,w2,w13,w60],[w26,w10,w1,w13,w52],[w55,w88,w10,w1,w13],[w10,w1,w66,w13,w54],[w121,w10,w1,w13,w54],[w22,w0,w2,w13,w52],[w88,w22,w0,w2,w13],[w0,w122,w2,w13],[w0,w51,w2,w15,w54],[w26,w0,w51,w2,w54],[w0,w51,w2,w13,w52],[w106,w0,w51,w2,w54],[w0,w51,w2,w52],[w7,w0,w13,w15,w52],[w7,w0,w2,w13,w60],[w26,w7,w0,w13,w52],[w0,w122,w2,w13,w52],[w104,w2,w13,w54],[w115,w2,w15,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4_1 : LevelN true s40_T 4 s40_d_4_1 := levelStep_fast (nl := 28) (nx := s40_x_3) (decHints s40_P 57 [1908528897117182907,13385163968873188475,13236558808651775152,1257707489377432508,14721490635370376221,260430212988092]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_d_4_2 : List (List Nat) := [[w55,w115,w2,w54],[w115,w2,w13,w52],[w88,w115,w2,w13],[w116,w106,w2,w13,w54],[w106,w0,w2,w15,w54],[w106,w0,w2,w13,w110],[w106,w0,w123,w2,w13],[w55,w106,w0,w2,w54],[w106,w0,w2,w13,w52],[w106,w0,w13,w52],[w88,w106,w0,w2,w13],[w0,w49,w2,w15,w52],[w88,w0,w49,w2,w15],[w55,w0,w49,w2,w52],[w55,w88,w0,w49,w2],[w0,w124,w2,w13,w52],[w0,w125,w2,w13,w52],[w126,w0,w1,w2,w54],[w127,w0,w1,w2,w13],[w0,w1,w2,w13,w109]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4_2 : LevelN true s40_T 4 s40_d_4_2 := levelStep_fast (nl := 28) (nx := s40_x_3) (decHints s40_P 73 [9893579334201725474,14741888754385931721,7332278409945472711,14360129198915024540,7388292308860230752,14189818625303329654,14101252975839392207,3]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_d_4_3 : List (List Nat) := [[w128,w0,w2,w13,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_4_3 : LevelN true s40_T 4 s40_d_4_3 := levelStep_fast (nl := 28) (nx := s40_x_3) (decHints s40_P 0 []) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_d_4 : List (List Nat) := ((s40_d_4_0 ++ s40_d_4_1) ++ (s40_d_4_2 ++ s40_d_4_3))
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := (LevelN_append (LevelN_append s40_l_4_0 s40_l_4_1) (LevelN_append s40_l_4_2 s40_l_4_3))
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 61 = s40_d_4.length := rfl
def s40_d_5_0 : List (List Nat) := [[w0,w117,w2,w13,w54],[w0,w119,w2,w13,w54],[w0,w8,w2,w13,w52],[w9,w0,w2,w13,w52],[w20,w19,w2,w13,w54],[w20,w49,w2,w13,w54],[w20,w1,w50,w2,w13,w54],[w55,w20,w1,w2,w13,w54],[w20,w1,w2,w13,w52],[w10,w1,w50,w2,w13,w54],[w10,w1,w2,w13,w15,w54],[w26,w10,w1,w2,w13,w54],[w55,w10,w1,w2,w13,w54],[w10,w1,w2,w13,w54,w52],[w10,w1,w2,w13,w52],[w81,w10,w1,w2,w13,w54],[w88,w10,w1,w2,w13],[w10,w1,w2,w13,w54,w72],[w73,w10,w1,w2,w13,w54],[w22,w0,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_0 : LevelN true s40_T 5 s40_d_5_0 := levelStep_fast (nl := 61) (nx := s40_x_4) (decHints s40_P 201 [13813139403425059098,1878311218848250292,10416926045787724466,10378858224435302409,40691041082579344,13489173898170339610,4337505275734669899,12726067929888271121,7599870671262172,5459572341282625488,13967017305113144523,3543185075709198647,1973386534496304236,8078051373655744950,13203269909841182765,3683405531843642579,7515205219116]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_1 : List (List Nat) := [[w0,w19,w2,w13,w52],[w88,w0,w19,w2,w13],[w0,w51,w2,w13,w54],[w0,w51,w2,w54],[w7,w0,w2,w13,w15,w54],[w26,w7,w0,w2,w13,w54],[w7,w0,w2,w13,w52],[w115,w2,w13,w54],[w106,w0,w2,w13,w54],[w0,w49,w2,w15,w54],[w55,w0,w49,w2,w54],[w0,w49,w2,w13,w52],[w88,w0,w49,w2,w13],[w0,w124,w2,w13,w54],[w48,w0,w2,w13,w52],[w0,w1,w2,w13,w59],[w0,w1,w50,w2,w15,w54],[w0,w1,w50,w2,w13,w52],[w88,w0,w1,w50,w2,w13],[w0,w1,w2,w13,w15,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_1 : LevelN true s40_T 5 s40_d_5_1 := levelStep_fast (nl := 61) (nx := s40_x_4) (decHints s40_P 280 [830452767046155161,8134827261803572811,3666389284810487479,801850546541371667,10170783415530295474,824423579659218898,7746456589709774094,8142178566543093213,15110732466573250804,5953224409538280153,13308409968889843727,3536200984547172597,4386784278227041555,9304296226592636195,6323816182240686623,2468239842125135189,12835557072173142290,7588843407081088711,17302581727097088783,13212291177761883153,6590772826894726581,1247765443040649079,10426711794611589402,12978042751823322953,2932474048278475697,7058386036871661602,18001363576793913119,17968]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_2 : List (List Nat) := [[w88,w0,w1,w2,w13,w15],[w0,w1,w2,w13,w60],[w26,w55,w0,w1,w2,w54],[w26,w0,w1,w2,w13,w52],[w26,w88,w0,w1,w2,w13],[w55,w0,w1,w2,w13,w52],[w55,w88,w0,w1,w2,w13],[w61,w1,w2,w13,w52],[w129,w1,w2,w13,w52],[w0,w62,w2,w13,w52],[w63,w0,w2,w13,w52],[w0,w1,w2,w130,w13,w52],[w131,w0,w1,w2,w13,w52],[w0,w1,w2,w13,w52],[w0,w1,w66,w2,w13,w54],[w121,w0,w1,w2,w13,w54],[w0,w1,w2,w132,w13,w54],[w0,w1,w70,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_5_2 : LevelN true s40_T 5 s40_d_5_2 := levelStep_fast (nl := 61) (nx := s40_x_4) (decHints s40_P 133 [6756161588294848368,8211823821523867663,14285448201809931756,1424951830674650,13371192260868288539,10376775245158023169,5423602746004106185,1964049256321161547,121597766677195627,149477507463530011,362560731688743169]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5 : List (List Nat) := (s40_d_5_0 ++ (s40_d_5_1 ++ s40_d_5_2))
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := (LevelN_append s40_l_5_0 (LevelN_append s40_l_5_1 s40_l_5_2))
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 58 = s40_d_5.length := rfl
def s40_d_6 : List (List Nat) := [[w0,w8,w2,w13,w54],[w9,w0,w2,w13,w54],[w20,w1,w2,w13,w54],[w10,w1,w2,w13,w54],[w0,w19,w2,w13,w54],[w7,w0,w2,w13,w54],[w0,w49,w2,w13,w54],[w48,w0,w2,w13,w54],[w0,w1,w50,w2,w13,w54],[w0,w1,w2,w13,w15,w54],[w26,w0,w1,w2,w13,w54],[w55,w0,w1,w2,w13,w54],[w0,w1,w2,w13,w54,w52],[w0,w1,w2,w13,w52],[w81,w0,w1,w2,w13,w54],[w88,w0,w1,w2,w13],[w0,w1,w2,w13,w54,w72],[w73,w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 58) (nx := s40_x_5) (decHints s40_P 606 [18092331962398015744,12878238710601724641,11736663607322085554,168082205482984161,1374094444727238848,12879083137731210298,1092150116747458,1382063099402584545,15045290832456388638,1370180330086456001,3544670538712682801,6134997038035755313,1523674371872031922,16259369031126881118,13096668620834003129,1240373020412917424,1382940626451117779,3535713778770580243,10293077953731187230,1256777942668868955,795770795931086355,72773729671580573,10025330740683062193,9711952387527202,3121762067740238509,959637260427507020,12471895716795878741,9585156506810196562,5918632682781151488,3121751028770243845,13903211236911601052,2382724161317445821,13313356291316535859,1089358540519384780,9079767025948888866,1405974380810385432,2675287978661648403,1962444379619854341,13767224441774457264,7333096922214767361,2253560266720830701,3676496032927986,221012695950328591,13293781730105382176,3300589724002945920,18262294088552051168,18145301557559932731,3841769622797811936,2257799782088126773,2526855704642330627,2581090489572730143,537403915]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_x_6 := toC16 s40_d_6
theorem s40_n_6 : 18 = s40_d_6.length := rfl
def s40_d_7 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := levelStep_fast (nl := 18) (nx := s40_x_6) (decHints s40_P 48 [869224073900653328,3657258369567166480,14390056551211676091,3244791494196529604,188]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 8 := lowSearch s40_B s40_l_7 (by decide +kernel)

def s41_T : Nat := 6293313557640927062
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s41_B s2_B s2_L (by decide +kernel)
def s41_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s41_Z_ok : ∀ s ∈ s41_Z, SliceProp true s41_R s41_T s := by
  intro s hs
  unfold s41_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s41_s_0
  exact absurd hs (by simp)
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[],[1,2,4,8,9,10],[0,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [2,4,16,256,512,1024]
def s41_QM : List Nat := [1,8,32,2048,8192]
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 31 6 5 32 34636833 1073741823 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
def s41_P : List (List Nat) := [[0]]
def s41_d_4 : List (List Nat) := [[w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_4 : LevelN true s41_T 4 s41_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [2272]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T : Nat := 1528714126702351718
def s42_R : List Nat := [0,1,2,3,4]
def s42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s42_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_1 : SliceProp true s42_R s42_T (3689348814741910323,4,[0,3,4],false) := mkSlice (w := 0) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_2 : SliceProp true s42_R s42_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_3 : SliceProp true s42_R s42_T (93823560602965,4,[2,1,3],false) := mkSlice (w := 0) s42_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_4 : SliceProp true s42_R s42_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_5 : SliceProp true s42_R s42_T (23925738098196565,4,[2,1,4],false) := mkSlice (w := 0) s42_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_6 : SliceProp true s42_R s42_T (71777214294589695,6,[1,2,0,4],false) := mkSlice (w := 0) s42_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_7 : SliceProp true s42_R s42_T (264913582878960,6,[0,1,3],false) := mkSlice (w := 4) s42_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_8 : SliceProp true s42_R s42_T (17361641481138401520,7,[1,0,3,4],false) := mkSlice (w := 4) s42_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_9 : SliceProp true s42_R s42_T (281470681808895,7,[0,2,1,3],false) := mkSlice (w := 0) s42_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_10 : SliceProp true s42_R s42_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s42_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_11 : SliceProp true s42_R s42_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s42_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_12 : SliceProp true s42_R s42_T (18446462603027742720,4,[2,3,0,1],true) := mkSlice (w := 16) s42_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_s_13 : SliceProp true s42_R s42_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s42_B s27_B s27_L (by decide +kernel)
def s42_Z : List SliceD := [(5787213827046133840,4,[1,3,4],false),(3689348814741910323,4,[0,3,4],false),(4222189076152335,4,[0,1,4],false),(93823560602965,4,[2,1,3],false),(217020518514230019,4,[0,3,4],false),(23925738098196565,4,[2,1,4],false),(71777214294589695,6,[1,2,0,4],false),(264913582878960,6,[0,1,3],false),(17361641481138401520,7,[1,0,3,4],false),(281470681808895,7,[0,2,1,3],false),(1085102592571150095,5,[0,1,3,4],false),(3472328296227680304,4,[0,3,4],false),(18446462603027742720,4,[2,3,0,1],true),(6148914691236517205,5,[2,1,3,4],false)]
theorem s42_Z_ok : ∀ s ∈ s42_Z, SliceProp true s42_R s42_T s := by
  intro s hs
  unfold s42_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s42_s_13
  exact absurd hs (by simp)
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(3,0,2),(1,3,1)]),(2,[]),(3,[(0,0,2)]),(4,[]),(5,[(0,0,1)]),(5,[(3,0,1)]),(2,[(1,0,2)]),(2,[(3,0,2),(1,3,1)]),(6,[]),(7,[(1,0,1)]),(8,[(1,2,3)]),(4,[(1,1,2)]),(3,[(3,0,1),(3,3,2)]),(8,[(1,1,2),(1,4,3)]),(8,[(1,2,3),(2,4,1)]),(1,[(1,1,2)]),(4,[(3,1,2)]),(0,[]),(3,[(0,0,1)]),(5,[]),(7,[(3,1,2),(1,1,2)]),(9,[(0,1,2),(0,4,3)]),(3,[(3,0,2)]),(7,[(3,0,1),(1,3,2)]),(7,[(1,0,1),(2,3,2)]),(7,[(2,1,2),(1,0,1)]),(1,[(1,0,2)]),(10,[(1,0,3)]),(7,[(1,0,1),(3,3,2)]),(7,[(1,1,2),(3,0,2)]),(9,[(0,1,2),(1,2,3)]),(2,[(3,0,2)]),(6,[(2,0,1),(0,4,3)]),(7,[(3,0,2),(1,3,1)]),(11,[(3,0,2),(1,3,1)]),(11,[(1,1,2)]),(7,[(1,0,2),(3,0,2)]),(2,[(1,1,2)]),(2,[(3,1,2),(1,3,0)]),(2,[(3,1,2)]),(8,[(1,1,3),(1,0,1)]),(9,[(3,0,1),(0,4,2)]),(8,[]),(7,[(1,0,1),(1,1,2)]),(9,[]),(12,[]),(8,[(1,1,3),(0,0,1)]),(7,[(3,0,1),(1,1,2)]),(9,[(3,0,1),(3,4,2)]),(10,[]),(9,[(3,0,1)]),(5,[(3,0,2)]),(9,[(3,0,1),(2,2,3)]),(7,[(1,0,1),(1,0,2)]),(7,[(1,1,2),(1,0,2)]),(13,[]),(3,[]),(9,[(0,2,3)]),(9,[(0,1,2)]),(9,[(3,0,1),(1,2,3)]),(7,[(3,0,1)]),(9,[(2,2,3),(0,1,2)]),(7,[(2,0,1)]),(9,[(0,1,2),(3,0,3)]),(7,[(1,1,2),(2,3,0)]),(11,[(1,0,2)]),(4,[(1,0,2)]),(7,[(1,0,2)]),(6,[(2,0,1)]),(7,[(3,1,2)]),(7,[(1,1,2)]),(7,[(0,1,2),(1,1,2)]),(6,[(2,0,3)]),(7,[(3,0,2)]),(5,[(0,0,2)]),(6,[(3,0,3),(1,4,2)]),(8,[(1,0,1)]),(8,[(1,0,1),(1,4,2)]),(8,[(1,0,2),(1,1,3)]),(9,[(3,0,3)]),(8,[(1,1,3),(2,4,2)]),(6,[(0,0,3)]),(6,[(1,0,3)]),(9,[(2,2,3)]),(6,[(3,0,3)]),(8,[(1,1,3)]),(8,[(2,0,2)])]
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[1,2,5,6,8,10,12,16,17,18,20,21,24,26,28],[0,3,4,7,13,14,15,19,22,23,25,27,30])
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [2,4,32,64,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s42_QM : List Nat := [1,8,16,128,8192,16384,32768,524288,4194304,8388608,33554432,134217728,1073741824]
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 88 88 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
def s42_P : List (List Nat) := [[4,20,2,56,9,50,7,18,12,57,5,43,46,45,16,0],[11,41,28,10,30,15,19,59,6,32,71,21,14,51,88,27],[77,31,89,90,91,60,92,93,94,95,96,97,115,100,107,112],[113,116,106,124,103,109,110,118,120,123,125,128,131,132,42,44],[66,70,98,99,25,114,119,126,61,8,24,108,117,121,122,127],[129,55,68,17,101,102,111,36,130,37,133,142,65,75,13,105],[35,53,136,137,138,139,143,144,146,147,148,155,157,69,86,104],[23,26,134,141,145,149,150,151,152,153,62,160,163,171,172,173],[179,182,185,189,190,192,195,204,205,211,212,213,214,1,3,29],[48,49,52,58,135,154,156,158,159,161,162,164,165,167,168,170],[174,175,176,180,183,187,188,191,194,196,197,198,199,201,202,203],[207,210,74,215,223,78,84,40,140,67,169,177,178,181,184,186],[200,72,206,208,209,216,217,218,220,221,222,224,79,80,81,83],[85,34,38,64,166,193,73,219,225,82,227,228,22,33,39,47],[54,63,76,226,229,230,87]]
def s42_d_1 : List (List Nat) := [[w133,w134]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_1 : LevelN true s42_T 1 s42_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 0 []) s42_cfg (LevelN_nil true s42_T 0) rfl rfl (by decide +kernel)
def s42_x_1 := toC16 s42_d_1
theorem s42_n_1 : 1 = s42_d_1.length := rfl
def s42_d_2 : List (List Nat) := [[w135,w136,w25],[w137,w25,w138],[w133,w19,w138],[w139,w133,w0],[w140,w134,w25],[w137,w133,w0],[w135,w0,w141]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_2 : LevelN true s42_T 2 s42_d_2 := levelStep_fast (nl := 1) (nx := s42_x_1) (decHints s42_P 7 [2734743113032289099]) s42_cfg s42_l_1 s42_n_1 rfl (by decide +kernel)
def s42_x_2 := toC16 s42_d_2
theorem s42_n_2 : 7 = s42_d_2.length := rfl
def s42_d_3_0 : List (List Nat) := [[w135,w0,w66,w25],[w8,w136,w25,w72],[w135,w1,w136,w13],[w1,w30,w25,w138],[w30,w25,w54,w138],[w30,w25,w138],[w142,w1,w30,w138],[w137,w1,w13,w138],[w143,w19,w25,w138],[w140,w19,w25,w138],[w144,w0,w25,w138],[w133,w1,w2,w138],[w145,w0,w146,w25],[w147,w145,w0,w13],[w85,w1,w148,w72],[w85,w137,w1,w72],[w149,w140,w1,w72],[w140,w1,w150,w2],[w85,w151,w1,w66],[w142,w30,w25,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3_0 : LevelN true s42_T 3 s42_d_3_0 := levelStep_fast (nl := 7) (nx := s42_x_2) (decHints s42_P 18 [13404036042659209788,10123120530308234349]) s42_cfg s42_l_2 s42_n_2 rfl (by decide +kernel)
def s42_d_3_1 : List (List Nat) := [[w30,w25,w152,w138],[w143,w30,w25,w72],[w30,w25,w72,w138],[w0,w148,w25,w72],[w137,w0,w25,w72],[w139,w0,w25,w138],[w144,w0,w25,w72],[w133,w0,w19,w72],[w139,w140,w0,w25],[w137,w140,w0,w25],[w140,w133,w0,w19],[w0,w134,w25,w72],[w140,w134,w1,w13],[w137,w153,w0,w13],[w145,w0,w66,w25],[w140,w154,w2,w25],[w140,w155,w2,w25],[w140,w1,w136,w25],[w135,w156,w0,w25],[w140,w0,w141,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3_1 : LevelN true s42_T 3 s42_d_3_1 := levelStep_fast (nl := 7) (nx := s42_x_2) (decHints s42_P 26 [14466889971647260614,14469159350612642761,15869626123941561532,220]) s42_cfg s42_l_2 s42_n_2 rfl (by decide +kernel)
def s42_d_3_2 : List (List Nat) := [[w0,w155,w66,w25],[w157,w0,w136,w25],[w158,w145,w0,w13],[w1,w159,w136,w13],[w135,w160,w0,w13],[w151,w1,w136,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_3_2 : LevelN true s42_T 3 s42_d_3_2 := levelStep_fast (nl := 7) (nx := s42_x_2) (decHints s42_P 2 [921404]) s42_cfg s42_l_2 s42_n_2 rfl (by decide +kernel)
def s42_d_3 : List (List Nat) := (s42_d_3_0 ++ (s42_d_3_1 ++ s42_d_3_2))
theorem s42_l_3 : LevelN true s42_T 3 s42_d_3 := (LevelN_append s42_l_3_0 (LevelN_append s42_l_3_1 s42_l_3_2))
def s42_x_3 := toC16 s42_d_3
theorem s42_n_3 : 46 = s42_d_3.length := rfl
def s42_d_4_0 : List (List Nat) := [[w161,w0,w19,w25,w54],[w0,w19,w8,w25,w72],[w161,w0,w19,w1,w72],[w143,w8,w2,w25,w72],[w161,w0,w117,w25,w54],[w0,w117,w8,w25,w72],[w0,w8,w23,w25,w72],[w0,w162,w2,w25,w72],[w135,w0,w2,w25,w72],[w0,w8,w66,w25,w72],[w161,w0,w1,w117,w72],[w161,w0,w1,w66,w72],[w135,w0,w1,w66,w13],[w1,w8,w136,w13,w72],[w163,w0,w1,w13,w72],[w0,w164,w2,w25,w72],[w165,w0,w1,w13,w72],[w165,w0,w1,w13],[w0,w166,w1,w25,w72],[w0,w167,w1,w25,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_0 : LevelN true s42_T 4 s42_d_4_0 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 36 [13990366014536819275,13990366034577963187,3403502081011099064,37075665831571683]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_1 : List (List Nat) := [[w157,w10,w0,w25,w72],[w1,w30,w84,w25,w54],[w30,w84,w25,w54],[w142,w1,w30,w84,w54],[w1,w30,w13,w138],[w0,w19,w1,w25,w138],[w143,w19,w84,w25,w54],[w0,w19,w25,w138],[w140,w19,w1,w13,w138],[w144,w0,w1,w13,w138],[w143,w1,w2,w25,w138],[w0,w1,w23,w25,w138],[w140,w1,w2,w25,w138],[w0,w168,w2,w25,w138],[w145,w0,w2,w25,w138],[w0,w1,w146,w25,w138],[w156,w140,w1,w13,w138],[w145,w0,w1,w146,w13],[w147,w0,w1,w13,w138],[w0,w19,w1,w169,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_1 : LevelN true s42_T 4 s42_d_4_1 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 70 [14555875476066300034,14296338821930462411,14825204258453253229,15807875470729201327,18165005128542482678,3270935863195340650,15821692785097907371]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_2 : List (List Nat) := [[w0,w170,w1,w169,w72],[w0,w1,w169,w66,w72],[w1,w30,w13,w171],[w0,w172,w1,w72],[w85,w1,w30,w72],[w85,w140,w19,w1,w72],[w85,w139,w0,w1,w72],[w140,w173,w1,w2,w72],[w85,w156,w140,w1,w72],[w85,w140,w174,w1,w2],[w175,w85,w140,w1,w2],[w85,w140,w1,w66,w72],[w0,w1,w150,w2,w72],[w85,w151,w1,w2,w72],[w85,w0,w1,w66,w176],[w85,w177,w1,w2,w72],[w85,w157,w0,w1,w66],[w85,w158,w0,w1,w72],[w1,w30,w13,w25,w152],[w30,w13,w25,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_2 : LevelN true s42_T 4 s42_d_4_2 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 46 [2453365535315977740,15042244692922026827,15289512881041962169,4580428204434387191,11805795939569251062,1808422276482779]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_3 : List (List Nat) := [[w14,w30,w13,w152],[w1,w30,w13,w178,w152],[w142,w1,w30,w13,w152],[w1,w30,w13,w152,w138],[w179,w1,w30,w13],[w143,w19,w1,w13,w152],[w143,w19,w13,w25,w152],[w0,w19,w25,w152,w138],[w144,w0,w1,w13,w152],[w143,w1,w23,w13,w152],[w180,w143,w1,w13,w152],[w143,w1,w30,w13,w54],[w0,w1,w30,w25,w72],[w143,w30,w13,w25,w54],[w142,w0,w30,w25,w54],[w0,w30,w25,w72],[w142,w0,w1,w30,w72],[w1,w30,w13,w72,w138],[w0,w1,w148,w13,w72],[w137,w0,w1,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_3 : LevelN true s42_T 4 s42_d_4_3 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 58 [6880095045162526284,18432597441002584932,11262160418932955905,12311190176940444475,14001042519881338045,13483673873265118173,81709525]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_4 : List (List Nat) := [[w140,w0,w19,w1,w25],[w139,w0,w1,w25,w72],[w157,w0,w19,w25,w72],[w0,w19,w25,w181,w72],[w143,w0,w19,w25,w72],[w0,w19,w25,w72,w138],[w140,w0,w19,w25,w72],[w140,w0,w19,w25],[w139,w0,w25,w72],[w139,w0,w1,w13,w138],[w144,w0,w1,w13,w72],[w0,w19,w159,w13,w72],[w139,w140,w0,w1,w13],[w137,w140,w0,w1,w13],[w140,w0,w19,w159,w13],[w140,w153,w0,w19,w13],[w0,w134,w1,w13,w72],[w143,w1,w182,w13,w54],[w0,w1,w182,w25,w72],[w140,w0,w1,w23,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_4 : LevelN true s42_T 4 s42_d_4_4 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 70 [18207449857973435355,7803939973850598845,1296673911524232477,17643713402380144027,17022212880430414634,881541611781754717,2253473407497395565,12853029217933189361,2994771995777466]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_5 : List (List Nat) := [[w157,w0,w23,w25,w72],[w0,w174,w2,w25,w138],[w157,w0,w2,w25,w138],[w145,w0,w2,w25,w72],[w0,w1,w66,w25,w138],[w133,w0,w1,w2,w72],[w140,w0,w174,w2,w25],[w157,w140,w0,w2,w25],[w140,w0,w1,w66,w25],[w183,w140,w0,w2,w25],[w135,w140,w0,w2,w25],[w156,w140,w0,w1,w25],[w140,w133,w0,w1,w2],[w0,w154,w2,w25,w72],[w0,w155,w2,w25,w72],[w157,w0,w184,w25,w72],[w157,w0,w66,w25,w72],[w157,w0,w66,w25],[w0,w1,w136,w25,w72],[w145,w0,w1,w66,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_5 : LevelN true s42_T 4 s42_d_4_5 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 63 [4836695245303867010,16973481975160625167,5980427219105330120,17591038144628779917,3376608786353462208,881580667429778061,18251819087389073211,3602069684854529851]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4_6 : List (List Nat) := [[w158,w0,w1,w13,w138],[w0,w174,w159,w2,w13],[w0,w1,w159,w66,w13],[w140,w1,w136,w13,w72],[w140,w1,w154,w2,w13],[w140,w155,w1,w2,w13],[w140,w1,w136,w13],[w158,w140,w0,w1,w13],[w183,w0,w159,w2,w13],[w156,w0,w1,w159,w13],[w135,w156,w0,w1,w13],[w140,w160,w0,w1,w13],[w151,w0,w1,w66,w13],[w0,w1,w136,w13,w176],[w0,w155,w1,w66,w13],[w158,w157,w0,w13,w72],[w157,w0,w1,w136,w13],[w0,w185,w1,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4_6 : LevelN true s42_T 4 s42_d_4_6 := levelStep_fast (nl := 46) (nx := s42_x_3) (decHints s42_P 47 [1085637096183242571,16282976725307828670,4587820010980506955,13384151708099141878,2376418526555064762,2268116425043407455,17422386329613431743,179642311]) s42_cfg s42_l_3 s42_n_3 rfl (by decide +kernel)
def s42_d_4 : List (List Nat) := ((s42_d_4_0 ++ (s42_d_4_1 ++ s42_d_4_2)) ++ ((s42_d_4_3 ++ s42_d_4_4) ++ (s42_d_4_5 ++ s42_d_4_6)))
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := (LevelN_append (LevelN_append s42_l_4_0 (LevelN_append s42_l_4_1 s42_l_4_2)) (LevelN_append (LevelN_append s42_l_4_3 s42_l_4_4) (LevelN_append s42_l_4_5 s42_l_4_6)))
def s42_x_4 := toC16 s42_d_4
set_option maxHeartbeats 0 in
theorem s42_n_4 : 138 = s42_d_4.length := by decide +kernel
def s42_d_5_0 : List (List Nat) := [[w0,w19,w1,w8,w13,w152],[w0,w1,w117,w8,w13,w152],[w0,w1,w117,w13,w152],[w0,w19,w8,w13,w25,w54],[w0,w19,w1,w13,w181,w54],[w161,w0,w19,w1,w13,w54],[w0,w19,w1,w8,w13,w72],[w143,w1,w8,w2,w13,w54],[w161,w0,w1,w2,w25,w54],[w0,w1,w8,w2,w25,w72],[w143,w8,w2,w13,w25,w54],[w0,w117,w8,w13,w25,w54],[w161,w0,w8,w2,w25,w54],[w0,w8,w23,w13,w25,w54],[w0,w8,w2,w25,w72],[w0,w1,w117,w13,w181,w54],[w161,w0,w1,w117,w13,w54],[w0,w1,w117,w8,w13,w72],[w161,w0,w1,w2,w181,w54],[w143,w1,w2,w13,w181,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_0 : LevelN true s42_T 5 s42_d_5_0 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 81 [3528489733131253611,13996104753486478263,13313340730853035447,5310378343470973104,15861866783527676353,4679852170663879041,15280675039544951826,6614786179275112688,185299186]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_1 : List (List Nat) := [[w0,w1,w186,w13,w181,w54],[w161,w0,w1,w8,w2,w72],[w161,w0,w1,w2,w72],[w0,w1,w162,w2,w13,w72],[w135,w0,w1,w2,w13,w72],[w0,w1,w8,w66,w13,w72],[w0,w19,w1,w13,w187],[w188,w0,w1,w13,w152],[w0,w1,w2,w189,w72],[w9,w0,w2,w25,w72],[w0,w164,w1,w2,w13,w72],[w64,w0,w1,w13,w72],[w0,w166,w1,w13,w25,w54],[w10,w0,w1,w25,w72],[w0,w167,w1,w13,w72],[w10,w0,w1,w13,w72,w176],[w157,w10,w0,w1,w13,w72],[w1,w30,w13,w84,w54],[w0,w19,w1,w84,w25,w54],[w0,w19,w84,w25,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_1 : LevelN true s42_T 5 s42_d_5_1 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 209 [3103337007645933835,10446116451009028395,18177287150658499308,13262865740812853037,13449097001693573841,3527179747819173559,9530658809576493542,2571980566426521359,6194769568168223666,13094388725702153720,4824550431174930981,7345973185003797467,9016808650858200400,3171088438599602763,8500367635838098220,4549265791244188475,17882705927559492229,6566001975426723073,8852569255231760165,18022890942508302555,15429226829076015776,2721]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_2 : List (List Nat) := [[w0,w19,w1,w13,w138],[w143,w1,w2,w84,w25,w54],[w0,w1,w23,w84,w25,w54],[w0,w1,w2,w25,w138],[w140,w1,w2,w13,w138],[w0,w168,w1,w2,w13,w138],[w145,w0,w1,w2,w13,w138],[w0,w1,w146,w13,w138],[w0,w19,w1,w169,w13,w54],[w0,w170,w1,w169,w13,w54],[w0,w1,w169,w2,w72],[w0,w19,w1,w13,w171],[w0,w172,w1,w13,w54],[w85,w1,w30,w13,w54],[w85,w0,w19,w1,w72],[w85,w140,w1,w2,w72],[w85,w0,w174,w1,w2,w72],[w85,w0,w1,w2,w72,w176],[w175,w85,w0,w1,w2,w72],[w85,w157,w0,w1,w2,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_2 : LevelN true s42_T 5 s42_d_5_2 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 217 [15809564011619831146,13503588106029364838,15411793945395306739,17372180303939755292,7061316697364569889,17785016065791593881,1809436675012681185,14975347895207834143,7988276751534175841,811201104880008475,17632752792550576143,7443132903755565824,8453791372040105247,2382328483154016114,2845465429507448834,1221121041763384098,2647198153219252002,3292960294492578319,1492713607817795391,13416103409603047921,12415060982352697332,1102009922271441137,13343993013703749401,13396618559682]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_3 : List (List Nat) := [[w85,w0,w1,w66,w72],[w0,w19,w1,w30,w13,w152],[w0,w1,w30,w13,w152],[w19,w1,w30,w13,w152],[w1,w30,w13,w152],[w32,w19,w1,w13,w152],[w0,w19,w1,w13,w152,w190],[w0,w19,w1,w13,w25,w152],[w0,w19,w13,w25,w152],[w14,w0,w19,w13,w152],[w0,w19,w1,w13,w152,w191],[w0,w19,w1,w13,w152,w138],[w179,w0,w19,w1,w13],[w143,w1,w2,w13,w25,w152],[w143,w1,w2,w13,w152],[w0,w1,w23,w13,w25,w152],[w0,w1,w23,w13,w152],[w0,w1,w2,w25,w152,w138],[w0,w1,w192,w13,w152],[w193,w0,w1,w2,w13,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_3 : LevelN true s42_T 5 s42_d_5_3 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 208 [10020028841968607010,10660762423452126091,8626499211736838191,13215714679574546283,13221279307615614651,13144801941394979687,3446087629659335863,7761048736623686862,7761875599159982655,7744921696874060863,3445527157897935799,3416645850154024829,13143312041532368494,7740392659372887149,16641920368133973580,11512314206679529649,13521700953286637496,3921991418617525926,3442435465562815071,4584964793025344177,13238817619945941857,11420936172824368742,7401590927444130713,6934]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_4 : List (List Nat) := [[w0,w1,w2,w13,w194,w152],[w145,w0,w1,w2,w13,w152],[w0,w1,w146,w13,w152],[w0,w1,w30,w13,w25,w54],[w0,w30,w13,w25,w54],[w14,w0,w30,w13,w54],[w0,w1,w30,w13,w178,w54],[w142,w0,w1,w30,w13,w54],[w0,w1,w30,w13,w72],[w0,w19,w1,w13,w195],[w143,w0,w19,w1,w13,w54],[w0,w19,w1,w25,w72],[w0,w19,w13,w25,w181,w54],[w143,w0,w19,w13,w25,w54],[w0,w19,w25,w72],[w0,w19,w1,w13,w72,w138],[w140,w0,w19,w1,w13,w72],[w140,w0,w19,w1,w13],[w139,w0,w1,w13,w72],[w0,w19,w1,w13,w72,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_4 : LevelN true s42_T 5 s42_d_5_4 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 250 [16282684321951035675,13726720350644632347,15203412898153392055,3157762211940364288,17486038041082355618,2455856042623220469,12623418206506196992,18104384693586567722,17459081519119233013,5718264938872896032,8041722969751375648,2190855497852631842,4260493088119532981,12841721681407097468,4261240816803135267,4385288550001621868,6890787113900114511,2664479655999976698,8022874789825361146,7812750239129137702,10313400818441612347,12949343332273439985,15379659681041424172,9942100131754011494,12368215310808624314,10352199918314777563,4549234592726066931,2483439391380277495,4570134321633049403,15]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_5 : List (List Nat) := [[w157,w0,w19,w1,w13,w72],[w0,w1,w23,w13,w181,w54],[w0,w1,w2,w25,w181,w72],[w143,w0,w1,w23,w13,w54],[w143,w0,w1,w2,w25,w72],[w180,w143,w0,w1,w13,w54],[w0,w1,w182,w13,w25,w54],[w0,w1,w23,w25,w72],[w0,w1,w182,w13,w54],[w0,w1,w2,w25,w72,w138],[w140,w0,w1,w2,w25,w72],[w140,w0,w1,w2,w25],[w0,w174,w2,w25,w72],[w157,w0,w1,w2,w25,w72],[w157,w0,w2,w25,w72],[w0,w1,w66,w25,w72],[w0,w174,w1,w2,w13,w138],[w157,w0,w1,w2,w13,w138],[w145,w0,w1,w2,w13,w72],[w0,w1,w66,w13,w138]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_5 : LevelN true s42_T 5 s42_d_5_5 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 224 [1319298809347224315,2598928231456643506,17820474572736676251,10215447134882560709,12836005485189145743,13302271771919524387,5754775830462637401,2280224867331572980,18071171777510873894,16643984632537144745,12789950260417780123,8042081980685810105,9403405688284756406,4261033991920912015,7563910988740403074,9278663363881828856,4766073995982503710,8049332551748208772,9277636049474912459,8044823891316111373,18180900313219408430,10052589113560920788,9894151218101588422,7357852632923849307,1975478836218538827,117698422143]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_6 : List (List Nat) := [[w0,w1,w159,w2,w13,w72],[w156,w140,w0,w1,w13,w72],[w140,w0,w174,w1,w2,w13],[w140,w0,w1,w2,w13,w176],[w175,w140,w0,w1,w2,w13],[w157,w140,w0,w1,w2,w13],[w140,w0,w1,w66,w13,w72],[w140,w0,w1,w66,w13],[w183,w140,w0,w1,w2,w13],[w140,w0,w1,w159,w2,w13],[w135,w140,w0,w1,w2,w13],[w140,w153,w0,w1,w2,w13],[w156,w140,w0,w1,w13],[w0,w1,w154,w2,w13,w72],[w151,w0,w1,w2,w13,w72],[w0,w1,w66,w13,w176],[w0,w177,w1,w2,w13,w72],[w0,w155,w1,w2,w13,w72],[w157,w0,w184,w1,w13,w72],[w157,w0,w1,w66,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_6 : LevelN true s42_T 5 s42_d_5_6 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 190 [7489849868259226959,15505655470453837659,16970407062900674328,12370239927842970027,12323521568867064811,17477163020509282795,15456179900632412132,1048063235576937138,5452710253562048331,16998547071859117035,17667525618834521935,16961953262447792118,10311531941613116331,11235262068116375036,1581379108404434673,18126822288131923947,5425601115774746568,5747154637810256875,17362979760010045439,11497285060654546708,9836903637838398199,12806881760548861979,2715775556947866661,4254817252630065556,13569231296687092863,193]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5_7 : List (List Nat) := [[w157,w0,w1,w66,w13],[w0,w1,w136,w13,w72],[w158,w0,w1,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_5_7 : LevelN true s42_T 5 s42_d_5_7 := levelStep_fast (nl := 138) (nx := s42_x_4) (decHints s42_P 72 [12746794498058805135,18194402442168289411,10182577152683686850,2518157803167650296,17560574397468782364,14245834640029446776,2466804906382963137,4550242781946556987,9155320117096057081,409385]) s42_cfg s42_l_4 s42_n_4 rfl (by decide +kernel)
def s42_d_5 : List (List Nat) := (((s42_d_5_0 ++ s42_d_5_1) ++ (s42_d_5_2 ++ s42_d_5_3)) ++ ((s42_d_5_4 ++ s42_d_5_5) ++ (s42_d_5_6 ++ s42_d_5_7)))
theorem s42_l_5 : LevelN true s42_T 5 s42_d_5 := (LevelN_append (LevelN_append (LevelN_append s42_l_5_0 s42_l_5_1) (LevelN_append s42_l_5_2 s42_l_5_3)) (LevelN_append (LevelN_append s42_l_5_4 s42_l_5_5) (LevelN_append s42_l_5_6 s42_l_5_7)))
def s42_x_5 := toC16 s42_d_5
set_option maxHeartbeats 0 in
theorem s42_n_5 : 143 = s42_d_5.length := by decide +kernel
def s42_d_6_0 : List (List Nat) := [[w196,w0,w1,w13,w54],[w0,w1,w2,w197,w54],[w0,w1,w2,w13,w198],[w10,w0,w1,w8,w13,w54],[w0,w1,w8,w2,w13,w152],[w0,w19,w1,w8,w13,w54],[w0,w1,w8,w2,w13,w25,w54],[w0,w8,w2,w13,w25,w54],[w14,w0,w8,w2,w13,w54],[w0,w1,w117,w8,w13,w54],[w0,w1,w117,w13,w54],[w0,w1,w8,w2,w13,w181,w54],[w0,w1,w2,w13,w181,w54],[w161,w0,w1,w8,w2,w13,w54],[w161,w0,w1,w2,w13,w54],[w0,w1,w8,w2,w13,w72],[w0,w1,w39,w13,w54],[w0,w1,w2,w13,w187],[w4,w0,w19,w1,w13,w54],[w188,w0,w1,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_0 : LevelN true s42_T 6 s42_d_6_0 := levelStep_fast (nl := 143) (nx := s42_x_5) (decHints s42_P 496 [16167447940878895957,3459857832170692129,1175404860342809312,3687109095815635006,8205611564188819499,216185272068519173,11037233147991307008,12921094859929096492,10454741236046837430,2168397350102874057,31525592816654635,2349876761984545728,13676509271996681404,5309744239738798856,2166232338818864380,4679811823601513235,10515909752423371792,3463727658021422095,7201255877196648464,8935147984774042688,2357001120849592459,3439496172683935645,2172236250329516212,13065142130752146359,17023085308293546064,1231101487848356305,5773422421566296381,12760897917170005259,17599835634618446258,6067267891044122000,3106106239899470603,15640739807342937057,976116040945118747,13309740142241620465,2255126579728426421,2164288265166893499,13059930816343509845,3738654363599549776,1290176801707076574,17471132895668510,1133630743319632903,535936054331225978,5788634419049509024,2103448272237617246,17491993584263951]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_1 : List (List Nat) := [[w0,w1,w2,w13,w189,w54],[w9,w0,w1,w2,w13,w152],[w9,w0,w2,w13,w25,w54],[w9,w0,w1,w2,w13,w72],[w64,w0,w1,w13,w54],[w10,w0,w1,w13,w152],[w10,w0,w1,w13,w25,w54],[w10,w0,w1,w13,w72],[w0,w19,w1,w13,w84,w54],[w0,w1,w2,w84,w25,w54],[w0,w1,w2,w13,w138],[w0,w1,w169,w2,w13,w54],[w0,w1,w199,w13,w54],[w0,w1,w2,w13,w171],[w85,w0,w19,w1,w13,w54],[w85,w0,w1,w2,w72],[w0,w19,w1,w13,w152],[w0,w1,w2,w13,w25,w152],[w14,w0,w1,w2,w13,w152],[w0,w1,w2,w13,w152,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_1 : LevelN true s42_T 6 s42_d_6_1 := levelStep_fast (nl := 143) (nx := s42_x_5) (decHints s42_P 681 [4630509730846216449,53778261824832768,12804211689253703440,8552854338722287858,3655113865277696875,11029725369869415695,1226109396631687185,1154433333113073936,2466584015978755423,1255686544385850203,12949504251188590660,41043635479900547,2179254947196939,1109559368823023474,2124351793373011755,3183036873871685559,4472612220297201123,15926141176802050064,144116361427292183,14610453592959361026,17934091223364149962,17448036913719140657,11727981291788968481,2482233408296464338,13547430345385649445,12250062701818180256,5905117636926229451,72728245114244881,216232292407837761,7065869630598767089,1229780740563124239,6873022394436534047,4630607587515851209,13067246070876036656,13371948229882219376,5815644516628232466,16163452408274231477,3112880000796352085,16221563305124668150,15560628452449544033,13508308520267699490,2487098036794653231,214961268249272946,1234287095683761186,2166990852070248737,12695413357022417170,16356281734317154532,11815110835608220402,15545932770902801215,12748765281972075633,8909799800948895974,14273020798376867515,6921986407972783604,6850840431527219131,11508374919767520766,17848221749797130593,7717470705380519700,1986387667154194673,13165912531821213979,3399682372928622839,16235742071711818950,11064154600236592785,7753494004874995995,17373507593070930811,112934]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_2 : List (List Nat) := [[w200,w0,w1,w2,w13,w152],[w0,w1,w2,w13,w152,w138],[w179,w0,w1,w2,w13],[w0,w19,w1,w30,w13,w54],[w0,w1,w30,w13,w54],[w32,w0,w19,w1,w13,w54],[w0,w19,w1,w13,w25,w54],[w0,w19,w13,w25,w54],[w14,w0,w19,w13,w54],[w0,w19,w1,w13,w72],[w0,w1,w2,w13,w25,w181,w54],[w143,w0,w1,w2,w13,w25,w54],[w143,w0,w1,w2,w13,w54],[w0,w1,w23,w13,w25,w54],[w0,w1,w23,w13,w54],[w0,w1,w2,w25,w72],[w0,w201,w1,w2,w13,w54],[w0,w1,w2,w13,w72,w138],[w140,w0,w1,w2,w13,w72],[w140,w0,w1,w2,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_2 : LevelN true s42_T 6 s42_d_6_2 := levelStep_fast (nl := 143) (nx := s42_x_5) (decHints s42_P 691 [1708754008842746139,10719907319485936495,11464784962182158619,1953314391216608754,14275407510563934457,1975808562214057905,12766330661863874923,17793186762640714002,6157922491980553988,13564714138921684997,13081640056233416888,10073178114869625019,6147421583081393035,13492709109140028834,6632404478584148984,2616313546982584496,13485588553437743280,13525003441469623179,2170928537488684376,6295113875210615671,2330470144380379141,3174767927453086240,17501106916155161543,13865459561420439331,14325020388074725382,4751897949702851766,6876049468977816098,4549233766566751403,7275215699348423170,49551956848853474,11664886003352338944,9083549290534797119,4300308389058508258,18014672767336772066,2634480599588884280,12030154615551055090,1760693172782722875,258112320384268367,1429083026733964036,15730812898834447967,1364790087912800275,12804211701759413003,10309291438256299714,2237566674839606001,1130772697471842861,52266385277116448,13816966356677950240,11664979848926141961,13065142611254210555,2237466452839227472,2446052430032533530,1150372445561638673,7273969746917228305,10355340716449921928,13380928644331336319,3169403406623473455,4747076710631655675,12876936222794798080,2373880656099979697,14191395442068484529,13148531909326740251,1955056682532624369,1842413543058253234,2493015405643698609,16335293905775602523,1088483195267138576,17761933595892052242,9795715852652204004,10351788867305156267,2210098613573372155,3450086148849966865,1260745244110289584,78]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6_3 : List (List Nat) := [[w0,w174,w1,w2,w13,w72],[w0,w1,w2,w13,w72,w176],[w175,w0,w1,w2,w13,w72],[w157,w0,w1,w2,w13,w72],[w0,w1,w66,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_6_3 : LevelN true s42_T 6 s42_d_6_3 := levelStep_fast (nl := 143) (nx := s42_x_5) (decHints s42_P 203 [14050843311615371505,4277049910205348943,17889565331064773467,9837427196115499872,18124165090704394267,1954086268190367725,13279426175210354929,9907667949157555073,14245366873987330587,11464066229506538186,13268309176312430976,15202920391285379007,13266248270541180699,1951428213900018161,17449389232444469787,17907485482219684960,431588975499513184,17545841571312761711,18419583628704354137,2519157112842549258,2518342275241275944,2173126552432508699,17417709099002505903,2475640730282490007,139]) s42_cfg s42_l_5 s42_n_5 rfl (by decide +kernel)
def s42_d_6 : List (List Nat) := ((s42_d_6_0 ++ s42_d_6_1) ++ (s42_d_6_2 ++ s42_d_6_3))
theorem s42_l_6 : LevelN true s42_T 6 s42_d_6 := (LevelN_append (LevelN_append s42_l_6_0 s42_l_6_1) (LevelN_append s42_l_6_2 s42_l_6_3))
def s42_x_6 := toC16 s42_d_6
set_option maxHeartbeats 0 in
theorem s42_n_6 : 65 = s42_d_6.length := by decide +kernel
def s42_d_7 : List (List Nat) := [[w3,w0,w1,w2,w13,w54],[w0,w1,w8,w2,w13,w54],[w4,w0,w1,w2,w13,w54],[w9,w0,w1,w2,w13,w54],[w10,w0,w1,w13,w54],[w0,w1,w2,w13,w84,w54],[w85,w0,w1,w2,w13,w54],[w0,w1,w2,w13,w152],[w0,w19,w1,w13,w54],[w0,w1,w2,w13,w25,w54],[w14,w0,w1,w2,w13,w54],[w0,w1,w2,w13,w72]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_7 : LevelN true s42_T 7 s42_d_7 := levelStep_fast (nl := 65) (nx := s42_x_6) (decHints s42_P 749 [792827804463792896,4746930415477179648,3110612990710262532,5755739068406489136,6655262532761042448,10057589732714716163,17067517082977698611,8139426233993666496,4706273754024250204,3140163563078998031,414349153086807691,3674946887029928284,5980977165161943132,3687098114406364223,229686547507790585,8072650166197497859,504685771559600384,12699397647824338455,8730143810957312,193655681359479808,1374442367364367150,16194203245283093907,16194116953524997916,3193705609984752976,3182957596921037509,198194259198618717,1374490879335776812,1239303750411235602,2252968729693200659,2274616959800788033,1522411640304792055,1346926222192570891,4918690220109296113,807078931935064835,3113171367606924043,2175998047062980915,4482282520413614898,16437736099049583090,14059761781757650721,1395398126574218555,17777599796527115027,4753861736662253363,4569905899265691663,17713212711654856371,9064624367412055824,14667603634743635232,14653786458696846094,914273807330407408,15856255862952473291,11596803922873614828,1358168651273936708,13457316416533275379,4760216885451505423,136423072108265502,13042628687227516164,309271296393326777,12878819272419161156,3429376812827119,310760471874520131,13835814522368043780,9156350206268091919,3386719561531375867,16437580380124753415,12876338466574835201,4545518638132762037,6594099861148081369,4608013944650744334,6616898489479574522,11614401970]) s42_cfg s42_l_6 s42_n_6 rfl (by decide +kernel)
def s42_x_7 := toC16 s42_d_7
theorem s42_n_7 : 12 = s42_d_7.length := rfl
def s42_d_8 : List (List Nat) := [[w0,w1,w2,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_8 : LevelN true s42_T 8 s42_d_8 := levelStep_fast (nl := 12) (nx := s42_x_7) (decHints s42_P 34 [14176256354461449276,796622477427690956,16335805928032832508,3110659197617168561]) s42_cfg s42_l_7 s42_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 9 := lowSearch s42_B s42_l_8 (by decide +kernel)

def stop_T : Nat := 1240272712970722810
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8),(4,6,22),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4278255360,3,[1,4,0],true) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,0],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (57421771435671756,6,[4,2,0,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (16557098929935,7,[5,0,1,3],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085102592318504960,7,[0,4,1,3],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (225176545447116,5,[0,5,2,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,5,2,3],false) := mkSlice (w := 16) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (868082074056920076,6,[4,3,0,5],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294967295,8,[4,1,3,0,2],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (23925738098196565,5,[4,1,5,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3689348813882916864,4,[0,3,2],false) := mkSlice (w := 32) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (281470681808895,8,[0,5,3,1,2],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,5,1,3],true) := mkSlice (w := 5) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1085086035472220160,7,[1,3,5,0],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1085102592571150095,9,[4,5,1,3,0],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (6148914691236517205,6,[4,1,5,2,3],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (71777214294589695,8,[1,4,5,2,0],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,1,2,3],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18446462598732840960,7,[1,0,3,2],false) := mkSlice (w := 48) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297829382473034410,6,[2,4,1,5,3],true) := mkSlice (w := 1) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (17361641481138401520,6,[5,3,4,0,1],true) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14714328930390887475,6,[4,1,5,0,2],false) := mkEqSlice (src := 1) (dst := 3) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,3,0,5,2],false) := mkSlice (w := 16) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (264913582878960,4,[1,5,3,0],true) := mkSlice (w := 4) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (858993459,4,[0,3,2],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (252645135,6,[4,1,3,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,5,3],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71777214277877760,6,[1,4,0,2],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (14757395258967641292,7,[4,0,5,2,3],false) := mkSlice (w := 2) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14106333703424951235,8,[4,5,1,0,3],false) := mkEqSlice (src := 1) (dst := 2) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (18446744069414584320,9,[0,1,4,3,2],false) := mkSlice (w := 32) stop_B s42_B s42_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,4,1,0],true) := mkSlice (w := 36) stop_B s33_B s33_L (by decide +kernel)
def stop_Z : List SliceD := [(4278255360,3,[1,4,0],true),(4222189076152335,4,[1,5,0],false),(56294136361779,4,[0,3,2],false),(57421771435671756,6,[4,2,0,5],false),(16557098929935,7,[5,0,1,3],false),(1085102592318504960,7,[0,4,1,3],false),(225176545447116,5,[0,5,2,3],false),(6148820867675914240,5,[1,5,2,3],false),(868082074056920076,6,[4,3,0,5],false),(4294967295,8,[4,1,3,0,2],false),(23925738098196565,5,[4,1,5,2],false),(3689348813882916864,4,[0,3,2],false),(281470681808895,8,[0,5,3,1,2],false),(11574427654092267680,4,[4,5,1,3],true),(1085086035472220160,7,[1,3,5,0],false),(1085102592571150095,9,[4,5,1,3,0],false),(6148914691236517205,6,[4,1,5,2,3],false),(71777214294589695,8,[1,4,5,2,0],false),(6148914689804861440,5,[4,1,2,3],false),(18446462598732840960,7,[1,0,3,2],false),(12297829382473034410,6,[2,4,1,5,3],true),(17361641481138401520,6,[5,3,4,0,1],true),(14714328930390887475,6,[4,1,5,0,2],false),(18446462603027742720,9,[1,3,0,5,2],false),(264913582878960,4,[1,5,3,0],true),(858993459,4,[0,3,2],false),(3689292520605548544,4,[0,3,2],false),(252645135,6,[4,1,3,0],false),(361700864190383365,5,[4,1,5,3],false),(71777214277877760,6,[1,4,0,2],false),(14757395258967641292,7,[4,0,5,2,3],false),(14106333703424951235,8,[4,5,1,0,3],false),(18446744069414584320,9,[0,1,4,3,2],false),(17361641477096079360,4,[3,4,1,0],true)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(1,[]),(2,[(1,1,2)]),(3,[(2,1,2),(3,4,3)]),(3,[(1,1,2)]),(3,[(0,0,1),(1,1,2)]),(3,[]),(4,[(2,1,3),(0,1,3)]),(5,[(0,1,3)]),(1,[(2,0,1)]),(4,[(2,1,3),(3,0,2)]),(4,[(0,0,2),(2,1,3)]),(6,[(1,2,3)]),(3,[(2,1,2),(0,0,1)]),(7,[(1,2,3)]),(6,[(1,0,2),(1,4,3)]),(3,[(2,1,2),(1,4,3)]),(8,[]),(9,[(0,0,1),(1,2,4)]),(3,[(2,1,2)]),(4,[(1,1,3),(3,0,2)]),(4,[(1,1,3),(0,0,2)]),(5,[(0,2,3),(1,2,3)]),(3,[(0,0,1)]),(10,[(0,0,3)]),(11,[(1,1,2)]),(3,[(3,0,1)]),(4,[(0,1,2),(1,4,3)]),(5,[]),(12,[(1,2,4),(2,0,2)]),(13,[]),(14,[(2,0,3),(1,4,1)]),(4,[(3,1,2),(1,4,3)]),(4,[(2,1,3),(3,4,2)]),(15,[(0,0,2)]),(16,[(0,0,1),(1,3,4)]),(17,[(0,0,1),(2,3,4)]),(4,[(2,1,3),(1,1,3)]),(17,[(0,0,1)]),(17,[(0,3,4),(2,0,1)]),(3,[(0,1,2)]),(18,[(0,0,1),(1,2,3)]),(17,[(0,0,1),(1,3,4)]),(5,[(0,1,2),(2,0,3)]),(4,[(2,1,3),(3,1,3)]),(5,[(0,1,2)]),(16,[(0,1,2),(1,3,4)]),(9,[(1,2,4),(3,2,3)]),(19,[(1,2,3),(2,1,2)]),(17,[(0,1,3),(1,3,4)]),(18,[(1,2,3)]),(20,[(1,0,4)]),(16,[(1,3,4)]),(21,[(0,1,3)]),(15,[(0,0,2),(3,3,4)]),(17,[]),(8,[(0,0,1)]),(4,[(2,1,3)]),(4,[(0,1,3)]),(5,[(3,0,3),(0,1,2)]),(4,[(3,1,3),(3,4,0)]),(14,[(0,0,1),(1,0,1)]),(22,[(1,1,4)]),(23,[(1,1,4)]),(24,[]),(12,[(1,2,4)]),(3,[(1,1,2),(2,4,0)]),(3,[(3,1,2),(1,4,0)]),(10,[(0,0,1)]),(4,[(3,1,3),(3,4,2)]),(25,[(1,1,2)]),(8,[(2,1,2)]),(10,[(0,1,2)]),(5,[(0,1,2),(1,0,3)]),(3,[(3,1,2)]),(5,[(3,0,3),(1,4,2)]),(9,[(1,2,4),(0,2,3)]),(5,[(3,0,3)]),(4,[(3,1,3),(0,0,2)]),(23,[(0,0,3),(1,1,4)]),(5,[(3,0,3),(0,1,3)]),(26,[(1,1,2)]),(5,[(2,0,2)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(0,0,1),(1,1,3)]),(15,[]),(12,[(1,0,2),(1,5,4)]),(21,[(3,2,4)]),(14,[(1,1,3)]),(19,[(1,1,2),(1,4,3)]),(5,[(0,1,3),(1,0,3)]),(21,[(3,0,4)]),(14,[(3,1,3),(0,1,3)]),(5,[(1,2,3)]),(5,[(3,1,2),(1,0,3)]),(27,[]),(19,[(1,2,3),(2,4,1)]),(4,[(3,1,3),(1,4,0)]),(27,[(0,1,2)]),(14,[(2,1,3),(3,4,2)]),(10,[(2,2,3)]),(20,[(0,0,2),(1,5,4)]),(28,[]),(8,[(2,1,2),(0,0,1)]),(14,[(0,0,1),(1,4,3)]),(9,[(1,2,4),(3,1,2)]),(5,[(0,1,3),(1,4,0)]),(12,[(1,2,4),(0,0,1)]),(12,[(1,2,4),(3,1,3)]),(12,[(0,1,3),(1,2,4)]),(29,[(0,1,3),(3,4,0)]),(5,[(1,2,3),(0,1,3)]),(19,[(1,0,2),(1,2,3)]),(10,[]),(30,[]),(6,[]),(18,[]),(23,[(0,0,3),(0,0,2)]),(12,[(0,1,3),(0,0,3)]),(9,[(0,0,1),(0,1,3)]),(5,[(0,1,2),(0,0,2)]),(4,[(0,1,2),(3,4,3)]),(12,[(1,2,4),(0,0,3)]),(21,[]),(5,[(3,0,2),(1,4,3)]),(12,[(1,2,4),(3,0,3)]),(23,[]),(9,[(1,2,3),(3,2,3)]),(9,[]),(28,[(0,1,2)]),(15,[(3,3,4),(3,5,2)]),(15,[(3,3,4),(0,2,3)]),(15,[(3,3,4),(3,2,3)]),(15,[(0,1,2),(3,3,4)]),(15,[(1,3,4),(3,0,2)]),(15,[(3,3,4),(2,3,4)]),(17,[(1,3,4)]),(4,[(3,1,3)]),(15,[(0,0,3),(3,3,4)]),(23,[(1,0,1),(1,1,4)]),(31,[(1,2,4)]),(9,[(1,1,2),(1,2,4)]),(4,[(3,1,3),(1,2,3)]),(5,[(3,0,3),(1,2,3)]),(15,[(0,0,2),(1,3,4)]),(5,[(0,1,2),(3,4,3)]),(5,[(0,0,3)]),(15,[(0,1,2),(1,3,4)]),(15,[(0,1,2),(2,3,4)]),(15,[(0,1,2),(0,2,3)]),(15,[(1,3,4),(0,2,3)]),(15,[(3,0,2),(3,3,4)]),(5,[(1,0,3)]),(15,[(3,1,2),(3,3,4)]),(15,[(2,3,4),(3,5,2)]),(29,[(3,2,3)]),(14,[(2,1,3)]),(15,[(2,3,4),(3,5,1)]),(32,[(1,3,4),(2,5,0)]),(5,[(0,2,3)]),(15,[(0,2,3),(2,3,4)]),(9,[(3,0,1),(1,2,4)]),(15,[(0,2,3),(1,5,4)]),(4,[(0,2,3)]),(14,[(0,0,1)]),(15,[(0,2,3),(2,5,4)]),(33,[]),(12,[(1,2,4),(3,0,1)]),(17,[(2,2,4),(0,1,3)]),(5,[(3,0,2)]),(9,[(1,2,4),(2,1,3)]),(23,[(0,0,2),(2,0,2)]),(11,[]),(9,[(0,1,3),(2,1,3)]),(2,[]),(15,[(0,2,4),(1,5,3)]),(5,[(0,0,2),(1,4,3)]),(12,[]),(23,[(0,0,2),(1,5,1)]),(23,[(2,0,1),(0,5,2)]),(23,[(0,0,2),(1,0,2)]),(9,[(0,0,1)]),(12,[(0,1,3)]),(23,[(0,0,2),(1,1,4)]),(9,[(0,1,3),(1,2,4)]),(23,[(3,0,2),(1,5,4)]),(20,[]),(15,[(2,2,4),(1,5,3)]),(9,[(2,1,3),(1,5,2)]),(15,[(2,2,3),(2,5,4)]),(23,[(2,0,1),(2,5,2)]),(9,[(0,0,1),(3,2,3)]),(23,[(1,1,4),(2,0,2)]),(23,[(3,1,2),(1,1,2)]),(15,[(1,3,4),(0,5,2)]),(23,[(1,1,2),(0,5,0)]),(12,[(1,0,2)]),(9,[(0,0,1),(1,2,3)]),(9,[(1,2,3)]),(23,[(0,0,3),(1,1,2)]),(23,[(3,1,2),(3,5,0)]),(9,[(3,2,3),(3,5,1)]),(12,[(2,0,2)]),(9,[(3,2,3)]),(23,[(0,0,3),(3,1,2)]),(15,[(3,3,4)]),(23,[(3,1,2),(1,1,4)]),(32,[(2,0,3),(1,3,4)]),(23,[(1,0,1),(2,5,2)]),(15,[(0,0,2),(0,1,2)]),(9,[(1,2,4)]),(15,[(2,3,4)]),(15,[(1,3,4)]),(17,[(2,3,4)]),(15,[(0,2,3)]),(14,[(2,0,1)]),(17,[(0,1,3)]),(15,[(2,2,4)]),(15,[(0,2,4)]),(23,[(0,0,2)]),(5,[(0,0,2)]),(9,[(0,1,3)]),(32,[(0,0,1)]),(9,[(1,1,3)]),(5,[(1,0,2)]),(23,[(3,0,2)]),(23,[(2,0,2)]),(9,[(2,1,3)]),(32,[(3,0,1)]),(23,[(1,1,2)]),(32,[(1,0,3)]),(23,[(3,1,2)]),(32,[(2,0,3)]),(9,[(1,1,2)]),(15,[(2,2,3)]),(23,[(2,0,1)]),(9,[(2,1,2)]),(5,[(2,2,3)]),(32,[(0,1,2)]),(15,[(0,1,2)]),(23,[(0,0,3)]),(32,[(1,3,4)]),(32,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[4,5,6,7,10,11,15,17,19,20,21,24,33,34,36,37,38,42,44,46,49,50,56],[2,9,13,16,18,22,23,25,26,27,32,35,39,43,45,48,51,54,55,57,58])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,128,1024,2048,32768,131072,524288,1048576,2097152,16777216,8589934592,17179869184,68719476736,137438953472,274877906944,4398046511104,17592186044416,70368744177664,562949953421312,1125899906842624,72057594037927936]
def stop_QM : List Nat := [4,512,8192,65536,262144,4194304,8388608,33554432,67108864,134217728,4294967296,34359738368,549755813888,8796093022208,35184372088832,281474976710656,2251799813685248,18014398509481984,36028797018963968,144115188075855872,288230376151711744]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 245 245 2097151 23 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[7,0,116,2,18,3,20,56,69,29,115,65,5,15,52,24],[41,66,31,51,19,39,36,30,87,75,49,26,1,130,64,38],[125,179,55,128,119,13,53,27,17,48,46,8,42,6,35,78],[37,59,44,45,139,4,9,121,71,183,32,40,80,14,136,73],[43,135,188,10,60,34,120,142,12,89,93,117,122,184,141,148],[22,88,257,25,262,198,204,256,171,176,245,252,81,132,161,174],[193,194,200,207,246,251,260,261,263,95,118,131,205,212,247,249],[250,253,255,264,266,33,61,74,127,160,254,268,272,28,72,154],[219,248,265,269,271,273,104,199,259,267,270,23,274,275,278,82],[83,111,158,165,166,201,206,220,258,276,277,280,62,126,129,196],[11,47,279,281,309,315,215,217,221,287,288,292,67,307,310,316],[327,329,110,124,133,138,149,172,209,214,228,16,21,282,283,286],[289,290,291,296,297,298,299,300,301,302,306,77,311,312,313,314],[317,323,328,90,92,94,143,146,182,202,218,236,284,285,57,293],[294,295,303,304,305,308,318,319,320,322,324,325,330,98,345,113],[168,189,191,192,197,213,222,223,229,237,241,50,63,68,70,79],[321,326,331,332,99,337,338,339,341,342,343]]
def stop_d_3 : List (List Nat) := [[w85,w202,w203,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w204,w205,w206,w15,w207],[w204,w208,w206,w1,w15],[w85,w0,w209,w210,w54],[w85,w0,w1,w210,w211],[w212,w204,w209,w213,w54],[w85,w212,w209,w210,w54],[w212,w209,w213,w214,w54],[w204,w205,w209,w54,w207],[w215,w204,w1,w15,w54],[w204,w208,w209,w1,w54],[w87,w204,w208,w1,w15],[w202,w204,w1,w15,w54],[w85,w212,w209,w216,w54],[w217,w209,w1,w54,w207],[w85,w218,w202,w1,w15],[w219,w85,w202,w1,w15],[w215,w220,w0,w15,w54],[w0,w209,w210,w221,w54],[w0,w209,w210,w222,w54],[w0,w1,w210,w222,w211]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 6 [64945721793]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w0,w209,w210,w21,w54],[w0,w209,w210,w223,w54],[w0,w1,w210,w223,w211],[w0,w1,w210,w25,w211],[w224,w0,w1,w210,w13],[w0,w225,w210,w13,w54],[w0,w209,w226,w222,w54],[w227,w228,w209,w13,w54],[w227,w228,w1,w13,w211],[w208,w1,w229,w15,w54],[w224,w230,w0,w1,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 1 [3]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (stop_d_4_0 ++ stop_d_4_1)
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append stop_l_4_0 stop_l_4_1)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 31 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w231,w0,w216,w13,w15,w54],[w85,w232,w0,w1,w15,w207],[w85,w205,w0,w206,w15,w207],[w85,w0,w208,w206,w1,w15],[w212,w204,w206,w1,w15,w207],[w85,w212,w205,w206,w15,w207],[w85,w212,w206,w1,w15,w233],[w85,w212,w208,w206,w1,w15],[w85,w234,w206,w1,w15,w207],[w85,w0,w1,w235,w15,w207],[w85,w0,w1,w210,w15,w54],[w85,w212,w0,w209,w213,w54],[w85,w212,w0,w213,w1,w211],[w212,w204,w213,w1,w15,w54],[w85,w212,w1,w210,w15,w54],[w85,w212,w209,w213,w54],[w0,w209,w213,w214,w15,w54],[w224,w85,w0,w1,w236,w207],[w237,w85,w0,w1,w211,w236],[w238,w1,w214,w15,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 28 [18075531295742489077,1607553293116395315,17411747661246362687,15046557841211113811,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w224,w85,w212,w0,w1,w207],[w237,w85,w212,w0,w1,w211],[w204,w205,w1,w15,w54,w207],[w204,w208,w1,w15,w54],[w212,w204,w209,w1,w54,w207],[w87,w212,w204,w1,w15,w207],[w237,w212,w204,w1,w15,w54],[w85,w212,w205,w209,w54,w207],[w85,w212,w209,w1,w54,w233],[w87,w85,w212,w1,w15,w233],[w85,w212,w216,w1,w15,w54],[w85,w215,w212,w1,w15,w54],[w85,w212,w208,w209,w1,w54],[w87,w85,w212,w208,w1,w15],[w212,w1,w214,w15,w54,w207],[w212,w209,w1,w214,w54,w207],[w239,w212,w209,w1,w54,w207],[w85,w212,w202,w1,w15,w54],[w85,w202,w1,w15,w54],[w0,w1,w240,w214,w15,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 42 [1603034210420993325,212574353604342769,1166364096174751551,12534637985996601119,13975186389217801201,9293194455516642639]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w241,w0,w1,w214,w15,w207],[w242,w224,w85,w0,w1,w15],[w243,w224,w85,w0,w1,w15],[w244,w1,w211,w236,w207],[w220,w0,w1,w15,w54,w233],[w220,w0,w208,w1,w15,w54],[w245,w220,w0,w1,w15,w54],[w246,w220,w0,w1,w15,w54],[w220,w0,w209,w15,w54,w207],[w215,w212,w0,w25,w15,w54],[w247,w0,w209,w15,w54,w207],[w0,w248,w209,w15,w54,w207],[w249,w0,w1,w250,w15,w207],[w0,w1,w210,w221,w15,w54],[w212,w0,w209,w210,w13,w54],[w0,w1,w210,w222,w15,w54],[w0,w209,w213,w210,w13,w54],[w0,w213,w1,w210,w13,w211],[w0,w209,w210,w13,w15,w54],[w0,w209,w210,w13,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 44 [17685544275306043123,644343694280020256,17874719828748518129,18243892964967259281,2022617881074544515,2025736327265246236,903487]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w0,w1,w210,w223,w15,w54],[w0,w1,w210,w13,w211,w54],[w0,w1,w210,w13,w211],[w251,w0,w1,w210,w13,w54],[w252,w0,w209,w213,w13,w54],[w212,w253,w0,w209,w13,w54],[w254,w212,w0,w1,w222,w54],[w212,w0,w209,w213,w222,w54],[w212,w0,w213,w1,w222,w211],[w212,w0,w209,w213,w221,w54],[w212,w209,w213,w255,w13,w54],[w256,w212,w209,w213,w13,w54],[w212,w0,w209,w213,w21,w54],[w0,w209,w213,w226,w13,w54],[w227,w0,w209,w222,w15,w54],[w227,w0,w209,w13,w257,w54],[w258,w0,w209,w213,w15,w54],[w254,w0,w209,w222,w54],[w228,w0,w209,w213,w13,w54],[w227,w0,w1,w222,w211,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 46 [17420422876735273279,1016939371009154052,3430355179067789135,8426540674938584861,1512586392235924496,1189468708433]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w227,w0,w1,w13,w211,w257],[w258,w0,w213,w1,w211,w15],[w254,w0,w1,w222,w211],[w228,w0,w213,w1,w13,w211],[w242,w224,w0,w1,w13,w236],[w243,w224,w0,w1,w13,w236],[w205,w0,w209,w221,w54,w207],[w212,w0,w209,w216,w13,w54],[w259,w0,w208,w1,w15,w54],[w212,w102,w208,w1,w15,w54],[w142,w212,w209,w1,w54,w207],[w0,w209,w210,w13,w54,w207],[w212,w0,w209,w222,w54,w207],[w242,w224,w212,w0,w1,w13],[w243,w224,w212,w0,w1,w13],[w0,w1,w210,w13,w211,w207],[w212,w0,w1,w222,w211,w207],[w260,w1,w13,w15,w54,w207],[w261,w1,w255,w13,w54,w207],[w256,w262,w1,w13,w15,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 31 [5697548193246105372,431727377054111994,1091543540852274975,1191570100472]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w242,w224,w83,w0,w1,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 31) (nx := stop_x_4) (decHints stop_P 2 [706575]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5)))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5)))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 101 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w197,w211,w15,w207],[w263,w0,w1,w197,w15,w207],[w231,w0,w1,w13,w15,w54,w264],[w231,w265,w0,w1,w13,w15,w54],[w0,w1,w189,w211,w15,w207],[w263,w0,w1,w189,w15,w207],[w85,w212,w266,w1,w15,w54,w207],[w85,w0,w266,w1,w211,w15,w207],[w85,w0,w206,w1,w15,w236,w207],[w85,w238,w206,w1,w15,w207],[w85,w212,w0,w206,w1,w15,w207],[w85,w212,w206,w1,w15,w207],[w85,w249,w0,w1,w15,w207],[w85,w0,w206,w1,w267,w15,w207],[w268,w85,w0,w206,w1,w15,w207],[w85,w238,w213,w1,w15,w54],[w85,w212,w0,w213,w1,w15,w54],[w85,w212,w213,w1,w15,w54],[w85,w0,w209,w213,w15,w54],[w85,w0,w213,w1,w211,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 217 [15370997472908218699,14754114522259181840,15261797760103092924,15211709556533730752,960687342056316080,18288216599956356365,12803966617167055665,3443930305511923956,15833443372745013945,5832677957415530709,17658398318146696176,3439548709720657219,3678629882097369850,14685055440012496067,13502917375546934067,15120385984485441343,18358711791481936657,15347527676629622630,2191897416815044337,1459469817964593169,13961167442080285169,15056344216778845713,17370895034351034129,880385543120]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w263,w85,w0,w213,w1,w15],[w85,w0,w209,w1,w236,w54,w207],[w85,w0,w269,w1,w15,w54,w207],[w85,w0,w1,w211,w236,w207],[w85,w238,w209,w1,w15,w54,w207],[w85,w205,w0,w1,w15,w54,w207],[w85,w212,w0,w209,w1,w54,w207],[w85,w212,w0,w1,w211,w207],[w85,w212,w204,w1,w15,w54,w207],[w212,w204,w1,w15,w54,w207],[w85,w212,w205,w1,w15,w54,w207],[w85,w212,w1,w15,w54,w233],[w85,w212,w208,w1,w15,w54],[w85,w212,w209,w1,w15,w54,w207],[w85,w212,w209,w1,w54,w207],[w270,w85,w212,w1,w54,w207],[w87,w85,w212,w1,w15,w207],[w237,w85,w212,w1,w15,w54],[w85,w0,w1,w214,w15,w54,w207],[w0,w209,w1,w214,w15,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 223 [14754105519995866316,1496967200224587292,15072759739281682459,14785063723893722416,1372871900497988628,842651690571949574,1095233372931879867,3709606126803951858,10068698102516118771,13532136345057686993,17892525278693626546,10735842592395584269,4545531364824207155,8909511021682735285,4256808411545860655,6850410086256914511,17524455041282732318,17892549750712143222,18036658082580819718,13144651710661353973,8890965421068785589,13785266891831189089,17920357511641104626,10732559604294848296,13598636121333832989,13396866762495]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w0,w1,w214,w15,w54,w207],[w85,w271,w1,w15,w54,w207],[w224,w85,w0,w1,w15,w207],[w237,w85,w0,w1,w211,w15],[w244,w1,w15,w236,w54,w207],[w244,w0,w1,w211,w15,w207],[w238,w0,w209,w25,w15,w54,w207],[w0,w1,w25,w211,w236,w207],[w212,w220,w0,w1,w15,w54,w207],[w220,w0,w1,w15,w54,w207],[w212,w0,w1,w25,w15,w54,w233],[w212,w0,w208,w1,w25,w15,w54],[w212,w0,w209,w25,w15,w54,w207],[w212,w0,w1,w25,w211,w207],[w272,w0,w209,w25,w15,w54,w207],[w0,w209,w255,w25,w15,w54,w207],[w256,w0,w209,w25,w15,w54,w207],[w273,w0,w209,w25,w15,w54,w207],[w274,w0,w209,w15,w54,w207],[w232,w0,w1,w13,w15,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 222 [8473938111250295,6754057054180798895,14644285071580619697,5425487243136414667,2249217761185701645,1292450306272228601,18244008553322600177,17960305801834642774,1995582598965578624,13527439007052143382,3594185988311020209,3146973025970335955,14029245770376868139,2175554656912722636,1193240676814368045,268924006635147407,17370523920315955056,1129656928464725578,4269230986789510201,17488571449028332272,1018080757793612576,1653225323609108275,17294684995776476076,1011968641626918684,9192675318979890027,343612223193657569]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w0,w1,w275,w13,w15,w207],[w212,w205,w0,w206,w13,w15,w207],[w205,w0,w206,w13,w15,w207],[w212,w0,w206,w1,w13,w15,w233],[w212,w0,w208,w206,w1,w13,w15],[w249,w276,w0,w1,w13,w15,w207],[w249,w277,w0,w1,w13,w15,w207],[w0,w213,w1,w278,w13,w15,w54],[w238,w0,w213,w1,w222,w15,w54],[w238,w0,w209,w213,w13,w15,w54],[w0,w209,w213,w13,w236,w54],[w0,w269,w213,w13,w15,w54],[w0,w213,w1,w13,w211,w236],[w0,w279,w213,w13,w15,w54],[w212,w0,w1,w210,w13,w15,w54],[w0,w213,w1,w210,w13,w15,w54],[w0,w1,w210,w13,w15,w54],[w252,w0,w213,w1,w13,w15,w54],[w212,w253,w0,w1,w13,w15,w54],[w212,w0,w213,w1,w222,w15,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 188 [17496346903934909371,17297496498808490796,17565097737183086140,7148968473935566388,11743613077915812687,3472184826295672771,1124510371360584459,1252311932892440308,1950553152245406783,123172866086738705,1355954140649051472,3251059204184412444,4679555234747506958,5903070488247055769,2069682548223048113,18288712374896413839,15891786566370892147,2072797112227704606,17338236993886748559,17420907536765951126,11468963591444601800,3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w212,w0,w213,w1,w13,w257,w54],[w254,w212,w0,w213,w1,w13,w54],[w212,w0,w209,w213,w13,w15,w54],[w212,w0,w209,w213,w13,w54],[w212,w0,w213,w1,w13,w211],[w0,w209,w213,w255,w13,w15,w54],[w256,w0,w209,w213,w13,w15,w54],[w0,w209,w213,w280,w13,w15,w54],[w227,w0,w209,w213,w13,w15,w54],[w0,w209,w213,w222,w15,w54],[w0,w209,w213,w13,w257,w54],[w254,w0,w209,w213,w13,w54],[w0,w213,w1,w280,w13,w211,w15],[w227,w0,w213,w1,w13,w211,w15],[w0,w213,w1,w222,w211,w15],[w0,w213,w1,w13,w211,w257],[w254,w0,w213,w1,w13,w211],[w238,w0,w1,w222,w15,w54,w207],[w0,w1,w13,w281,w236,w207],[w0,w1,w13,w15,w282,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 275 [11464211486133768603,1950553148573973233,9193809123466776320,7370134671545616883,7322730900451453983,18342910668297935900,1220970077135707175,3394619104761594127,2026884684757013233,6868019190074314524,5891974212855378180,17681056206608068880,11462044766978289610,12616083391062752850,1008154655438751070,1238016374540800325,17587775972154741073,14219529720614180109,13833635016950792465,6148432813482815312,1248925247897415249,11462053637182676165,2022486841899437655,6147726118026024273,4681981901536581617,868176525333312179,14065502364965743917,14318827687118024896,17526543886238481098,189849568]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w237,w0,w1,w13,w211,w236],[w224,w0,w1,w13,w236,w207],[w283,w0,w1,w13,w15,w207],[w205,w0,w1,w13,w15,w54,w233],[w205,w0,w208,w1,w13,w15,w54],[w212,w205,w0,w209,w13,w54,w207],[w205,w0,w209,w13,w15,w54,w207],[w212,w0,w209,w1,w13,w54,w233],[w87,w212,w0,w1,w13,w15,w233],[w212,w0,w216,w1,w13,w15,w54],[w215,w212,w0,w1,w13,w15,w54],[w212,w0,w208,w1,w13,w15,w284],[w285,w212,w0,w208,w1,w13,w15],[w48,w212,w0,w208,w1,w15,w54],[w212,w0,w208,w209,w1,w13,w54],[w87,w212,w0,w208,w1,w13,w15],[w0,w208,w209,w1,w13,w15,w54],[w212,w209,w1,w255,w13,w54,w207],[w256,w212,w209,w1,w13,w54,w207],[w212,w0,w209,w213,w13,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 145 [1797738478492580255,3278885716430608799,644928505720540974,2246482534637316909,1089358604040065849,13970926024384755390,11231101136803590634,9006589769246527689,15914653791053738879,16084833913136279647,15896541296695558240,15685224468888673429,17703621525634080602,14930325503917292416,18076676905647453177,6865190052920353821,6200876983262328831,12967382912192438189,16115836004957500333,5899513181575249729,190185707991360]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w224,w212,w0,w1,w13,w207],[w212,w0,w213,w1,w13,w211,w207],[w237,w212,w0,w1,w13,w211],[w272,w1,w255,w13,w15,w54,w207],[w276,w1,w255,w13,w15,w54,w207],[w256,w273,w1,w13,w15,w54,w207],[w0,w262,w209,w1,w13,w15,w54],[w0,w1,w286,w13,w15,w54,w207],[w287,w0,w1,w13,w15,w54,w207],[w261,w0,w209,w1,w13,w54,w207],[w0,w209,w1,w250,w15,w54,w207],[w0,w209,w222,w15,w54,w207],[w288,w0,w1,w13,w211,w15,w207],[w0,w1,w13,w15,w289,w207],[w290,w0,w1,w13,w211,w15,w207],[w0,w1,w250,w211,w15,w207],[w242,w224,w0,w1,w13,w15],[w243,w224,w0,w1,w13,w15],[w0,w1,w222,w211,w15,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 101) (nx := stop_x_5) (decHints stop_P 221 [17567693113904914227,17542913505511682913,1388548985586774816,1364924392918695375,1086203203775704860,13813119563074826968,9291506109314441471,16140055330106177551,2158271308229311072,4353743962967446917,18432957407793216953,6980435461847333008,17367553263106121179,16212977715505791004,3121364831082464753,13891387210679721745,1347441733559967504,2067386781721300465,16118908483853595003,6304791340796326096,13616210474705034350,6854018005415871829,17325594036670219606,8034691484088385510,3800789385707476725,1211768283113504963,4807888600501745]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 139 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w0,w1,w197,w15,w54,w207],[w291,w0,w2,w13,w54,w207],[w3,w0,w206,w213,w2,w13],[w231,w0,w1,w13,w15,w54,w207],[w3,w0,w1,w13,w211,w15,w207],[w9,w0,w1,w189,w15,w54,w207],[w0,w1,w189,w15,w54,w207],[w85,w9,w0,w1,w15,w54,w207],[w273,w0,w1,w13,w15,w54,w207],[w0,w292,w1,w13,w15,w54,w207],[w9,w0,w1,w13,w211,w15,w207],[w85,w0,w206,w1,w2,w84,w207],[w85,w0,w213,w1,w2,w84,w54],[w85,w0,w266,w1,w15,w54,w207],[w85,w0,w206,w1,w15,w207],[w85,w0,w213,w1,w15,w54],[w85,w0,w1,w15,w236,w54,w207],[w85,w238,w1,w15,w54,w207],[w85,w212,w0,w1,w15,w54,w207],[w85,w212,w1,w15,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 139) (nx := stop_x_6) (decHints stop_P 820 [10052799815391217632,9357228645884035096,2244184052863176113,2417073170724891423,17488233950726972446,136501038793305857,16180176410843985950,3137648852813766211,18216442227656868386,16145954699643583693,4692538387715914179,11290798910754263540,17933367582509886223,5754324228872625488,12953415437034306995,11212666720448936374,8133275868302183366,5425583608285754171,3797081980419656571,13267383191687657139,2287741970508985792,9365269695927357003,12947650282359901003,1037975475977410,11813997163563783095,8882380511590950641,4256318392844345467,31526999956366266,1891471235078020615,4610863857063354877,307617077915368981,18157330052104784816,13835264679674244299,4259062930544133051,13093010259379436406,4294626145517945798,17524437773127687067,6573913482071621632,15842392296736381696,11068558415649006519,8884277374404680603,7724600336200479563,18091816270867971391,13020161273960575483,14759412759331389636,5497923308472237375,17295164797927336875,15463543344467766,13835263861593146352,11744192362808025851,13598197820453023931,2165888200781643711,4468675499877642287,15831234368161922428,4592297247239166903,9060048343052084223,13195316882844949947,15345971601078092268,17408118168675598336,17207426380050337632,3413994268487785985,13893886049413730812,15057751075717049358,5833585485128865855,17853130644947409691,17418827951985384240,4539925632254973965,357123281461646006,18091465251161756865,13527665929465154555,13527893383375993783,989592057638796225,13599564358991158715,12743986054239936270,15398189227507954139,3391442218389337072,12245622556281917915,1284036965332488403,15831953509235768252,13543713878056754104,9046584637353872315,4280316221623860731,13559086253214579899,8356351383028937101,10174000501167501099,7354764841536396573,1788258411920022063,13317403318191274782,6852436150609040050,17930526600314435071,13155561576682665665,16252702366994147576,416463057]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w85,w0,w209,w1,w15,w54,w207],[w270,w85,w0,w1,w15,w54,w207],[w85,w0,w1,w211,w15,w207],[w244,w0,w1,w15,w54,w207],[w238,w0,w1,w25,w15,w54,w207],[w0,w1,w25,w15,w236,w54,w207],[w293,w0,w1,w25,w15,w54,w207],[w212,w0,w1,w25,w15,w54,w207],[w0,w209,w25,w15,w54,w207],[w0,w1,w25,w211,w15,w207],[w238,w0,w206,w1,w13,w15,w207],[w0,w206,w1,w13,w15,w236,w207],[w293,w0,w206,w1,w13,w15,w207],[w212,w0,w206,w1,w13,w15,w207],[w249,w0,w1,w13,w15,w207],[w238,w0,w213,w1,w13,w15,w54],[w0,w213,w1,w13,w15,w236,w54],[w293,w0,w213,w1,w13,w15,w54],[w212,w0,w213,w1,w13,w15,w54],[w0,w209,w213,w13,w15,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 139) (nx := stop_x_6) (decHints stop_P 1006 [17853024403140344832,10950853513197878423,10662359235762568004,14641202489231538511,15555095286911335371,3462475442337877703,4259196588955618227,2067152348344554639,9042643986859293691,17400520569321021676,5425451286152478982,17369553763744019633,12817646121100718340,5697952846317925554,17055690319604282128,18123594518556829425,4524987103328563195,14329240636419478291,13532115989035731899,10357359118038839771,13532115989068237749,13154781269086417371,15119349972905538018,6609976935196594865,2282316053919543405,13483266986157552115,13226791661664803515,13529712568135242469,1087075163878152433,868931814630838517,3527179623857238043,1946030856726072347,1188678658344214960,16227018247158672430,13906747313172166067,1953453840632179691,16261561544380456721,9340780893801724849,1233682267838016280,7255017552198263217,12407965765743650223,13398640934773549809,7606410264671528636,1005180577459838286,1805363530656550665,10365312236606558431,8046974795454029326,17298430647864137457,14057688746913030266,1417752078690836250,16479141726106235247,4236413127644768498,13784376792432279315,3679778659921683220,3696130471463347377,14057055039358054675,1374631511779458250,25732340612037643,4412889083440511835,13527053854947268779,7890500855566547893,15047060387884617743,1012050147773821104,5499159796861569885,12733559295175320051,12805157726467436726,5499160890484392368,13564572746624273276,12733564767071883209,3214332234799856,14534539915715677163,12733870431153012687,16947901968541223808,7732945232317038264,17796237812063509917,12370083117247867687,13361915097794590136,10096891642214996409,3714728198317062155,10446334433175626637,7724533642024597775,3971926596138427166,17550773184003014446,4525058541933572889,11187208241717909731,11053796115355467867,13093390119180058864,1085720432748488437,5328010918814761460,1085844430950178395,11173741913282318612,1016589695156165041,1216447004405680113,6482121400493601051,1085632565351502097,1062490732397703505,12805984104751214848,18353962133128016209,1074986681952571744,17992356674520870577,11198761977566310346,7609228554007479963,7282585645622759168,1445396062515151606,7378812689788368461,14923861483052463487,9003187501063235572,3395157577677983573,8788069999392890637,25149495949870581,5892205595075252447,4746535622255173376,16158917546150326623,5618990652497]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w213,w1,w13,w211,w15],[w294,w0,w1,w13,w15,w54,w207],[w238,w0,w209,w1,w13,w15,w54,w207],[w87,w238,w0,w1,w13,w15,w207],[w238,w0,w213,w1,w13,w15,w54,w207],[w237,w238,w0,w1,w13,w15,w54],[w238,w0,w1,w13,w267,w15,w54,w207],[w0,w209,w1,w13,w236,w54,w207],[w0,w269,w1,w13,w15,w54,w207],[w87,w0,w1,w13,w15,w236,w207],[w237,w0,w1,w13,w15,w236,w54],[w0,w1,w13,w211,w236,w207],[w0,w279,w1,w13,w15,w54,w207],[w87,w293,w0,w1,w13,w15,w207],[w237,w293,w0,w1,w13,w15,w54],[w212,w205,w0,w1,w13,w15,w54,w207],[w205,w0,w1,w13,w15,w54,w207],[w212,w0,w1,w13,w15,w54,w233],[w212,w0,w208,w1,w13,w15,w54,w207],[w212,w0,w208,w1,w13,w15,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 139) (nx := stop_x_6) (decHints stop_P 782 [2041455222128094453,7347164646958109003,13643231879764054469,7346871487867852107,14921908935267280373,13066267753111138653,17370192180468106580,1220774364267353360,4934667251375672268,4340462179471291828,13530420459993668459,4013804270107604919,17905014727728170419,11491201836978625668,17489085744038458308,1106478528237089536,927005607509966848,12686405958353542412,12686458916303860402,700445649535038901,2234065580619045305,2259472154814062484,132205302798398900,6899432615398940048,13767376016540261149,9293194607001450680,8870325019031082015,17343562029494024328,16941218196404275469,4594785164847268700,13433974774976078268,4259103541704376545,17418814435438251803,864885400414133184,11199111126987860843,12804221988656356249,13898588382879133872,1094859178825003237,14109231437214616062,12806075562422092746,13695286003296694962,1094640454917096161,17491622034636075443,18289330076948422624,14119264558632947524,13308616627920542783,16266737348762136824,1088679174286088962,1801175469601132031,8644079980100252607,15192927839033692155,3676328598795401138,1738243297947809311,1036376626215026451,17378558680512483807,17374378546102742361,14276141520344893453,1594100491060911925,13613123866694037771,13551309017792056234,13164232864466173630,13373921451652989894,795989156948786873,14559872525928566507,4374435541277722053,3741131727224650795,3527091121554460459,15928120126251119375,12246112836838632427,13742943930583587001,4971614167800657336,9176278784409934731,2228139358151627223,16096904042270129533,5752537068578237584,2157891957558773203,17826285312968462309,14318632458116154420,11212091272176513987,7418868905429394358,4265811489898099663,10726954539486600206,4269967374236289945,13310868995118726139,12950310047376603315,440787137217623992,15159643106791042939,17848673310377742580,5570278781137522576,5570171911306842353,2160279574159379729,13492776846902406613,1007468740151474899,17722010964611513174,5563667334730854715,9868901770034282047,17973720385097982431,3725589271105472029,2879]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w212,w0,w209,w1,w13,w15,w54,w207],[w212,w0,w209,w1,w13,w54,w207],[w270,w212,w0,w1,w13,w54,w207],[w87,w212,w0,w1,w13,w15,w207],[w212,w0,w213,w1,w13,w15,w54,w207],[w237,w212,w0,w1,w13,w15,w54],[w212,w0,w1,w13,w211,w207],[w212,w0,w1,w13,w267,w15,w54,w207],[w272,w0,w209,w1,w13,w15,w54,w207],[w0,w209,w1,w255,w13,w15,w54,w207],[w0,w1,w255,w13,w15,w54,w207],[w256,w0,w209,w1,w13,w15,w54,w207],[w273,w0,w209,w1,w13,w15,w54,w207],[w276,w0,w209,w1,w13,w15,w54,w207],[w277,w0,w209,w1,w13,w15,w54,w207],[w0,w295,w209,w1,w13,w15,w54,w207],[w296,w0,w209,w1,w13,w15,w54,w207],[w0,w209,w213,w13,w15,w54,w207],[w0,w209,w1,w13,w267,w15,w54,w207],[w0,w271,w1,w13,w15,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 139) (nx := stop_x_6) (decHints stop_P 542 [3670520909359591430,15696666891805876703,13097370962974274357,16133334156863078497,7052362267240972960,17756393568565583751,15432162425422935700,1121669893290420441,6586085629956673129,13238566627617507451,49743072409016535,7473274670402521008,11361522670391681135,17525581435135024989,4920005597306490848,12736953652081766406,7178983948559446223,1093214667648492214,4583305367376449134,4546869368551224254,16425998106916009438,5592978035538742605,17946722427629524185,475574858349419504,7545330358633740464,5651753151090966079,17874756127183403279,3518275985308857315,3330326227511156670,12767444325506101583,17570263933861294903,2157557454978672157,11068513050086739958,8891109493767256475,3700750496179287556,11969991323770903439,2016644182819081720,12806372044268345328,16085515894542515041,49569536505936480,8631082384704884251,12954242261054148848,12806471085251085251,17969082934442963767,13041124757043280005,17662543483431875384,16085511095857404676,13107994130763346545,17709686314901118457,9327482069768431389,13310864897720835465,15751537267222378681,6128818850278481373,10743815401381432817,12915022867590070283,17421645129723228921,75322714328608562,1268142845475949568,4697873891925488,17948328809565642816,115848052372920589,10332297571703920063,4878655576325796020,12953415437428723572,16617043731374781366,2071672052]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w276,w0,w1,w13,w211,w15,w207],[w277,w0,w1,w13,w211,w15,w207],[w224,w0,w1,w13,w15,w207],[w0,w213,w1,w13,w211,w15,w207],[w237,w0,w1,w13,w211,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 139) (nx := stop_x_6) (decHints stop_P 285 [3536336287274049457,12761637700290605419,1239352695264982710,15573199141409329451,16266192277989039581,17371429526928302001,1846721498733201181,8868004455030764395,2152116581425069329,913118138075910589,12901751855160126380,15500810213606601524,13020118515634342924,16209368130538647748,15984996860686914015,5418046632117472268,868151343943797555,4454917886071475275,1246116245386679052,1439764012494381535,1612125058710838769,1230381048060908395,2004472692006980683,5972149548448026446,13640085024464950717,15374116464153113781,8006920014692466011,1117162603190113471,6873020251472083967,5428327753046117195,13021590198573943637,55025056724]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := ((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4)))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4)))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 85 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w9,w3,w0,w1,w2,w13,w54,w207],[w9,w3,w0,w2,w13,w54,w207],[w0,w1,w2,w13,w197,w54,w207],[w297,w0,w1,w2,w13,w54,w207],[w3,w0,w8,w2,w13,w54,w207],[w3,w0,w206,w1,w2,w13,w207],[w3,w0,w213,w1,w2,w13,w54],[w3,w0,w1,w13,w15,w54,w207],[w0,w1,w89,w13,w54,w207],[w4,w9,w0,w2,w13,w54,w207],[w9,w0,w1,w2,w13,w189,w54,w207],[w0,w1,w2,w13,w189,w54,w207],[w298,w0,w1,w2,w13,w54,w207],[w85,w9,w0,w1,w2,w13,w54,w207],[w9,w0,w206,w1,w2,w13,w207],[w9,w0,w213,w1,w2,w13,w54],[w9,w0,w1,w13,w15,w54,w207],[w85,w0,w1,w2,w84,w54,w207],[w0,w299,w1,w2,w13,w54,w207],[w0,w206,w1,w2,w13,w84,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 85) (nx := stop_x_7) (decHints stop_P 1312 [1089309393667879458,1292849536329959883,18085789662542176973,4774909378477292243,2468814413132595714,3323649987826691883,2511638738071845042,3115087664726637378,1006757598837399339,9261657582551048954,9241184917839329323,13297866052256958468,13005061689996638984,16114032341842688840,12152996591496773024,9981949328211616224,13692913225027979914,12517788214569840863,12744956206839085660,17501164081084572913,12017855617195507748,12216474445919340684,1004952713193213740,9637773414561341515,10100285889018790906,13369369992181758152,16142018185357296328,18305083594780453761,286909879643291400,6561170577605803915,16470493564345486123,10054488665120841217,9419326457456247458,6792518966463477899,17447555783122875872,14632068318342442160,2242304229926776614,18364793842318377937,12753874048335739921,4479691034657485871,14780252260874187823,5408587594136154399,17374800440311544591,15141668067964276144,17374831553638708220,10749191957107494161,3335270537242660245,2446274567578869257,14835406996588339149,2205670910988514274,11249434199021773298,4468382493166789150,2236607864307195548,5740547780493385231,9706017819521149830,738038077926771611,9419326494674566174,9177777518705948811,9798056936869676024,9199462025736663263,2162260114197230264,6869671693032033786,424532435403993845,13478699049602260830,575944130332921634,12690909739628757476,13267043635120617651,6792519552903687042,720623817101276640,265713466536804349,4611120474162726671,12587806316869677306,2314850346444500992,13005058740238922208,9210986999857494791,1126428531369169404,146118528578157991,18025370140794528263,7781059552861675632,6659695474299151088,2806569219246775293,11814595973144014845,17783095953407671660,16110061491778808589,1142295814101716656,1097572621223660062,1111328109557036988,3187260393760471239,12817293403225822991,4297483107515741111,8897969989533541306,556123616085260223,8881136114889965406,2282550610656212091,5743487830958309293,18212486235354593227,266240715623595346,13889701584208689982,3397614937357992134,3317657852327482404,935637099274374315,2607338726399872237,15928120125933347886,2441164166359302898,14204953421144121534,5279030143474030930,11266252692485179694,3323415864592900597,6079654941046203438,16293550524895257074,17325359165369237003,7202301928823517267,4320068854659898491,7769821804004519787,11225214630678731579,13237125696363880608,18303678075876555683,3421455873445069830,8922184725762368246,9761379557178539327,15814237018943441408,591933679157652300,5510001071519744944,12703589090025850923,17487690610020911111,3425839772192488461,16486135394685635599,9567945014688139442,247500253374642315,759571417456051970,15816818537569757214,14443853730256946634,9917709698436992166,16167437711863458985,17915875804984548341,13026883975231065249,17925443821198504426,13973176389912883396,2271719434448139972,12330303959335171274,16912107453752016926,9499442500691285187,13455699385613864095,18213681522197381626,3989110728]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w213,w1,w2,w13,w84,w54],[w85,w0,w266,w1,w2,w13,w54,w207],[w0,w266,w1,w2,w13,w54,w207],[w85,w0,w206,w1,w2,w13,w207],[w85,w0,w213,w1,w2,w13,w54],[w85,w0,w1,w15,w54,w207],[w244,w0,w1,w2,w13,w54,w207],[w143,w0,w1,w2,w13,w54,w207],[w0,w1,w25,w15,w54,w207],[w0,w206,w213,w1,w2,w13],[w0,w206,w1,w13,w15,w207],[w0,w213,w1,w13,w15,w54],[w238,w0,w1,w13,w15,w54,w207],[w0,w1,w13,w15,w236,w54,w207],[w293,w0,w1,w13,w15,w54,w207],[w212,w0,w1,w13,w15,w54,w207],[w0,w209,w1,w13,w15,w54,w207],[w270,w0,w1,w13,w15,w54,w207],[w0,w1,w13,w211,w15,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 85) (nx := stop_x_7) (decHints stop_P 1431 [17429147110434077775,2242235296269434705,5905362216846044679,2289231036794565360,3399308353836609541,17811526462827623159,184090268775428036,13257330206552490496,136550238638806303,11957654397432918512,2162325208034447260,2518127509952831618,12254205111721568783,720717161037803311,33709029934481536,9042474872332074167,3763637684405551,18018653662465163783,11502459395379441442,724850494495395758,989119690271734287,17928442455514361351,3223466786893565161,201466675029057327,18018659060836928254,11502474028333260834,10024926969104231102,13835623204372921119,12376448901235327959,17101011968997187288,16198236166464151499,1057151778022352833,14749484425380616152,18210266275001126071,12370048979456614577,12819428078276029308,4545243377657971178,2305891743960088817,17335170870318923808,1124974058456281201,17383704286542756292,534427579264832,17586475168388089631,5977982404270485712,17667361806976157199,17429127303412965584,17429137779121462880,15817481695673416917,17076519406558510027,14713139018089824444,14753721721554981627,12723777757533683646,18356686434937656572,18150910234678243506,14969893472751902715,2821292062295440574,9740730799466273602,3208465883442457452,280417395921226123,16324291598919841854,6791956024866635823,8350284535820318176,16172667253806080626,17925374106961460082,17959114030492380161,4297525027473075312,16141743443851060154,17496729751847460419,2161814880172171009,2282222172190865487,18316107779882627571,61904747942606777,1022863983610039728,12446258526840135596,17208784274769756959,17568788420302683937,2243336674597420301,2441228220761111586,18166993329436152557,16911544497001790464,18401679431609079025,12323731614356773685,13217834468698188715,1056950334594731974,16911267083534189536,4549754624756664753,9723393689322916274,43226067245789839,2592299046781583935,1942423784421212059,17487214509144250336,6558853526412860944,15818748280982534064,18049143145032805741,13174093495740886443,13302379411805281158,12378329101251360181,12086119654695696671,1120134203272866669,13722362577441584560,8010596580821678005,10322801959041037759,14992248967581324726,3113915890003804406,8881648356161934123,4259028258274942829,8885879343891870991,14609460983536596426,5832622973221318837,17711108470217854747,13019726320329493255,13717695092071795456,17417793676413733361,9435338297694400324,1084049132688519004,6632579796236046101,2236982842427504159,6632407266968210198,4340445344200092523,11172183351399377675,16978775826184576779,857929856065339568,12953419103637055482,10491992312884802496,10072436419526859019,818713649775938504,10736220977257035819,6848826091014760683,16945058630362906303,13263295412258443147,13096662011061830016,4256098119813499664,10305931823644573532,13671450364146997500,12284544036275861981,13390261294014098333,17964183714470146998,15255497490510163834,13185747697362777845,14590356829083392063,15255051873223424469,10347859549563735909,6873442585864534895,9173097484387789559,15696693347618823523,1871759794482042069,16488416685053140859,11790272065357600689,7202838707914077343,13870907524270847456,10806773809975106293,914005269438724191,15842411205213817871,7726029614483508656,17565098020482670443,3673023019307985797,17717342292837883129,310187279408160960,11483116231619796830,3401053757070570950,1084236077197923827,1130301190350780,13885657357306522379,10491992312886915251,13236241989086419211,8033026626632594880,13903984333611012284,12733295408843857888,6624989326303344064,11472708168367468811,10330186512211439855,14969328595445429704,16627183397938088758,17843039367605213169,3595760048422079274,14318842755895487853,6338251056819]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 39 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w3,w0,w1,w2,w13,w54,w207],[w0,w1,w8,w2,w13,w54,w207],[w4,w0,w1,w2,w13,w54,w207],[w9,w0,w1,w2,w13,w54,w207],[w0,w1,w2,w13,w84,w54,w207],[w85,w0,w1,w2,w13,w54,w207],[w0,w1,w2,w13,w25,w54,w207],[w14,w0,w1,w2,w13,w54,w207],[w0,w206,w1,w2,w13,w207],[w0,w213,w1,w2,w13,w54],[w0,w1,w13,w15,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 39) (nx := stop_x_8) (decHints stop_P 868 [18281330216631661090,18046164827942707124,14468313850675788339,12230636164278057161,17434034782725786617,11286207603221154095,4777404049109381020,8042343990696215042,16203876635093286701,14126770860438450208,13890777756746512841,15491466875418537737,5710041231255236508,11518501538414847013,16081806651897610749,3292254344565355232,2482048691613672482,7793699891397684332,198889707318029346,2295129502634075198,2511634393112697328,2316870826061882356,2937064440499808034,2491221915937982146,16149418929316572204,17681026719833710497,6792518966463901525,16203764496651646432,15802110277486322211,13976709722515039567,7131105929112712975,14343803150484778892,2246412180167184882,17676420677959324415,3456496040793801812,15131285352638014198,5762340338685593359,3111947704124976941,14048221484507069727,2253294351427851508,2238147204362346317,3445805875799637773,1129980404796686502,11959906044896812659,8285010292948204127,950156060151186191,594371736709853426,526766058658200159,12902600110580298831,16715913970413725693,17514395541178807055,6807506909637316420,17927246324386155039,17989985996022705313,8284969262227860594,5734192841082513271,17860005217756362702,13112453925795133329,11348838050253447052,14798547599589612927,8727825959210681079,4589725883760844663,9435177644640425969,16120054345426214512,16129625044224510432,2197562520791091936,14424885235299344252,12824949581807031287,10732674336484630847,17518775982877897442,1008296018512502529,8782633290997818046,12836062826626086727,14322051439721374765,13990083201375308838,17302596850438185666,17293933551896375089,788130875512914033,630657908458290608,153170804648099948,8064805533261957876,16203931728178300668,8215145029270638079,144150381045707383,12631593428942317344,13819012604509597504,15344367833428313854,17125787472273022525,4440105092383636732,13985364395810300882,4406195901539749375,3395200568388266830,17338788179346649642,2448209708034051956,146721691568516140,2517758053367882226,11081405673792076793,17293874391919886879,17537005919319222210,2591456289031745398,9725373470739677081,271271671857424624,15781722362386707007,7714169427087189774,17057184046748223]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 11 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w13,w54,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 11) (nx := stop_x_9) (decHints stop_P 47 [2223481836943900447,11037230375389578231,10119640739678706476,16112177365855553087,10293948906931930352,137573951131646151]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1240272712970722810
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [14, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 9) (p2 := 11) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127237__k13

theorem PEqualNP.Outside.V_meta_127237__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1240272712970722810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1240272712970722810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127237__k13.upper, PEqualNP.Outside.V_meta_127237__k13.lower⟩
