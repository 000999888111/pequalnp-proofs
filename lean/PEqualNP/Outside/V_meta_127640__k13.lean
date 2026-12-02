import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127640__k13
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
def w8 : Nat := 18374966859414961920
def w9 : Nat := 18446462603027742720
def w10 : Nat := 10127624197330734220
def w11 : Nat := 4919131752989213764
def w12 : Nat := 18432388630850633676
def w13 : Nat := 15914838024376868060
def w14 : Nat := 18085043209519168250
def w15 : Nat := 3472328296227680304
def w16 : Nat := 17940362863843014904
def w17 : Nat := 14178673876263027908
def w18 : Nat := 3674993371882992384
def w19 : Nat := 12153149036796881064
def w20 : Nat := 18446687779573189836
def w21 : Nat := 6293574064587359300
def w22 : Nat := 57421771435671756
def w23 : Nat := 3689348595698578176
def w24 : Nat := 17361376567555522560
def w25 : Nat := 18229670572478745804
def w26 : Nat := 11574427654092267680
def w27 : Nat := 18394107449893519172
def w28 : Nat := 17072280789786094828
def w29 : Nat := 6872295447291972684
def w30 : Nat := 17723288258805613764
def w31 : Nat := 18229723555195321596
def w32 : Nat := 17197820544983690922
def w33 : Nat := 18446742978492890880
def w34 : Nat := 17364755143450165452
def w35 : Nat := 71776995251257548
def w36 : Nat := 12297791853048793224
def w37 : Nat := 17361588498421825728
def w38 : Nat := 6076556857492915268
def w39 : Nat := 66992066674950382
def w40 : Nat := 18446537661876225092
def w41 : Nat := 18422818335611355050
def w42 : Nat := 14902075604643794638
def w43 : Nat := 280375465148160
def w44 : Nat := 18446556061516125440
def w45 : Nat := 6124988953138320640
def w46 : Nat := 71776849222369450
def w47 : Nat := 18446686903399861248
def w48 : Nat := 14699973487531969536
def w49 : Nat := 3689292520605548544
def w50 : Nat := 1085086035472220160
def w51 : Nat := 18446463479201071308
def w52 : Nat := 6148895926524396612
def w53 : Nat := 1085099281151364108
def w54 : Nat := 18374910784321932288
def w55 : Nat := 18374967735588290508
def w56 : Nat := 14974412466062085324
def w57 : Nat := 12297922840961417130
def w58 : Nat := 14757451334060670924
def w59 : Nat := 18446650250148948650
def w60 : Nat := 225176545447116
def w61 : Nat := 2459565876494606882
def w62 : Nat := 868082074056920076
def w63 : Nat := 3688504376926679856
def w64 : Nat := 18413248040372076424
def w65 : Nat := 13889313184910721216
def w66 : Nat := 18377781652132396810
def w67 : Nat := 14766965554206919918
def w68 : Nat := 17364456273855836410
def w69 : Nat := 3038287259199220266
def w70 : Nat := 18429010879589711808
def w71 : Nat := 18442521884633399280
def w72 : Nat := 67555025218437360
def w73 : Nat := 12288259087233755784
def w74 : Nat := 1084258154755919628
def w75 : Nat := 17365019232399323388
def w76 : Nat := 12252792698994076170
def w77 : Nat := 14770906264011328764
def w78 : Nat := 47851476196393130
def w79 : Nat := 3689570679867571452
def w80 : Nat := 12297818344407081120
def w81 : Nat := 3746770521753072624
def w82 : Nat := 18422713839057019040
def w83 : Nat := 18446744009285042160
def w84 : Nat := 72057525335228400
def w85 : Nat := 71777149870080240
def w86 : Nat := 13527600178847789232
def w87 : Nat := 18427603435986354096
def w88 : Nat := 14738310889611001770
def w89 : Nat := 3472553472773127420
def w90 : Nat := 18229710309516177648
def w91 : Nat := 14757170082422194176
def w92 : Nat := 18388478740631977980
def w93 : Nat := 278159262022908
def w94 : Nat := 18446727516610621680
def w95 : Nat := 18374967941746720764
def w96 : Nat := 18374689782484697856
def w97 : Nat := 18446479147241770764
def w98 : Nat := 18446740762289765628
def w99 : Nat := 3689557434188427504
def w100 : Nat := 6148909172203540560
def w101 : Nat := 18389323114022698992
def w102 : Nat := 4919144998668357712
def w103 : Nat := 14757434996005073136
def w104 : Nat := 3689345503322124336
def w105 : Nat := 18374742559042843392
def w106 : Nat := 13527582517942263968
def w107 : Nat := 14700029562624999168
def w108 : Nat := 3746767223218188528
def w109 : Nat := 14771737443262513392
def w110 : Nat := 14699976786066853632
def w111 : Nat := 18389322289388977968
def w112 : Nat := 18374686483949813760
def w113 : Nat := 14757170958595522764
def w114 : Nat := 3689348801857008432
def w115 : Nat := 14771750688941657340
def w116 : Nat := 18446617135951088780
def w117 : Nat := 3473172721158008880
def w118 : Nat := 11577242403860029600
def w119 : Nat := 18374388447579140336
def w120 : Nat := 17216698429492559872
def w121 : Nat := 262705969688302
def w122 : Nat := 17216945682169913568
def w123 : Nat := 18446731931837002996
def w124 : Nat := 18157371240484696304
def w125 : Nat := 18427602680072109824
def w126 : Nat := 14738254668489084040
def w127 : Nat := 281251638476748
def w128 : Nat := 18446518824149660450
def w129 : Nat := 3684563667122271010
def w130 : Nat := 3684788551609941930
def w131 : Nat := 281105609588650
def w132 : Nat := 18422593451123684130
def w133 : Nat := 18422537230001766400
def w134 : Nat := 18445320141726740720
def w135 : Nat := 3689330050029789730
def w136 : Nat := 17578658688232845552
def w137 : Nat := 18413248332429852620
def w138 : Nat := 6076574518398440532
def w139 : Nat := 18229445395933298688
def w140 : Nat := 18445899635894321148
def w141 : Nat := 70932776479359228
def w142 : Nat := 281457796907004
def w143 : Nat := 18446463685359501564
def w144 : Nat := 18375811284345290496
def w145 : Nat := 18378344610675883788
def w146 : Nat := 280427004755724
def w147 : Nat := 18446475848706886668
def w148 : Nat := 18374966910954569484
def w149 : Nat := 264913582878960
def w150 : Nat := 18446743854666219468
def w151 : Nat := 18445883091680293104
def w152 : Nat := 17362485906068730096
def w153 : Nat := 18389322083230547712
def w154 : Nat := 264965122486524
def w155 : Nat := 17365019180859715824
def w156 : Nat := 18389041707765399552
def w157 : Nat := 18443349816889307376
def w158 : Nat := 17216886076613765802
def w159 : Nat := 17361654726817545468
def w160 : Nat := 6076570103172059216
def w161 : Nat := 12153140206344118432
def w162 : Nat := 3689517697150995660
def w163 : Nat := 13527593556008217258
def w164 : Nat := 9838301035402668714
def w165 : Nat := 5859552896077615184
def w166 : Nat := 13889366167627297008
def w167 : Nat := 14699974363705298124
def w168 : Nat := 14757382013288497344
def w169 : Nat := 3689347710935314994
def w170 : Nat := 15987177093408349404
def w171 : Nat := 9838267921204808844
def w172 : Nat := 18446550907555369040
def w173 : Nat := 6148913587429921876
def w174 : Nat := 12297833797699415726
def w175 : Nat := 6148914669761680720
def w176 : Nat := 17365863605790044400
def w177 : Nat := 5788621201930014800
def w178 : Nat := 17651002172490708212
def w179 : Nat := 13527405908887011328
def w180 : Nat := 14757320200119158920
def w181 : Nat := 15987159432502824140
def w182 : Nat := 9838338564826909900
def w183 : Nat := 17723336826295808240
def w184 : Nat := 6148820867675914240
def w185 : Nat := 217017207094444032
def w186 : Nat := 3377751260921868
def w187 : Nat := 868068828377776128
def w188 : Nat := 13245679143948
def w189 : Nat := 17578393774649966592
def w190 : Nat := 71776119077928960
def w191 : Nat := 18432107379212156928
def w192 : Nat := 14355223815585792
def w193 : Nat := 57420895262343168
def w194 : Nat := 876173328588
def w195 : Nat := 3472540227093983472
def w196 : Nat := 18432387754677305088
def w197 : Nat := 12297904441321516782
def w198 : Nat := 4222124651642880
def w199 : Nat := 18446738554676574970
def w200 : Nat := 13889326430589865164
def w201 : Nat := 18379188984066604800
def w202 : Nat := 14757394382794312704
def w203 : Nat := 1085102528146640640
def w204 : Nat := 14771750482783227084
def w205 : Nat := 17294087486712115440
def w206 : Nat := 13889382454143287232
def w207 : Nat := 12259548201515919906
def w208 : Nat := 6148914326164296960
def w209 : Nat := 72056494543077120
def w210 : Nat := 12297828652328593920
def w211 : Nat := 71776943711649984
def w212 : Nat := 4557430618215890688
def w213 : Nat := 18388477864458649392
def w214 : Nat := 14916149568230969088
def w215 : Nat := 18226345803934399728
def w216 : Nat := 3526372316402430192
def w217 : Nat := 3746713415867891712
def w218 : Nat := 3732415143318664140
def w219 : Nat := 14771749606609898496
def w220 : Nat := 18432108255385485516
def w221 : Nat := 17361657973812822000
def w222 : Nat := 17361377598347673840
def w223 : Nat := 3472329120861401328
def w224 : Nat := 4539697694678990592
def w225 : Nat := 18446674533894045888
def w226 : Nat := 18446515585744318512
def w227 : Nat := 224300372118528
def w228 : Nat := 18446518678120772352
def w229 : Nat := 3675217672255110912
def w230 : Nat := 18446726485818470400
def w231 : Nat := 17294086455919964160
def w232 : Nat := 18446463633819894000
def w233 : Nat := 18442520853841248000
def w234 : Nat := 1081144286285725440
def w235 : Nat := 57646071807790284
def w236 : Nat := 18432332555757604044
def w237 : Nat := 47888859591746218
def w238 : Nat := 57477846528701388
def w239 : Nat := 17365810674613076172
def w240 : Nat := 1080880403494997760
def w241 : Nat := 14757448241684217084
def w242 : Nat := 9982380893111093896
def w243 : Nat := 1080933180053143296
def w244 : Nat := 1152654100211371212
def w245 : Nat := 18374950366740541440
def w246 : Nat := 18374702976624234240
def w247 : Nat := 18442505391958978800
def w248 : Nat := 18216212550151634124
def w249 : Nat := 14973571339666640844
def w250 : Nat := 1080877104960113664
def w251 : Nat := 52982716575792
def w252 : Nat := 18374963560880077824
def w253 : Nat := 18374914082856816384
def w254 : Nat := 17294089754454848256
def w255 : Nat := 56075093029632
def w256 : Nat := 18442518586098515184
def w257 : Nat := 17361644779673285616
def w258 : Nat := 1084254856221035532
def w259 : Nat := 6845575888801652480
def w260 : Nat := 17654379923751630080
def w261 : Nat := 18082228416801733360
def w262 : Nat := 12249977906276641280
def w263 : Nat := 18085032171453214960
def w264 : Nat := 17361652519204354810
def w265 : Nat := 18374779942438196480
def w266 : Nat := 187647121205930
def w267 : Nat := 18158790778715962368
def w268 : Nat := 216176080698999552
def w269 : Nat := 768438411859724970
def w270 : Nat := 18378908608601456640
def w271 : Nat := 11577242446809702570
def w272 : Nat := 18446479095702163200
def w273 : Nat := 16492674420480
def w274 : Nat := 48038393173158570
def w275 : Nat := 12297641735351828480
def w276 : Nat := 12144132319892512768
def w277 : Nat := 12252781660928122880
def w278 : Nat := 14757170907055915200
def w279 : Nat := 14757245691026490564
def w280 : Nat := 18216198479838769152
def w281 : Nat := 12252229740450589192
def w282 : Nat := 17297464207180886028
def w283 : Nat := 12297817657212313600
def w284 : Nat := 922126094231669964
def w285 : Nat := 1152640029898506240
def w286 : Nat := 1152641060690657520
def w287 : Nat := 18379172491392184320
def w288 : Nat := 1148435428713435120
def w289 : Nat := 18377781609182723840
def w290 : Nat := 12252605739067637760
def w291 : Nat := 186959926438410
def w292 : Nat := 17294102948594384640
def w293 : Nat := 12288259052874017408
def w294 : Nat := 3689361789838114560
def w295 : Nat := 868069704551104716
def w296 : Nat := 868082898690641100
def w297 : Nat := 5497853685449641164
def w298 : Nat := 18446673709260324864
def w299 : Nat := 4557361348983324672
def w300 : Nat := 12261800035689867818
def w301 : Nat := 18446463427661463744
def w302 : Nat := 18374897590182395904
def w303 : Nat := 18374967684048682944
def w304 : Nat := 18446729784353354496
def w305 : Nat := 17510262536618963712
def w306 : Nat := 12297820552020271778
def w307 : Nat := 12297828798357482018
def w308 : Nat := 70932724939751664
def w309 : Nat := 12288258503118203392
def w310 : Nat := 14770681912099602672
def w311 : Nat := 3689572896070696704
def w312 : Nat := 14757381188654776320
def w313 : Nat := 14757184152735059148
def w314 : Nat := 14754017507706719424
def w315 : Nat := 17365862574997893120
def w316 : Nat := 17361640450346250240
def w317 : Nat := 18442241509168251120
def w318 : Nat := 12297829339523361440
def w319 : Nat := 14757395207428033728
def w320 : Nat := 9802234159195260936
def w321 : Nat := 2814792717434890
def w322 : Nat := 12297828695278266890
def w323 : Nat := 12297818387356754090
def w324 : Nat := 14757382064828104908
def w325 : Nat := 1085350949055099120
def w326 : Nat := 12249966911160360960
def w327 : Nat := 47851433246720160
def w328 : Nat := 18432388579311026112
def w329 : Nat := 3675006566022528768
def w330 : Nat := 12252792656044403200
def w331 : Nat := 922112900092133580
def w332 : Nat := 17361656943020670720
def w333 : Nat := 9838262921862875136
def w334 : Nat := 11574426966897500160
def w335 : Nat := 723401685431093760
def w336 : Nat := 13835269164735971328
def w337 : Nat := 54044020174749888
def w338 : Nat := 211930866303168
def w339 : Nat := 864704322795998208
def w340 : Nat := 17307597460963651632
def w341 : Nat := 263882790727680
def w342 : Nat := 281406257299440
def w343 : Nat := 14703351238792891404
def w344 : Nat := 1030792151280
def w345 : Nat := 13892690936171643084
def w346 : Nat := 868294004923223244
def w347 : Nat := 14757183328101338124
def w348 : Nat := 18374967890207113200
def w349 : Nat := 67818908009165040
def w350 : Nat := 5787213827046133840
def w351 : Nat := 14757395258954271744
def w352 : Nat := 17361553176610734080
def w353 : Nat := 18229622004988551328
def w354 : Nat := 18446744069414584320
def w355 : Nat := 3689480167726754474
def w356 : Nat := 17361553176610775200
def w357 : Nat := 18446650245854003200
def w358 : Nat := 18441958926089912302
def w359 : Nat := 14757357729543400106
def w360 : Nat := 3435973836
def w361 : Nat := 4008636142
def w362 : Nat := 18446744073692839680
def w363 : Nat := 17216886072605147136
def w364 : Nat := 18441958634032136106
def w365 : Nat := 18441958629738283008
def w366 : Nat := 66991774617174186
def w367 : Nat := 18441958634016538368
def w368 : Nat := 1225072561411391232
def w369 : Nat := 7378697629483820646
def w370 : Nat := 18403677745132797798
def w371 : Nat := 12731870419501494448
def w372 : Nat := 1012833063355174478
def w373 : Nat := 14757245141270676548
def w374 : Nat := 1157619374464479408
def w375 : Nat := 18446650250148904960
def w376 : Nat := 13527593553717559296
def w377 : Nat := 17216961131453612032
def w378 : Nat := 2459715994191571626
def w379 : Nat := 1157690018086580464
def w380 : Nat := 18374967881617178606
def w381 : Nat := 1013009672410427118
def w382 : Nat := 17216713882784894478
def w383 : Nat := 5787390436101386480
def w384 : Nat := 6149008514797120170
def w385 : Nat := 14757432788391882478
def w386 : Nat := 3435982574
def w387 : Nat := 12731852756440055808
def w388 : Nat := 17216961134889585868
def w389 : Nat := 4008618666
def w390 : Nat := 187651129780906
def w391 : Nat := 18384537738769792938
def w392 : Nat := 18432388630837264128
def w393 : Nat := 18441865175539296938
def w394 : Nat := 18446612720724707464
def w395 : Nat := 13527556026583976072
def w396 : Nat := 17216773488341042244
def w397 : Nat := 12297829379609722880
def w398 : Nat := 17216735958916801058
def w399 : Nat := 16204198715729174752
def w400 : Nat := 12731941063123595504
def w401 : Nat := 17216923606038006988
def w402 : Nat := 4294945450
def w403 : Nat := 18229705894289796332
def w404 : Nat := 868152717679021132
def w405 : Nat := 3472469583471882416
def w406 : Nat := 17216698428919906304
def w407 : Nat := 12731870417345589296
def w408 : Nat := 13527405906596397056
def w409 : Nat := 4919131755279862988
def w410 : Nat := 3689330050029780992
def w411 : Nat := 17216886076041068544
def w412 : Nat := 18446462598732840960
def w413 : Nat := 281470681743360
def w414 : Nat := 18422818627669131246
def w415 : Nat := 6124989245196096836
def w416 : Nat := 12731852758595969184
def w417 : Nat := 18432107379198787584
def w418 : Nat := 14355223828955136
def w419 : Nat := 3472540227093934128
def w420 : Nat := 8608349214746279936
def w421 : Nat := 18446725308997431022
def w422 : Nat := 18446500132451983906
def w423 : Nat := 15986934255957377024
def w424 : Nat := 4919056694140731392
def w425 : Nat := 4919281870686178508
def w426 : Nat := 6148820870539182080
def w427 : Nat := 14757451549668016128
def w428 : Nat := 14757395255531667456
def w429 : Nat := 3689348813882916864
def w430 : Nat := 18446687779573137408
def w431 : Nat := 3689292524041469952
def w432 : Nat := 18446518897164091392
def w433 : Nat := 14757170083281174528
def w434 : Nat := 18446687778714209484
def w435 : Nat := 225179981368524
def w436 : Nat := 14757451553103989964
def w437 : Nat := 14757170082422246604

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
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

def s2_T : Nat := 6915382748194037752
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,5,6,9,10,12],[1,2,13])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64,512,1024,4096]
def s2_QM : List Nat := [2,4,8192]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 6 3 8 37449 262143 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [53216]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 6872346179445684848
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[4,5,6,9,11,12,13,16,17,18,20,24],[0,1,2,3,7,8,15,21])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [16,32,64,512,2048,4096,8192,65536,131072,262144,1048576,16777216]
def s3_QM : List Nat := [1,2,4,8,128,256,32768,2097152]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_6 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [143328]) s3_cfg (LevelN_nil true s3_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 8970181431921507452
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,64]
def s4_QM : List Nat := [1,2,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,3,1]]
def s4_d_1 : List (List Nat) := [[w10,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w3,w1,w2],[w11,w1,w2]]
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

def s5_T : Nat := 6877101567236923248
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [16,32,64,256,512,1024,4096]
def s5_QM : List Nat := [1,4,128,8192]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 7 4 16 17895697 268435455 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [1504]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 8391460049216894068
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [4,16,32,64]
def s6_QM : List Nat := [1,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 4 2 4 85 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 17862674584841811940
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[5,6,9,10,12,15],[1,4,11])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [32,64,512,1024,4096,32768]
def s7_QM : List Nat := [2,16,2048]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 7 6 3 8 37449 262143 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1]]
def s7_d_3 : List (List Nat) := [[w7,w0,w1,w8],[w0,w1,w2,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decHints s7_P 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 18068717411758045888
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [64,128,2048,4096]
def s8_QM : List Nat := [4,8,16,32,256]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 4 5 32 33825 1048575 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8536140394893047414
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16,32,64]
def s9_QM : List Nat := [1,8,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 7 5 3 8 4681 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,2,1,3]]
def s9_d_1 : List (List Nat) := [[w0,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 1 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w1,w14],[w15,w0,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 1) (nx := s9_x_1) (decHints s9_P 1 [0]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 2 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 2) (nx := s9_x_2) (decHints s9_P 4 [12321]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 6292187640553953106
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,16,64,256,512,1024]
def s10_QM : List Nat := [1,4,8,32,2048,8192]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 6 6 64 1090785345 68719476735 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1504]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 17690409270534796672
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[7,8,13],[2,3,5,6,9])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [128,256,8192]
def s11_QM : List Nat := [4,8,32,64,512]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 4574601124375183228
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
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
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,3,4,5,6,8,9,10,12],[0,1,7,14])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64,256,512,1024,4096]
def s12_QM : List Nat := [1,2,128,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 9 4 16 4581298449 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [53216]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 9186920471163993982
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
def s13_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,2,4,8,11,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,16,256,2048,8192,16384]
def s13_QM : List Nat := [1,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 3 7 2 4 5461 16383 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_5 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [53216]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 3761688987579986996
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,16,32]
def s14_QM : List Nat := [1,2,8,64,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 3 5 32 1057 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w1,w16],[w17,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w3,w1,w2],[w11,w1,w2],[w1,w2,w14],[w7,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 4 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 4) (nx := s14_x_2) (decHints s14_P 4 [12816]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 1393638977169732420
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,17,21),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (5787213827046133840,4,[1,3,4],false) := mkSlice (w := 4) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (281470681808895,4,[0,1,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,3,4],false),(2459565876494606882,3,[2,4,3],false),(16557098929935,4,[0,1,3],false),(264913582878960,4,[0,1,3],false),(4222189076152335,3,[0,1,4],false),(5787213827046133840,4,[1,3,4],false),(281470681808895,4,[0,1,3],false),(18446462603027742720,4,[2,3,1,0],true),(3472328296227680304,3,[0,4,3],false),(361700864190383365,4,[1,3,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(3,0,1)]),(0,[(1,1,2)]),(7,[]),(8,[]),(6,[(1,0,2)]),(2,[(1,0,2)]),(9,[(1,1,2)]),(5,[(1,0,2)]),(9,[(1,0,2)]),(5,[(3,0,2)]),(9,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[6,9,12,13,16,17,18,20,22,24,25,28],[0,1,3,4,5,7,11,14,15,19,21,26,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [64,512,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,268435456]
def s15_QM : List Nat := [1,2,8,16,32,128,2048,16384,32768,524288,2097152,67108864,536870912,1073741824]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 17 17 16383 12 14 16384 (ofL [72061992352890881,4503874522055680,17180917824]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[5,2,1,4,8,3,0,9,16,17,13,25,19,20,24,28],[18,22,23,26,29,30,32,35,6,21,27,31,34,11,15,33],[36,37,7,10,12,14,38,39,42,43,44,45,46,47,49,50],[51,52,53,54,56,57,66,68,40,41,48,55,58,59,60,61],[62,63,64,65,67,69,70,71,72]]
def s15_d_3 : List (List Nat) := [[w18,w19,w8,w20],[w21,w1,w8,w20],[w22,w23,w0,w24],[w23,w0,w25,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 4 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w26,w1,w8,w27,w9],[w0,w28,w8,w20],[w29,w0,w1,w8,w20],[w0,w1,w30,w8,w20],[w19,w1,w8,w12,w9],[w18,w19,w1,w8,w9],[w19,w1,w8,w20],[w18,w0,w31,w8,w20],[w0,w1,w25,w8,w20],[w1,w32,w2,w9,w33],[w0,w1,w34,w8,w9],[w22,w0,w1,w24,w33],[w22,w23,w0,w2,w9],[w35,w0,w1,w24,w8],[w35,w36,w1,w2,w8],[w35,w0,w1,w37,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 28 [13125343507661611558,122073291737606437]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w38,w1,w25,w8,w9],[w0,w1,w25,w8,w33],[w23,w0,w1,w24,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 4) (nx := s15_x_3) (decHints s15_P 8 [477948980743600]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := (s15_d_4_0 ++ s15_d_4_1)
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append s15_l_4_0 s15_l_4_1)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 19 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w39,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w27,w9],[w0,w1,w2,w8,w40],[w11,w26,w1,w8,w9],[w0,w1,w28,w8,w9],[w26,w1,w8,w41,w9],[w26,w0,w1,w8,w12,w9],[w26,w0,w1,w8,w20],[w0,w1,w42,w8,w9],[w7,w0,w1,w8,w12,w9],[w7,w18,w0,w1,w8,w9],[w7,w0,w1,w8,w20],[w0,w1,w2,w41,w9,w33],[w43,w0,w1,w2,w41,w9],[w0,w1,w2,w8,w44],[w45,w0,w1,w2,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 105 [10376336701892215337,2162290780447703522,152583287920918562,2534400819741638688,2459441559622459680,7071180427133784678,3675109009466140203,13223732002]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w46,w0,w1,w2,w8,w9],[w19,w1,w8,w9],[w0,w1,w31,w8,w12,w9],[w18,w0,w1,w31,w8,w9],[w0,w1,w31,w8,w20],[w15,w0,w1,w8,w12,w9],[w15,w0,w1,w8,w20],[w1,w32,w2,w8,w9],[w0,w1,w2,w8,w47],[w0,w48,w1,w2,w9,w33],[w0,w1,w2,w8,w12,w20],[w49,w0,w1,w2,w8,w12],[w0,w1,w24,w8,w12,w9],[w50,w0,w1,w8,w12,w9],[w0,w1,w2,w8,w12,w9],[w0,w1,w2,w8,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 77 [16512365736592353760,11684506916468735667,1302121981494894866,8296512537530280647,4834815621384516491,7976058503713]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w22,w0,w1,w24,w8,w9],[w22,w0,w1,w2,w9,w33],[w43,w22,w0,w1,w2,w9],[w18,w0,w1,w2,w8,w20],[w18,w49,w0,w1,w2,w8],[w50,w18,w0,w1,w8,w9],[w52,w1,w2,w8,w9],[w0,w1,w24,w8,w20],[w50,w0,w1,w8,w20],[w35,w0,w1,w2,w8,w9],[w36,w1,w2,w8,w20],[w52,w1,w2,w8,w20],[w0,w1,w37,w8,w20],[w53,w0,w1,w8,w20],[w0,w1,w2,w54,w8,w20],[w35,w0,w1,w2,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 80 [2571919991644439035,8205852384373234542,12331159537300413108,873209916010179174,811880778628743714,1459466954555544033,766145]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w0,w1,w2,w8,w55,w9],[w0,w1,w2,w8,w20],[w0,w1,w25,w8,w9],[w0,w1,w24,w8,w33],[w0,w1,w56,w8,w9],[w23,w0,w1,w2,w8,w9],[w57,w1,w2,w8,w9],[w0,w1,w58,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 19) (nx := s15_x_4) (decHints s15_P 73 [13837319222924026913,75154991493624084,4950319947251978524,1665794277714772427,2464071302146756625,286279875]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5 : List (List Nat) := ((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ s15_d_5_3))
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append s15_l_5_0 s15_l_5_1) (LevelN_append s15_l_5_2 s15_l_5_3))
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 56 = s15_d_5.length := rfl
def s15_d_6_0 : List (List Nat) := [[w0,w1,w4,w2,w8,w9],[w11,w0,w1,w2,w8,w9],[w26,w0,w1,w8,w9],[w7,w0,w1,w8,w9],[w0,w1,w2,w8,w41,w9],[w45,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 56) (nx := s15_x_5) (decHints s15_P 195 [135703932715409408,146389120814624257,2428602599221559902,2314850393655476498,12889330587344439330,12759585820332437506,11385555058807557651,6130826582442059954,144963109221564449,13380195055022769890,229123045622628890,3458783424767266817,3315699372807827456,76562422581756161,79897390]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w0,w1,w31,w8,w9],[w15,w0,w1,w8,w9],[w0,w48,w1,w2,w8,w9],[w0,w1,w2,w8,w12,w9],[w22,w0,w1,w2,w8,w9],[w18,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 56) (nx := s15_x_5) (decHints s15_P 236 [6641879271017137376,5845110663538699345,2314988828002156565,13912511790665707552,3617238283620208156,17096529711921627922,15885077913946689843,3156093160575776691,15046544083843756835,149516135241617953,1310499255544254976,15336794273112858145,4698116433516704261,7868407804970644243,145242471316116349,1861360078151487298,1459453256115793182,554758979]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w0,w1,w2,w8,w20],[w60,w0,w1,w2,w8,w9],[w49,w0,w1,w2,w8],[w0,w1,w24,w8,w9],[w50,w0,w1,w8,w9],[w0,w1,w2,w8,w9,w33],[w43,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 56) (nx := s15_x_5) (decHints s15_P 226 [11719106525245673954,13918028384084173327,1086798104055966764,508700466135126356,1094674876160086050,9084342236552962856,2576430489148187069,1716711626936226364,3494810907328938014,15047389579299590160,14776591873344344371,11385502322455871761,11193100582339310039,1463067437256688059,72868814872703554,4327716263222776069,16212962035402485763,16232612520059539762,4401]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6 : List (List Nat) := (s15_d_6_0 ++ (s15_d_6_1 ++ s15_d_6_2))
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append s15_l_6_0 (LevelN_append s15_l_6_1 s15_l_6_2))
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 21 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 21) (nx := s15_x_6) (decHints s15_P 48 [16933581878366417040,797202009802081968,1995317499088599947,13964256176637018444,5829]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 15564677810327967744
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2048,4096,16384]
def s16_QM : List Nat := [8,64,256,512,1024,8192]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 63 3 6 64 4161 262143 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 17872807838624577544
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[2,3,1],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[2,3,1],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,11,13,14],[1,2,7,8])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,2048,8192,16384]
def s17_QM : List Nat := [2,4,128,256]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 4 4 16 4369 65535 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 18172174034252367872
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (12297829382473034410,4,[2,4,1,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (17361641481138401520,4,[1,0,3,4],false) := mkSlice (w := 4) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,2,4,1],false) := mkSlice (w := 8) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (6148820867675914240,3,[1,3,2],false) := mkSlice (w := 16) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(6148914691236517205,4,[1,3,2,4],false),(12297829382473034410,4,[2,4,1,3],false),(17361641481138401520,4,[1,0,3,4],false),(18374966859414961920,4,[0,2,4,1],false),(6148820867675914240,3,[1,3,2],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[11,15,20,26,28,29,30],[3,4,9,10,12,13,14,16,18,22,23,24,25])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2048,32768,1048576,67108864,268435456,536870912,1073741824]
def s18_QM : List Nat := [8,16,512,1024,4096,8192,16384,65536,262144,4194304,8388608,16777216,33554432]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 5 5 8191 7 13 8192 (ofL [4504149450301441,262176]) (ofL [1152921504606846975,2147483647]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[5,0,1,2,6,3,4]]
def s18_d_3 : List (List Nat) := [[w15,w0,w48,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 1 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w15,w0,w1,w8,w9],[w0,w48,w1,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 1) (nx := s18_x_3) (decHints s18_P 2 [0]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 2 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 2) (nx := s18_x_4) (decHints s18_P 12 [59734456672545]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 8608199088459380598
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s19_B s9_B s9_L (by decide +kernel)
def s19_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s19_QM : List Nat := [1,8,128,2048]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 8 4 16 286331153 4294967295 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2784]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8607636129915893620
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,16,32,256,512]
def s20_QM : List Nat := [1,2,8,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 5 4 16 69905 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 9186357512620507004
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s21_QM : List Nat := [1,2,128,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 15 10 4 16 73300775185 1099511627775 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [1504]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 18442390011957512192
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,16,20),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,4,3],false) := mkSlice (w := 2) s22_B s8_B s8_L (by decide +kernel)
def s22_Z : List SliceD := [(14757395258967641292,4,[0,2,4,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[11,15,23,25,26],[3,7,9,10,13,14,17,18])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2048,32768,8388608,33554432,67108864]
def s22_QM : List Nat := [8,128,512,1024,8192,16384,131072,262144]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 5 8 256 4311810305 1099511627775 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 6365935209750747224
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [8,16,64]
def s23_QM : List Nat := [1,2,4,32,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 31 3 5 32 1057 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3]]
def s23_d_1 : List (List Nat) := [[w0,w5],[w19,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 2 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w3,w0,w2],[w61,w0,w2],[w0,w2,w31],[w62,w0,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 2) (nx := s23_x_1) (decHints s23_P 2 [16]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 4 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 4) (nx := s23_x_2) (decHints s23_P 4 [12816]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 2105464952641297720
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[3,2,1],false) := mkSlice (w := 1) s24_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_5 : SliceProp true s24_R s24_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[3,2,1],false),(3689348814741910323,3,[0,3,2],false),(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[1,2,0],true),(71777214294589695,4,[1,0,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_5
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,0,1)]),(4,[]),(4,[(0,0,1)]),(5,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,8,10,11,12],[0,1,2,6,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,16,32,256,1024,2048,4096]
def s24_QM : List Nat := [1,2,4,64,128,512,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 8 8 511 7 9 512 18049651735527937 9223372036854775807 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,5,2,7,3,1,8,9,10,12,13,11,14,15,16,17],[18,19,20,21,22,23,24,4,6,25,26,27,28,29,30]]
def s24_d_3 : List (List Nat) := [[w15,w0,w5,w8],[w62,w63,w0,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := rfl
def s24_d_4_0 : List (List Nat) := [[w0,w1,w2,w16,w8],[w0,w1,w2,w64],[w15,w3,w0,w2,w8],[w0,w1,w2,w5,w8],[w61,w0,w65,w2,w8],[w61,w15,w0,w2,w8],[w0,w1,w28,w2,w8],[w0,w1,w42,w2,w8],[w0,w1,w2,w66],[w0,w1,w67,w2,w8],[w0,w1,w2,w68,w8],[w69,w1,w2,w8],[w0,w1,w2,w70],[w0,w65,w1,w8,w71],[w0,w1,w2,w31,w8],[w62,w0,w1,w8,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_0 : LevelN true s24_T 4 s24_d_4_0 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 17 [1450945643150582352,113]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4_1 : List (List Nat) := [[w72,w62,w0,w1,w8],[w73,w1,w2,w8],[w74,w0,w1,w2,w8],[w0,w1,w2,w75,w8],[w63,w0,w1,w2,w8],[w76,w1,w2,w8],[w0,w1,w77,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4_1 : LevelN true s24_T 4 s24_d_4_1 := levelStep_fast (nl := 2) (nx := s24_x_3) (decHints s24_P 11 [21106125550626]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_d_4 : List (List Nat) := (s24_d_4_0 ++ s24_d_4_1)
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := (LevelN_append s24_l_4_0 s24_l_4_1)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 23 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w3,w0,w1,w2,w8],[w61,w0,w1,w2,w8],[w26,w0,w1,w2,w8],[w7,w0,w1,w2,w8],[w78,w0,w1,w2,w8],[w0,w65,w1,w2,w8],[w0,w1,w2,w31,w8],[w62,w0,w1,w2,w8],[w15,w0,w1,w2,w8],[w0,w1,w2,w8,w12],[w22,w0,w1,w2,w8],[w0,w1,w2,w8,w71],[w72,w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 23) (nx := s24_x_4) (decHints s24_P 268 [1234676933780963330,2355945565889626624,191719789006234643,2314851462867657138,1307086370699881248,5929868587991835137,2395915079070721458,3545269231198347312,160074819756570548,149816521797219586,12922288874368348960,1387446901858642874,4620951886721528744,4754451217769382160,1446010900792287234,4922798024781997073,2522019240690782492,13488634038016262956,4401]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 13 = s24_d_5.length := rfl
def s24_d_6 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 13) (nx := s24_x_5) (decHints s24_P 24 [1990749433876711174,1708747815417625387]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 8629028554568398784
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s25_B s4_B s4_L (by decide +kernel)
def s25_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[6,7,9,10,12,14],[1,2,3,4,11,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [64,128,512,1024,4096,16384]
def s25_QM : List Nat := [2,4,8,16,2048,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 6 6 64 1090785345 68719476735 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 6878227484323897204
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,4,5,6,8,11,12,14],[0,3,7,13,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,16,32,64,256,2048,4096,16384]
def s26_QM : List Nat := [1,8,128,8192,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 4 4 31 8 5 32 35468117025 1099511627775 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[2,3,0,5,1,4,6]]
def s26_d_3 : List (List Nat) := [[w73,w2,w8,w12],[w0,w2,w12,w71]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 2 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w0,w2,w8,w12],[w0,w1,w2,w8,w71],[w72,w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 2) (nx := s26_x_3) (decHints s26_P 9 [12887213378]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 3 = s26_d_4.length := rfl
def s26_d_5 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 3) (nx := s26_x_4) (decHints s26_P 14 [7142709369256153568,2]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 3708537667767983964
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (17294086455919964160,3,[4,1,0],true) := mkSlice (w := 12) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s27_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (281470681808895,4,[0,2,1,3],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (6148914691236517205,6,[1,3,4,2],false) := mkSlice (w := 0) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s27_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (47851476196393130,4,[2,1,4],false) := mkSlice (w := 1) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_10 : SliceProp true s27_R s27_T (12249977906276641280,3,[4,1,2],true) := mkSlice (w := 9) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_11 : SliceProp true s27_R s27_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_12 : SliceProp true s27_R s27_T (14757395258967641292,4,[2,3,4,0],true) := mkSlice (w := 2) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(17294086455919964160,3,[4,1,0],true),(4222189076152335,4,[0,1,4],false),(361700864190383365,5,[1,3,4],false),(17361641481138401520,4,[4,3,1,0],true),(723401728380766730,4,[1,4,3],false),(281470681808895,4,[0,2,1,3],false),(56294136361779,3,[0,2,3],false),(6148914691236517205,6,[1,3,4,2],false),(71777214294589695,6,[0,2,1,4],false),(47851476196393130,4,[2,1,4],false),(12249977906276641280,3,[4,1,2],true),(1095216660735,3,[0,2,1],false),(14757395258967641292,4,[2,3,4,0],true)]
set_option maxRecDepth 16384 in
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_12
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(3,0,2),(1,3,1)]),(3,[]),(2,[(0,0,2)]),(4,[]),(5,[]),(2,[(3,0,2)]),(6,[]),(2,[(2,0,2)]),(7,[(1,2,3),(2,4,0)]),(8,[(1,1,3)]),(9,[(1,0,2)]),(8,[]),(7,[]),(10,[]),(2,[(1,0,2),(0,0,2)]),(2,[(2,0,2),(1,3,1)]),(8,[(2,1,3)]),(11,[]),(8,[(2,2,3)]),(12,[]),(2,[(1,0,2)]),(2,[(3,1,2)]),(2,[(1,1,2)]),(7,[(1,1,3),(2,4,2)]),(9,[]),(2,[(1,0,1)]),(2,[(2,0,1)]),(8,[(1,2,3)]),(7,[(2,0,1),(1,4,2)]),(7,[(2,0,1),(3,4,2)]),(8,[(1,2,3),(1,1,3)]),(7,[(2,0,2),(3,4,1)]),(7,[(3,0,2),(3,4,1)]),(7,[(3,1,2),(3,4,0)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,4,6,8,9,10,11,12,14,16,17,18,21,22,24,25,28,29],[0,1,5,7,13,15,19,23,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,16,64,256,512,1024,2048,4096,16384,65536,131072,262144,2097152,4194304,16777216,33554432,268435456,536870912]
def s27_QM : List Nat := [1,2,32,128,8192,32768,524288,8388608,67108864,134217728,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 37 37 4095 19 12 4096 (ofL [281543712968705,281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[9,2,7,0,4,14,15,6,12,20,8,5,22,19,10,13],[23,1,27,28,24,21,25,29,18,3,11,41,16,37,17,50],[111,38,39,43,49,54,70,91,97,115,40,44,48,56,67,76],[109,128,137,42,45,46,51,52,53,59,61,63,71,74,75,85],[86,120,136,189,47,57,58,60,68,69,73,78,82,83,84,88],[90,93,160,181,182,184,186,212,55,62,64,65,66,72,77,79],[80,81,89,99,100,103,104,107,30,113,116,117,121,124,125,127],[135,138,139,140,143,146,154,155,156,157,158,159,161,175,176,178],[179,180,203,87,92,94,95,96,101,102,105,106,108,110,114,118],[123,126,129,130,131,132,133,134,141,142,144,145,147,148,149,150],[151,152,153,162,163,164,165,166,167,168,169,170,171,173,174,177],[183,190,191,192,195,196,199,200,202,204,205,98,112,119,122,172],[185,187,188,193,194,197,198,201,206,207,208,209,210,211,213,214],[215,26,31,32,33,34,35,36,216,217,218]]
def s27_d_3 : List (List Nat) := [[w79,w80,w8,w9],[w81,w80,w1,w9],[w1,w82,w9,w83],[w84,w80,w1,w9],[w85,w80,w58,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 5 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w0,w86,w1,w87,w9],[w0,w88,w2,w12,w9],[w89,w0,w90,w8,w9],[w0,w91,w2,w92,w9],[w93,w0,w91,w8,w94],[w79,w0,w2,w8,w9],[w0,w91,w2,w95,w9],[w93,w49,w0,w8,w94],[w49,w0,w2,w95,w9],[w93,w0,w1,w96,w94],[w0,w91,w2,w8,w97],[w80,w91,w8,w9,w98],[w99,w100,w1,w8,w9],[w99,w0,w8,w9,w98],[w99,w0,w1,w101,w9],[w79,w0,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 5) (nx := s27_x_3) (decHints s27_P 4 [46319283]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w102,w1,w103,w8,w9],[w104,w80,w8,w9,w20],[w80,w1,w105,w9,w94],[w60,w104,w80,w8,w9],[w106,w1,w8,w9,w94],[w100,w1,w103,w8,w9],[w0,w103,w8,w9,w98],[w80,w107,w1,w9,w94],[w49,w80,w8,w9,w98],[w108,w80,w1,w8,w9],[w80,w48,w1,w9,w83],[w80,w1,w109,w8,w9],[w85,w18,w80,w1,w9],[w80,w110,w1,w9,w94],[w104,w80,w1,w111,w9],[w80,w1,w111,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 5) (nx := s27_x_3) (decHints s27_P 9 [913365269222188]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w104,w80,w110,w1,w9],[w1,w8,w82,w9,w94],[w80,w1,w112,w9,w83],[w80,w58,w8,w9,w94],[w80,w113,w8,w9,w94],[w43,w85,w80,w1,w9],[w114,w80,w1,w8,w9],[w80,w1,w115,w8,w9],[w100,w1,w8,w116,w94],[w117,w118,w1,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 5) (nx := s27_x_3) (decHints s27_P 9 [229912008022542275]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := (s27_d_4_0 ++ (s27_d_4_1 ++ s27_d_4_2))
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append s27_l_4_0 (LevelN_append s27_l_4_1 s27_l_4_2))
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 42 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w0,w1,w4,w90,w8,w9],[w0,w1,w119,w8,w9],[w0,w1,w120,w8,w94],[w121,w0,w1,w8,w9,w94],[w121,w0,w1,w8,w94],[w0,w1,w122,w8,w9,w94],[w0,w1,w8,w9,w123],[w0,w1,w124,w8,w9],[w0,w1,w2,w125,w9],[w0,w86,w1,w8,w9,w94],[w0,w86,w1,w8,w9],[w0,w126,w2,w12,w9],[w0,w91,w2,w41,w12,w9],[w49,w0,w2,w41,w12,w9],[w127,w0,w1,w2,w41,w9],[w0,w1,w2,w8,w9,w128]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 62 [8336164122098602308,16299390461217608305,3178987163794518322,16155256494469878091,1347442370]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w60,w129,w0,w2,w8,w9],[w129,w0,w1,w8,w9,w94],[w130,w0,w1,w2,w8,w9],[w131,w0,w1,w2,w8,w20],[w0,w1,w2,w8,w132,w9],[w0,w88,w1,w2,w8,w9],[w131,w49,w0,w1,w2,w8],[w0,w1,w8,w133,w94],[w131,w0,w1,w8,w9,w94],[w131,w0,w1,w8,w94],[w23,w0,w1,w2,w41,w9],[w0,w1,w2,w133,w33],[w0,w1,w8,w134,w9],[w0,w1,w90,w8,w9,w59],[w0,w1,w8,w59,w20,w94],[w60,w135,w0,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 45 [14392828243567875,154019808150696738,126383451080438304]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w0,w1,w136,w8,w9,w59],[w49,w0,w1,w8,w59,w94],[w135,w0,w1,w8,w9,w94],[w0,w1,w2,w137,w9],[w138,w91,w2,w31,w8,w9],[w138,w1,w2,w139,w8,w9],[w93,w138,w1,w2,w8,w9],[w138,w91,w1,w2,w8,w9],[w60,w138,w1,w2,w8,w9],[w138,w1,w8,w9,w94],[w0,w91,w90,w31,w8,w9],[w89,w0,w91,w2,w8,w9],[w0,w91,w31,w8,w9,w94],[w0,w91,w2,w8,w140,w9],[w141,w0,w91,w2,w8,w9],[w0,w91,w2,w8,w9,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 39 [1446183452129042609,1473878513986876177,15044850136624402609,968]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w93,w0,w91,w2,w8,w9],[w49,w0,w31,w8,w9,w94],[w141,w49,w0,w2,w8,w9],[w93,w49,w0,w2,w8,w9],[w93,w0,w1,w8,w9,w94],[w93,w0,w1,w8,w94],[w0,w1,w90,w8,w9],[w142,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w143],[w93,w0,w1,w2,w95,w9],[w0,w1,w2,w95,w9],[w93,w0,w1,w2,w96,w9],[w0,w1,w136,w8,w9],[w0,w1,w2,w144,w9],[w0,w91,w2,w8,w145,w9],[w49,w0,w2,w8,w145,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 53 [15697526136106961089,3513846544961995536,13061308294103306669,3719283063908055245,9589584786013619]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w146,w0,w1,w2,w8,w9],[w0,w91,w2,w8,w147],[w0,w1,w8,w147,w94],[w0,w1,w2,w148,w9],[w74,w0,w91,w2,w8,w9],[w74,w49,w0,w2,w8,w9],[w0,w1,w2,w8,w9,w97],[w127,w0,w1,w8,w9,w94],[w149,w0,w1,w8,w9,w150],[w149,w127,w0,w1,w8,w9],[w0,w1,w2,w55,w9],[w0,w1,w8,w151,w9],[w127,w0,w1,w2,w55,w9],[w0,w1,w152,w8,w9],[w0,w1,w2,w153,w9],[w0,w91,w2,w75,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 36 [17428949524503875077,196346942829694864,599305426650158]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w49,w0,w2,w75,w8,w9],[w154,w0,w1,w2,w8,w9],[w0,w1,w155,w8,w9],[w0,w1,w8,w51,w94],[w0,w1,w2,w156,w71,w9],[w0,w1,w8,w157,w9],[w0,w1,w8,w156,w94],[w22,w0,w91,w2,w71,w9],[w22,w49,w0,w2,w71,w9],[w0,w1,w158,w90,w8,w9],[w0,w91,w2,w159,w8,w9],[w0,w91,w2,w55,w9],[w160,w91,w1,w2,w8,w9],[w161,w91,w1,w90,w8,w9],[w160,w91,w1,w90,w8,w9],[w161,w1,w90,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 51 [1369097796048917265,3684507664757371249,4674931075152112434,4617998515]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w160,w0,w1,w90,w8,w9],[w160,w1,w90,w8,w9],[w162,w0,w1,w2,w8],[w162,w0,w2,w8,w9],[w149,w0,w91,w8,w20],[w100,w91,w1,w2,w8,w9],[w80,w91,w1,w8,w9,w94],[w100,w91,w1,w8,w9,w94],[w99,w0,w1,w8,w9,w94],[w99,w0,w1,w8,w9],[w0,w91,w8,w9,w94,w98],[w0,w1,w103,w8,w9],[w100,w1,w2,w8,w9,w20],[w80,w1,w8,w9,w20,w94],[w100,w1,w8,w9,w20,w94],[w104,w0,w8,w9,w20,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 62 [2576659182954744587,13968499223164078396,13620222608353100569,14108885661564047641,12398728671190175920,704788]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_7 : List (List Nat) := [[w0,w1,w2,w159,w105,w9],[w49,w0,w2,w159,w8,w9],[w149,w0,w1,w8,w55,w9],[w49,w0,w2,w55,w9],[w0,w1,w55,w9,w94],[w149,w0,w1,w55,w9],[w60,w100,w1,w2,w8,w9],[w60,w104,w0,w2,w8,w9],[w60,w80,w1,w8,w9,w94],[w60,w100,w1,w8,w9,w94],[w60,w104,w0,w8,w9,w94],[w60,w149,w0,w1,w8,w33],[w0,w163,w1,w136,w8,w9],[w163,w1,w2,w136,w8,w9],[w163,w1,w136,w8,w9],[w163,w1,w2,w153,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_7 : LevelN true s27_T 5 s27_d_5_7 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 35 [15784469094469941216,15128498059454972891,16297169415860071700,1]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_8 : List (List Nat) := [[w163,w1,w8,w9,w94],[w164,w1,w136,w8,w9],[w164,w1,w2,w153,w9],[w164,w107,w1,w2,w9],[w0,w107,w1,w2,w136,w9],[w0,w1,w136,w153,w9],[w0,w107,w1,w136,w9],[w165,w0,w1,w136,w8,w9],[w0,w166,w1,w153,w9],[w0,w1,w153,w9,w94],[w149,w0,w1,w153,w9],[w49,w100,w1,w2,w8,w9],[w0,w1,w103,w8,w9,w94],[w49,w80,w1,w8,w9,w94],[w49,w100,w1,w8,w9,w94],[w49,w0,w8,w9,w94,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_8 : LevelN true s27_T 5 s27_d_5_8 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 71 [658090767631415823,2454095350462291995,2566683361853715202,1084084703075545346,846944023193120027,16127933084865884669,0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_9 : List (List Nat) := [[w0,w167,w1,w2,w71,w9],[w100,w168,w1,w2,w8,w9],[w104,w100,w1,w2,w8,w9],[w100,w1,w8,w9,w94],[w0,w1,w2,w111,w9],[w104,w0,w1,w8,w9,w94],[w80,w48,w1,w8,w9,w94],[w18,w80,w1,w8,w9,w94],[w80,w168,w1,w8,w9,w94],[w80,w1,w8,w9,w98],[w104,w80,w1,w8,w9,w94],[w104,w80,w1,w8,w9],[w80,w1,w112,w8,w9,w94],[w43,w80,w1,w8,w9,w94],[w80,w1,w8,w9,w83],[w85,w80,w1,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_9 : LevelN true s27_T 5 s27_d_5_9 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 90 [9505748523410568004,215925667141907707,5746542359544018171,4970842871116872500,2232397698153116477,3391485061171620915,17634894589575098610,7634783416190190336,17553677935704881588,2159362]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_10 : List (List Nat) := [[w169,w0,w1,w8,w9,w94],[w0,w1,w170,w8,w9,w94],[w100,w1,w170,w8,w9,w94],[w100,w171,w1,w8,w9,w94],[w100,w1,w8,w9,w172,w94],[w100,w168,w1,w8,w9,w94],[w104,w100,w1,w8,w9,w94],[w173,w1,w8,w9,w94],[w174,w1,w8,w9,w94],[w0,w1,w148,w9,w94],[w104,w0,w1,w111,w9,w94],[w0,w1,w111,w9,w94],[w104,w0,w110,w1,w9,w94],[w175,w1,w8,w9,w94],[w114,w0,w1,w8,w9,w94],[w0,w1,w115,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_10 : LevelN true s27_T 5 s27_d_5_10 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 49 [12906774675936622004,4900220250994515892,15056636628670087172,5122635535566680547,5058803]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_11 : List (List Nat) := [[w118,w1,w176,w8,w9],[w177,w1,w176,w8,w9],[w117,w0,w1,w176,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_11 : LevelN true s27_T 5 s27_d_5_11 := levelStep_fast (nl := 42) (nx := s27_x_4) (decHints s27_P 17 [11173769333486335131,33044292]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_5 : List (List Nat) := (((s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2)) ++ (s27_d_5_3 ++ (s27_d_5_4 ++ s27_d_5_5))) ++ ((s27_d_5_6 ++ (s27_d_5_7 ++ s27_d_5_8)) ++ (s27_d_5_9 ++ (s27_d_5_10 ++ s27_d_5_11))))
set_option maxRecDepth 16384 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2)) (LevelN_append s27_l_5_3 (LevelN_append s27_l_5_4 s27_l_5_5))) (LevelN_append (LevelN_append s27_l_5_6 (LevelN_append s27_l_5_7 s27_l_5_8)) (LevelN_append s27_l_5_9 (LevelN_append s27_l_5_10 s27_l_5_11))))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 179 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w0,w91,w1,w4,w2,w8,w9],[w60,w0,w1,w4,w2,w8,w9],[w0,w1,w120,w2,w8,w9],[w121,w0,w1,w2,w8,w9],[w0,w1,w4,w8,w9,w94],[w0,w1,w178,w8,w9],[w0,w1,w2,w8,w9,w40],[w0,w179,w1,w2,w8,w9],[w11,w0,w1,w8,w9,w94],[w0,w1,w2,w41,w12,w9],[w0,w126,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 290 [2741395512789904443,2480430139952210443,10531599606705435921,3824753616625875810,12804212799924713299,1231655005550858179,8629591998599729168,1697319692758208455,4630618638073737374,6584362730956814220,1783496921332449286,8261290588826697744,4762029261851370022,2689257914330325517,2883290096614907938,1805852193463468544,7162222252708135184,14539118239336150963,13632396511052247860,5837810672746321494,2103184461994681952,503804384]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w129,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w41,w9],[w0,w1,w2,w8,w41,w9,w20],[w60,w0,w1,w2,w8,w41,w9],[w49,w0,w1,w2,w8,w41,w9],[w0,w1,w8,w41,w9,w94],[w0,w1,w2,w41,w9,w33],[w0,w1,w2,w8,w133,w9],[w131,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w9,w59],[w0,w1,w2,w8,w9,w59,w20],[w60,w0,w1,w2,w8,w9,w59],[w49,w0,w1,w2,w8,w9,w59],[w0,w180,w1,w2,w8,w9],[w135,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 301 [15156412733629621590,8848959404808544700,12726277485198775143,217633050327844145,17452102848826116623,1258782557660662960,2559033125200136243,1388290531378019343,3459718253045437233,7079411375301931023,8441525082875307619,2601235612700770850,7287599293493547055,6152448094743438690,3847852284404505350,3710438315541059443,7192723622406058595,433953372826437211,13885918997351136527,5837808609352092523,7124829853423379715,3697811629109421991,13236565979028416037,2702168305]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w0,w1,w8,w9,w59,w94],[w0,w1,w181,w2,w8,w9],[w182,w0,w1,w2,w8,w9],[w0,w1,w183,w8,w9],[w184,w0,w1,w8,w9,w94],[w138,w1,w2,w31,w8,w9],[w138,w1,w2,w8,w9],[w62,w0,w1,w31,w8,w9],[w0,w91,w1,w2,w31,w8,w9],[w0,w91,w2,w31,w8,w9],[w60,w0,w1,w2,w31,w8,w9],[w49,w0,w2,w31,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 259 [847757627489130241,6943246688425414407,3823627700340393563,1307736822022932048,28516942959628548,9728479876285366,2955213494345103073,1308632408936165888,8147332652349260290,17370736800776327456,4760097286535584752,16659783766346121999,3394391729532247570,12919438716983710131,12817263510373523764,1084816770896839888,1962253257970822943,2243339205044531210,17561420656821354739,1270491295577152306,5832163418673188379,1160045358543290]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w0,w1,w31,w8,w9,w94],[w0,w1,w2,w8,w140,w9],[w141,w0,w1,w2,w8,w9],[w0,w1,w2,w139,w31,w8,w9],[w0,w1,w2,w139,w8,w9],[w0,w1,w2,w8,w9,w98],[w93,w0,w1,w2,w31,w8,w9],[w93,w0,w1,w2,w8,w9],[w185,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w145,w9],[w186,w0,w1,w2,w8,w9],[w187,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 301 [7129501804456264673,17600709684107674895,1233991573262638962,13207006320211473547,4085965644987919158,6214041874404095668,12841485628063618321,14642407793197757244,4702234147306911411,1297319414822478907,5923678423445785636,8384405513623511842,4972074338945801984,4281570850808019765,449017889677226767,18317529800839483,4997956802625294161,2241415205265585076,11701253686221549380,10318412793193587239,10043986712480535072,4703045505525043456,13127235565525709633,2162290921482225164,2676084601010921654,30]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w0,w1,w2,w8,w9,w147],[w188,w0,w1,w2,w8,w9],[w0,w1,w2,w189,w8,w9],[w62,w0,w91,w2,w8,w9],[w62,w49,w0,w2,w8,w9],[w62,w0,w1,w8,w9,w94],[w22,w0,w1,w2,w12,w9],[w0,w91,w1,w2,w8,w12,w9],[w0,w91,w2,w8,w12,w9],[w60,w0,w1,w2,w8,w12,w9],[w49,w0,w2,w8,w12,w9],[w74,w0,w1,w2,w8,w9],[w0,w1,w8,w12,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 280 [72340052341974454,1157496575223676961,7350001793230721872,16164827206097649664,15862821525990304357,81718131405627681,1031042874840121601,1360248691214057488,180205824367399168,2144839597983572720,27554893939355140,12323409001700327509,11149030659636971776,4150381558274920953,14525614671141351061,1988653736886475668,1166788636816214889,13309415874443395826,3943099609294786358,11063233807102587267,4837252144065677363,207668]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_5 : List (List Nat) := [[w149,w0,w1,w8,w12,w9],[w190,w0,w1,w2,w12,w9],[w0,w1,w2,w8,w191,w12,w9],[w0,w1,w2,w8,w191,w9],[w0,w1,w2,w8,w9,w150],[w127,w0,w1,w2,w8,w12,w9],[w127,w0,w1,w2,w8,w9],[w192,w0,w1,w2,w8,w9],[w0,w1,w2,w75,w8,w9],[w193,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w51],[w194,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_5 : LevelN true s27_T 6 s27_d_6_5 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 279 [10053031731388944011,16334603314490028331,2476800712818997648,229685665602199675,4228886145621623582,10314388859355555682,3612505184546198033,6715880313217838383,12849778241143062849,10760694928932811521,3819153906161763346,1583326549192129491,2765816493352616543,3369573307989836304,32874729339931422,12985003642782160149,2749274150121059356,154003174033670672,3316468441696576304,4683850197181465861,27151340223660801,4262154211393]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_6 : List (List Nat) := [[w0,w1,w2,w8,w156,w9],[w22,w0,w91,w2,w8,w9],[w22,w49,w0,w2,w8,w9],[w22,w0,w1,w2,w71,w9],[w22,w0,w1,w8,w9,w94],[w149,w22,w0,w1,w8,w9],[w22,w0,w1,w2,w9,w33],[w0,w91,w1,w158,w2,w8,w9],[w60,w0,w91,w2,w8,w9],[w60,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w90,w8,w9],[w0,w91,w1,w90,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_6 : LevelN true s27_T 6 s27_d_6_6 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 276 [360439643304784502,2393929565371040293,2732597909628330785,10380567688103780914,4470143618924958688,23925733270224959,1382980279750136639,7724584517837591345,1635874519555974131,2307548352420020487,2393100798657887,914262271741933571,194412402006240203,759419660927531,14051268221417323307,6873097020538826254,30839120379117750,5837810971459341856,9009399704083504,793811183078956811,186328047060148000,649696071776342194,11808]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_7 : List (List Nat) := [[w0,w1,w2,w90,w8,w9],[w0,w1,w90,w8,w9],[w195,w0,w91,w1,w8,w9],[w0,w1,w2,w8,w196,w9],[w49,w0,w91,w1,w2,w8],[w49,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w20],[w0,w91,w2,w8,w9,w20],[w0,w91,w1,w2,w8,w71,w9],[w0,w91,w1,w2,w8,w9,w94],[w0,w91,w1,w8,w9,w94],[w149,w0,w91,w1,w8,w9],[w60,w0,w1,w2,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_7 : LevelN true s27_T 6 s27_d_6_7 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 296 [522617969714086923,4774733843520293636,805020706054361611,4163009817166082224,3461865145386594963,1202815432141046416,10425846108712506146,10531994421569827106,360298292760945152,7125351217201681429,11700510278117679618,1234791424149840423,2346553687036314405,13858688622754144770,13990167272509678115,3824684221274750243,4542725882392261186,793512070776693782,9234700803115196785,2308629160389650467,13789776527305031458,12691725052827732736,10531617153522774674,409090]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_8 : List (List Nat) := [[w49,w0,w2,w8,w9,w20],[w0,w1,w2,w8,w71,w9,w20],[w0,w1,w2,w8,w9,w20,w94],[w0,w1,w8,w9,w20,w94],[w149,w0,w1,w8,w9,w20],[w53,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w20,w33],[w35,w0,w1,w2,w8,w9],[w60,w0,w197,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w9],[w60,w0,w1,w2,w159,w8,w9],[w0,w1,w2,w159,w8,w9],[w60,w0,w1,w2,w8,w55,w9],[w60,w0,w1,w2,w55,w9],[w0,w1,w2,w8,w55,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_8 : LevelN true s27_T 6 s27_d_6_8 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 255 [3819625336852055778,1563224089612544832,4540034160571715604,17304782647576237818,6561816516680497305,97689502268581296,12205863836089632,5779596142876580704,8525372392701169665,5766067744291292512,820976497090310624,2544835247919399462,306014014809354789,16717405278892816,6031446105701421584,13860584356217886004,12325701477216606977,3492038670009720325,4702072718615710384,6535656180419679987]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_9 : List (List Nat) := [[w0,w1,w2,w55,w9],[w60,w0,w1,w2,w105,w9],[w0,w1,w2,w8,w9,w20],[w60,w49,w0,w1,w2,w8],[w60,w49,w0,w2,w8,w9],[w60,w0,w1,w2,w8,w71,w9],[w60,w0,w1,w2,w8,w9,w94],[w60,w0,w1,w8,w9,w94],[w60,w149,w0,w1,w8,w9],[w60,w0,w1,w2,w8,w9,w33],[w49,w0,w163,w1,w2,w8,w9],[w49,w163,w1,w2,w8,w9],[w163,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_9 : LevelN true s27_T 6 s27_d_6_9 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 271 [3736821331598881216,220025677245693980,3467268613491577003,63880529081907055,481945564559831115,2314857198089428139,4552581998530592802,10377541972264878629,7711294203833091695,882488992992530497,8012046815456378175,4556236564975878151,1418639311997432830,7999151743029022779,12698743759706305525,3842422737339547875,14561534671497171024,10878567091773514929,2862357138710362658,535965877062402482,11560786915116033914,17809950446923088304,11159108278]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_10 : List (List Nat) := [[w49,w164,w1,w2,w8,w9],[w49,w0,w1,w2,w136,w8,w9],[w49,w0,w1,w136,w8,w9],[w0,w1,w2,w136,w8,w9],[w0,w1,w136,w8,w9],[w49,w0,w166,w1,w8,w9],[w49,w0,w1,w2,w153,w9],[w0,w1,w2,w8,w153,w9],[w0,w1,w2,w153,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_10 : LevelN true s27_T 6 s27_d_6_10 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 294 [2383016010804373410,10421943544417447826,3576467813161894432,8004288657450188655,17519594225911439913,2346405239105069575,291155533499605506,5954924413889156122,17602893204646077748,12700198094815574344,1451342369275839233,2383010729882231322,7751295839965818314,2027218112824347170,17519568622843996783,1955223192942092807,7163313385038291088,4702072717511820041,12803774775423017619,12808962167163579150,3602924795004465198,10602077149135319582,2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_11 : List (List Nat) := [[w49,w0,w107,w1,w2,w9],[w49,w0,w1,w2,w8,w71,w9],[w49,w0,w1,w2,w8,w9,w94],[w49,w0,w1,w8,w9,w94],[w149,w49,w0,w1,w8,w9],[w0,w1,w8,w71,w9,w94],[w190,w0,w1,w2,w71,w9],[w0,w1,w2,w8,w9,w83],[w198,w0,w1,w2,w8,w9],[w100,w1,w2,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_11 : LevelN true s27_T 6 s27_d_6_11 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 271 [10585424635077806882,7719759097115050732,8224138206447739499,122511344269603137,1095775536708469015,1234750420390255365,17447657586935670786,672430865259650887,6857472130679775266,2383010729883705518,2462109046937297584,12700212830555611657,13165290840762056982,2248264963351479590,3718659449684046616,3799748578372703595,1946684818484126824,8521571921891670152,4692226518653469282,9170615206648615188,1388291846414013461,1]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_12 : List (List Nat) := [[w100,w1,w2,w8,w9],[w0,w168,w1,w2,w8,w9,w94],[w0,w168,w1,w2,w8,w9],[w104,w0,w1,w2,w8,w9,w94],[w104,w0,w1,w2,w8,w9],[w50,w0,w1,w8,w9,w94],[w85,w0,w1,w2,w8,w9],[w80,w1,w8,w9,w94],[w0,w1,w8,w9,w94,w199],[w100,w0,w1,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_12 : LevelN true s27_T 6 s27_d_6_12 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 243 [6779944324746514919,18176254275784225611,5419150940923224372,12700232391454748851,1165521912156523360,3315494026107572277,7646625631777788481,13046978440783480490,18095764934489378609,12825476699877556475,7053061668502380058,9804391022438256961,9814358785526077480,10349832563691587716,18320542091483607862,9797439455127670596,17530682951221590159,10305372976685769127,556458523980170378,8174369162016162616,8074105201]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_13 : List (List Nat) := [[w100,w1,w8,w9,w94],[w0,w168,w1,w8,w9,w94],[w0,w1,w8,w9,w94,w98],[w188,w0,w1,w8,w9,w94],[w104,w0,w1,w8,w9,w94],[w0,w1,w8,w9,w94,w33],[w190,w0,w1,w8,w9,w94],[w0,w1,w8,w9,w94,w83],[w85,w0,w1,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_13 : LevelN true s27_T 6 s27_d_6_13 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 280 [10337084096881604599,1655142455274319388,5437239263828967231,1081270597604029619,17303131585238849528,17607679262832067505,4604917911272899687,4055574062041163001,17798507554338436187,61065810655903991,301182915355541640,4579948132179212052,8646823332498931871,356469587312621695,617328721248534592,9451692464630435888,9808875315174840344,9477869946880602808,1446862191372809003,9412246159333738260,9706501069785565315,1263330322439812888,9815651714189605000,3782788]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_14 : List (List Nat) := [[w0,w1,w8,w9,w94],[w149,w0,w1,w8,w9,w33],[w149,w190,w0,w1,w8,w9],[w0,w1,w56,w2,w8,w9],[w0,w200,w1,w2,w8,w9],[w0,w1,w2,w8,w201,w9],[w0,w202,w1,w2,w8,w9],[w23,w0,w1,w2,w8,w9],[w203,w0,w1,w2,w8,w9],[w190,w0,w1,w2,w9,w33],[w0,w1,w204,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_14 : LevelN true s27_T 6 s27_d_6_14 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 277 [288793471741984481,3652678443530619679,13337149418847189784,2369659788573407490,11171663252217311787,16335121006348829483,6585022083464571648,5779543568729514502,293332538359812097,3459362927320302417,1735092033678828393,1818683787585844,217058242540671041,14093192879193814574,3473278132357845038,295837104146082096,3763200683408503172,440880111499819412,2451776905575346720,5766103086753980931,0]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_15 : List (List Nat) := [[w0,w167,w1,w2,w8,w9],[w190,w0,w1,w176,w8,w9],[w0,w1,w2,w176,w8,w9],[w0,w1,w176,w8,w9],[w190,w0,w1,w205,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_15 : LevelN true s27_T 6 s27_d_6_15 := levelStep_fast (nl := 179) (nx := s27_x_5) (decHints s27_P 153 [364863187489654390,2450011317534197187,187784156892805151,9475630277378386690,7235512505068585656,2427511233684391780,1247928185258122882,5423523595833527045,17311882823671383199,1851329649894877273,12863265836183786216,12838403003101413602,690]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_d_6 : List (List Nat) := ((((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ s27_d_6_3)) ++ ((s27_d_6_4 ++ s27_d_6_5) ++ (s27_d_6_6 ++ s27_d_6_7))) ++ (((s27_d_6_8 ++ s27_d_6_9) ++ (s27_d_6_10 ++ s27_d_6_11)) ++ ((s27_d_6_12 ++ s27_d_6_13) ++ (s27_d_6_14 ++ s27_d_6_15))))
set_option maxRecDepth 16384 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 s27_l_6_3)) (LevelN_append (LevelN_append s27_l_6_4 s27_l_6_5) (LevelN_append s27_l_6_6 s27_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s27_l_6_8 s27_l_6_9) (LevelN_append s27_l_6_10 s27_l_6_11)) (LevelN_append (LevelN_append s27_l_6_12 s27_l_6_13) (LevelN_append s27_l_6_14 s27_l_6_15))))
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_6 : 182 = s27_d_6.length := by decide +kernel
def s27_d_7_0 : List (List Nat) := [[w0,w1,w4,w2,w8,w9],[w11,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w41,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 163 [13020436274319094758,6778399857213487025,14373093579737757527,13237399891526686591,1788334845381273524,10090039498935586878,4494977701284728944,2163047763403695719,16574574495459300321,1614107694339450390,3979228742381557022,15988286365059784055,17822250903993192733,30917751761]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w0,w1,w2,w8,w9,w59],[w184,w0,w1,w2,w8,w9],[w0,w1,w2,w31,w8,w9],[w62,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 209 [1686165842655867622,12752522111721622302,16276557606497816557,8625721173145092339,515224442108213109,3393199605453106975,11413695027509083665,10410917031194349153,2995475479011598338,18234812524847524065,7724635631649415648,2373888550201651471,4985785164423609361,17600894311064597325,12928464487454224210,5772420521176162614,17316604807601992179,13844031663333568644,1441488469758235,482730760083857868]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w0,w1,w2,w8,w12,w9],[w22,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 303 [6164077189152840587,13221270478405326253,2186694675270252472,5700348740530755103,3545690885714723260,6022149121697689743,11744912654255612405,6972402380206748403,6859269571916269435,418929457851797249,916394670351450719,57274668352746443,3388208173882395395,3482794088441249806,6144586990629994287,12880420693994960421,11597491118049987328,17550266149827969547,6848656659530792789,15157248431159058710,13051152646313899510,6848254231849881344,13429618444155786744,2473585312206811792,13025225617914397337,8193736965857792757,12689742628972332635,563074132031856385,950078531280820063,1950073341859854143,3428348611725210927,17721754398093955085,118428656]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_3 : List (List Nat) := [[w60,w0,w1,w2,w8,w9],[w49,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w71,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_3 : LevelN true s27_T 7 s27_d_7_3 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 212 [17730397110340185952,4269957971773952163,463684894480332033,12967850167652821852,12338663610367850176,5693588902791855824,14118909009527352076,17577737619342867775,770483874587455567,18046670239146995554,18189777984138798774,574809229852831702,17449184176689992209,12728288355112450498,12398174121528041633,15860282384039484162,18176255212856620528,11853250960835279315,6994493609627231311,5568338881756944353,4567769734814843124,6120696532739106046,2253689557674251233,39179433656]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_4 : List (List Nat) := [[w0,w1,w2,w8,w9,w94],[w0,w1,w8,w9,w94],[w149,w0,w1,w8,w9],[w50,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_4 : LevelN true s27_T 7 s27_d_7_4 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 164 [9156206244696965089,1266902587703140853,3818840776404599608,10322800458039686543,16249287987048839414,5008991830957719797,15063447935619794975,9156892269356375321,17883663894882387959,17617805731565009138,10051906342445809559,287699859854560383,3099594949551593295,9163493694997132607,5832833187549016766,9291463624301402352,6021861327819142385,5625559060683186145,176933640207]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_5 : List (List Nat) := [[w0,w1,w2,w8,w9,w33],[w190,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_5 : LevelN true s27_T 7 s27_d_7_5 := levelStep_fast (nl := 182) (nx := s27_x_6) (decHints s27_P 150 [6177588194196552635,3978536351339730348,6079611401171351446,12894661125581280249,13510580209515992515,11471011432509990907,2690269611980439122,4174939274970560438,11482475984833266418,17659170438417410557,12914547588291749313,6462718421010357849,7274810933666764021,6138265124180534613,89506293]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := ((s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2)) ++ (s27_d_7_3 ++ (s27_d_7_4 ++ s27_d_7_5)))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2)) (LevelN_append s27_l_7_3 (LevelN_append s27_l_7_4 s27_l_7_5)))
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 20 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 20) (nx := s27_x_7) (decHints s27_P 42 [7307026718599701190,11316791102755882748,1519051850585799381,3268803379401444797]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 17852541331059046336
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [64,512,1024,8192,32768]
def s28_QM : List Nat := [4,16,2048]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 7 5 3 8 4681 32767 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 1431994873377945536
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s29_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (5787213827046133840,5,[1,3,4],false) := mkSlice (w := 4) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (361700864190383365,4,[1,3,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (71777214294589695,4,[0,2,1,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (4919131752989213764,4,[3,4,2],false) := mkSlice (w := 2) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (47851476196393130,3,[2,1,4],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (12297829382473034410,7,[2,1,3,4],false) := mkSlice (w := 1) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (14757395258967641292,5,[3,0,4,2],false) := mkSlice (w := 2) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (17361376567555522560,3,[1,3,0],true) := mkSlice (w := 20) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (225176545447116,3,[0,3,2],false) := mkSlice (w := 2) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(868082074056920076,4,[0,3,4],false),(1085102592571150095,5,[1,0,3,4],false),(5787213827046133840,5,[1,3,4],false),(281470681808895,5,[0,1,2,3],false),(361700864190383365,4,[1,3,4],false),(2459565876494606882,3,[2,4,3],false),(71777214294589695,4,[0,2,1,4],false),(4919131752989213764,4,[3,4,2],false),(47851476196393130,3,[2,1,4],false),(264913582878960,4,[0,1,3],false),(12297829382473034410,7,[2,1,3,4],false),(14757395258967641292,5,[3,0,4,2],false),(17361376567555522560,3,[1,3,0],true),(3472328296227680304,3,[0,4,3],false),(225176545447116,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(2,2,3),(3,4,0)]),(2,[(2,1,2)]),(2,[(1,0,1)]),(10,[]),(11,[]),(12,[]),(10,[(3,1,3)]),(13,[]),(14,[]),(10,[(2,0,1)]),(10,[(0,1,2),(1,2,3)]),(10,[(2,1,2),(2,4,3)]),(10,[(2,1,2),(1,2,3)]),(10,[(2,2,3),(2,1,2)]),(10,[(1,1,2)]),(10,[(2,1,2),(1,4,3)]),(10,[(2,1,2),(3,4,3)]),(10,[(0,2,3),(1,2,3)]),(2,[(0,1,2)]),(10,[(1,2,3)]),(2,[(1,1,2)]),(10,[(2,2,3)]),(10,[(3,2,3)]),(2,[(3,1,2)]),(10,[(3,1,3),(1,4,2)]),(10,[(2,0,2)]),(10,[(1,2,3),(2,4,1)]),(10,[(2,2,3),(1,4,0)]),(10,[(3,2,3),(3,4,1)]),(10,[(2,1,2)]),(10,[(0,1,2)]),(10,[(2,1,3)]),(10,[(1,1,3)]),(10,[(0,2,3)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[6,7,8,9,10,12,13,14,17,18,19,20,22,23,24,25,28],[1,2,3,4,5,11,15,21,26,27,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [64,128,256,512,1024,4096,8192,16384,131072,262144,524288,1048576,4194304,8388608,16777216,33554432,268435456]
def s29_QM : List Nat := [2,4,8,16,32,2048,32768,2097152,67108864,134217728,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 44 44 8191 17 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,268468228]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[2,3,14,1,9,0,5,13,7,6,15,18,17,16,21,29],[42,31,4,34,20,23,32,47,55,75,56,44,45,8,46,53],[54,22,10,62,27,12,48,49,50,51,52,57,58,59,60,61],[64,65,66,67,68,69,70,77,78,79,80,81,83,111,11,63],[71,72,73,76,82,84,85,86,87,39,74,33,40,41,99,101],[102,106,118,19,24,25,26,28,30,35,36,37,38,88,89,90],[91,92,93,94,95,96,97,98,100,103,104,43,105,107,108,109],[110,112,113,114,115,116,117,119]]
def s29_d_4 : List (List Nat) := [[w0,w206,w48,w2,w9],[w207,w1,w2,w156,w33],[w22,w23,w208,w2,w9],[w209,w210,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 4 = s29_d_4.length := rfl
def s29_d_5_0 : List (List Nat) := [[w0,w48,w2,w8,w70,w9],[w211,w0,w1,w2,w8,w9],[w0,w65,w48,w2,w9,w33],[w43,w0,w65,w48,w2,w9],[w212,w0,w1,w2,w8,w9],[w0,w206,w1,w2,w8,w9],[w0,w1,w2,w213,w9,w33],[w43,w0,w1,w2,w213,w9],[w0,w1,w214,w2,w9,w33],[w15,w0,w48,w2,w9,w33],[w43,w15,w0,w48,w2,w9],[w22,w0,w48,w2,w9,w33],[w0,w48,w1,w215,w9,w33],[w216,w0,w1,w8,w9,w47],[w216,w217,w0,w1,w8,w9],[w216,w0,w48,w1,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 11 [42053790307716149]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_1 : List (List Nat) := [[w216,w0,w1,w8,w9,w33],[w190,w216,w0,w1,w8,w9],[w218,w0,w2,w8,w9],[w210,w48,w1,w2,w9,w33],[w0,w1,w219,w2,w8,w9],[w0,w202,w2,w8,w12,w9],[w0,w1,w2,w8,w220,w9],[w207,w1,w2,w8,w9,w51],[w207,w1,w2,w8,w156,w9],[w22,w207,w1,w2,w9,w33],[w43,w22,w207,w1,w2,w9],[w22,w0,w1,w2,w51,w33],[w190,w0,w1,w2,w8,w51],[w22,w0,w1,w2,w156,w33],[w22,w218,w0,w2,w8,w9],[w43,w22,w0,w1,w2,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 11 [3178558106301347451,8]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5_2 : List (List Nat) := [[w22,w210,w1,w2,w9,w33],[w22,w0,w202,w2,w9,w33],[w22,w23,w0,w2,w9,w33],[w43,w22,w0,w1,w221,w9],[w43,w22,w0,w1,w222,w9],[w210,w1,w2,w112,w8,w33],[w209,w0,w1,w2,w8,w33],[w209,w0,w1,w2,w8],[w210,w202,w1,w2,w8,w9],[w223,w0,w1,w8,w9,w33],[w0,w1,w58,w221,w8,w9],[w0,w113,w1,w222,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 4) (nx := s29_x_4) (decHints s29_P 13 [10843395779779670984,3209156]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_d_5 : List (List Nat) := (s29_d_5_0 ++ (s29_d_5_1 ++ s29_d_5_2))
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append s29_l_5_0 (LevelN_append s29_l_5_1 s29_l_5_2))
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 44 = s29_d_5.length := rfl
def s29_d_6_0 : List (List Nat) := [[w0,w1,w2,w8,w70,w9],[w224,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w225],[w0,w65,w48,w2,w8,w9],[w0,w65,w1,w2,w8,w9,w33],[w43,w0,w65,w1,w2,w8,w9],[w0,w1,w2,w8,w213,w9],[w0,w1,w214,w2,w8,w9],[w0,w1,w2,w8,w9,w226],[w15,w0,w48,w2,w8,w9],[w15,w0,w1,w2,w8,w9,w33],[w43,w15,w0,w1,w2,w8,w9],[w22,w0,w48,w2,w8,w9],[w0,w48,w1,w215,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 293 [13858996980384467651,4234231386939195914,13548184274053651,316434177918112563,4842261307736672007,3682988582638912307,456284484116963464,4194554069130748496,11746404614497778876,16292741107853823153,3675785238476358065,144801764814744796,4121244539929269026,3675220018337980355,2428059274028188419,13050062072230650293,122621921293257809,257183673042126879,7072154595113082563,6225693635638047270,13072069236730647861,159]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w216,w0,w48,w1,w8,w9],[w216,w0,w1,w8,w9],[w0,w48,w1,w2,w8,w9,w47],[w0,w1,w2,w8,w9,w47],[w227,w0,w1,w2,w8,w9],[w217,w0,w48,w1,w2,w8,w9],[w0,w48,w2,w8,w12,w9],[w0,w48,w1,w2,w8,w9,w33],[w0,w48,w1,w2,w9,w33],[w43,w0,w48,w1,w2,w9],[w190,w0,w48,w1,w2,w8,w9],[w0,w1,w2,w8,w12,w9,w33],[w43,w0,w1,w2,w8,w12,w9],[w127,w0,w1,w2,w8,w9],[w22,w207,w1,w2,w8,w9],[w22,w0,w1,w2,w8,w9,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 227 [15424095715338834021,7574594855286170961,10653650119052211835,7361618571679131725,3115108196653494432,536040583464551171,11964669150321730406,2964030005842291130,11362779584717530508,12759506670522577935,1302131357736222896,11032018884182839849,10518241908702432433,15396702881735688813,1369148309095516855,7458999721808444171,9700024443041677416,13048732256397274504,179458289]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w0,w1,w2,w8,w9,w51],[w194,w0,w1,w2,w8,w9],[w22,w0,w1,w2,w8,w156,w9],[w22,w18,w0,w2,w8,w9],[w22,w0,w1,w2,w112,w8,w9],[w22,w0,w1,w2,w8,w9,w33],[w22,w0,w1,w2,w9,w33],[w43,w22,w0,w1,w2,w8,w9],[w43,w22,w0,w1,w2,w9],[w22,w190,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w228],[w18,w0,w1,w2,w8,w9,w33],[w195,w0,w1,w8,w9],[w0,w1,w2,w8,w196,w9],[w229,w0,w1,w2,w8,w9],[w0,w1,w37,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 236 [4195844905792598128,7183824241570127920,12898369118842352560,12332573894198845616,2474027369085597455,15128922347079179362,16944471696645759258,1661635786155208044,15934524297493680673,13344436953602059179,13172676923834282174,2286442891332656090,2812225867258880240,13333754434608505118,11399393911188362768,5900111020279353825,2572230929867464990,3900786291572278019,2175768659354325760,6788580632689132008,19108]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_3 : List (List Nat) := [[w0,w1,w2,w54,w8,w9],[w35,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w55,w9],[w0,w1,w2,w105,w8,w9],[w0,w1,w2,w8,w153,w9],[w0,w1,w2,w153,w9],[w0,w107,w1,w2,w8,w9],[w0,w107,w1,w2,w9],[w0,w1,w2,w8,w9,w230],[w0,w1,w231,w2,w8,w9,w33],[w0,w1,w2,w8,w9,w232],[w72,w0,w1,w2,w8,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 238 [2450806067086651504,225481279508453025,507396171650638384,12947901920299757751,12831343607183184096,797736783154524336,2849494817730104075,4747495565195076702,1576855881800780574,2443326425765372958,2171827055824487198,1289188524311843300,1288625519700599326,217073441678848094,5351194175504126100,4842254866358497392,11758916307901416243,266808078353]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_4 : List (List Nat) := [[w43,w72,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w233,w9],[w234,w0,w1,w2,w8,w9],[w235,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w33],[w210,w1,w2,w8,w9,w33],[w0,w202,w1,w2,w8,w9,w33],[w0,w202,w1,w2,w8,w9],[w23,w0,w1,w2,w8,w9,w33],[w43,w0,w1,w2,w8,w33],[w43,w0,w1,w58,w2,w8,w9],[w43,w0,w113,w1,w2,w8,w9],[w0,w113,w1,w2,w8,w9],[w43,w0,w1,w221,w8,w9],[w43,w0,w1,w222,w8,w9],[w0,w1,w222,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 281 [5932744459019748100,8070749728531297074,77461694817903879,1186418208827330577,820184045095944241,1087929097673019873,1099150211832418553,12250055559262806264,13479069866957341178,7150422113255215641,7113049824889626624,16077717195394018587,1291295760726989357,1987823227740681769,8534491379688455439,1234570139411050592,10416877643766084538,10683827232739925007,17679298803578213613,5302141501675947216,5378590739315700197,11116541142137459171,4]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_5 : List (List Nat) := [[w43,w190,w0,w1,w2,w8],[w0,w167,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 44) (nx := s29_x_5) (decHints s29_P 33 [17800206021247962905,2571751306508176146,2067501695457]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := ((s29_d_6_0 ++ (s29_d_6_1 ++ s29_d_6_2)) ++ (s29_d_6_3 ++ (s29_d_6_4 ++ s29_d_6_5)))
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append s29_l_6_0 (LevelN_append s29_l_6_1 s29_l_6_2)) (LevelN_append s29_l_6_3 (LevelN_append s29_l_6_4 s29_l_6_5)))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 76 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w0,w65,w1,w2,w8,w9],[w15,w0,w1,w2,w8,w9],[w0,w48,w1,w2,w8,w9],[w0,w1,w2,w8,w12,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 76) (nx := s29_x_6) (decHints s29_P 223 [3472363138072997888,3691879884335025203,5928185358451990547,21616141407563266,3736918072932462704,4530642339130064579,3315526761295127264,8505177674324755459,7523377974891545128,432359974746783670,7265380843289129429,2471391169466339212,10744271918530016861,11352897184692130229,16749452652833571298,158222304015105569,12469110635833393714,5155550464707517]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w22,w0,w1,w2,w8,w9],[w18,w0,w1,w2,w8,w9],[w0,w91,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 76) (nx := s29_x_6) (decHints s29_P 246 [6987462053796461320,5791659035547645440,18354122275295732259,9491433227393597824,3437976207386458171,13050114183707151646,10443865119164013393,2530495393161027855,11597351858718580768,15556086903628501538,1205188923188649516,5197865422998148880,135426795140311070,2093911163962200080,7089301617640615697,11410817511808963090,6590367282740180401,1306362055185102256,2531379319663569681,2425769079506740015,9604393773966383]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w60,w0,w1,w2,w8,w9],[w49,w0,w1,w2,w8,w9],[w0,w1,w231,w2,w8,w9],[w72,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 76) (nx := s29_x_6) (decHints s29_P 209 [303167312606202632,13742280098999317764,6073247207348400880,2748924364297693288,1244141749432033809,1165151059631583658,3395172128793892273,1232631299905262328,1289175382479789611,3691228141255450718,312228201478960434,16146306001448148483,504408188196741169,2162577963511656455,3485751009686516499,2162640428746490341,1159676404]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_3 : List (List Nat) := [[w0,w1,w24,w2,w8,w9],[w149,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w9],[w0,w1,w2,w8,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_3 : LevelN true s29_T 7 s29_d_7_3 := levelStep_fast (nl := 76) (nx := s29_x_6) (decHints s29_P 212 [1301850219029230816,1161385429656862997,5624766210176389392,8101975858757053955,3688465975623234304,4692279159853167412,284083099360485396,1159413098107112203,1230014991171361943,16216297925025808146,16243144727602475268,16479870486476579313,5404951792184937234,6648646159383069879,12257408394107649389,2684122986708939761,304578195349259039,3319733061132813370,2160314]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_4 : List (List Nat) := [[w43,w0,w1,w2,w8,w9],[w190,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_4 : LevelN true s29_T 7 s29_d_7_4 := levelStep_fast (nl := 76) (nx := s29_x_6) (decHints s29_P 128 [7203728634666248969,666325591052776082,18019213542460203072,13166672926175087392,15698216569475084694,5267700392917007320,17375162313656583455,1301839458644005233,12759559830463332113,1291321311498014996,16216073509373338654,1588984880705]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := ((s29_d_7_0 ++ s29_d_7_1) ++ (s29_d_7_2 ++ (s29_d_7_3 ++ s29_d_7_4)))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append (LevelN_append s29_l_7_0 s29_l_7_1) (LevelN_append s29_l_7_2 (LevelN_append s29_l_7_3 s29_l_7_4)))
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 18 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 18) (nx := s29_x_7) (decHints s29_P 26 [14685310129679683047,12743785913433116108,1358802323508495]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 9182979761359585136
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s30_B s6_B s6_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s30_QM : List Nat := [1,128]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 3 7 2 4 5461 16383 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_3 : List (List Nat) := [[w0,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 1114428100994088564
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757170082422194176,3,[3,2,0],true) := mkSlice (w := 18) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s31_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (93823560602965,4,[3,1,2],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (3674993371882992384,4,[2,4,0],false) := mkSlice (w := 8) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s31_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_5 : SliceProp true s31_R s31_T (280375465148160,4,[1,2,0],false) := mkSlice (w := 8) s31_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_6 : SliceProp true s31_R s31_T (16557098929935,3,[0,3,1],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_7 : SliceProp true s31_R s31_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_8 : SliceProp true s31_R s31_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s31_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_9 : SliceProp true s31_R s31_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s31_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_10 : SliceProp true s31_R s31_T (17361641481138401520,4,[0,4,3,1],true) := mkSlice (w := 4) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_11 : SliceProp true s31_R s31_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s31_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_12 : SliceProp true s31_R s31_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s31_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_13 : SliceProp true s31_R s31_T (225176545447116,3,[3,2,0],true) := mkSlice (w := 2) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_14 : SliceProp true s31_R s31_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s31_B s6_B s6_L (by decide +kernel)
def s31_Z : List SliceD := [(14757170082422194176,3,[3,2,0],true),(2459565876494606882,5,[2,3,4],false),(93823560602965,4,[3,1,2],false),(3674993371882992384,4,[2,4,0],false),(3689348814741910323,6,[3,0,2,4],false),(280375465148160,4,[1,2,0],false),(16557098929935,3,[0,3,1],false),(4222189076152335,3,[0,1,4],false),(1085102592571150095,5,[0,1,3,4],false),(1229782938247303441,4,[3,2,4],false),(17361641481138401520,4,[0,4,3,1],true),(71777214294589695,4,[0,1,2,4],false),(187647121205930,3,[1,2,3],false),(225176545447116,3,[3,2,0],true),(1095216660735,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_14
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(0,0,1)]),(3,[]),(2,[]),(1,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[(1,1,3)]),(4,[(0,2,3),(1,2,3)]),(4,[(2,2,3),(3,4,0)]),(4,[(3,2,3),(3,4,0)]),(9,[]),(1,[(0,0,1)]),(10,[]),(11,[]),(2,[(0,0,2)]),(8,[(2,0,2)]),(1,[(3,0,2)]),(12,[]),(8,[]),(4,[(3,2,3)]),(13,[]),(1,[(3,0,1)]),(4,[(0,2,3)]),(1,[(0,0,2)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(14,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[2,4,5,6,9,10,11,12,13,16,17,18,20,21,22,24,25,26,27],[0,1,3,7,8,14,15,19,23,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,16,32,64,512,1024,2048,4096,8192,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728]
def s31_QM : List Nat := [1,2,8,128,256,16384,32768,524288,8388608,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 35 35 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[3,4,5,0,6,7,8,22,16,10,15,17,14,1,23,25],[43,38,44,47,35,45,28,39,41,51,36,37,42,9,46,48],[24,52,62,40,18,49,50,53,57,61,63,29,12,54,26,55],[56,58,59,60,65,66,67,76,2,64,68,69,70,72,73,75],[77,82,83,84,104,11,20,21,71,74,78,79,80,81,85,86],[87,91,92,95,97,105,106,109,110,114,33,34,13,19,27,88],[89,90,93,94,96,98,99,100,101,102,30,103,107,31,108,111],[112,113,32,115,116,117,118,119,120,121,122,123]]
def s31_d_4 : List (List Nat) := [[w73,w37,w2,w8,w20],[w53,w73,w2,w8,w20],[w73,w2,w54,w20],[w53,w0,w2,w8,w236],[w237,w2,w54,w12,w20],[w238,w0,w2,w54,w20],[w53,w164,w2,w8,w20],[w0,w1,w239,w8,w94],[w240,w104,w0,w8,w20],[w240,w0,w241,w8,w20],[w240,w242,w2,w8,w20],[w0,w1,w239,w8,w98],[w240,w0,w1,w54,w98],[w243,w0,w1,w8,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 7 [15246329500339]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
def s31_x_4 := toC16 s31_d_4
theorem s31_n_4 : 14 = s31_d_4.length := rfl
def s31_d_5_0 : List (List Nat) := [[w0,w1,w231,w8,w9,w98],[w93,w0,w1,w231,w8,w9],[w93,w240,w0,w1,w8,w9],[w240,w0,w1,w8,w9,w226],[w73,w2,w8,w20],[w0,w37,w2,w8,w12,w20],[w53,w0,w2,w8,w12,w20],[w0,w2,w54,w12,w20],[w0,w2,w8,w236,w20],[w164,w2,w8,w20],[w53,w49,w0,w2,w8,w20],[w244,w0,w1,w2,w8,w9],[w0,w1,w231,w8,w20,w94],[w0,w1,w2,w239,w8,w9],[w240,w0,w1,w8,w20,w94],[w149,w240,w0,w1,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_0 : LevelN true s31_T 5 s31_d_5_0 := levelStep_fast (nl := 14) (nx := s31_x_4) (decHints s31_P 68 [4157350304072737249,7780876217343545267,2462909270313771,2172389914313143089,4673420529102971365,554723064298979430]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_1 : List (List Nat) := [[w104,w0,w2,w8,w20],[w0,w1,w2,w245,w8,w20],[w0,w241,w2,w8,w20],[w0,w1,w2,w246,w8,w20],[w53,w0,w1,w2,w112,w8],[w43,w53,w0,w1,w2,w8],[w0,w1,w2,w8,w247,w20],[w0,w2,w248,w8,w20],[w244,w0,w1,w2,w8,w20],[w0,w1,w231,w8,w20,w98],[w240,w0,w249,w2,w8,w20],[w0,w249,w2,w8,w20],[w250,w0,w1,w2,w8,w20],[w0,w1,w2,w239,w8,w20],[w240,w0,w1,w8,w20,w98],[w251,w240,w0,w1,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_1 : LevelN true s31_T 5 s31_d_5_1 := levelStep_fast (nl := 14) (nx := s31_x_4) (decHints s31_P 69 [1311492402623615795,302646868813295939,12342502031100227947,4913744072730161457,2173415322303491]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_2 : List (List Nat) := [[w240,w0,w1,w2,w54,w20],[w243,w0,w1,w2,w8,w20],[w0,w1,w37,w8,w98],[w0,w1,w2,w54,w8,w98],[w0,w1,w2,w252,w8,w20],[w0,w1,w2,w253,w8,w20],[w0,w1,w2,w253,w20],[w0,w1,w254,w2,w8,w20],[w53,w0,w1,w2,w54,w8],[w255,w53,w0,w1,w2,w8],[w237,w1,w2,w54,w8,w20],[w0,w2,w54,w8,w236,w20],[w0,w1,w2,w8,w256,w20],[w0,w1,w2,w257,w8,w20],[w240,w242,w1,w2,w8,w9],[w240,w104,w0,w1,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_2 : LevelN true s31_T 5 s31_d_5_2 := levelStep_fast (nl := 14) (nx := s31_x_4) (decHints s31_P 52 [11597677302787574579,3760831939730524467,4121692867117830979,1350150462232335092,96120836]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5_3 : List (List Nat) := [[w240,w0,w1,w241,w8,w9],[w0,w2,w8,w236,w94],[w258,w0,w2,w8,w236,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_5_3 : LevelN true s31_T 5 s31_d_5_3 := levelStep_fast (nl := 14) (nx := s31_x_4) (decHints s31_P 14 [220732457659618683]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
def s31_d_5 : List (List Nat) := ((s31_d_5_0 ++ s31_d_5_1) ++ (s31_d_5_2 ++ s31_d_5_3))
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := (LevelN_append (LevelN_append s31_l_5_0 s31_l_5_1) (LevelN_append s31_l_5_2 s31_l_5_3))
def s31_x_5 := toC16 s31_d_5
theorem s31_n_5 : 51 = s31_d_5.length := rfl
def s31_d_6_0 : List (List Nat) := [[w259,w0,w1,w2,w8,w9],[w0,w1,w2,w260,w8,w9],[w0,w1,w2,w261,w8,w9],[w262,w0,w1,w231,w2,w9],[w72,w262,w0,w1,w2,w9],[w0,w1,w2,w68,w8,w9],[w78,w0,w1,w231,w2,w9],[w0,w1,w2,w263,w8,w9],[w0,w1,w2,w264,w8,w9],[w0,w1,w2,w265,w8,w9],[w266,w0,w1,w231,w2,w8,w9],[w266,w240,w0,w1,w2,w8,w9],[w0,w1,w231,w31,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_0 : LevelN true s31_T 6 s31_d_6_0 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 293 [3535642376552059425,1878307125694501139,1888191394097467810,1274821270991020064,1232636321273610753,3680012650878077825,3245806243684353,13847614478585301922,1230011048473002530,1153065404269068818,17338879666586394753,6470029730589444130,3761670213692898821,3685352218322604315,3754611349306546962,2456713644481780532,1346894121182243601,3509859395002647361,5847427202168136195,4658869501310517491,70820643576088068]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_1 : List (List Nat) := [[w240,w0,w1,w31,w8,w9],[w0,w1,w2,w267,w31,w8,w9],[w0,w1,w2,w267,w8,w9],[w268,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w98],[w93,w0,w1,w2,w8,w9],[w6,w1,w2,w8,w9],[w0,w1,w214,w2,w8,w9],[w0,w1,w2,w8,w9,w226],[w240,w15,w0,w1,w8,w9],[w73,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_1 : LevelN true s31_T 6 s31_d_6_1 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 223 [9225342860981977220,1369239429537628160,4468701171808932514,2464314739928859652,2531304595216400433,807766367318684131,4914609448207724592,2896042923329847345,1686435204202422622,16158988108370743603,1180049974314139714,3762312612789039666,451486081737963028,1288592953140344651,3220511481788490270,32990500610078]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_2 : List (List Nat) := [[w0,w2,w8,w12,w20],[w74,w0,w1,w2,w8,w9],[w255,w0,w1,w2,w8,w9],[w49,w0,w2,w8,w20],[w0,w1,w231,w2,w8,w9,w20],[w240,w0,w1,w2,w8,w9,w20],[w0,w1,w24,w2,w8,w20],[w0,w1,w2,w8,w20,w94],[w149,w0,w1,w2,w8,w20],[w50,w0,w1,w2,w8,w20],[w0,w1,w37,w2,w8,w9,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_2 : LevelN true s31_T 6 s31_d_6_2 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 256 [3714447176341587938,2163331871633851611,3532018377583497761,4048790087963762707,8872441048143814710,6476814260579275539,4832928673003955456,7618273335350211349,13595334572560822595,5999711773950741368,3573952740676808981,16947963714203755297,7796508392229874827,3752100142631829552,16375879906699197635,4121845424412890177,15082556471746236961,1459559175915131155,123707]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_3 : List (List Nat) := [[w53,w0,w1,w2,w8,w9,w20],[w53,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w20],[w43,w0,w1,w2,w8,w20],[w0,w1,w2,w54,w8,w9,w20],[w0,w1,w2,w54,w8,w9],[w0,w1,w231,w2,w8,w20],[w240,w0,w1,w2,w8,w20],[w0,w1,w37,w2,w8,w20],[w0,w1,w2,w8,w20,w98]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_3 : LevelN true s31_T 6 s31_d_6_3 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 280 [3752097853270791233,10683729158888502083,420193296043979569,5021799602245997073,3807161943304822848,3765014800017535712,849105911821621,4635122186083065139,1202780723703119876,9693538619587035826,2162928487891124400,4657315274945568771,10416831702021467536,4693341857470512435,4593829967846424812,11313052515509669587,3756320066926329261,14990569348891685684,2394711242942528415,4151630472469525283,941024788505374735,13059]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_4 : List (List Nat) := [[w251,w0,w1,w2,w8,w20],[w53,w0,w1,w2,w8,w20],[w0,w1,w2,w54,w8,w20],[w255,w0,w1,w2,w8,w20],[w164,w1,w2,w8,w9],[w0,w1,w2,w136,w8,w9],[w49,w0,w1,w2,w8,w94],[w149,w49,w0,w1,w2,w8],[w49,w164,w1,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_4 : LevelN true s31_T 6 s31_d_6_4 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 250 [4124385976958198323,3518211873976811523,1306388261032374483,13375144440242586420,4155480209446121715,1309176585463795513,6625059210254202127,142232824638866436,3315565154770161609,4121109446565962499,2305909886954779104,16509676929144971550,4841952414457213713,5863987247440442179,7125628385300321536,3554804879411196755,1388010362664846085,2386385892607741955,6778447485721580411,1988066]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_5 : List (List Nat) := [[w49,w0,w1,w2,w136,w8],[w49,w0,w166,w1,w2,w8],[w49,w0,w1,w231,w2,w8],[w240,w49,w0,w1,w2,w8],[w269,w1,w2,w8,w9],[w0,w1,w2,w248,w8,w9],[w240,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w230],[w0,w1,w231,w8,w9,w94],[w0,w1,w2,w8,w232]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_5 : LevelN true s31_T 6 s31_d_6_5 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 249 [2400807154483966225,5766108576325317409,3756319931362271505,5981595263650050883,729971431006295379,1393079162321634308,5788621269368848674,12007079146413907973,8536028911410199067,7867788755982296801,2454992879290957824,2162065441537916993,3761687814737297414,7364233136580866101,5864062088994403740,2163547933258350622,2163191615515022133]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_6 : List (List Nat) := [[w0,w1,w2,w8,w270],[w240,w271,w0,w1,w2,w8,w9],[w240,w0,w1,w249,w2,w8,w9],[w0,w1,w249,w2,w8,w9],[w0,w1,w2,w8,w9,w272],[w273,w0,w1,w2,w8,w9],[w240,w0,w1,w8,w9,w94],[w149,w240,w0,w1,w8,w9],[w0,w1,w2,w25,w8,w9],[w104,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w94],[w43,w0,w1,w2,w8,w94],[w0,w1,w2,w245,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_6 : LevelN true s31_T 6 s31_d_6_6 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 273 [1143947367475450336,4830608340388158992,2391696179613446687,4613870876934284067,3616976738854372352,3482215104331858755,3834028052516582192,6539244255783769630,1104918270153416952,1375212043880562807,4847581716940022322,2458459914112075027,3508307696358199602,4518014481221235524,9291261465583816547,1382909999844842545,3675781932210073606,2405245599973847381,7282338562287289611,855846963]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_7 : List (List Nat) := [[w0,w1,w241,w2,w8,w9],[w0,w1,w2,w246,w8,w9],[w0,w1,w2,w8,w9,w94],[w0,w1,w56,w2,w8,w9],[w274,w1,w2,w8,w9],[w0,w1,w2,w8,w236,w9],[w0,w2,w8,w236,w9],[w0,w1,w2,w8,w247,w9],[w203,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_7 : LevelN true s31_T 6 s31_d_6_7 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 265 [4698323356602278689,1113587452204813108,2104364149115066167,3473215764528452309,6139589586250183427,3545180652505740081,4692246357932712737,1383805972149257139,5959998552571515667,6778450775643329835,3665983079985513264,87876685244248832,12965459437421572,3703366617331217169,1166521447698600735,2387189301964178176,217613233913869364,1432215067732017968,859701555]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
def s31_d_6_8 : List (List Nat) := [[w0,w1,w2,w176,w8,w9],[w0,w1,w176,w8,w9],[w0,w1,w205,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_6_8 : LevelN true s31_T 6 s31_d_6_8 := levelStep_fast (nl := 51) (nx := s31_x_5) (decHints s31_P 46 [1648388115294921441,135457638670524446,9079785718133416222,16213237942559048161,7681]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_d_6 : List (List Nat) := (((s31_d_6_0 ++ s31_d_6_1) ++ (s31_d_6_2 ++ s31_d_6_3)) ++ ((s31_d_6_4 ++ s31_d_6_5) ++ (s31_d_6_6 ++ (s31_d_6_7 ++ s31_d_6_8))))
set_option maxRecDepth 16384 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := (LevelN_append (LevelN_append (LevelN_append s31_l_6_0 s31_l_6_1) (LevelN_append s31_l_6_2 s31_l_6_3)) (LevelN_append (LevelN_append s31_l_6_4 s31_l_6_5) (LevelN_append s31_l_6_6 (LevelN_append s31_l_6_7 s31_l_6_8))))
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 89 = s31_d_6.length := by decide +kernel
def s31_d_7_0 : List (List Nat) := [[w26,w0,w1,w2,w8,w9],[w7,w0,w1,w2,w8,w9],[w262,w0,w1,w2,w8,w9],[w78,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_0 : LevelN true s31_T 7 s31_d_7_0 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 150 [76880207430296082,8062030344932143361,3324819887189616480,6782334181714240036,8678471537849930978,1230659330903268888,856350311134073100,1206032343009079266,18826122097594414,4503746310572224,14853274130334605840,32993420643760]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_1 : List (List Nat) := [[w275,w0,w1,w2,w8,w9],[w266,w0,w1,w2,w8,w9],[w0,w1,w2,w31,w8,w9],[w15,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_1 : LevelN true s31_T 7 s31_d_7_1 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 164 [1232879176363811346,1161896066421952881,16303630047608987106,3463610135479391042,143588668553198352,16434533423705249195,12558081350483246625,13595385648654583991,1426575393450308064,16461832185320583260,8312854590212933425,7702409100770010131,851448122077191]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_2 : List (List Nat) := [[w0,w1,w2,w8,w12,w9],[w18,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w20],[w0,w1,w2,w8,w20]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_2 : LevelN true s31_T 7 s31_d_7_2 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 160 [568753342499398116,8277649408976502852,1360162151470781152,31595866280185856,1062849581923962544,16171934016925212224,18312799248435196753,13926392389793211398,15113300605073805327,15055832017687478527,18306851220519657713,16303679638067150912,17297437500880272969,1090417700280143696,462598]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_3 : List (List Nat) := [[w49,w0,w1,w2,w8,w9],[w49,w0,w1,w2,w8],[w0,w1,w231,w2,w8,w9],[w0,w1,w2,w8,w71,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_3 : LevelN true s31_T 7 s31_d_7_3 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 198 [2238627752447186658,2658338869366690099,1513302127913067742,5980813381214674737,5976637088759734784,16455627352936899313,11628481185432232437,13148930257378701938,8360277011355141808,16174124693943748655,17829751345482883010,31548796407518593,16163513030376052592,5908724915200559218,16174361677234888734,5764631575359685107,0]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_4 : List (List Nat) := [[w72,w0,w1,w2,w8,w9],[w240,w0,w1,w2,w8,w9],[w0,w1,w24,w2,w8,w9],[w0,w1,w2,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_4 : LevelN true s31_T 7 s31_d_7_4 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 239 [18823914215972864,805882514826939911,136548403552679454,5411107945771893246,16356281374076773554,17505869395178819256,8091643624662466623,4344659380431796299,1147624116757776389,17892924466849248517,1319009678087288737,6995235083840786961,1670300897540137943,1662361599007002641,2589940739944952702,13490011597469455153,3755777433231768499,6165980067831966772,4332249635888407032,6417400994986054131,30512]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_5 : List (List Nat) := [[w149,w0,w1,w2,w8,w9],[w50,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w9],[w0,w1,w2,w8,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_5 : LevelN true s31_T 7 s31_d_7_5 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 233 [8310253206804571923,3908966354504454467,1519427285314298359,5984493164272228159,17822281194733818675,2441288623022346673,1243294230516928801,143575396855651871,5841728441641483142,1157708034692276510,5094308240822862,17412025843141313249,148358066297979059,1247502669262877409,4467871194681318431,86432475679683057,288235658995040769,59658265852850494,351745]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7_6 : List (List Nat) := [[w43,w0,w1,w2,w8,w9],[w190,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_7_6 : LevelN true s31_T 7 s31_d_7_6 := levelStep_fast (nl := 89) (nx := s31_x_6) (decHints s31_P 109 [1063785471620097299,16145709611351365428,5764892232170668849,220450845226963761,1247845775938946387,16158933193167213024,17806686743751155778,1288062555550572548,5594444280619038]) s31_cfg s31_l_6 s31_n_6 rfl (by decide +kernel)
def s31_d_7 : List (List Nat) := ((s31_d_7_0 ++ (s31_d_7_1 ++ s31_d_7_2)) ++ ((s31_d_7_3 ++ s31_d_7_4) ++ (s31_d_7_5 ++ s31_d_7_6)))
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := (LevelN_append (LevelN_append s31_l_7_0 (LevelN_append s31_l_7_1 s31_l_7_2)) (LevelN_append (LevelN_append s31_l_7_3 s31_l_7_4) (LevelN_append s31_l_7_5 s31_l_7_6)))
def s31_x_7 := toC16 s31_d_7
theorem s31_n_7 : 26 = s31_d_7.length := rfl
def s31_d_8 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_8 : LevelN true s31_T 8 s31_d_8 := levelStep_fast (nl := 26) (nx := s31_x_7) (decHints s31_P 42 [2788304518295274020,5022670604485575371,13595325536146207867,7916304831072726251,36221]) s31_cfg s31_l_7 s31_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 9 := lowSearch s31_B s31_l_8 (by decide +kernel)

def s32_T : Nat := 9187200838039207548
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s32_B s13_B s13_L (by decide +kernel)
def s32_Z : List SliceD := [(18374966859414961920,6,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[2,3,4,5,6,9,10,12,16,17,19,21,22,24],[0,1,7,8,23])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,16,32,64,512,1024,4096,65536,131072,524288,2097152,4194304,16777216]
def s32_QM : List Nat := [1,2,128,256,8388608]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 31 14 5 32 (ofL [37191016277640225,33]) (ofL [1152921504606846975,1023]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_6 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [143328]) s32_cfg (LevelN_nil true s32_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 7 := lowSearch s32_B s32_l_6 (by decide +kernel)

def s33_T : Nat := 1972394461914683984
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,24,26),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (14757395258967641292,7,[3,0,2,4],false) := mkSlice (w := 2) s33_B s24_B s24_L (by decide +kernel)
def s33_Z : List SliceD := [(14757395258967641292,7,[3,0,2,4],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[4,6,9,14,16,17,18,22,24,27,28],[0,1,2,5,8,26,30,31])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,64,512,16384,65536,131072,262144,4194304,16777216,134217728,268435456]
def s33_QM : List Nat := [1,2,4,32,256,67108864,1073741824,2147483648]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 11 8 256 (ofL [72340172838076673,1052688]) (ofL [1152921504606846975,268435455]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_7 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [118752]) s33_cfg (LevelN_nil true s33_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 6338640280261451712
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (723401728380766730,3,[1,4,3],false) := mkSlice (w := 1) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (14757395258967641292,6,[0,4,3,2],false) := mkSlice (w := 2) s34_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (3472328296227680304,3,[0,3,4],false) := mkSlice (w := 4) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (18446462603027742720,4,[2,3,1,0],true) := mkSlice (w := 16) s34_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (187647121205930,4,[2,1,3],false) := mkSlice (w := 1) s34_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (12297641735351828480,3,[2,3,1],true) := mkSlice (w := 17) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s34_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s34_B s0_B s0_L (by decide +kernel)
def s34_Z : List SliceD := [(225176545447116,4,[0,2,3],false),(723401728380766730,3,[1,4,3],false),(14757395258967641292,6,[0,4,3,2],false),(3472328296227680304,3,[0,3,4],false),(18446462603027742720,4,[2,3,1,0],true),(187647121205930,4,[2,1,3],false),(12297641735351828480,3,[2,3,1],true),(264913582878960,3,[0,3,1],false),(281470681808895,5,[0,2,1,3],false),(868082074056920076,3,[0,4,3],false),(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,7,[1,2,3,4],false),(47851476196393130,3,[1,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,1,3)]),(4,[]),(5,[(0,0,1)]),(6,[]),(7,[]),(8,[(0,0,3)]),(8,[]),(9,[]),(2,[(2,2,3)]),(10,[]),(2,[(1,1,3),(0,4,0)]),(11,[]),(5,[]),(2,[(1,1,2),(0,4,0)]),(11,[(2,2,3),(2,1,2)]),(11,[(3,1,2),(2,1,2)]),(11,[(2,1,2),(1,2,3)]),(12,[]),(11,[(1,1,3),(2,4,2)]),(11,[(1,2,3),(0,1,2)]),(11,[(0,1,2),(3,4,0)]),(11,[(0,0,1),(1,4,2)]),(2,[(1,2,3)]),(11,[(3,1,2)]),(11,[(1,1,3),(0,4,0)]),(11,[(0,0,1),(1,4,3)]),(11,[(0,0,1),(0,1,2)]),(11,[(2,0,1),(0,1,2)]),(11,[(0,0,1),(3,1,2)]),(11,[(2,0,1),(0,4,2)]),(11,[(2,0,1),(1,4,2)]),(11,[(2,0,1),(2,4,2)]),(11,[(2,0,2),(2,0,1)]),(11,[(2,0,3),(2,0,1)]),(11,[(2,0,1),(3,1,2)]),(11,[(0,0,2),(1,4,1)]),(11,[(2,2,3),(3,4,0)]),(11,[(2,0,2),(1,4,1)]),(11,[(2,0,2),(0,0,3)]),(11,[(2,0,2)]),(11,[(1,2,3),(0,0,3)]),(11,[(0,1,2)]),(11,[(0,1,2),(1,4,3)]),(11,[(1,1,2),(0,4,0)]),(11,[(1,1,2)]),(11,[(1,1,2),(3,1,2)]),(11,[(2,1,2)]),(11,[(3,2,3)]),(11,[(3,1,2),(3,4,0)]),(11,[(3,1,2),(2,4,3)]),(11,[(1,1,3)]),(11,[(1,1,3),(2,4,0)]),(11,[(3,2,3),(1,1,3)]),(11,[(2,1,3),(1,4,2)]),(11,[(1,2,3),(3,1,3)]),(11,[(1,2,3)]),(11,[(1,2,3),(0,4,0)]),(11,[(1,2,3),(2,4,1)]),(11,[(2,2,3),(1,4,1)]),(11,[(3,2,3),(1,4,1)]),(11,[(0,0,1)]),(11,[(2,0,1)]),(11,[(0,0,2)]),(11,[(2,0,3)]),(11,[(2,1,3)]),(11,[(2,2,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[6,7,8,9,10,11,12,14,16,17,18,20,21,22,23,25,26,28,30],[0,1,2,3,4,5,13,15,19,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [64,128,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,8388608,33554432,67108864,268435456,1073741824]
def s34_QM : List Nat := [1,2,4,8,16,32,8192,32768,524288,134217728,536870912,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 70 70 4095 19 12 4096 (ofL [281543712968705,281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[3,13,10,2,1,5,8,15,0,11,21,7,16,27,6,12],[23,9,45,48,59,18,22,4,26,43,20,28,50,51,70,71],[73,77,74,17,46,54,76,99,101,106,116,68,69,72,75,81],[89,91,105,115,125,32,40,64,78,82,84,86,87,88,92,94],[96,98,107,109,130,24,25,33,136,149,155,156,65,80,90,95],[97,100,104,108,113,114,117,118,120,133,30,151,194,206,216,221],[14,79,83,85,102,111,112,119,122,123,124,126,127,129,29,135],[141,152,157,167,170,172,173,177,212,67,93,103,110,121,128,131],[132,134,31,44,138,145,146,147,148,159,160,161,169,171,174,175],[176,178,179,182,183,187,195,196,204,209,211,213,231,58,66,19],[137,139,140,142,143,144,150,153,158,162,163,164,166,168,180,184],[185,186,192,193,197,198,199,200,202,207,210,214,215,217,218,219],[220,222,223,226,227,228,229,230,232,251,267,268,269,34,35,36],[37,39,154,165,47,181,188,189,190,191,201,203,205,208,224,225],[233,235,236,238,239,240,243,244,245,246,56,57,254,255,256,258],[259,260,261,60,61,270,271,272,62,63,38,41,42,49,52,53],[234,237,241,242,55,247,248,249,250,252,253]]
def s34_d_3 : List (List Nat) := [[w276,w65,w8,w9],[w72,w161,w1,w33],[w76,w1,w90,w33],[w277,w1,w2,w33],[w76,w278,w2,w33],[w76,w279,w2,w33],[w76,w168,w2,w33],[w76,w113,w2,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 8 = s34_d_3.length := rfl
def s34_d_4_0 : List (List Nat) := [[w211,w0,w91,w2,w8],[w211,w0,w168,w2,w8],[w0,w65,w280,w8,w9],[w0,w65,w91,w231,w33],[w0,w206,w1,w231,w9],[w281,w1,w2,w9,w33],[w43,w281,w1,w2,w9],[w0,w1,w282,w8,w9],[w60,w62,w0,w231,w33],[w72,w161,w1,w8,w9],[w161,w1,w2,w8,w33],[w76,w1,w90,w8,w9],[w72,w0,w1,w90,w33],[w76,w1,w2,w196,w9],[w229,w76,w1,w2,w9],[w276,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4_0 : LevelN true s34_T 4 s34_d_4_0 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 8 [271556088317659196]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_d_4_1 : List (List Nat) := [[w76,w91,w1,w2,w33],[w60,w76,w1,w2,w33],[w283,w2,w248,w8,w9],[w283,w2,w248,w8,w230],[w284,w283,w2,w8,w9],[w284,w283,w2,w8,w230],[w284,w285,w0,w2,w33],[w284,w210,w2,w8,w9],[w285,w283,w1,w2,w8],[w283,w1,w231,w2,w33],[w190,w283,w1,w2,w8],[w0,w1,w2,w201,w230],[w80,w1,w231,w2,w33],[w0,w168,w231,w2,w33],[w286,w0,w1,w2,w33],[w277,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4_1 : LevelN true s34_T 4 s34_d_4_1 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 2 [23597]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_d_4_2 : List (List Nat) := [[w0,w1,w2,w287,w33],[w76,w278,w2,w8,w9],[w76,w1,w2,w232,w33],[w76,w1,w2,w201,w9],[w76,w1,w2,w270,w33],[w288,w76,w1,w8,w9],[w76,w1,w2,w289,w9],[w290,w76,w1,w2,w33],[w76,w279,w2,w8,w9],[w291,w76,w1,w2,w33],[w76,w168,w2,w8,w9],[w76,w1,w2,w94,w33],[w76,w1,w292,w2,w9],[w50,w76,w1,w2,w33],[w43,w76,w1,w2,w33],[w76,w113,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4_2 : LevelN true s34_T 4 s34_d_4_2 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 10 [13572930348198427740,27756]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_d_4_3 : List (List Nat) := [[w43,w76,w58,w2,w9],[w43,w76,w113,w2,w9],[w76,w1,w176,w8,w9],[w72,w0,w278,w2,w33],[w190,w0,w278,w2,w8],[w72,w80,w1,w2,w33],[w72,w0,w168,w2,w33],[w72,w0,w113,w2,w33],[w72,w203,w208,w1,w9],[w293,w1,w2,w8,w9],[w293,w168,w2,w8,w9],[w294,w0,w168,w2,w8],[w210,w1,w292,w2,w33],[w295,w0,w2,w8,w33],[w209,w210,w1,w2,w8],[w296,w210,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4_3 : LevelN true s34_T 4 s34_d_4_3 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 5 [467016645740]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_d_4_4 : List (List Nat) := [[w297,w210,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4_4 : LevelN true s34_T 4 s34_d_4_4 := levelStep_fast (nl := 8) (nx := s34_x_3) (decHints s34_P 0 []) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_d_4 : List (List Nat) := ((s34_d_4_0 ++ s34_d_4_1) ++ (s34_d_4_2 ++ (s34_d_4_3 ++ s34_d_4_4)))
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := (LevelN_append (LevelN_append s34_l_4_0 s34_l_4_1) (LevelN_append s34_l_4_2 (LevelN_append s34_l_4_3 s34_l_4_4)))
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_4 : 65 = s34_d_4.length := by decide +kernel
def s34_d_5_0 : List (List Nat) := [[w62,w0,w2,w8,w70,w9],[w62,w0,w2,w8,w225],[w0,w1,w2,w8,w298],[w0,w1,w2,w8,w70,w225],[w299,w0,w1,w2,w8,w70],[w0,w91,w2,w8,w70,w9],[w0,w1,w231,w8,w70,w9],[w240,w0,w1,w8,w70,w9],[w300,w1,w2,w8,w9],[w0,w1,w2,w8,w301],[w224,w0,w1,w2,w8,w225],[w224,w299,w0,w1,w2,w8],[w0,w91,w2,w8,w225],[w211,w0,w1,w2,w8,w9],[w0,w168,w2,w8,w225],[w0,w1,w2,w302,w8,w225]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_0 : LevelN true s34_T 5 s34_d_5_0 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 43 [4918001491203080244,4268010698342150227,49733367708864992,5002782]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_1 : List (List Nat) := [[w211,w0,w1,w2,w8,w225],[w0,w1,w2,w8,w303,w9],[w0,w65,w91,w231,w8,w9],[w0,w65,w91,w2,w8,w33],[w0,w65,w1,w231,w9,w33],[w43,w0,w65,w1,w231,w9],[w210,w65,w1,w2,w8,w9],[w212,w0,w1,w2,w8,w9],[w0,w206,w1,w2,w8,w9],[w281,w1,w2,w8,w9],[w240,w0,w1,w8,w145,w9],[w0,w1,w2,w145,w9,w33],[w43,w0,w1,w2,w145,w9],[w186,w0,w1,w231,w8,w9],[w0,w1,w2,w8,w304],[w0,w1,w2,w305,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_1 : LevelN true s34_T 5 s34_d_5_1 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 26 [6324678703049790284,276632469128622187,626445248]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_2 : List (List Nat) := [[w306,w1,w2,w8,w9],[w0,w1,w2,w8,w148,w9],[w62,w0,w2,w8,w9,w51],[w22,w62,w0,w231,w8,w9],[w60,w62,w0,w231,w8,w9],[w60,w62,w0,w2,w8,w33],[w62,w0,w1,w231,w9,w33],[w43,w62,w0,w1,w231,w9],[w62,w210,w1,w2,w8,w9],[w76,w48,w1,w2,w8,w9],[w210,w48,w1,w2,w8,w9],[w72,w0,w1,w75,w8,w9],[w307,w1,w2,w8,w9],[w22,w0,w91,w2,w8,w33],[w22,w0,w1,w2,w8,w230],[w22,w76,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_2 : LevelN true s34_T 5 s34_d_5_2 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 9 [400286078515557]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_3 : List (List Nat) := [[w22,w210,w1,w2,w8,w9],[w161,w1,w2,w8,w9],[w72,w0,w1,w90,w8,w9],[w308,w0,w1,w2,w8,w9],[w0,w1,w2,w90,w8,w33],[w309,w1,w2,w8,w196,w9],[w309,w1,w2,w8,w9],[w0,w1,w231,w2,w196,w9],[w72,w0,w1,w2,w196,w9],[w72,w229,w0,w1,w2,w9],[w0,w1,w2,w280,w8,w9],[w0,w91,w1,w2,w8,w230],[w0,w91,w1,w231,w2,w33],[w76,w91,w1,w2,w8,w9],[w0,w1,w310,w2,w8,w9],[w72,w0,w91,w1,w2,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_3 : LevelN true s34_T 5 s34_d_5_3 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 36 [2447195126184997344,571203024826070230,13921426355793195762,67555093237417173,237]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_4 : List (List Nat) := [[w210,w91,w1,w2,w8,w33],[w311,w0,w1,w2,w8,w33],[w60,w0,w1,w231,w2,w33],[w60,w76,w1,w2,w8,w9],[w60,w72,w0,w1,w2,w33],[w0,w2,w248,w8,w9,w230],[w0,w2,w248,w8,w230],[w0,w231,w2,w248,w9,w33],[w284,w0,w2,w8,w9,w230],[w284,w0,w2,w8,w230],[w284,w285,w0,w2,w8,w9],[w284,w285,w0,w2,w8],[w284,w0,w231,w2,w9,w33],[w284,w0,w2,w8,w9,w33],[w190,w284,w0,w2,w8,w9],[w72,w0,w1,w231,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_4 : LevelN true s34_T 5 s34_d_5_4 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 28 [4760041958693241265,7873171212908911945,5710336664995565332]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_5 : List (List Nat) := [[w283,w1,w231,w2,w8,w9],[w285,w0,w1,w2,w8,w230],[w0,w1,w231,w2,w230,w33],[w283,w1,w231,w2,w8,w230],[w283,w1,w2,w8,w9],[w50,w0,w1,w2,w8,w230],[w190,w0,w1,w2,w8,w230],[w283,w1,w2,w8,w230],[w0,w312,w1,w2,w8,w230],[w0,w1,w2,w8,w71,w230],[w0,w313,w2,w8,w9],[w285,w0,w1,w231,w2,w33],[w288,w0,w1,w2,w8,w9],[w288,w0,w1,w2,w9],[w0,w314,w1,w231,w8,w9],[w288,w0,w1,w8,w71,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_5 : LevelN true s34_T 5 s34_d_5_5 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 29 [1086527773955191311,17586395317752951364,4976219337514108225,13145280341]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_6 : List (List Nat) := [[w288,w0,w1,w8,w9],[w80,w1,w231,w2,w8,w9],[w0,w168,w231,w2,w8,w9],[w286,w0,w1,w2,w8,w9],[w0,w1,w231,w2,w94,w33],[w0,w1,w2,w8,w287,w9],[w0,w1,w231,w2,w201,w9],[w50,w0,w1,w231,w2,w33],[w210,w1,w231,w2,w8,w9],[w210,w1,w231,w2,w9,w33],[w0,w1,w2,w315,w8,w9],[w76,w1,w2,w8,w71,w9],[w210,w1,w2,w8,w71,w9],[w0,w1,w316,w8,w71,w9],[w0,w1,w2,w8,w317,w9],[w318,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_6 : LevelN true s34_T 5 s34_d_5_6 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 34 [920511710557963567,15880251688676880659,14496846540738998023,97554658296]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_7 : List (List Nat) := [[w0,w319,w2,w8,w9],[w76,w1,w2,w8,w9,w232],[w76,w1,w2,w8,w270,w9],[w72,w240,w76,w1,w8,w9],[w72,w76,w1,w2,w9,w33],[w43,w72,w76,w1,w2,w9],[w320,w76,w1,w2,w8,w9],[w321,w76,w1,w2,w8,w9],[w290,w76,w1,w2,w8,w9],[w291,w76,w1,w2,w8,w9],[w240,w76,w1,w2,w8,w9],[w76,w1,w2,w8,w9,w94],[w50,w76,w1,w2,w8,w9],[w76,w1,w2,w112,w8,w9],[w76,w1,w2,w8,w9,w33],[w76,w1,w2,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_7 : LevelN true s34_T 5 s34_d_5_7 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 42 [12357221458572013579,17613435122147069932,15898534958727146369,13319993472082096884,4281695057049568954,1137925098533089295]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_8 : List (List Nat) := [[w43,w76,w1,w2,w8,w9],[w43,w76,w1,w2,w9],[w190,w76,w1,w2,w8,w9],[w72,w0,w278,w2,w8,w9],[w72,w0,w1,w2,w232,w33],[w0,w278,w2,w8,w9],[w190,w0,w1,w2,w8,w232],[w322,w1,w2,w8,w9],[w72,w0,w1,w2,w201,w9],[w72,w0,w1,w2,w270,w33],[w72,w288,w0,w1,w8,w9],[w72,w80,w1,w2,w8,w9],[w72,w0,w168,w2,w8,w9],[w72,w0,w1,w2,w94,w33],[w72,w0,w1,w292,w2,w9],[w72,w50,w0,w1,w2,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_8 : LevelN true s34_T 5 s34_d_5_8 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 41 [18157602185775198713,2244182736631450911,15203359937717282039,3448837508579491131,17955730764552401854,39795698617495522]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_9 : List (List Nat) := [[w72,w210,w1,w2,w8,w9],[w72,w203,w0,w1,w8,w9],[w43,w72,w0,w1,w2,w33],[w72,w210,w1,w2,w9,w33],[w72,w0,w1,w316,w9,w33],[w72,w203,w0,w1,w9,w33],[w72,w0,w113,w2,w8,w9],[w43,w72,w0,w58,w2,w9],[w43,w72,w0,w113,w2,w9],[w72,w0,w1,w176,w8,w9],[w323,w1,w2,w8,w9],[w0,w324,w2,w8,w9],[w240,w210,w1,w2,w8,w9],[w0,w1,w2,w8,w233,w94],[w325,w0,w1,w2,w8],[w80,w168,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_9 : LevelN true s34_T 5 s34_d_5_9 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 26 [11547066081145088779,15131021202668772127,28435569729470945]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_10 : List (List Nat) := [[w104,w80,w2,w8,w9],[w80,w1,w2,w245,w8,w9],[w85,w80,w1,w2,w8,w9],[w326,w80,w1,w2,w8,w9],[w327,w80,w1,w2,w8,w9],[w80,w1,w2,w8,w33],[w190,w80,w1,w2,w8],[w0,w1,w2,w8,w328,w9],[w0,w168,w1,w2,w8,w33],[w0,w168,w2,w245,w8,w9],[w85,w0,w168,w2,w8,w9],[w0,w168,w2,w8,w328,w9],[w329,w0,w168,w2,w8,w9],[w0,w168,w2,w8,w33],[w190,w0,w168,w2,w8],[w104,w0,w2,w245,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_10 : LevelN true s34_T 5 s34_d_5_10 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 56 [17677157086127285605,9441537088511946592,7306255020863087973,6858925212320472587,94812853024357]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_11 : List (List Nat) := [[w85,w104,w0,w2,w8,w9],[w330,w1,w2,w8,w201,w9],[w330,w1,w2,w8,w9],[w330,w1,w2,w201,w9],[w331,w0,w2,w8,w9],[w0,w1,w292,w2,w33],[w331,w0,w292,w2,w9],[w0,w1,w2,w332,w8,w33],[w50,w210,w1,w2,w8,w33],[w0,w1,w2,w8,w247,w33],[w210,w1,w2,w112,w8,w33],[w209,w0,w1,w2,w8,w33],[w209,w0,w1,w2,w8],[w210,w202,w1,w2,w8,w9],[w210,w1,w316,w2,w8,w9],[w203,w210,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_11 : LevelN true s34_T 5 s34_d_5_11 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 33 [13165063733064742583,1162229596647710982,11911832968094830353,1801330572]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_d_5_12 : List (List Nat) := [[w333,w210,w1,w2,w8,w9],[w334,w210,w1,w2,w8,w9],[w335,w210,w1,w2,w8,w9],[w296,w0,w2,w8,w9,w33],[w296,w0,w2,w8,w9],[w0,w113,w1,w2,w8,w33],[w0,w113,w2,w8,w33],[w0,w1,w2,w221,w8,w33],[w0,w58,w2,w221,w8,w9],[w0,w113,w222,w2,w8,w9],[w190,w0,w113,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5_12 : LevelN true s34_T 5 s34_d_5_12 := levelStep_fast (nl := 65) (nx := s34_x_4) (decHints s34_P 20 [5629318576156856204,5944050487219617]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_d_5 : List (List Nat) := (((s34_d_5_0 ++ (s34_d_5_1 ++ s34_d_5_2)) ++ (s34_d_5_3 ++ (s34_d_5_4 ++ s34_d_5_5))) ++ ((s34_d_5_6 ++ (s34_d_5_7 ++ s34_d_5_8)) ++ ((s34_d_5_9 ++ s34_d_5_10) ++ (s34_d_5_11 ++ s34_d_5_12))))
set_option maxRecDepth 16384 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := (LevelN_append (LevelN_append (LevelN_append s34_l_5_0 (LevelN_append s34_l_5_1 s34_l_5_2)) (LevelN_append s34_l_5_3 (LevelN_append s34_l_5_4 s34_l_5_5))) (LevelN_append (LevelN_append s34_l_5_6 (LevelN_append s34_l_5_7 s34_l_5_8)) (LevelN_append (LevelN_append s34_l_5_9 s34_l_5_10) (LevelN_append s34_l_5_11 s34_l_5_12))))
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 203 = s34_d_5.length := by decide +kernel
def s34_d_6_0 : List (List Nat) := [[w62,w0,w65,w2,w8,w9],[w0,w336,w1,w2,w8,w9],[w0,w65,w1,w2,w8,w70,w9],[w0,w1,w2,w8,w70,w9],[w337,w0,w1,w2,w8,w9],[w224,w0,w65,w1,w2,w8,w9],[w224,w0,w1,w2,w8,w9],[w0,w65,w1,w2,w8,w9,w225],[w0,w65,w1,w2,w8,w225],[w0,w1,w2,w8,w9,w225],[w0,w1,w2,w8,w225],[w338,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 289 [271113479832154944,1081273414292884576,270815292364296218,18283223927918189584,1070613761830576,15796029056085119747,8071107078242087683,3409239979847401591,15781899386612752390,1907015288729113779,1302966441217313587,3515906682976815898,13835141618237178944,12703725324718972677,7446432901338172288,3514229062209820166,1753448574388028976,916556462032367381,4558556805881410548,21406048356469571,4629784770195032072,321725964239433808,306468319388561694,1566]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_1 : List (List Nat) := [[w299,w0,w65,w1,w2,w8],[w299,w0,w1,w2,w8],[w0,w65,w91,w2,w8,w9],[w0,w65,w1,w231,w8,w9],[w240,w0,w65,w1,w8,w9],[w0,w65,w1,w2,w8,w9,w33],[w43,w0,w65,w1,w2,w8,w9],[w339,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w145,w9],[w186,w0,w1,w2,w8,w9],[w0,w1,w2,w305,w8,w9],[w0,w1,w2,w8,w9,w147],[w188,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 287 [4468767117262506760,2450488179577639036,12970437862555254816,18093598478441281,275616781979106107,7336400021906058592,14137982542380396319,4949616584479153739,2234682663110521332,1102007548240743183,17511648187860015827,7864695628191826993,1590069824506099569,10899266531772829970,1517432230857672599,5936013822370853945,649837761267200037,3565286354595738118,235050301875351809,7574423595667903201,3616953657695696246,10588156751006163281,819672745590656000,413696]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_2 : List (List Nat) := [[w22,w62,w0,w2,w8,w9],[w60,w62,w0,w2,w8,w9],[w62,w0,w1,w231,w8,w9],[w62,w240,w0,w1,w8,w9],[w62,w0,w1,w2,w8,w9,w33],[w43,w62,w0,w1,w2,w8,w9],[w22,w0,w48,w2,w8,w9],[w0,w1,w2,w215,w8,w9],[w216,w0,w1,w2,w8,w9],[w0,w48,w1,w2,w8,w9,w47],[w0,w1,w2,w8,w9,w47],[w227,w0,w1,w2,w8,w9],[w72,w0,w48,w1,w2,w8,w9],[w149,w0,w48,w1,w2,w8,w9],[w0,w48,w1,w2,w8,w9,w33],[w0,w1,w2,w75,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_2 : LevelN true s34_T 6 s34_d_6_2 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 265 [513185086502997760,333125703676676592,11458055219919716477,1085016052787577653,5725478969096139879,10714323650443032887,5405167599372698105,14438769247670512,5970737298479036239,17309321014178451536,1087072865642154369,11493523870543213368,15794176671633284870,8360372180678090256,360908107918028807,8121540513633468420,1226390872383291509,125258183304356643,7051408836494692609,508053612756157973,3571899863097468087,6300339]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_3 : List (List Nat) := [[w0,w1,w340,w2,w8,w9],[w22,w0,w1,w2,w8,w9,w51],[w0,w1,w2,w8,w9,w51],[w194,w0,w1,w2,w8,w9],[w22,w0,w91,w2,w8,w9],[w22,w0,w1,w231,w2,w8,w9],[w22,w72,w0,w1,w2,w8,w9],[w149,w22,w0,w1,w2,w8,w9],[w22,w0,w1,w2,w8,w9,w33],[w43,w22,w0,w1,w2,w8,w9],[w0,w1,w2,w90,w8,w9],[w195,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w196,w9],[w229,w0,w1,w2,w8,w9],[w0,w91,w1,w231,w2,w8,w9],[w72,w0,w91,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_3 : LevelN true s34_T 6 s34_d_6_3 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 299 [261472662007608384,4613095777874479406,8462466388113490432,5986336482348003832,8205612609823900672,9246036135316074615,5778962818736869376,10174493579642990592,218702195792299192,387313630971204083,639155039271658755,8105405113656083331,144256132540784752,2319675896554659630,1152977581700731635,1946190420432138560,512128017506381582,1130315029611264,86432228706427682,1382906433682604477,5697635244347293978,17448055527653888259,17510071556893522832,248426260591825]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_4 : List (List Nat) := [[w0,w91,w1,w2,w8,w33],[w60,w0,w1,w231,w2,w8,w9],[w60,w72,w0,w1,w2,w8,w9],[w60,w0,w1,w2,w8,w33],[w0,w231,w2,w248,w8,w9],[w284,w0,w1,w2,w8,w9],[w284,w0,w231,w2,w8,w9],[w284,w0,w2,w8,w9],[w72,w0,w1,w231,w8,w9],[w240,w0,w1,w231,w2,w9],[w0,w1,w231,w2,w8,w9,w230],[w0,w1,w231,w2,w8,w230],[w0,w1,w2,w8,w9,w230]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_4 : LevelN true s34_T 6 s34_d_6_4 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 305 [3409934061296059634,6020618211017494829,220818368561221429,6264705028344194540,1248928120432054019,1118388802403644723,4905028366944777047,7417958142745777297,6048634780981991279,86430629097993985,648809797999919621,17429283588155912601,1227881426840022918,1193768400300651761,5336512951006564496,14191128316383152655,1446015109075096817,1231173133698731838,8027375770228818176,4689849629796397336,8005560592524668692,1243559681507562521,8788102069555913713,4828713486751586135,1161670388695895893,70162]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_5 : List (List Nat) := [[w0,w1,w2,w8,w230],[w341,w0,w1,w2,w8,w9],[w285,w0,w1,w231,w2,w8,w9],[w285,w0,w1,w231,w2,w8],[w285,w0,w1,w2,w8],[w0,w1,w231,w2,w8,w71,w9],[w0,w1,w231,w2,w71,w9],[w0,w1,w231,w8,w71,w9],[w0,w1,w231,w2,w8,w9,w94],[w50,w0,w1,w231,w2,w8,w9],[w0,w1,w231,w2,w8,w9,w33],[w0,w1,w231,w2,w9,w33],[w43,w0,w1,w231,w2,w9],[w190,w0,w1,w231,w2,w8,w9],[w0,w314,w1,w2,w8,w9],[w72,w0,w1,w2,w8,w71,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_5 : LevelN true s34_T 6 s34_d_6_5 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 279 [4583567388008105116,17436971602483627351,1104861088179639766,3688752071397283103,6582509007521402625,3391315042524360577,9331762172568509456,1231190521487707929,7369160584469813730,5048966278455338004,4630059841248759217,1270402197719806016,1231726385179705471,17463032944128442177,583848533888155413,14193229697436823311,6576928799678592549,17946705921303704895,2451636323417460688,1235078115965353830,9292844791088877825,15346116154956520113,11096219093323227167,2328414725363216384,14121230179858701056,4161]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_6 : List (List Nat) := [[w72,w0,w1,w2,w71,w9],[w240,w0,w1,w8,w71,w9],[w0,w1,w2,w8,w71,w9,w33],[w43,w0,w1,w2,w8,w71,w9],[w0,w1,w2,w8,w9,w83],[w342,w0,w1,w2,w8,w9],[w72,w76,w1,w2,w8,w9],[w76,w1,w2,w8,w9],[w0,w343,w1,w2,w8,w9],[w72,w0,w1,w2,w8,w9,w232],[w0,w1,w2,w8,w9,w232],[w344,w0,w1,w2,w8,w9],[w72,w0,w1,w2,w8,w270,w9],[w72,w240,w0,w1,w2,w8,w9],[w72,w240,w0,w1,w2,w9],[w72,w240,w0,w1,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_6 : LevelN true s34_T 6 s34_d_6_6 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 270 [3238477222948111428,17921616225074424593,9155167475781841013,506560331544312499,13483217645872738311,1301575695833976928,4928345806935687510,5287028322168555847,18041252936367883391,11478724655052002489,2277184554656505677,17637209488372289435,14266100779642778743,8750713958973307263,2328414415322415113,2686783153704077568,6272964160267460511,4990924084590479703,8207171573839253520,6225188764934686071,2518679082568537157,4618299769427492779,1346301410966566640,8003178036424274303,276]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_7 : List (List Nat) := [[w72,w0,w1,w2,w8,w9,w94],[w72,w50,w0,w1,w2,w8,w9],[w72,w0,w1,w2,w112,w8,w9],[w72,w0,w1,w2,w8,w9,w33],[w72,w0,w1,w2,w9,w33],[w43,w72,w0,w1,w2,w8,w9],[w43,w72,w0,w1,w2,w9],[w72,w190,w0,w1,w2,w8,w9],[w0,w345,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w272],[w273,w0,w1,w2,w8,w9],[w240,w0,w1,w2,w8,w9,w33],[w346,w0,w2,w8,w9],[w0,w1,w2,w8,w233,w9],[w234,w0,w1,w2,w8,w9],[w0,w1,w24,w2,w8,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_7 : LevelN true s34_T 6 s34_d_6_7 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 282 [9173374107631779771,2391194892564914079,9202536321526997748,10314652882820250291,18157162335747051328,9161937991139047039,2232415573745264637,8067628428993475215,10822988507924936944,4825153104733250959,6893792750000408207,12874572122583202490,5156389987762225243,5418134574793191675,76643795819770160,7363438169279583819,8205876421948736000,86466778465366391,1563048232635864239,3316905535291217393,1964048825710675976,12817809697130421796,5783821501733761249,3577952679389400875,1878583859129024771,10304831937251901972,177144361]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_8 : List (List Nat) := [[w80,w1,w2,w8,w9,w94],[w80,w1,w2,w8,w9],[w0,w168,w1,w2,w8,w9],[w0,w168,w2,w8,w9,w94],[w0,w168,w2,w8,w9],[w104,w0,w2,w8,w9,w94],[w149,w0,w1,w2,w8,w94],[w0,w1,w2,w8,w94,w33],[w190,w0,w1,w2,w8,w94],[w0,w1,w2,w245,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_8 : LevelN true s34_T 6 s34_d_6_8 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 274 [2164981405011652619,17294226524165508239,12685162762900342488,456377271226948347,9508793183061225262,7307923139644679664,3387047461455791,14650263493149917232,13114570110330077952,52055325762161404,7286267857590075451,55081163142728111,881311599824997388,10155754542309135931,1116613980507405648,16198029883435517446,792854467719508161,61632376440134896,319796668327292591,10012035694164052814,2519193617798904565,1557213177044882772,8047773858193891880,1234662269758367663,412965413256667503,1]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_9 : List (List Nat) := [[w0,w1,w2,w245,w8,w9],[w85,w0,w1,w2,w8,w9,w94],[w85,w0,w1,w2,w8,w9],[w0,w347,w1,w2,w8,w9],[w0,w1,w2,w8,w348,w9],[w0,w1,w2,w246,w8,w9],[w149,w50,w0,w1,w2,w8],[w0,w1,w2,w8,w201,w9],[w0,w1,w2,w201,w9],[w0,w1,w292,w2,w8,w9],[w0,w1,w292,w2,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_9 : LevelN true s34_T 6 s34_d_6_9 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 291 [3319174920708127345,15632366015908747717,13221354670539845563,12778154706404913931,3594039177526643643,434597571861713155,7363438676006625471,1324082919238709762,1252329588143626151,6926547836294537569,14923586778364059140,578720366570487034,18032140761690883,4251427771561098784,2171214071175368475,3389591076766515936,12256448606160159234,1227252738115703569,15271726269660533776,11603700504027144465,14918315732218419994,2437556810473988126,8625725071]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_10 : List (List Nat) := [[w50,w0,w1,w2,w8,w33],[w0,w1,w2,w8,w247,w9],[w349,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w33],[w210,w1,w2,w8,w9,w33],[w210,w1,w2,w8,w9],[w0,w202,w1,w2,w8,w9,w33],[w0,w202,w1,w2,w8,w9],[w0,w1,w316,w2,w8,w9,w33],[w0,w1,w316,w2,w8,w9],[w203,w0,w1,w2,w8,w9,w33],[w203,w0,w1,w2,w8,w9],[w43,w0,w1,w2,w8,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_10 : LevelN true s34_T 6 s34_d_6_10 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 292 [3354920181741790962,9398761675406376911,1946032382770394104,72653610994894599,3487883988396326721,5072216472646914307,17877667616165847569,12832091314228158763,13787294674703724729,17419732659000100181,6247993774094374251,2157427393965449045,13382922072060005232,5732010257603474870,6248968918853155009,13298858078900713669,13788885942829233494,4469695048167272744,13764416633048346659,10304889450590500934,16086915251684267347,6062603904633551361,6567467909137842588,361775582569821202,2450714662145736567,1585705971577389312,2166687761033007386,36502681002354]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_d_6_11 : List (List Nat) := [[w43,w0,w58,w2,w8,w9],[w43,w0,w113,w1,w2,w8,w9],[w43,w0,w113,w2,w8,w9],[w0,w113,w1,w2,w8,w9],[w0,w113,w2,w8,w9],[w43,w0,w1,w2,w221,w8,w9],[w0,w1,w2,w221,w8,w9],[w43,w0,w1,w222,w2,w8,w9],[w0,w1,w222,w2,w8,w9],[w43,w190,w0,w1,w2,w8],[w0,w1,w2,w176,w8,w9],[w0,w1,w205,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6_11 : LevelN true s34_T 6 s34_d_6_11 := levelStep_fast (nl := 203) (nx := s34_x_5) (decHints s34_P 267 [1265982025022677409,1734819416047198545,13542606894947508111,1231328890243207441,1288048222177842949,5769253088561279283,11532540783673446272,74329050395974305,17658702655392847877,11475471656382595337,506615310631743761,9295275613033219,1205831522926854676,1369943415835437841,17443937862279053329,2382805247615672651,216180512718384113,2502787601364090883,2757050722383511840,7081380588504700434,482]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_d_6 : List (List Nat) := (((s34_d_6_0 ++ (s34_d_6_1 ++ s34_d_6_2)) ++ (s34_d_6_3 ++ (s34_d_6_4 ++ s34_d_6_5))) ++ ((s34_d_6_6 ++ (s34_d_6_7 ++ s34_d_6_8)) ++ (s34_d_6_9 ++ (s34_d_6_10 ++ s34_d_6_11))))
set_option maxRecDepth 16384 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append (LevelN_append (LevelN_append s34_l_6_0 (LevelN_append s34_l_6_1 s34_l_6_2)) (LevelN_append s34_l_6_3 (LevelN_append s34_l_6_4 s34_l_6_5))) (LevelN_append (LevelN_append s34_l_6_6 (LevelN_append s34_l_6_7 s34_l_6_8)) (LevelN_append s34_l_6_9 (LevelN_append s34_l_6_10 s34_l_6_11))))
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 164 = s34_d_6.length := by decide +kernel
def s34_d_7_0 : List (List Nat) := [[w0,w65,w1,w2,w8,w9],[w62,w0,w1,w2,w8,w9],[w0,w48,w1,w2,w8,w9],[w22,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_0 : LevelN true s34_T 7 s34_d_7_0 := levelStep_fast (nl := 164) (nx := s34_x_6) (decHints s34_P 266 [16414836745079282896,14820728095098588481,136018637262346413,13982484799514488140,3375532592226041302,2179694817101887279,17871413623390241524,8105369999083966224,2275954014841672185,17362491606564433155,1292534328158529088,7786462055029144591,4753236304480828431,1083402818532995811,3959057834194264166,15465607901674106,1431082789402421786,3688534981225934924,14259285839662489377,585195371710463549,16965199153774821617,7854646119819494379,657440823124927216,12686272792810916383,3755753844075365102,2238220722897829315,10169060854236907531]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_1 : List (List Nat) := [[w0,w91,w1,w2,w8,w9],[w60,w0,w1,w2,w8,w9],[w0,w1,w231,w2,w8,w9],[w0,w1,w2,w8,w71,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_1 : LevelN true s34_T 7 s34_d_7_1 := levelStep_fast (nl := 164) (nx := s34_x_6) (decHints s34_P 273 [7633045971694112,3616920719243025211,17447176885206577184,6791377540061733090,2306951992102282125,10249913622305316896,1083121002624878343,16395532497903683588,4542725628149097457,17429816017170985150,2589628003535545168,16697136922994167840,16696840221324180241,4128694645204679441,3559249016052593743,15131128574126949108,15055846107467960217,8572161626309861675,5739541505357337585,5552679127666898170,17366719567758314831,628446261397974883,16769025166771873968,218317988101303809,18108874003378614381,17487604827742474180,17726715479919560307,429800126734553046,32]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_2 : List (List Nat) := [[w72,w0,w1,w2,w8,w9],[w240,w0,w1,w2,w8,w9],[w0,w1,w24,w2,w8,w9],[w0,w1,w2,w8,w9,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_2 : LevelN true s34_T 7 s34_d_7_2 := levelStep_fast (nl := 164) (nx := s34_x_6) (decHints s34_P 284 [2082620658757157316,17584297272789454703,11467443391882558275,10672443148031236088,14131242041325395012,12824405609759906881,17362572046788789241,11814109474935140383,14120296960730575860,3130765962462492255,17309567786950185259,12247013052350827379,5404584389841946097,12703248293594620144,17960097990635753236,5208520265675703845,4734521563967287842,2629864838788949019,2459198364672353859,7233944450200905087,777645576138434034,6137204301397473984,12395890379520131250,14650350887436470203,3492539998558800672,4543374703157330160,2450522450273104394,12103845961686277970,15476615169608578288,4848]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_3 : List (List Nat) := [[w149,w0,w1,w2,w8,w9],[w50,w0,w1,w2,w8,w9],[w0,w1,w2,w112,w8,w9],[w0,w1,w2,w8,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_3 : LevelN true s34_T 7 s34_d_7_3 := levelStep_fast (nl := 164) (nx := s34_x_6) (decHints s34_P 300 [6009162056364155093,15561717874730966883,985183266442478581,954996275014354052,13977064330231960868,2391237843684054312,12857902418533428575,2452986286722712065,12675365904137001714,1962162178756715042,578763137742478139,153320234478084226,12115296933710225186,8150150978082315176,2531612769080449697,17866379085027480344,1288613743753819634,11178533703303176658,13381806057957210203,11193023035231286713,11193503974080231858,9293402685761501019,17478739883125687032,13183032401390153496,2981195986410860591,6021076299800753653,4550200542093074255,301491941877675309]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7_4 : List (List Nat) := [[w43,w0,w1,w2,w8,w9],[w190,w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7_4 : LevelN true s34_T 7 s34_d_7_4 := levelStep_fast (nl := 164) (nx := s34_x_6) (decHints s34_P 139 [10344417727218164177,10325333030674305846,17897052648242495256,2133372469096779704,2137552971144223370,17877146439179719969,4604075469830431185,2607392947961947644,3612498397776191855,6553338722948121138,16340857024019602210,2171553497314237986,3197312087834259240,2191198]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_d_7 : List (List Nat) := ((s34_d_7_0 ++ s34_d_7_1) ++ (s34_d_7_2 ++ (s34_d_7_3 ++ s34_d_7_4)))
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := (LevelN_append (LevelN_append s34_l_7_0 s34_l_7_1) (LevelN_append s34_l_7_2 (LevelN_append s34_l_7_3 s34_l_7_4)))
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 18 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 18) (nx := s34_x_7) (decHints s34_P 26 [14077182418351279591,2261649061876809015,69858559826777298,271]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 2251623273873760112
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (4919131752989213764,4,[2,4,3],false) := mkSlice (w := 2) s35_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (14757395258967641292,5,[2,0,4,3],false) := mkSlice (w := 2) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (23925738098196565,4,[1,2,4],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (6148914691236517205,5,[1,2,4,3],false) := mkSlice (w := 0) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (71777214294589695,5,[1,0,2,4],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s35_B s14_B s14_L (by decide +kernel)
def s35_Z : List SliceD := [(4919131752989213764,4,[2,4,3],false),(17361641481138401520,4,[3,4,1,0],true),(3689348814741910323,5,[0,2,3,4],false),(14757395258967641292,5,[2,0,4,3],false),(23925738098196565,4,[1,2,4],false),(56294136361779,4,[0,2,3],false),(12297829382473034410,5,[2,1,3,4],false),(6148914691236517205,5,[1,2,4,3],false),(71777214294589695,5,[1,0,2,4],false),(281470681808895,5,[0,1,2,3],false),(57421771435671756,4,[0,2,4],false),(187647121205930,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[(0,0,1)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(6,[(2,0,1)]),(7,[]),(6,[]),(8,[]),(8,[(0,1,2)]),(4,[]),(9,[(0,0,2)]),(3,[]),(2,[]),(8,[(3,0,2)]),(10,[]),(9,[(3,1,2)]),(9,[]),(11,[]),(5,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[0,3]],[4,5,6,9,10,12,14,16,17,18,20,21,25,26,28],[0,1,2,7,13,15,22,23,29,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,32,64,512,1024,4096,16384,65536,131072,262144,1048576,2097152,33554432,67108864,268435456]
def s35_QM : List Nat := [1,2,4,128,8192,32768,4194304,8388608,536870912,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 21 21 2047 15 11 2048 (ofL [36046397799139329,1126449931223104,17188261890]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[7,13,1,9,0,8,14,18,2,3,11,16,10,22,15,24],[27,28,5,6,21,23,25,26,19,20,29,4,12,17,37]]
def s35_d_5 : List (List Nat) := [[w26,w65,w2,w8,w9],[w149,w26,w1,w2,w8,w9],[w15,w350,w2,w8,w9],[w149,w15,w0,w2,w8,w9],[w342,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w348,w9],[w344,w0,w1,w2,w8,w9],[w149,w0,w1,w2,w8,w33],[w0,w1,w316,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 24 [8897741508687971364,932985202557988]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 9 = s35_d_5.length := rfl
def s35_d_6 : List (List Nat) := [[w26,w1,w2,w8,w9],[w15,w0,w2,w8,w9],[w0,w1,w2,w8,w71,w9],[w149,w0,w1,w2,w8,w9],[w0,w1,w2,w8,w9,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := levelStep_fast (nl := 9) (nx := s35_x_5) (decHints s35_P 153 [5298937444464677344,2025390696841123992,7377425749337907890,802685152331188193,2356421315881804482,3508907900603075122,8223065164553262630,12931911602224004018,2831616117291759036,5787260365354527607,14057447525314137067,8319049173693066099,51]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 5 = s35_d_6.length := rfl
def s35_d_7 : List (List Nat) := [[w0,w1,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := levelStep_fast (nl := 5) (nx := s35_x_6) (decHints s35_P 44 [5787225921831330134,1591506892293034064,8410110838504101398,474035]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 8 := lowSearch s35_B s35_l_7 (by decide +kernel)

def stop_T : Nat := 3689115834254295022
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,4,20),(5,5,37)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829379609722880,3,[4,1,2],true) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,5,1,2,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1431655765,6,[4,2,1,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (361700864190383365,5,[4,5,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348813882916864,5,[2,0,4,3],false) := mkSlice (w := 32) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (9838263505978427528,4,[2,3,4,5],true) := mkSlice (w := 3) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,5,3,2],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,3,1,5],true) := mkSlice (w := 5) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (5787213827046133840,6,[5,1,4,3],false) := mkSlice (w := 4) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4042322160,6,[1,3,4,0],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,5,3,0],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757226376558555955,8,[5,1,2,3,0],false) := mkEqSlice (src := 1) (dst := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (12297829382473034410,6,[3,4,2,1,5],true) := mkSlice (w := 1) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4294901760,5,[1,3,0,2],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,5,4,1],true) := mkSlice (w := 9) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476196393130,4,[4,1,2,5],true) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (281470681743360,4,[2,0,1,3],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (252645135,5,[4,1,3,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395258967641292,5,[0,2,3,5,4],true) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (71777214277877760,7,[2,4,1,0],false) := mkSlice (w := 32) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (23925738098196565,5,[5,4,2,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,3,4,5],true) := mkSlice (w := 6) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361641481138401520,9,[5,1,0,3,4],false) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (14355442858917939,4,[5,2,4,0],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12273903644374837845,9,[5,4,2,1,0],false) := mkEqSlice (src := 0) (dst := 3) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (56294136361779,4,[2,5,0,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (12297829381041378645,9,[2,0,1,4,3],false) := mkEqSlice (src := 0) (dst := 5) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (1095216660735,4,[2,5,0,1],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4294967295,7,[4,1,3,2,0],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (264913582878960,4,[5,0,1,3],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (71776119077928960,4,[5,1,0,2],false) := mkSlice (w := 16) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14714328930390887475,8,[4,5,1,2,0],false) := mkEqSlice (src := 1) (dst := 3) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (71777214294589695,9,[5,2,4,1,0],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (14106333703424951235,8,[4,5,1,3,0],false) := mkEqSlice (src := 1) (dst := 2) stop_B s35_B s35_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829379609722880,3,[4,1,2],true),(6148914691236517205,7,[4,5,1,2,3],false),(1431655765,6,[4,2,1,3],false),(361700864190383365,5,[4,5,1,3],false),(3689348813882916864,5,[2,0,4,3],false),(9838263505978427528,4,[2,3,4,5],true),(6148820867675914240,5,[1,5,3,2],false),(11574427654092267680,4,[4,3,1,5],true),(5787213827046133840,6,[5,1,4,3],false),(4042322160,6,[1,3,4,0],false),(1085086035472220160,5,[1,5,3,0],false),(14757226376558555955,8,[5,1,2,3,0],false),(12297829382473034410,6,[3,4,2,1,5],true),(4294901760,5,[1,3,0,2],false),(12249977906276641280,4,[2,5,4,1],true),(47851476196393130,4,[4,1,2,5],true),(281470681743360,4,[2,0,1,3],false),(252645135,5,[4,1,3,0],false),(14757395258967641292,5,[0,2,3,5,4],true),(71777214277877760,7,[2,4,1,0],false),(23925738098196565,5,[5,4,2,1],false),(13889313184910721216,4,[0,3,4,5],true),(17361641481138401520,9,[5,1,0,3,4],false),(14355442858917939,4,[5,2,4,0],false),(12273903644374837845,9,[5,4,2,1,0],false),(56294136361779,4,[2,5,0,3],false),(12297829381041378645,9,[2,0,1,4,3],false),(1095216660735,4,[2,5,0,1],false),(4294967295,7,[4,1,3,2,0],false),(264913582878960,4,[5,0,1,3],false),(71776119077928960,4,[5,1,0,2],false),(14714328930390887475,8,[4,5,1,2,0],false),(71777214294589695,9,[5,2,4,1,0],false),(14106333703424951235,8,[4,5,1,3,0],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,3),(0,1,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(1,[]),(6,[]),(7,[]),(8,[(3,1,2)]),(9,[(0,0,2),(1,0,3)]),(10,[(1,0,3)]),(11,[(3,1,4)]),(12,[(0,1,3)]),(11,[(1,1,4),(3,1,4)]),(13,[(1,0,2)]),(2,[(0,0,2),(0,0,1)]),(12,[]),(14,[]),(15,[]),(2,[(2,2,3)]),(12,[(3,1,2)]),(9,[(0,0,2)]),(2,[(0,0,2),(3,4,1)]),(2,[(0,0,2),(1,4,1)]),(12,[(3,1,2),(0,1,3)]),(9,[(1,0,3)]),(16,[]),(9,[(0,0,2),(1,4,3)]),(9,[(3,2,3)]),(17,[]),(18,[]),(19,[(1,2,3),(2,4,1)]),(6,[(2,0,1)]),(2,[(0,0,2)]),(19,[]),(13,[]),(19,[(1,1,3),(0,4,0)]),(20,[(0,1,2)]),(21,[]),(3,[(3,1,2)]),(19,[(0,1,2),(1,4,3)]),(22,[]),(11,[(0,0,2),(0,5,4)]),(23,[]),(17,[(1,2,3)]),(4,[(1,1,3)]),(24,[(0,1,3)]),(2,[(0,0,3)]),(25,[]),(11,[]),(11,[(1,1,4),(0,0,4)]),(26,[(0,2,3),(1,1,2)]),(11,[(1,1,4)]),(22,[(1,2,4),(2,5,1)]),(1,[(3,0,2)]),(8,[(0,1,2)]),(19,[(3,1,3),(1,2,3)]),(27,[]),(28,[(1,1,4)]),(8,[(3,0,1)]),(19,[(1,2,3),(1,1,3)]),(19,[(0,1,2),(1,2,3)]),(19,[(2,1,2),(1,2,3)]),(19,[(1,2,3)]),(9,[(3,0,2),(1,0,3)]),(19,[(1,2,3),(0,4,1)]),(11,[(3,1,2),(1,1,4)]),(19,[(0,1,2),(3,4,0)]),(10,[]),(6,[(0,0,1)]),(1,[(0,0,2)]),(20,[]),(1,[(2,0,2)]),(22,[(1,1,2),(0,1,4)]),(6,[(3,0,3)]),(24,[(0,1,3),(1,5,4)]),(22,[(2,1,4),(1,5,3)]),(19,[(3,1,2)]),(2,[(2,0,2)]),(22,[(0,1,4),(1,5,2)]),(29,[]),(11,[(3,1,2)]),(8,[(2,1,2),(1,4,3)]),(8,[(2,1,2)]),(30,[]),(2,[(0,0,1)]),(19,[(0,0,3),(1,2,3)]),(24,[(1,1,4),(0,5,2)]),(22,[(3,1,4),(1,5,2)]),(24,[(2,1,3),(1,5,4)]),(22,[(2,1,2),(3,5,4)]),(19,[(2,2,3),(3,4,0)]),(22,[(3,1,4),(2,1,2)]),(19,[(0,1,3),(3,4,0)]),(26,[(0,2,3),(1,5,1)]),(22,[(1,2,4),(0,1,4)]),(19,[(1,1,3)]),(19,[(1,1,3),(2,4,2)]),(2,[(2,0,3)]),(31,[(3,0,4),(1,5,2)]),(24,[(0,1,3),(1,3,4)]),(24,[(0,1,3),(2,3,4)]),(19,[(3,1,3),(1,4,2)]),(22,[(0,0,2),(1,5,1)]),(19,[(2,2,3),(3,4,1)]),(19,[(2,1,2),(2,2,3)]),(26,[]),(19,[(2,1,2),(1,4,3)]),(9,[(3,0,2)]),(11,[(0,0,4)]),(22,[(0,1,4)]),(32,[(0,2,3),(3,5,4)]),(3,[(0,0,2)]),(4,[(2,0,2)]),(32,[(3,2,3),(3,3,4)]),(19,[(1,1,2)]),(19,[(2,1,2)]),(19,[(0,1,2)]),(9,[(0,1,2)]),(32,[(0,3,4),(1,5,2)]),(32,[(0,3,4),(3,5,2)]),(8,[]),(32,[(0,3,4),(1,3,4)]),(32,[(0,3,4),(2,2,3)]),(24,[(2,1,3)]),(22,[(1,1,2),(2,1,2)]),(32,[(1,2,4),(1,3,4)]),(22,[(1,1,2),(1,2,4)]),(26,[(1,1,2)]),(32,[(3,2,4),(1,3,4)]),(32,[(1,3,4),(0,2,3)]),(26,[(0,2,3)]),(22,[(1,1,4)]),(32,[(1,2,3),(1,3,4)]),(22,[(2,1,4)]),(32,[(3,2,3),(1,3,4)]),(22,[(2,1,4),(1,1,2)]),(22,[(3,1,4),(1,1,2)]),(32,[(2,2,3),(1,3,4)]),(26,[(3,2,3)]),(26,[(3,2,3),(1,1,2)]),(22,[(1,1,2),(0,5,4)]),(32,[(1,3,4),(0,5,2)]),(33,[]),(32,[(1,2,3),(1,5,4)]),(32,[(1,3,4),(2,5,2)]),(32,[(3,3,4),(1,5,2)]),(32,[(3,3,4),(3,5,2)]),(32,[(1,2,4),(3,3,4)]),(24,[(1,1,4)]),(32,[(3,3,4),(0,2,3)]),(32,[(3,3,4),(2,2,3)]),(19,[(3,2,3)]),(32,[(2,3,4),(3,5,1)]),(32,[(0,2,3),(2,5,4)]),(8,[(1,1,2)]),(22,[(2,1,2),(1,5,4)]),(32,[(2,3,4),(1,5,2)]),(19,[(2,2,3)]),(32,[(2,3,4),(3,5,2)]),(32,[(0,2,3),(2,3,4)]),(22,[(2,1,2),(0,1,4)]),(32,[(1,2,3),(2,3,4)]),(22,[(3,1,4)]),(32,[(2,3,4),(2,2,3)]),(11,[(2,1,4)]),(32,[(0,2,4),(1,5,3)]),(32,[(0,2,4),(3,5,3)]),(32,[(0,2,4),(3,5,1)]),(32,[(0,2,4),(1,2,4)]),(19,[(0,1,3)]),(32,[(0,2,3),(1,2,4)]),(32,[(2,2,3),(1,2,4)]),(22,[(1,2,4),(0,5,1)]),(32,[(1,2,4),(0,5,3)]),(32,[(1,2,4),(2,5,3)]),(32,[(1,2,4),(0,5,1)]),(22,[(1,2,4)]),(9,[]),(19,[(2,1,3)]),(22,[(1,2,4),(2,5,0)]),(32,[(3,2,4),(1,5,3)]),(28,[]),(32,[(3,2,4),(3,5,3)]),(32,[(3,2,4),(2,2,4)]),(32,[(3,2,4),(0,2,3)]),(32,[(3,2,4),(2,2,3)]),(19,[(3,1,3)]),(32,[(2,2,4),(1,5,3)]),(2,[(1,0,2)]),(19,[(2,1,3),(1,4,2)]),(32,[(2,2,4),(3,5,3)]),(22,[(0,0,2)]),(32,[(0,2,3),(1,5,4)]),(32,[(0,2,3),(3,5,1)]),(32,[(0,2,3),(1,2,3)]),(22,[(0,1,4),(1,1,4)]),(19,[(1,1,2),(2,4,3)]),(32,[(3,2,3)]),(32,[(2,2,3),(1,5,4)]),(32,[(2,2,3),(3,5,0)]),(11,[(0,0,1)]),(11,[(3,0,1)]),(22,[(2,1,2)]),(24,[]),(32,[(0,3,4)]),(22,[(1,1,2)]),(32,[(1,3,4)]),(32,[(3,3,4)]),(32,[(2,3,4)]),(22,[(3,2,4)]),(32,[(0,2,4)]),(32,[(1,2,4)]),(32,[(3,2,4)]),(32,[(2,2,4)]),(32,[(0,2,3)]),(32,[(1,2,3)]),(32,[(2,2,3)]),(32,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,5,6,10,11,12,13,15,17,18,19,20,22,23,24,25,29,33,34,35,38,40,41,43,44,46,49,52,53,56,60,61],[0,4,16,26,27,31,32,36,37,39,45,47,48,50,51,54,55,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,32,64,1024,2048,4096,8192,32768,131072,262144,524288,1048576,4194304,8388608,16777216,33554432,536870912,8589934592,17179869184,34359738368,274877906944,1099511627776,2199023255552,8796093022208,17592186044416,70368744177664,562949953421312,4503599627370496,9007199254740992,72057594037927936,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,16,65536,67108864,134217728,2147483648,4294967296,68719476736,137438953472,549755813888,35184372088832,140737488355328,281474976710656,1125899906842624,2251799813685248,18014398509481984,36028797018963968,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 220 220 524287 33 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,35184439197824,4398054899728,288230925908574210,36028865738571776,4503608217321472,562951027165184,256]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,134217727]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[36,4,6,3,17,35,31,15,69,7,2,5,27,50,64,18],[42,22,71,183,73,9,44,117,41,179,11,63,97,49,37,34],[107,53,62,79,80,74,30,118,13,26,180,66,58,28,56,91],[39,116,59,111,109,19,54,12,68,51,0,61,98,55,108,8],[92,159,164,78,93,21,33,72,103,104,76,112,122,89,105,193],[224,47,106,133,138,194,222,57,226,227,40,207,14,236,46,81],[142,182,204,223,225,229,234,242,243,195,216,220,228,230,231,233],[235,237,238,264,77,125,131,135,146,176,211,213,218,221,32,239],[241,244,139,152,177,187,189,205,208,217,1,232,240,245,248,249],[257,258,262,263,280,281,299,310,130,143,165,178,186,199,200,210],[219,10,16,48,52,60,67,246,247,250,254,255,256,261,265,266],[277,279,284,286,288,289,290,291,292,295,99,301,302,303,304,305],[309,313,316,317,330,158,215,20,251,252,259,260,267,268,269,271],[272,273,274,82,276,278,282,283,285,94,287,294,296,297,298,300],[110,311,312,314,318,319,320,132,154,160,166,171,172,184,214,38],[253,270,275,86,293,306,307,308,315,321,322,323,324,328,331,333],[334,124,129,140,147,169,175,192,196,197,201]]
def stop_d_4 : List (List Nat) := [[w351,w4,w352,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [253]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 1 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w91,w4,w353,w8,w9,w354],[w39,w355,w2,w8,w9,w354],[w39,w91,w356,w8,w9,w354],[w39,w91,w2,w8,w9,w357],[w39,w49,w356,w8,w9,w354],[w266,w190,w91,w2,w358,w354],[w39,w359,w2,w8,w9,w354],[w1,w120,w4,w352,w8,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w360,w1,w4,w352,w8,w9],[w1,w352,w8,w358,w9,w354],[w39,w1,w352,w8,w9,w354],[w361,w1,w4,w352,w8,w9],[w1,w4,w352,w8,w9,w362],[w39,w91,w363,w2,w8,w9],[w361,w26,w91,w4,w24,w8],[w22,w355,w2,w41,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 4 [1086693826383]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w22,w91,w356,w41,w9,w354],[w195,w1,w363,w8,w364,w9],[w195,w1,w158,w8,w365,w9],[w366,w195,w1,w363,w8,w9],[w195,w1,w363,w158,w367,w9],[w368,w195,w1,w363,w158,w9],[w366,w1,w363,w90,w8,w9],[w366,w91,w363,w2,w12,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w130,w1,w363,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 1 [10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 25 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w39,w369,w1,w2,w8,w9,w354],[w369,w1,w2,w8,w370,w9,w354],[w49,w371,w4,w8,w9,w354],[w355,w1,w4,w2,w8,w9,w354],[w91,w1,w4,w356,w8,w9,w354],[w91,w4,w90,w8,w9,w59,w354],[w355,w91,w4,w2,w8,w9,w354],[w355,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 32 [1122278192324874547,14842570178975959860,17460416911549594539,14448402]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w39,w91,w2,w8,w9,w59,w354],[w91,w4,w356,w8,w9,w354],[w49,w4,w356,w8,w9,w354],[w360,w1,w4,w356,w8,w9,w354],[w372,w1,w356,w8,w9,w354],[w39,w1,w356,w8,w9,w354],[w39,w373,w4,w2,w8,w9,w354],[w374,w1,w4,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 67 [18087574960480580175,8636973889060058891,13189759848716696540,8001620053456895920,3509628691648037111,12469135085124451323,2178774294196255519,691390118907]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w266,w91,w2,w8,w358,w9,w354],[w266,w39,w91,w2,w8,w9,w354],[w361,w266,w91,w4,w2,w8,w9],[w266,w190,w91,w4,w2,w8,w354],[w266,w49,w2,w8,w358,w9,w354],[w266,w39,w49,w2,w8,w9,w354],[w361,w266,w49,w4,w2,w8,w9],[w1,w120,w4,w2,w8,w375,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 9 [18287199489728524043,236968996]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w1,w4,w352,w8,w9,w354],[w376,w1,w4,w2,w8,w9,w354],[w195,w0,w1,w8,w358,w9,w354],[w39,w195,w0,w1,w8,w9,w354],[w195,w0,w1,w377,w4,w8,w9],[w39,w91,w158,w2,w8,w9,w354],[w91,w158,w4,w24,w2,w8,w354],[w149,w91,w158,w4,w2,w8,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 30 [2592436431929964339,8320242390786342431,18128800476341145963,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w378,w4,w2,w8,w196,w9,w354],[w378,w91,w2,w8,w358,w9,w354],[w39,w378,w91,w2,w8,w9,w354],[w195,w0,w91,w8,w358,w9,w354],[w39,w195,w0,w91,w8,w9,w354],[w195,w0,w91,w377,w4,w8,w9],[w379,w0,w91,w4,w8,w9,w354],[w0,w91,w377,w4,w90,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 6 [9299369952730484217]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w39,w0,w91,w377,w2,w8,w9],[w0,w91,w377,w4,w24,w2,w8],[w149,w0,w91,w377,w4,w2,w8],[w361,w26,w91,w4,w2,w8,w9],[w361,w0,w91,w4,w24,w2,w8],[w361,w149,w0,w91,w4,w2,w8],[w39,w49,w0,w377,w2,w8,w9],[w379,w0,w1,w120,w377,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 7 [16119222198028072815,2700523792]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w39,w379,w0,w1,w8,w9,w354],[w361,w379,w0,w1,w8,w9],[w0,w1,w120,w377,w119,w8,w9],[w0,w1,w120,w377,w24,w2,w8],[w149,w0,w1,w120,w377,w2,w8],[w361,w149,w0,w1,w120,w2,w8],[w379,w1,w158,w8,w9,w354],[w379,w0,w1,w8,w12,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 12 [5462040473789930476,118665168566]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w361,w0,w1,w2,w380,w9],[w361,w121,w0,w1,w24,w2,w8],[w381,w0,w1,w377,w2,w8,w9],[w0,w347,w377,w4,w2,w8,w9],[w0,w1,w382,w377,w2,w8,w9],[w361,w26,w1,w4,w24,w8,w9],[w361,w381,w0,w1,w2,w8,w9],[w361,w0,w1,w382,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 17 [5408736236547667787,1894660070662537039,27]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w22,w61,w1,w356,w8,w9,w354],[w49,w0,w371,w8,w27,w9,w354],[w383,w1,w158,w8,w9,w354],[w384,w1,w2,w8,w12,w9,w354],[w355,w1,w158,w2,w8,w9,w354],[w91,w1,w158,w356,w8,w9,w354],[w355,w1,w2,w8,w41,w9,w354],[w355,w0,w2,w8,w12,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 20 [3976110165648493485,992268679502607375,220]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w22,w355,w0,w2,w8,w9,w354],[w91,w1,w356,w8,w41,w9,w354],[w0,w91,w356,w8,w12,w9,w354],[w22,w0,w91,w356,w8,w9,w354],[w22,w0,w359,w2,w8,w9,w354],[w22,w49,w0,w356,w8,w9,w354],[w0,w385,w2,w8,w196,w9,w354],[w386,w0,w91,w385,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 20 [13782338410850369500,12685271189855937268,64950739424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w190,w0,w91,w385,w2,w8,w354],[w266,w366,w1,w2,w8,w9,w354],[w0,w387,w376,w1,w8,w9,w354],[w378,w158,w2,w8,w12,w9,w354],[w378,w1,w2,w8,w364,w9,w354],[w366,w378,w1,w2,w8,w9,w354],[w195,w1,w158,w8,w41,w9,w354],[w78,w195,w1,w158,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 13 [1935346838298541494,1988878324855073]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w195,w0,w1,w8,w364,w9,w354],[w366,w195,w0,w1,w8,w9,w354],[w195,w0,w1,w363,w158,w8,w9],[w195,w1,w158,w8,w364,w9,w354],[w366,w195,w1,w158,w8,w9,w354],[w195,w1,w363,w158,w8,w9],[w1,w363,w158,w90,w8,w9],[w195,w1,w363,w158,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 22 [1463413964945822059,16232369708818587422,203467028696261329]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w91,w363,w158,w388,w2,w8,w9],[w91,w363,w158,w2,w8,w12,w9],[w91,w1,w363,w158,w2,w367,w9],[w368,w91,w1,w363,w158,w2,w9],[w91,w1,w363,w2,w8,w364,w9],[w366,w91,w1,w363,w2,w8,w9],[w91,w1,w363,w158,w24,w2,w8],[w149,w91,w1,w363,w158,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 33 [1581566661877378842,15808747464230383015,17639152629344259915,8011291299262255042,29398]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w1,w158,w2,w367,w9,w354],[w1,w363,w158,w2,w367,w9],[w368,w1,w363,w158,w2,w9],[w366,w1,w363,w2,w8,w9],[w1,w363,w158,w24,w2,w8,w9],[w389,w149,w1,w158,w2,w8,w9],[w390,w1,w158,w2,w8,w9,w354],[w378,w1,w2,w391,w364,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 45 [18265042629722734551,17282298576860184535,15783784161723906673,2295553577771653963,208806]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w378,w91,w2,w391,w358,w9,w354],[w149,w378,w91,w2,w8,w12,w354],[w1,w2,w392,w393,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 25) (nx := stop_x_5) (decHints stop_P 7 [8060277330938458043,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ (((stop_d_6_7 ++ stop_d_6_8) ++ (stop_d_6_9 ++ stop_d_6_10)) ++ ((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ stop_d_6_14))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_7 stop_l_6_8) (LevelN_append stop_l_6_9 stop_l_6_10)) (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 stop_l_6_14))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 115 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w1,w4,w2,w8,w9,w394,w354],[w369,w1,w4,w2,w8,w9,w354],[w369,w1,w2,w8,w9,w354],[w0,w395,w1,w2,w8,w9,w354],[w371,w1,w4,w8,w9,w354],[w1,w4,w2,w8,w9,w40,w354],[w49,w11,w4,w2,w8,w9,w354],[w91,w1,w4,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 186 [2535938956205351202,7143291162621518098,7392144630267754155,13488486162442150305,16225356273761169999,16261153808131502127,7073789288763857841,12733142575970517521,3761597526718947668,4476494446249331508,1447313673224678931,16232909622284630814,1383012073602159217,12759086288844494366,4681797915257582079,679852164802686971]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w91,w4,w2,w8,w9,w59,w354],[w1,w120,w2,w8,w9,w59,w354],[w1,w4,w356,w8,w9,w354],[w373,w4,w2,w8,w9,w354],[w1,w396,w4,w2,w8,w9,w354],[w266,w91,w1,w4,w2,w8,w9,w354],[w266,w91,w4,w2,w8,w9,w354],[w266,w49,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 200 [2269004417044393881,18148504943807692238,2844427091228721079,5411949878951275890,12818157670332331035,5907267716763566320,3742692655335176751,4917682591323407415,15225323568440309572,8623675584292796218,18307733018239088459,13488242105700233984,4229757572566447819,3204235397952664507,14034099266936251873,17369051285421375282,14369979744415623968,18103662347358305142,17803564285586010415,17807658387416546163,7366440897]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w266,w49,w4,w2,w8,w9,w354],[w266,w1,w120,w4,w2,w8,w9,w354],[w266,w1,w120,w2,w8,w9,w354],[w361,w266,w1,w4,w2,w8,w9],[w1,w4,w2,w8,w9,w375,w354],[w397,w91,w4,w2,w8,w9,w354],[w49,w397,w1,w4,w2,w8,w9,w354],[w49,w397,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 180 [4503520383044883191,6120778308305104674,3397756379257598255,16651065052585474737,1953343958375166497,15861426610997828381,5337234071179360119,17816040018866251514,8224729339332588738,1716699253104383767,8074799534379634545,7419431997259638562,869496058986067911,8629308580526062609,17082372264385717745,1445082709734003239,898447295278182599,50958]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w397,w1,w120,w4,w2,w8,w9,w354],[w195,w0,w1,w4,w8,w9,w354],[w0,w91,w1,w377,w4,w2,w8,w9],[w91,w158,w4,w2,w8,w9,w354],[w378,w91,w4,w2,w8,w9,w354],[w195,w0,w91,w4,w8,w9,w354],[w0,w91,w120,w4,w2,w8,w9,w354],[w0,w91,w377,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 187 [15255731320750157601,1230346035741668144,14338858058725266427,13922299597838736751,6912009539158289947,2220575440408088931,13914274697429630897,13659390121298314749,1258610393303683351,17380254815959982321,17707905355549307368,14969887358395931126,18091295265096691482,9202808644208497147,7814162160191805424,18288923911192079570,17833626432957992180,1253784102387868685,6856712843167550540,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w361,w0,w91,w4,w2,w8,w9],[w0,w1,w398,w4,w2,w8,w9,w354],[w0,w1,w398,w2,w8,w9,w354],[w0,w1,w4,w2,w55,w9,w354],[w60,w0,w1,w377,w4,w2,w8,w9],[w121,w49,w0,w4,w2,w8,w354],[w49,w0,w377,w4,w2,w8,w9],[w361,w49,w0,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 193 [9651524176444702993,8962464370424536284,1302524922069769340,12759279463587692577,6571053131127816119,441963356418429787,5445152438582759509,13325329623193992123,13262902215287804916,13911652303094591490,10866472769100756164,7453661208325916265,8414419552576687918,14467264558408689863,6980797539660627816,15123547035693091852,1109680764983750837,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w379,w0,w1,w120,w4,w8,w9,w354],[w379,w0,w1,w4,w8,w9,w354],[w0,w1,w120,w377,w2,w8,w9],[w361,w0,w1,w120,w2,w8,w9],[w1,w120,w158,w2,w8,w9,w354],[w379,w0,w1,w120,w8,w9,w354],[w379,w0,w1,w8,w9,w354],[w0,w1,w4,w2,w380,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 240 [13182992658915266540,3210558223310102776,17752965022486606531,9807464679655546294,1990856824177954587,5148765581080249247,13815921827159367776,5421134092545615542,6481980716172589899,16201652437656030027,7008080686888337729,13747923872359605857,13142925438439387633,859361456511871473,1958393130518280173,4961590136341503995,12983626230802968855,17548823185698574772,13406964419416497056,12813217796188242145,1368585976600965585,1998505877581578028,10070525661747395611,16649327962414992158,13273530821464640401,5425430499478770148,10089295]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w361,w121,w0,w1,w2,w8,w9],[w121,w0,w1,w4,w24,w2,w8,w354],[w0,w1,w2,w380,w9,w354],[w39,w0,w1,w377,w2,w8,w9],[w0,w1,w377,w4,w24,w2,w8,w9],[w149,w0,w1,w377,w4,w2,w8,w9],[w361,w26,w1,w4,w2,w8,w9],[w361,w0,w1,w399,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 203 [12750622058921579941,1110817970605605711,12751363996662828827,4928721060711997259,5454129077524261647,4975906282769460299,16479207922840721392,5425523694479367681,215611930218680543,12947914216013118267,338815317355248643,12991916546015689424,5424568842878488387,17779115287442859067,9180429828392470185,12751766014906009094,14900111053162527851,1100085647823992286,17025251869062810276,11958381610004333804,5701378446242792541,13021364893390216897,17632913858037095252,24049]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w361,w0,w1,w4,w24,w2,w8,w9],[w361,w149,w0,w1,w4,w2,w8,w9],[w61,w371,w1,w8,w9,w354],[w61,w1,w356,w8,w9,w354],[w61,w1,w158,w2,w8,w9,w354],[w61,w163,w1,w2,w8,w9,w354],[w0,w371,w179,w1,w8,w9,w354],[w49,w11,w0,w371,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 179 [7755024527325002304,1606102260593917727,1096619980007828239,1374129710516117754,16121723476693096419,7941028522096311104,5475782882556924127,8570553550209777419,8570888431494283019,1230642233935132863,18379044376752631163,1979312089788546032,2464331773682729697,5433067342598838804,4842533069127307487,5563142994740421155,5427103500393837779,1230381048095117131,2134584116143763723,24]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w49,w0,w371,w1,w8,w9,w354],[w0,w400,w1,w8,w9,w354],[w1,w401,w2,w8,w9,w59,w354],[w383,w0,w91,w1,w8,w9,w354],[w49,w383,w0,w1,w8,w9,w354],[w384,w1,w2,w8,w9,w354],[w275,w1,w158,w2,w8,w9,w354],[w275,w163,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 209 [13021330494313411651,17369183167824613616,2175546556476297649,10223556214615060961,846040243477274910,4229364073355274059,8874482821740660792,15110088787499345842,9422051916674347441,11212594765125655432,12083634789401344130,13383187027464231707,9813881835517821401,4072131481510515608,9476521402842455852,8883264421662568416,13294621132794375547,2481790454165401847,2243348651312454468,2469179557655722418]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w91,w1,w158,w2,w8,w9,w59,w354],[w355,w0,w91,w1,w2,w8,w9,w354],[w355,w0,w1,w2,w8,w9,w354],[w135,w0,w91,w1,w2,w8,w9,w354],[w0,w91,w1,w356,w8,w9,w354],[w0,w359,w1,w2,w8,w9,w354],[w49,w0,w1,w356,w8,w9,w354],[w0,w180,w1,w356,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 247 [14591407128309350642,17396138732028235257,12837995257595403159,6571739363269566898,2451448359066229675,13384169789986985216,9207591887773342601,4830318449728167949,11110188936768735871,6980350726582827145,4344648987463695744,4080334769676299,12820940045624018955,8866316114241962167,17669228493464019424,6128081741052988400,9439602281337778352,792645886932630584,12732308413193520064,50295009925183616,4661757987122332416,809584168312018052,1320206473378891]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w0,w180,w1,w2,w8,w9,w357],[w135,w0,w1,w356,w8,w9,w354],[w135,w0,w1,w2,w8,w9,w357],[w402,w135,w0,w1,w2,w8,w9],[w0,w1,w356,w8,w9,w357],[w402,w0,w1,w356,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 170 [343475071142380260,127420967091399552,4918828758549072734,270414661814857731,9799996084900349022,9223904907206085387,6773907196851284843,12731685786702365764,5700967874240004,4908366214202348008,9431823928060342543,13972521214271570884,4361802613596139699,4343772732173938656,13970199287661977662,6160867]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w0,w1,w356,w403,w8,w9,w354],[w404,w0,w1,w356,w8,w9,w354],[w46,w0,w1,w2,w8,w9,w357],[w0,w91,w1,w385,w2,w8,w9,w354],[w0,w91,w385,w2,w8,w9,w354],[w386,w0,w1,w385,w2,w8,w9],[w386,w0,w385,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 250 [3688643684417725195,14682640831001867019,36237157488439475,17511055008563465160,5425496355972006720,3751221153906034748,16269397899064119091,7749235609695274049,4739058908394293355,2355910491139742748,14323612922033711872,15204287586625551142,16085446161326451587,17681377525831365728,17296274412923807245,12470288345473878858,7338154897801194086,6728390347771047183,12254296085277009366,1107307096508640527,15055537871009215965,17752457293149939306,17435123788941424336,1107042122615168861,13692941]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w405,w0,w1,w8,w9,w354],[w405,w0,w373,w8,w9,w354],[w0,w91,w359,w1,w2,w8,w9,w354],[w266,w91,w1,w158,w2,w8,w9,w354],[w266,w1,w158,w2,w8,w9,w354],[w195,w184,w0,w1,w8,w9,w354],[w0,w91,w388,w2,w8,w9,w354],[w49,w0,w388,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 172 [4026603106680771043,3539325598156317022,2201663587634732593,593633389159953889,15194002687554949136,1258593417276997555,17365615696158054215,13196234203758058359,18106568881466571584,15067685440593283959,3940956108018004445,76842742212272952,2459083113016097792,6973285263896289792,25056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w0,w1,w406,w388,w2,w8,w9,w354],[w0,w407,w1,w8,w9,w354],[w0,w408,w1,w2,w8,w9,w354],[w49,w409,w0,w2,w8,w9,w354],[w410,w0,w1,w2,w8,w9,w354],[w0,w1,w352,w8,w9,w354],[w0,w1,w411,w2,w8,w9,w354],[w397,w1,w158,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 206 [2175344439676248097,18294006746862990305,2306513896625741392,95454316532708787,5101734221665552,2306249767872692225,1221941928459773483,11195954537884164182,10247465084200685814,136165596030251836,7927403932541795422,2178893097276689,15805019734362096130,14201358550191703515,8587646333250174997,2390986705961160667,105576555377017106]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w0,w376,w1,w2,w8,w9,w354],[w378,w1,w158,w2,w8,w9,w354],[w195,w0,w1,w158,w8,w9,w354],[w0,w91,w1,w363,w158,w2,w8,w9],[w195,w1,w158,w8,w9,w354],[w91,w158,w2,w8,w9,w20,w354],[w91,w1,w363,w158,w2,w8,w9],[w1,w158,w2,w8,w9,w20,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 253 [13381056076879123125,13390806092492046857,153213712041588149,17514223799490686812,12886967739269251120,13240318957115129783,12839219067485011383,12335668415836590375,2863080515353424811,18426826618578454962,4474558687183108930,18157136815800893371,13678997549507535131,5493859114502173489,16214309267924721089,18105310227455397810,12695613384888622011,13816957601594698491,1998466953556430609,9140035040255776481,13939191761946618993,10366144055643804068,13913746851690007318,17429336383193978621,14986852284434657178,8121973034842131216,5438056063406118727,993]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w1,w363,w158,w2,w8,w9,w354],[w1,w363,w158,w2,w8,w9],[w389,w1,w158,w2,w8,w9],[w1,w158,w2,w8,w412,w9,w354],[w413,w1,w158,w2,w8,w9,w354],[w378,w91,w1,w2,w391,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 197 [2089027506034014689,3323010093361650551,799126661973348727,1202792166275760497,3274417143405195531,16130615416137151191,4932600433808930369,8587517542025507959,14979328470523829037,2158366730573553216,11021559399781702548,15842380870878851447,1978331349414670615,1662351070467027671,18379043917660231441,13238818717612014576,17359884728937714887,140507952203117362,14131726411369132847,162535245976367]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w378,w195,w1,w8,w9,w354],[w378,w91,w1,w24,w2,w8,w354],[w149,w378,w91,w1,w2,w8,w354],[w0,w1,w2,w55,w414,w9,w354],[w415,w0,w1,w2,w55,w9,w354],[w0,w416,w1,w8,w9,w354],[w49,w0,w1,w2,w392,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 206 [3882523102977004003,6778405286571794782,4438608711270603581,12745676029251099421,12880806077210407354,1987265300270881681,3390835849525053723,2814174512458626004,5457038161424211773,1491587903330651835,4576986089508434251,45000626057557177,1117158015150133323,10068845074633701400,13477038379744607160,16984395720549970193,16376746300018506641,10003814988707259202,2198297311189056542,11343278408527825098,1500902114244309,842522779792245132,0]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w0,w1,w2,w417,w392,w9,w354],[w418,w0,w1,w2,w392,w9,w354],[w419,w0,w1,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 115) (nx := stop_x_6) (decHints stop_P 97 [18139016770017265402,562040747981847430,13599670670667267259,842187149216374635,9196363306281295040,13167335413051488255,24027284200491974,12685738323394689008,1577137356684528572,423653778212119390]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)))) ++ (((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12)) ++ ((stop_d_7_13 ++ stop_d_7_14) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12)) (LevelN_append (LevelN_append stop_l_7_13 stop_l_7_14) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 133 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w0,w1,w2,w8,w9,w394,w354],[w420,w0,w1,w2,w8,w9,w354],[w3,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 189 [12768128307080216354,194464105603533584,1601107445121822,9731698596211253339,16285104578039521760,13345028997663207701,16076611871007158709,743464517457254768,797331958241718242,12946496396698127121,1988651089085020474,2662226762344866074,2323644244724427551,13504806809510224222,16258392002745798134,12817714276776258353,25252641691]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w49,w3,w0,w1,w2,w8,w9,w354],[w11,w1,w4,w2,w8,w9,w354],[w1,w4,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 209 [3533964210142900491,16265607041885866923,1860427486213052612,1225454092165988120,16289813495003814320,16236037892383577523,15130653434902057715,1605047584844825057,6713947076570062356,13496086446236135647,12974602224715293003,4603224242623545584,8377107904129447793,68887832055312399,11742080565775299652,1100923501533193335,68878562583904496,2590704541682595835,69525350298961015,1081135796763708279,8610029078309905008,32116]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w266,w1,w4,w2,w8,w9,w354],[w397,w1,w4,w2,w8,w9,w354],[w0,w91,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 220 [17501557639446729954,12907923268690108945,13978434191090465466,12043458006482089023,15417160674063369082,12091399152049845262,12930867223718023076,12285080326496533055,3369504038720512743,17010696380104138590,18171768675053222705,4525769210168425426,4286647598440201787,17021129270251205557,1315405263783448123,16283550341066854674,1273652354967540799,4257612149917689331,12966334033091563835,13267066595179042753,3133577332426311350,13843533842736950016,2762]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w91,w4,w2,w8,w9,w354],[w0,w1,w4,w2,w8,w9,w20,w354],[w60,w0,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 239 [16222914907005246497,14396542118024366001,12895970944685164477,11067999931738683321,1963310363698711233,14394044002478222460,13875764653588395005,14394857422858024134,14177635933629172426,1497377709062323351,2841974847906559169,7356936099876578854,9286254028150703814,7089334342365918822,15087340650634543616,1246155021486547718,1301843903921208189,12906966848519477953,1590812666459278099,18127288808324021051,4579827742579691895,1006696214147154940,6740762238128008,659292094945]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w49,w0,w1,w4,w2,w8,w9,w354],[w49,w0,w4,w2,w8,w9,w354],[w0,w1,w120,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 283 [432950734286636130,5420986965357374310,13438003394277086134,833712513417786905,7574885298961989387,7812644145180993823,14311709955710577942,14773498594223148896,803343539517583462,7810937364649981548,7785710858224977442,823187204850756716,13380398038327097615,836276015852196336,924075410863397740,10517754497745259532,462864025165717702,10307726207707272697,16798158956204592239,897606970771556545,5242401934737983311,4905092836338320428,17385670574635631919,16642061933462334694,14899366826661932134,5425495218865176266,4985341005877044795,13156217713875539005,9651447404461572786,5174180401908]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w0,w1,w120,w2,w8,w9,w354],[w0,w1,w2,w8,w9,w421,w354],[w121,w0,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 256 [11278126458239169659,956931886556639867,8356352345784403892,3108241492168440644,17353828606193443504,940491727084268773,1971269673740868428,15352005814717263707,1020998656538174961,4399177655389311052,13055822426291623215,16023685242649892033,940491589156204976,9430611151404033100,16194185624036234886,12684685150762573442,1528345596198917,5790605123311951621,1301949458640033024,14898799587691668009,12950464778332617534,2182354469016557155,7391569135604626505,5566242778587354617,4899991462024400191,339099530453185359]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w121,w0,w1,w2,w8,w9,w354],[w0,w1,w377,w4,w2,w8,w9]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 179 [2315446152360800288,361138650118881536,6043924287381820400,4760095964454125648,4818924234586669583,14789260344809128416,16200568126710907616,15254955814780576837,4878610946410301399,11989627282221056948,8015082853478720980,1025525447795333372,13248081293656115157,17035828507832909219,4272214304016254571,17022276199679128635,4317942685699619659,4930379]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w361,w0,w1,w4,w2,w8,w9],[w0,w1,w2,w8,w9,w422,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 123 [5049691747010256443,16437640691185566433,2178441915251574001,5078922354908129521,17605384260867761908,11465666873869485701,14979568550905640409,1125048677626513456,2165055905671687692,1601107439682435,16185075387256463451,345054913057]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w0,w1,w423,w2,w8,w9,w354],[w61,w11,w1,w2,w8,w9,w354],[w61,w1,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 184 [3103743078144579554,17493014129415467022,3596755607302719757,13372624575932357523,11934717280942362097,1960072143168024741,1308271621028160419,17531968265961745183,12946494879610167721,3223341146611333435,1005396443785209313,16326157152241639257,10439075384617798449,12773352794334400693,3716476481144299168,3358060491115358201,5306470311399434564,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w61,w0,w91,w1,w2,w8,w9,w354],[w61,w49,w0,w1,w2,w8,w9,w354],[w11,w0,w371,w1,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 212 [13239106792777153297,14389253832338867894,1450177783253875911,4430153878715050335,17380254815962929081,1004832000838826253,15448018058842018169,15450836645529919531,12737985417630345321,76608658966578796,12350666945243093858,17394609873534383670,13380646811667110157,1592109779755053232,16238657618199187917,1261308409979984627,3545143376563255793,3797482351671709492,14554192725769401615,6779242416392172001]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w0,w371,w1,w8,w9,w354],[w424,w0,w1,w2,w8,w9,w354],[w11,w0,w1,w2,w8,w9,w40,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 170 [3760974026348171747,1390789924050187535,13912608273899707123,1693098463641579291,1517672345509367582,16256940326533222641,5898012442886518196,13928808262414175729,16257504141022401813,13371675153440419887,5107393943647755793,15640434780076382511,135575219672811537,4905564590379471248,17947427335991018050,6986409098794554256,254283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w0,w1,w2,w8,w9,w40,w354],[w11,w0,w179,w1,w2,w8,w9,w354],[w0,w179,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 234 [5280831512572931905,1288099999613207264,5620785419677276184,2198566043431993858,6260103537698550496,22619018601975808,5553304809136755009,1806245949931985823,2455659831089054286,1095734612749914817,3004683672217760950,11176161942721639092,5310623137306462644,1948124877302286772,15398288389196947755,16929522133582946100,1968443579845137183,1377853748316032272,5570163229060698513,13914084031169934111,17371262389361127928,454105905]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w11,w0,w91,w2,w8,w9,w354],[w11,w0,w1,w2,w8,w9,w20,w354],[w49,w11,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 177 [6778498058944621585,1319009402812997855,14392879602058990097,1143379374016018365,14677689541250981401,1351819720372391410,2168041297631886110,4183265195608635423,1227282623169042129,1202761551758536976,819924320552292107,2612810211300521487,813850755760730379,15123476367994131983,13976342516179497209,2238483632926425104,2238483675885935037,16660500759]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w49,w11,w0,w2,w8,w9,w354],[w0,w1,w401,w2,w8,w9,w354],[w425,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 217 [804368281419618571,861866618659059983,17924883907255277343,10446397401267637242,17435122316401938673,12817574397432242165,2277426620563828921,17924636238731590071,2202531932732460913,17723669592469672332,16324442044215924511,3200570836340174959,7650316926566752966,5963722184155607914,13071593323850501622,11916703516635194034,11793582973485002853,1264990233038498979,9947872482953991601,1158780806384144657,18085014665219282197,16261153808131502561,6464676273073]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w383,w0,w1,w8,w9,w354],[w275,w1,w2,w8,w9,w59,w354],[w275,w0,w91,w1,w2,w8,w9,w354],[w49,w275,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 235 [4229912743641821666,12465576595148126264,16904253022105369295,9160988679744317937,2778966428204154408,4072131655941365806,9484019870143143724,2389687514476568707,8867891280519834491,10190374350360350251,7058864087580048235,9158986839520672636,34621484332907307,15110475814169915827,15009455262638657969,2745956739508638401,2459294817932915122,3459373341482130203,12804245777248623531,721052788034575111,11239561469734853392,14519475154398977435,76591546410705904,10383941871498956443,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w184,w1,w2,w8,w9,w59,w354],[w0,w91,w1,w2,w8,w9,w59,w354],[w49,w0,w1,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 184 [16304237014116354372,15325954942647010739,153695224330755594,16283119123867583102,2173854621995327,9853172713306193947,11236493286439591043,491601719724784,1941192788905165067,16148764805091584768,17096278606608386803,13885919004451668548,2017806331524350129,13294820398961045984,11591996067750648720,4247042049473249469,11591984019309370624,223201008229901]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w0,w180,w1,w2,w8,w9,w59,w354],[w0,w180,w1,w2,w8,w9,w354],[w135,w0,w1,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 227 [9529812404875183170,2033519267848127636,851192433329589003,13110120033915964190,13614394586911672320,1446236091249783264,8883265470571028892,76631595502225332,17388733903529906462,193971581055209916,2169555510972716304,629241536702321120,76609575314329728,4072098633634417454,1156020066283375388,700670674116821472,9502607309638665216,17294121348636870896,11522882277597411]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w135,w0,w1,w2,w8,w9,w354],[w0,w1,w356,w8,w9,w59,w354],[w0,w1,w356,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 230 [3891112943519183910,4603793051896667069,2314897921545224046,11169021982022835839,12975139474248058438,1220773483858563321,6984589758201321088,1220494147868036735,1085631942878099645,1085632371971133185,4049918354415365633,3315843408320869443,17501054444970457219,4339273079264043189,17501054595201270496,20533243165794452,3490064614110150467,233225054613418941,14104142357095235648,12610108590994199795,233124292990876675,13876980250735526016,3015619]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w0,w1,w2,w8,w9,w357,w59],[w402,w0,w1,w2,w8,w9,w59]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 106 [14574846606880055780,12732170823805043713,13947417168647684548,3315651017042937985,14696054946773512299,5268725306614634464,1135998097552066606,10317185093464080872,3315932490945913282,360293665411751688,28]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w0,w1,w385,w2,w8,w9,w354],[w0,w385,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 125 [1096079688577654754,10358549684602454268,12296516298080306677,13903568327209792256,2162107107030478693,6155007090362024630,261349531633496832,16297975785471347727,17739609610025381935,12294945733298884450,11565247877046536111,3317640422306352899]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w0,w373,w1,w2,w8,w9,w354],[w0,w373,w2,w8,w9,w354],[w266,w184,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 182 [503878962202677730,7562407282189119969,1288048533306077521,1923337208925847595,2021853529925292817,12898342386902572545,52636991023725370,18312549925851828268,13769948485975191809,12898608584637288210,868914423484623674,12103743054516595696,11300825873222995938,11074596990816372867,12744954091711365666,3449901914806932169,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w266,w0,w91,w1,w2,w8,w9,w354],[w266,w49,w0,w1,w2,w8,w9,w354],[w0,w1,w181,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 248 [17694361645607749552,7057149440906297541,10322881520498378271,3405838096354412791,12684301967884269499,2248290909220438023,17501214384824719100,1652830739806383894,30504892209233104,11815825843750240945,13380803295418452992,5750314434516801969,1004528120239357146,13380809480589140171,5695276759613676425,4928170201294152954,10706345578656195083,3110690556940489876,3110688570917377629,13130634791859479222,6247893007206865813,6437342776231223851,17431566864514502406,2203913543422438157,512879439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w182,w0,w1,w2,w8,w9,w354],[w184,w0,w91,w1,w2,w8,w9,w354],[w49,w184,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 230 [12779876614893908257,1302966482624647957,4688270392300802064,17591328566881087761,1868453027172643872,1290769257307552542,1242999963692677918,12804051648501785266,10937109804540342498,1964133557789752347,2164369735686948,11165297704261300659,14969994968387243004,14491205912996093199,4693421658545087684,12335361723149327137,122089503597773595,7039408380205530139,10432761836738819627,795730930002758683,49569471878770843]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w0,w1,w388,w2,w8,w9,w354],[w409,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 156 [16208525300179555554,13471956069515148062,17153929761421723824,4314727784940369328,13122929382481126325,6032771311017429762,10019962714406843840,16180178934212833419,2166832119960118562,1522145416612764507,932559587839645199,1306708020773303744,8146283765182434,12683098858281012107,436568105230764806,48270219]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w0,w1,w2,w8,w9,w375,w354],[w426,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 133 [2474695131998019362,135604329925304914,2026062662838649134,4746516028487592752,6260103562030766854,2449960121464279040,6630706371519872514,756464273777234,18158519195211422467,2720262481003029072,16149622625720796414,5489080625973]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w397,w0,w91,w1,w2,w8,w9,w354],[w49,w397,w0,w1,w2,w8,w9,w354],[w0,w91,w1,w158,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 239 [144805809975591440,481903854694236177,920915781356355691,17400521454548763198,2238621075045618004,2162099234129252580,7714683754354070805,10672950965337972752,3459498554368731910,96176254868386847,12637101782851738352,12684899198224502795,17992972098959614972,700798722903977922,57362750011853568,2144242944607719696,18023365158276832623,16220691513059564528,14959851424955049908,14826941836092853011,7746500397576028426,195847346024073323,135612599229084336,40092]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w0,w1,w158,w2,w8,w9,w354],[w91,w1,w158,w2,w8,w9,w354],[w1,w158,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 240 [4943900027596850193,4967738965563296196,3239289386990614516,797770531143434721,1202754797636882609,4923617859238900766,3117126746354524660,13097687355326487620,1496278755821532349,12762555645912003777,16224656560658388173,1230836867605842369,17861676421073672735,16239121407290040790,13671274399443052997,2252326555849054193,2205668547544013598,7931328990402437403,1882251488602447636,11249453937488425435,17619195143638436292,17371036731295265928,16847326057453597981,13411679704125653266,5899453025432219933,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w378,w0,w91,w1,w2,w8,w9,w354],[w378,w91,w1,w2,w8,w9,w354],[w378,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 188 [12817715232214448913,12746910410549409463,2310631038801201095,6852140940559219489,2268474436832927251,13105786608265443248,1161664954536893114,10651322154545701275,12759038528952834289,5899436200264446935,1276692957348214710,8439168587224034190,14776593987263394065,15831808086047325153,17985215130588873203,1998351052840867101,2239162787362121185,12335889125349531408,10385196371588758195,177135744057849]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w195,w0,w91,w1,w8,w9,w354],[w195,w0,w1,w8,w9,w354],[w0,w91,w1,w2,w8,w9,w20,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 199 [16238600168465253112,15602896340603043281,17379757035992965512,18289418553836795165,9084244790758748130,9086187147292122671,13679927264340221487,16353436168523832849,2734173230934277587,4156602819285283603,11463945638764461073,1287434648390802968,368715774464998621,554136307296704793,17404180009883598992,9303876835401454044,3098758026423497089,844055530732793345,138550276768448]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w0,w91,w1,w2,w8,w20,w354],[w0,w91,w2,w8,w9,w20,w354],[w0,w91,w1,w2,w8,w412,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 180 [13526855855870019553,3142969244006789120,9228160100236070955,643152793209387101,1360105790975488017,7926873136381385977,1283957034689043977,9358527316218785821,5484505685758566430,5476742296852831729,7740299076537417851,5836670738206845713,24014433730712853,1288047165877263552,8992563657259267760,98618368]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w413,w0,w91,w1,w2,w8,w9,w354],[w52,w0,w1,w2,w8,w9,w354],[w0,w197,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 255 [12686658614643590336,5481409044881107718,5476742296853880305,14724636704248631552,8092771006939473,2620534008868179984,6576860966882591412,4746833951594927156,5268725306420911106,9421732748856516734,651615231122541485,576613413887683595,5405639013246091487,7946673097742344365,2604225176509891040,4923617859238900753,5862563296886150292,12470662535983775825,5440367053149045425,12685180072009698008,48238852]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w0,w1,w2,w55,w9,w354],[w0,w163,w1,w2,w8,w9,w354],[w0,w1,w427,w2,w8,w9],[w49,w0,w428,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 282 [2159908764916451313,76719565033044389,12790488091295060977,9889764117276962818,36292752958327103,5309993218561081967,2448186101108963764,14409746630959188404,299969429246331316,6578723174777768916,3959865100811852612,5027165253369386068,8012169690583156037,3528783487455672051,1090418800579887887,10101841212292866547,16361356388820513551,12690766355703593153,12307189253324605624,7776318770915576523,3155894139536272235,10018451482278374144,12686278130575127008,16116352040697859254,11343278408523909824,2163228723252083893,707082802817964940,12736194391501897885,1288047085912538636,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w49,w429,w0,w1,w2,w8,w9,w354],[w49,w0,w1,w2,w8,w412,w9,w354],[w413,w49,w0,w1,w2,w8,w9,w354],[w0,w1,w2,w392,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 240 [7549721848172580864,96488028744933386,72340173324899600,6917810506912825601,728330383889797473,417650977176730064,12682418048491440896,11208343230926050652,1004323265638746880,914241555489886396,121616422815141067,914403389827211419,13389212805612298252,14627715554733577910,129420818814862677,1918865548264655646,13087463725133949931,5037872464862808,7776427839156212191,5899467403228283115,2452898589831182]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w0,w1,w2,w8,w9,w430,w354],[w431,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 149 [138181585192819361,1635121142274458158,23327309244584427,7776427839150272592,6260103537698550496,1413826038747136,5776710968541446146,12682224513132638256,11640397683433014540,14684845215230716698,12820365713918517260,13598250488805985308,63900966406]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w0,w1,w2,w8,w9,w432,w354],[w0,w433,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 131 [16149537413570408929,16167379367152844834,12687168259486650386,12696457599545947838,17316340940370804741,2305878194934112384,14734910927454023184,1153009809518263500,5769111466264954288,85011906897662944,18306763585359674398,4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w0,w1,w2,w8,w9,w434,w354],[w435,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 191 [210239179230746209,628445980534385312,3125501102261363041,13742380976237490912,12926938685906095798,15478879412036502966,10055138112807818838,10040975344258798256,1224981371019202565,1261273226686436785,10040968905043759441,16927741735652429829,35483511874953218,16933688028042104305,16767019064394247019,10055139453560746000,2332037120]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w0,w1,w436,w2,w8,w9,w354],[w0,w437,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 133) (nx := stop_x_7) (decHints stop_P 210 [16954405829994441313,724177713055361899,7016996476043178144,12721268298380784075,13165629466045364408,78075138336146277,13081702412059370757,16963876082044394680,14627704821297212160,9003048740852381872,13168157049766355233,720760438430092982,12779908552300989323,1282423153999425813,6390610831818625361,2162257563445364107,14755683264533934081,558599783022857911,3163437075648]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3)) ++ ((stop_d_8_4 ++ stop_d_8_5) ++ (stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)))) ++ (((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12)) ++ ((stop_d_8_13 ++ stop_d_8_14) ++ (stop_d_8_15 ++ (stop_d_8_16 ++ stop_d_8_17))))) ++ ((((stop_d_8_18 ++ stop_d_8_19) ++ (stop_d_8_20 ++ stop_d_8_21)) ++ ((stop_d_8_22 ++ stop_d_8_23) ++ (stop_d_8_24 ++ (stop_d_8_25 ++ stop_d_8_26)))) ++ (((stop_d_8_27 ++ stop_d_8_28) ++ (stop_d_8_29 ++ (stop_d_8_30 ++ stop_d_8_31))) ++ ((stop_d_8_32 ++ stop_d_8_33) ++ (stop_d_8_34 ++ (stop_d_8_35 ++ stop_d_8_36))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3)) (LevelN_append (LevelN_append stop_l_8_4 stop_l_8_5) (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12)) (LevelN_append (LevelN_append stop_l_8_13 stop_l_8_14) (LevelN_append stop_l_8_15 (LevelN_append stop_l_8_16 stop_l_8_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_18 stop_l_8_19) (LevelN_append stop_l_8_20 stop_l_8_21)) (LevelN_append (LevelN_append stop_l_8_22 stop_l_8_23) (LevelN_append stop_l_8_24 (LevelN_append stop_l_8_25 stop_l_8_26)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_27 stop_l_8_28) (LevelN_append stop_l_8_29 (LevelN_append stop_l_8_30 stop_l_8_31))) (LevelN_append (LevelN_append stop_l_8_32 stop_l_8_33) (LevelN_append stop_l_8_34 (LevelN_append stop_l_8_35 stop_l_8_36))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 104 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w3,w0,w1,w2,w8,w9,w354],[w0,w1,w4,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 188 [17463593427071595234,17447598215673303569,12849422993443660291,3578972126728811048,9435482591419174385,1417289432023380449,11608850534267015073,4980772465868448026,212834677467248431,2653168368473059906,212270052507106847,13641355939426577580,428755813284123635,4624918616091632703,4988590967781829723,17605691549007539535,14145703850517348130,6648809894341490117,3435123861433068603,4311338724483640000,2879877072272719]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w61,w0,w1,w2,w8,w9,w354],[w11,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 186 [17463593427064255202,5900495049747223057,2462394919966155301,17501783046834824485,13453278903660700177,17424672274177871674,12335898994656042884,10975170740272839347,213110942510943737,6582981676239884834,1395960842330240433,1540499830482093813,18342927213271643231,17591724340080394587,1091036747525988945,8282485938561754150,1188940343223076593,3408487084973224319,1895297414100639991,1100837704414138273,691932295446]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w275,w0,w1,w2,w8,w9,w354],[w0,w1,w2,w8,w9,w59,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 185 [12818081208292733922,5911521101923165621,2463256937834398962,3882709791537833253,1005658273207266219,2209120729938575181,18030788601082231475,3405388330217478411,4777143540059098921,2461201948155519055,152040742564692980,2019002755540835288,17305628709556847487,2025501350790606882,502292130778829248,6593391924694611103,17294315271041167471,5693945210577689604,7634410755518635008,414425147929287772]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w266,w0,w1,w2,w8,w9,w354],[w184,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 187 [17689891025452791010,5913774259002548905,17448442365726183202,15128198844641321478,17789847392427832034,13809430276061913703,747316707316415475,4181592506135949482,4819038534352545008,13022713876360656959,10787347746979094418,18210574168567566143,6676019510916686373,4769244120243913282,17578727757547972671,10356308608719909151,18229636292675108811,11093491572725120970,10375343335731405087,12081686507467]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w397,w0,w1,w2,w8,w9,w354],[w0,w91,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 172 [3431498998406587733,5932740576883661602,17447674972599114831,16523194794123838887,16509705807796182563,17718721538343090161,9160636483523386945,12619561041579187197,18027649760368868082,18388140235179880741,8645045653692468321,10165383785612385151,10211341326819744526,14929185580556555439,10021939741576801116,3395485364541790417,16334882341401459919,5660405215016001040,14768144094891642129,80200252509201]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w0,w1,w2,w8,w9,w20,w354],[w60,w0,w1,w2,w8,w9,w354],[w49,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 285 [9808701415721870329,17305521413316038509,17872208362993164322,7918733661917683585,15005478298435776655,9799981053609772758,7855887993240487967,16496780947866283272,12684061593218994000,626088655067153074,15181953969707283122,14119547550808353544,16334780090580413264,5787278388169999696,17914263243526707376,1227513026531454848,1733624649916104464,10105936899377115179,1227446334223517711,12889320835684270320,3110616125710215970,17489081221389662239,13046412539510205296,13065701975297413810,6882340667862494034,8139516458166076400,17897247349182286622,18211638250483375943,14636158914549714828,14662309424307064363,13597184280008652559,14633598927711727868,152818102472478]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w0,w428,w1,w2,w8,w9,w354],[w429,w0,w1,w2,w8,w9,w354],[w0,w1,w2,w8,w412,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 209 [1918916082234329888,6485361472282782699,13092064771656967563,280872399431622328,10040932636705747083,7705660192380250901,13072543353199440869,13096569469009653336,13092064771656996136,10018731297915952824,7776338461865650928,12762737352777263979,10040686309080951574,12820303753165846245,6668458988062291646,2186697318061572747,10055132680043588587,16036037452676015,13309747377135834767,18327598154765785870,37394680582]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := [[w413,w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 104) (nx := stop_x_8) (decHints stop_P 65 [13308181659961297696,13308151161269844984,6393393945847203256,729124328523608554,2188387364948272544,16960090783467177103,50958661151488]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((stop_d_9_0 ++ stop_d_9_1) ++ (stop_d_9_2 ++ stop_d_9_3)) ++ ((stop_d_9_4 ++ stop_d_9_5) ++ (stop_d_9_6 ++ stop_d_9_7)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) (LevelN_append stop_l_9_2 stop_l_9_3)) (LevelN_append (LevelN_append stop_l_9_4 stop_l_9_5) (LevelN_append stop_l_9_6 stop_l_9_7)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w1,w2,w8,w9,w354]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 44 [2187486059089424447,2275150276701673205,5901322745815228925,3743124209431672175,6477789451010699359,17678105311827678575,34]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 3689115834254295022
def wit : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [11, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 37) (p2 := 53) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127640__k13

theorem PEqualNP.Outside.V_meta_127640__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689115834254295022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689115834254295022 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127640__k13.upper, PEqualNP.Outside.V_meta_127640__k13.lower⟩
