import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127322__k13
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
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18374966859414961920
def w6 : Nat := 9838263505978427528
def w7 : Nat := 2459565876494606882
def w8 : Nat := 3472328296227680304
def w9 : Nat := 11574427654092267680
def w10 : Nat := 17506321826814554866
def w11 : Nat := 12153149036796881064
def w12 : Nat := 14916149568230969088
def w13 : Nat := 10127624197330734220
def w14 : Nat := 4919131752989213764
def w15 : Nat := 6845575888801652480
def w16 : Nat := 13889313184910721216
def w17 : Nat := 1012762419733073422
def w18 : Nat := 17216961135462248174
def w19 : Nat := 723401728380766730
def w20 : Nat := 14472538235963230424
def w21 : Nat := 18422818335611355050
def w22 : Nat := 14738254668489084040
def w23 : Nat := 18085043209519168250
def w24 : Nat := 3684563667122271010
def w25 : Nat := 17197820544983690922
def w26 : Nat := 12316969972951591662
def w27 : Nat := 18394107449893519172
def w28 : Nat := 19140590478557252
def w29 : Nat := 5787213827046133840
def w30 : Nat := 14699973487531969536
def w31 : Nat := 57421771435671756
def w32 : Nat := 9857404096456984780
def w33 : Nat := 6124988953138320640
def w34 : Nat := 18378344610675883788
def w35 : Nat := 14754017507706719424
def w36 : Nat := 1084258154755919628
def w37 : Nat := 18432388630850633676
def w38 : Nat := 1080880403494997760
def w39 : Nat := 12153241756550888700
def w40 : Nat := 18446462603027742720
def w41 : Nat := 6148820867675914240
def w42 : Nat := 18374686483949813760
def w43 : Nat := 6269106340270987008
def w44 : Nat := 6293499005738876928
def w45 : Nat := 18379471558555009024
def w46 : Nat := 67253750442421998
def w47 : Nat := 17433980550169882864
def w48 : Nat := 18302049378547658992
def w49 : Nat := 17726151576063570160
def w50 : Nat := 18302062624226802940
def w51 : Nat := 3544667365259161648
def w52 : Nat := 14767002937602273006
def w53 : Nat := 12317044739742297838
def w54 : Nat := 3689292520605548544
def w55 : Nat := 3674937296789962752
def w56 : Nat := 17940362863843014904
def w57 : Nat := 8574853692509913088
def w58 : Nat := 8608349214746279936
def w59 : Nat := 18413117198488340616
def w60 : Nat := 12249977906276641280
def w61 : Nat := 3674993371882992384
def w62 : Nat := 12297641735351828480
def w63 : Nat := 17149969068787297792
def w64 : Nat := 6076574518398440532
def w65 : Nat := 66992066674950382
def w66 : Nat := 71776119077928960
def w67 : Nat := 18226345803934399728
def w68 : Nat := 18229710309516177648
def w69 : Nat := 18302908165848628736
def w70 : Nat := 17149707385019826176
def w71 : Nat := 1296755218007916544
def w72 : Nat := 17149987760484974336
def w73 : Nat := 1229764173535182848
def w74 : Nat := 17149970090989514478
def w75 : Nat := 15986934255957377024
def w76 : Nat := 17651002172490708212
def w77 : Nat := 13527405908887011328
def w78 : Nat := 13310591802206107832
def w79 : Nat := 3617008641903833650
def w80 : Nat := 14829453952533974476
def w81 : Nat := 14902075604643794638
def w82 : Nat := 14844090874664635904
def w83 : Nat := 17207390840222969548
def w84 : Nat := 6196671613727866880
def w85 : Nat := 15982393049595305420
def w86 : Nat := 15982374357897628876
def w87 : Nat := 17721929451411927280
def w88 : Nat := 12321567108377804800
def w89 : Nat := 17216923606038006988
def w90 : Nat := 17149931685391944704
def w91 : Nat := 15987159432502824140
def w92 : Nat := 17723336826295808240
def w93 : Nat := 18422724877122972330
def w94 : Nat := 48038393173158570
def w95 : Nat := 14973571339666640844
def w96 : Nat := 12369888076039367594
def w97 : Nat := 12153711995340368042
def w98 : Nat := 217017207094444032
def w99 : Nat := 18432332555757604044
def w100 : Nat := 57646071807790284
def w101 : Nat := 3746713415867891712
def w102 : Nat := 17149894301996591616
def w103 : Nat := 13527593556008217258
def w104 : Nat := 14718964544429114436
def w105 : Nat := 17364467268972116730
def w106 : Nat := 9857478863247690956
def w107 : Nat := 18226332609794863344
def w108 : Nat := 12259398667934507554
def w109 : Nat := 17365032426538859772
def w110 : Nat := 8574984534393648896
def w111 : Nat := 14757170082422194176
def w112 : Nat := 18374403900871474942
def w113 : Nat := 1224997790627664128
def w114 : Nat := 17216698429492559872
def w115 : Nat := 15924971278159633664
def w116 : Nat := 18014673391583296000
def w117 : Nat := 360293467831665920
def w118 : Nat := 17654379923751630080
def w119 : Nat := 18082228416801733360
def w120 : Nat := 17721934948970067440
def w121 : Nat := 6124895494649937920
def w122 : Nat := 6125175870115086080
def w123 : Nat := 12250071364765024000
def w124 : Nat := 18158790778715962368
def w125 : Nat := 216176080698999552
def w126 : Nat := 144680345676153346
def w127 : Nat := 18229445395933298688
def w128 : Nat := 12587190073825341102
def w129 : Nat := 17216886076613765802
def w130 : Nat := 14700029562624999168
def w131 : Nat := 12658122850304700330
def w132 : Nat := 12249790989299875840
def w133 : Nat := 14699749187159851008
def w134 : Nat := 3684788551609941930
def w135 : Nat := 14766740961777025194
def w136 : Nat := 47851476196393130
def w137 : Nat := 66991774617174186
def w138 : Nat := 17207315197258934784
def w139 : Nat := 18037191733322775120
def w140 : Nat := 14468034567615334600
def w141 : Nat := 2459715994191571626
def w142 : Nat := 3675217672255110912
def w143 : Nat := 14738029784001413120
def w144 : Nat := 18398611856975790080
def w145 : Nat := 13475050463695011584
def w146 : Nat := 18432387754677305088
def w147 : Nat := 12316969680893815466
def w148 : Nat := 12259548785631472298
def w149 : Nat := 1085086035472220160
def w150 : Nat := 70369817935872250
def w151 : Nat := 18422537230001766400
def w152 : Nat := 17364456273855836410
def w153 : Nat := 18085032171453214960
def w154 : Nat := 9838113388281462784
def w155 : Nat := 4919056694140731392
def w156 : Nat := 57420895262343168
def w157 : Nat := 17365863605790044400
def w158 : Nat := 18442521884633399280
def w159 : Nat := 13892479829939060940
def w160 : Nat := 17940239237504338056
def w161 : Nat := 14178532589018825796
def w162 : Nat := 18226291996584102912
def w163 : Nat := 723578337436019370
def w164 : Nat := 868294004923223244
def w165 : Nat := 18442520853841248000
def w166 : Nat := 1081144286285725440
def w167 : Nat := 17361376567555522560
def w168 : Nat := 578862669948815496
def w169 : Nat := 17364755143450165452
def w170 : Nat := 14754016683072998400
def w171 : Nat := 9259542123273814144
def w172 : Nat := 10304393179985645312
def w173 : Nat := 8102099357864587376
def w174 : Nat := 17723071912712929280
def w175 : Nat := 10088217099286645760
def w176 : Nat := 864971504121609984
def w177 : Nat := 17578393774649966592
def w178 : Nat := 13889101254044418048
def w179 : Nat := 11718966712524218914
def w180 : Nat := 864915429028580352
def w181 : Nat := 3378575894642892
def w182 : Nat := 9799982325021313024
def w183 : Nat := 17294086455919964160
def w184 : Nat := 12610271374108307200
def w185 : Nat := 11596945995831746800
def w186 : Nat := 9838338564826909900
def w187 : Nat := 18446687779573189836
def w188 : Nat := 280375465148160
def w189 : Nat := 18442240478376099840
def w190 : Nat := 940407897409257472
def w191 : Nat := 2459808868564401954
def w192 : Nat := 1012760212119882764
def w193 : Nat := 11718929183099977728
def w194 : Nat := 2459528347070365696
def w195 : Nat := 17578658688232845552
def w196 : Nat := 18389322083230547712
def w197 : Nat := 14754073788958179312
def w198 : Nat := 3692670220326862848
def w199 : Nat := 14757451334060670924
def w200 : Nat := 18374742559042843392
def w201 : Nat := 13889326430589865164
def w202 : Nat := 225176545447116
def w203 : Nat := 4957562467527740620
def w204 : Nat := 4919281870686178508
def w205 : Nat := 13474975696904305408
def w206 : Nat := 17908837185407744136
def w207 : Nat := 17447774138291909154
def w208 : Nat := 14771525306237779968
def w209 : Nat := 14829509151453675520
def w210 : Nat := 3617229403222899450
def w211 : Nat := 14766965554206919918
def w212 : Nat := 14766740231632584704
def w213 : Nat := 18377781652132396810
def w214 : Nat := 17316604797659443280
def w215 : Nat := 15914838024376868060
def w216 : Nat := 15914595186925895680
def w217 : Nat := 15914683491453522000
def w218 : Nat := 3472553472773127420
def w219 : Nat := 18216198479838769152
def w220 : Nat := 18062524867779689130
def w221 : Nat := 768438411859724970
def w222 : Nat := 18216212550151634124
def w223 : Nat := 3688729501932519408
def w224 : Nat := 3688504376926679856
def w225 : Nat := 14770681912099602672
def w226 : Nat := 14770906264011328764
def w227 : Nat := 17361654726817545468
def w228 : Nat := 18374967735588290508
def w229 : Nat := 17294100526232829132
def w230 : Nat := 18215934597048041472
def w231 : Nat := 277953103592652
def w232 : Nat := 14758014507352522752
def w233 : Nat := 262705969688302
def w234 : Nat := 18446500132451983906
def w235 : Nat := 16927600444109941482
def w236 : Nat := 2497847057451721386
def w237 : Nat := 278159262022908
def w238 : Nat := 18446515585744318512
def w239 : Nat := 3472540227093983472
def w240 : Nat := 67555025218437360
def w241 : Nat := 12297904441321516782
def w242 : Nat := 12297679264776069666
def w243 : Nat := 17361429550272098352
def w244 : Nat := 18446726485818470400
def w245 : Nat := 1152640029898506240
def w246 : Nat := 18446650250148948650
def w247 : Nat := 187647121205930
def w248 : Nat := 18446727516610621680
def w249 : Nat := 264913582878960
def w250 : Nat := 14178673876263027908
def w251 : Nat := 11719107999768421026
def w252 : Nat := 13901135314323947754
def w253 : Nat := 12538212680541974016
def w254 : Nat := 12297677057162879008
def w255 : Nat := 6148838528581439504
def w256 : Nat := 14757320200119158920
def w257 : Nat := 18374873400926579200
def w258 : Nat := 18374890993112627712
def w259 : Nat := 12250053772578975488
def w260 : Nat := 18374892092624255744
def w261 : Nat := 3675142905464404736
def w262 : Nat := 14757245141270676548
def w263 : Nat := 18446667911054473914
def w264 : Nat := 152325310155402
def w265 : Nat := 12250052673067347456
def w266 : Nat := 18446612720724707464
def w267 : Nat := 150117696964744
def w268 : Nat := 4899991162510656512
def w269 : Nat := 18446537661876225092
def w270 : Nat := 75058848482372
def w271 : Nat := 4957412933946328268
def w272 : Nat := 18446649520004508160
def w273 : Nat := 186916976765440
def w274 : Nat := 18446556061516125440
def w275 : Nat := 93458488382720
def w276 : Nat := 71776849222369450
def w277 : Nat := 18374779942438196480
def w278 : Nat := 18446686903399861248
def w279 : Nat := 224300372118528
def w280 : Nat := 855651072
def w281 : Nat := 17316428875798958160
def w282 : Nat := 18442505391956610252
def w283 : Nat := 72057590612033484
def w284 : Nat := 18419899089289257120
def w285 : Nat := 18446744069414584320
def w286 : Nat := 17294086456171626240
def w287 : Nat := 18401531468117463120
def w288 : Nat := 18446744072850558156
def w289 : Nat := 17361641480532053196
def w290 : Nat := 17320667557548544080
def w291 : Nat := 17361641481387704268
def w292 : Nat := 1085102592318504960
def w293 : Nat := 1130315197908299660
def w294 : Nat := 1085102593174156032
def w295 : Nat := 17361641480329937088
def w296 : Nat := 4291624908
def w297 : Nat := 4278255360
def w298 : Nat := 67818908009165040
def w299 : Nat := 18442505391943188480
def w300 : Nat := 3486314444
def w301 : Nat := 17361641477096079360
def w302 : Nat := 14973606524038737868
def w303 : Nat := 72057589758750960
def w304 : Nat := 17339035178468679840
def w305 : Nat := 18374686483094175744
def w306 : Nat := 18446744073706209228
def w307 : Nat := 72057589756382412
def w308 : Nat := 45212605339443360
def w309 : Nat := 1130315197657948320
def w310 : Nat := 18378925165699399680
def w311 : Nat := 49451287089687210
def w312 : Nat := 72057589756395468
def w313 : Nat := 67818908006809548
def w314 : Nat := 67818908006796492
def w315 : Nat := 4238681749585920
def w316 : Nat := 18379189048490131200
def w317 : Nat := 18397485201154441040
def w318 : Nat := 17316428875262087248
def w319 : Nat := 18442505391955820736
def w320 : Nat := 18446744072900898764
def w321 : Nat := 72057589748224080
def w322 : Nat := 18442505391958978800
def w323 : Nat := 18446744073692774400
def w324 : Nat := 18378925161421209600
def w325 : Nat := 72057589742960640
def w326 : Nat := 1085102595754478796
def w327 : Nat := 18446744073692839680
def w328 : Nat := 1085102592570163200
def w329 : Nat := 17365880162887987440
def w330 : Nat := 18397292786619535440
def w331 : Nat := 1081056325355482880
def w332 : Nat := 48038393172500640
def w333 : Nat := 24019196586250320
def w334 : Nat := 17348130476347162572
def w335 : Nat := 1081056328590094284
def w336 : Nat := 17361641481122611200
def w337 : Nat := 14757395259823292364
def w338 : Nat := 18446462602168762368
def w339 : Nat := 17293822573129236480
def w340 : Nat := 18419899088970490016
def w341 : Nat := 3683979817857851424
def w342 : Nat := 6196953084324802800
def w343 : Nat := 18446744073456906480
def w344 : Nat := 12249790989300533770
def w345 : Nat := 18424137771039500970
def w346 : Nat := 45212605340101290
def w347 : Nat := 18378925164843761664
def w348 : Nat := 12614317641239101440
def w349 : Nat := 1130315197658606250
def w350 : Nat := 48038393743583914
def w351 : Nat := 1080880404300316416
def w352 : Nat := 18446744069430374640
def w353 : Nat := 18397292786032332880
def w354 : Nat := 18446744073446379600
def w355 : Nat := 1130315197647421440
def w356 : Nat := 1085102592520621068
def w357 : Nat := 1130315197860196014
def w358 : Nat := 18378925164844551180
def w359 : Nat := 72057590598611712
def w360 : Nat := 67818908814471408
def w361 : Nat := 18229723554386857164
def w362 : Nat := 18398705680284405840
def w363 : Nat := 15790320
def w364 : Nat := 4042322160
def w365 : Nat := 3435973836
def w366 : Nat := 18446744069666287360
def w367 : Nat := 72057589746118704
def w368 : Nat := 14770959040569474300
def w369 : Nat := 1080880403495059200
def w370 : Nat := 6872211557990727680
def w371 : Nat := 71777214291247308
def w372 : Nat := 18374966855136771840
def w373 : Nat := 4288716960
def w374 : Nat := 11574427655686103200
def w375 : Nat := 1152921500526628044
def w376 : Nat := 1152657617735912652
def w377 : Nat := 17365599786615177420
def w378 : Nat := 1085367506103487692
def w379 : Nat := 1085102593126969392
def w380 : Nat := 12297829381900372104
def w381 : Nat := 17294086455114645504
def w382 : Nat := 17361376566747070464
def w383 : Nat := 1085086036280672256
def w384 : Nat := 5787390436101386480
def w385 : Nat := 11574438691619252906
def w386 : Nat := 67818908006006976
def w387 : Nat := 17293822573132394544
def w388 : Nat := 22606302669721680
def w389 : Nat := 1085102596596695040
def w390 : Nat := 14974415777431342284
def w391 : Nat := 18220681034127432924
def w392 : Nat := 18182250319588906068
def w393 : Nat := 18446744070223048752
def w394 : Nat := 14771806776916233420
def w395 : Nat := 17361641478443520080
def w396 : Nat := 18374686483960998570
def w397 : Nat := 13563781601833008
def w398 : Nat := 9847306027046316200
def w399 : Nat := 12297829379620249760
def w400 : Nat := 11574427651407913120
def w401 : Nat := 17361641477111869680
def w402 : Nat := 5787213825703956560
def w403 : Nat := 5787213829982146640
def w404 : Nat := 4278190080
def w405 : Nat := 18374966858559310848
def w406 : Nat := 4294901760
def w407 : Nat := 18446462598749552640
def w408 : Nat := 18446744073441177600
def w409 : Nat := 18446744073456844800
def w410 : Nat := 11574427653553291392
def w411 : Nat := 723401728919743018
def w412 : Nat := 17361641480333082864
def w413 : Nat := 17294102948594384640
def w414 : Nat := 1080880407521591040
def w415 : Nat := 18374686483698155520
def w416 : Nat := 18446463697991762160
def w417 : Nat := 280375716806400
def w418 : Nat := 280379743338240
def w419 : Nat := 17361641477096141040
def w420 : Nat := 3689348813882916864
def w421 : Nat := 2863311530
def w422 : Nat := 18446744073441116160
def w423 : Nat := 12252616777133591050
def w424 : Nat := 18446744069666242560
def w425 : Nat := 17365880158845665280
def w426 : Nat := 67555029244969200
def w427 : Nat := 808464432
def w428 : Nat := 17365598692207165440
def w429 : Nat := 1085086039514480640
def w430 : Nat := 18374966859163299840
def w431 : Nat := 18446462602775101440
def w432 : Nat := 17361376567808163840
def w433 : Nat := 18446462598732840960
def w434 : Nat := 1080863910820577280
def w435 : Nat := 18374686479671623680
def w436 : Nat := 71776123356119040
def w437 : Nat := 17361641477111808240
def w438 : Nat := 18374966855136706560

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2166264475337891344
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (18374966859414961920,4,[2,0,1],false) := mkSlice (w := 8) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(18374966859414961920,4,[2,0,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[4,9,10,12],[0,1,2,5,6,8,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,512,1024,4096]
def s1_QM : List Nat := [1,2,4,32,64,256,8192,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 255 4 8 256 16843009 4294967295 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [1248]) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 8680820740569200760
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,32,64]
def s2_QM : List Nat := [2,4,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,1,2,5]]
def s2_d_1 : List (List Nat) := [[w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w6,w0,w4],[w6,w4],[w7,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 3 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 3) (nx := s2_x_2) (decHints s2_P 5 [274960]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 15336116641672254676
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,7],[0,3,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,128]
def s3_QM : List Nat := [1,8,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 10416984888683040912
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [16,128]
def s4_QM : List Nat := [1,8,32,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,3,2,1]]
def s4_d_1 : List (List Nat) := [[w8,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 1 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w9,w2,w4],[w8,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 1) (nx := s4_x_1) (decHints s4_P 2 [0]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 6365935209750747224
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [8,16,64]
def s5_QM : List Nat := [1,2,4,32,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w0,w10],[w11,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w6,w0,w4],[w7,w0,w4],[w0,w4,w1],[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 3 4 2 4 85 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 15208888010844197648
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(18374966859414961920,4,[2,0,1],true),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,3,[3,1,0],true)]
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
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,8,9,12,14,15],[0,1,5,6,10,13])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,256,512,4096,16384,32768]
def s7_QM : List Nat := [1,2,32,64,1024,8192]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 5 5 63 6 6 64 1090785345 68719476735 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,2,3,1,4,5]]
def s7_d_3 : List (List Nat) := [[w0,w2,w12,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 1 = s7_d_3.length := rfl
def s7_d_4 : List (List Nat) := [[w8,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 1) (nx := s7_x_3) (decHints s7_P 5 [151856]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 1 = s7_d_4.length := rfl
def s7_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 1) (nx := s7_x_4) (decHints s7_P 20 [1320190337445921536,4276498]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 8970181431921507452
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [4,8,16,32,64]
def s8_QM : List Nat := [1,2,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,3,1]]
def s8_d_1 : List (List Nat) := [[w13,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w6,w2,w4],[w14,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12321]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 8609887964089841532
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[2,3,4,5,6,8,9,10],[0,7,11])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,16,32,64,256,512,1024]
def s9_QM : List Nat := [1,128,2048]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 7 8 3 8 2396745 16777215 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [1248]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 8944285338921106464
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[1,0,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[]),(1,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,10,11,12,14],[1,2,3,4,6,7,8,9,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,1024,2048,4096,16384]
def s10_QM : List Nat := [2,4,8,16,64,128,256,512,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 511 5 9 512 68853957121 35184372088831 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,2,3,5,1,4,6]]
def s10_d_3 : List (List Nat) := [[w15,w9,w2,w4],[w8,w9,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w9,w2,w4,w5],[w0,w16,w2,w4,w5],[w8,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 9 [13223678976]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 14 [2390890307540505312,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 14033993530586874562
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,64,128]
def s11_QM : List Nat := [1,4,8,16,32]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,3,2,1]]
def s11_d_1 : List (List Nat) := [[w17,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 1 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w2,w18,w4],[w19,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 1) (nx := s11_x_1) (decHints s11_P 1 [0]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 2 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 2) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 15625477333024561368
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [8,16,128]
def s12_QM : List Nat := [2,4,32]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 3 3 8 73 511 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := []
def s12_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 4024027668844918744
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (17361641481138401520,4,[0,1,3],true) := mkSlice (w := 4) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],true),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(0,0,2)]),(2,[]),(1,[]),(0,[(3,1,2)]),(3,[(3,0,1)]),(0,[]),(2,[(1,0,2)]),(3,[]),(4,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6,7,8,9,10,12,13],[0,1,2,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,256,512,1024,4096,8192]
def s13_QM : List Nat := [1,2,4,32,2048,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 127 9 7 128 72624976668147841 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[3,2,6,8,9,0,1,11,10,7,12,13,4,14,15,16],[5,17,18,19,20,21,22,23,24,25]]
def s13_d_2 : List (List Nat) := [[w20,w5,w21]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w22,w23,w5,w21],[w24,w23,w5,w21],[w2,w25,w23,w5],[w26,w2,w23,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 2 [133]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 4 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w0,w2,w4,w5,w27],[w28,w0,w2,w4,w5],[w14,w29,w2,w5],[w14,w2,w4,w5,w21],[w2,w23,w5,w21],[w0,w30,w2,w23,w5],[w31,w0,w2,w23,w5],[w29,w0,w30,w2,w5],[w31,w29,w0,w2,w5],[w0,w22,w2,w4,w5],[w0,w22,w4,w5,w21],[w0,w22,w4,w5],[w24,w0,w4,w5,w21],[w32,w0,w2,w4,w5],[w0,w2,w25,w4,w5],[w0,w26,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 4) (nx := s13_x_3) (decHints s13_P 36 [8455676687562047766,2909337800191195541,191526502]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 16 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w14,w0,w2,w4,w5],[w0,w2,w23,w5],[w29,w0,w2,w5],[w0,w2,w4,w5,w21],[w33,w0,w2,w4,w5],[w0,w30,w2,w4,w5],[w31,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 16) (nx := s13_x_4) (decHints s13_P 129 [16149986896835182594,5313183783560626,16236801822626414635,7718618004143145217,3315415688303835931,3655558586999288836,3536393480383234353,12948521888593756896,9128836156535943750,2470141597821514304,2]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 7 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 26 [3098670757875580960,5369072887472419]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 15096296302146802048
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s14_B s12_B s12_L (by decide +kernel)
def s14_Z : List SliceD := [(18374966859414961920,3,[2,1,0],true),(17361641481138401520,3,[0,1,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[7,8,14],[0,3,5,6,9,10])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [128,256,16384]
def s14_QM : List Nat := [1,8,32,64,512,1024]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 63 3 6 64 4161 262143 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,3,1]]
def s14_d_3 : List (List Nat) := [[w33,w0,w2,w4],[w0,w16,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 2 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 2) (nx := s14_x_3) (decHints s14_P 4 [12816]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 15938482283203321136
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s15_B s11_B s11_L (by decide +kernel)
def s15_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[4,5,8,11,12,14],[0,1,3,6,9,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,256,2048,4096,16384]
def s15_QM : List Nat := [1,2,8,64,512,8192]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 6904123577324298192
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[4,7,8,11,14],[0,5,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,128,256,2048,16384]
def s16_QM : List Nat := [1,32,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 7 5 3 8 4681 32767 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1504]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 9219009108142751728
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,5,6,7,8,9,10,11,13,14],[0,1,2,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [16,32,64,128,256,512,1024,2048,8192,16384]
def s17_QM : List Nat := [1,2,4,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 10 4 16 73300775185 1099511627775 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 14087474592218137472
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[3,1,2],false) := mkSlice (w := 1) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[3,1,2],false),(6148914691236517205,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(2,3,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(0,[(1,0,1)]),(1,[(3,1,2)]),(0,[(2,0,2)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[1]],[7,8,9,14],[0,1,2,3,4,5,6,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [128,256,512,16384]
def s18_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 7 7 2047 4 11 2048 8594130945 17592186044415 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[1,2,7,8,11,0,14,3,4,15,5,6,9,16,10,12],[20,17,18,19,13]]
def s18_d_3 : List (List Nat) := [[w0,w16,w1,w5],[w0,w2,w4,w34],[w0,w2,w12,w4],[w0,w35,w4,w5],[w36,w0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [5]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 5 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w0,w16,w2,w4,w5],[w0,w2,w4,w1,w5],[w3,w0,w2,w4,w5],[w0,w30,w2,w4,w5],[w0,w2,w4,w5,w37],[w31,w0,w2,w4,w5],[w38,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 5) (nx := s18_x_3) (decHints s18_P 24 [1190922151195116048,3120631881]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 7 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 7) (nx := s18_x_4) (decHints s18_P 24 [3602880801724699360,13237967942424668955,2488]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 10772774688166811008
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s19_B s11_B s11_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[7,10,12,15],[2,3,4,5,6,11,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [128,1024,4096,32768]
def s19_QM : List Nat := [4,8,16,32,64,2048,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 255 4 8 256 16843009 4294967295 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1248]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 8649295062133929992
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s20_B s2_B s2_L (by decide +kernel)
def s20_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,11,13,14],[1,2,5,6,7,9,10,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,2048,8192,16384]
def s20_QM : List Nat := [2,4,32,64,128,512,1024,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 255 4 8 256 16843009 4294967295 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1248]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 6273610008618882832
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s21_B s6_B s6_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[4,8,9,10,14],[0,1,5,6,11,13,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,256,512,1024,16384]
def s21_QM : List Nat := [1,2,32,64,2048,8192,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 5 7 128 270549121 34359738367 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 15947489619899112784
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [16,64,256,32768]
def s22_QM : List Nat := [1,4,32,128,512]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 31 4 5 32 33825 1048575 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 6723976843408465232
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[4,6,8,10,11],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [16,64,256,1024,2048]
def s23_QM : List Nat := [1,4,32,128,512]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 31 5 5 32 1082401 33554431 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := []
def s23_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8142632372995649792
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[8,13,14],[0,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [256,8192,16384]
def s24_QM : List Nat := [1,32,64,512,1024,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 3 6 64 4161 262143 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [992]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 18253367814021774672
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
def s25_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[4,6,8,11,13],[0,2,3,5,7,9])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,64,256,2048,8192]
def s25_QM : List Nat := [1,4,8,32,128,512]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 63 5 6 64 17043521 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [992]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 6273813418270068752
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s26_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1085086035472220160,4,[3,0,1],true) := mkSlice (w := 16) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s26_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (18446462603027742720,5,[3,2,1,0],true) := mkSlice (w := 16) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(1085086035472220160,4,[3,0,1],true),(6148914691236517205,4,[1,3,2,4],false),(3689348814741910323,4,[0,3,2,4],false),(1085102592571150095,5,[0,1,3,4],false),(3674993371882992384,3,[0,2,4],false),(18446462603027742720,5,[3,2,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,12,16,20,24,25,26,28,30],[0,5,6,8,9,10,13,14,17,18,19,22,27,29,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,4096,65536,1048576,16777216,33554432,67108864,268435456,1073741824]
def s26_QM : List Nat := [1,32,64,256,512,1024,8192,16384,131072,262144,524288,4194304,134217728,536870912,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 8 8 32767 9 15 32768 (ofL [35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,0,4,3,6,2,5,7,17,9,13,14,15,16,18,19],[20,28,36,21,22,27,8,10,26,11,12,23,24,25,40,45],[51,53,57,72,74,87,29,32,33,34,35,44,46,47,49,50],[55,59,61,62,64,66,68,69,71,79,86,89,91,93,30,31],[37,38,42,43,52,54,58,65,67,73,75,76,77,78,81,82],[83,84,85,88,90,98,102,114,39,41,48,56,60,63,70,80],[92,94,95,96,97,99,100,101,103,104,105,107,112,113,115,120],[121,106,108,109,110,111,116,117,118,119,122,123,124,125,126,127],[128,129,130,131,132,133]]
def s26_d_3 : List (List Nat) := [[w39,w18,w5,w40],[w41,w18,w1,w42],[w43,w18,w1,w40],[w44,w18,w1,w5],[w0,w18,w1,w45],[w46,w0,w1,w40],[w0,w2,w47,w42],[w0,w2,w48,w42],[w0,w2,w49,w42],[w0,w2,w50,w42],[w51,w0,w2,w42],[w41,w52,w4,w42],[w53,w1,w42,w40],[w54,w53,w4,w42],[w55,w53,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 15 = s26_d_3.length := rfl
def s26_d_4_0 : List (List Nat) := [[w0,w2,w56,w42,w40],[w57,w0,w2,w4,w40],[w58,w0,w2,w4,w42],[w57,w58,w0,w2,w4],[w0,w2,w4,w59,w40],[w60,w18,w1,w5,w40],[w60,w30,w18,w4,w40],[w33,w18,w1,w5,w40],[w61,w33,w18,w4,w40],[w62,w18,w1,w5,w40],[w41,w18,w1,w5,w40],[w54,w41,w18,w4,w5],[w41,w2,w18,w4,w42],[w0,w2,w63,w1,w40],[w11,w18,w1,w5,w40],[w64,w18,w1,w5,w40],[w0,w63,w18,w1,w40],[w65,w0,w18,w1,w40],[w0,w18,w1,w42,w40],[w66,w0,w18,w1,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 8 [186899457874363]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w0,w18,w1,w5,w40],[w8,w0,w2,w63,w40],[w0,w18,w67,w5,w40],[w0,w18,w68,w5,w40],[w54,w0,w18,w4,w42],[w0,w2,w4,w69,w40],[w0,w2,w70,w4,w40],[w71,w0,w2,w4,w40],[w0,w2,w63,w4,w40],[w0,w2,w18,w4,w45],[w0,w2,w47,w5,w40],[w0,w2,w72,w4,w40],[w73,w0,w2,w4,w42],[w46,w0,w2,w4,w40],[w0,w2,w74,w4,w40],[w0,w2,w48,w5,w40],[w0,w2,w75,w4,w42],[w7,w41,w2,w4,w42],[w0,w2,w76,w42,w40],[w0,w77,w2,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 8 [476887684680699]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_2 : List (List Nat) := [[w0,w78,w1,w5,w40],[w14,w0,w1,w42,w40],[w54,w14,w0,w4,w42],[w79,w0,w1,w5,w40],[w0,w80,w4,w5,w40],[w0,w81,w1,w5,w40],[w0,w2,w82,w4,w40],[w0,w83,w1,w5,w40],[w0,w2,w49,w5,w40],[w84,w0,w2,w4,w42],[w8,w0,w85,w5,w40],[w0,w86,w4,w5,w40],[w0,w2,w87,w5,w40],[w0,w88,w2,w4,w42],[w0,w89,w1,w5,w40],[w0,w2,w90,w4,w40],[w0,w2,w50,w5,w40],[w0,w2,w91,w4,w42],[w41,w0,w2,w92,w42],[w51,w0,w2,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_2 : LevelN true s26_T 4 s26_d_4_2 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 6 [15980475056]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_3 : List (List Nat) := [[w0,w2,w92,w42,w5],[w0,w2,w92,w42],[w39,w0,w2,w5,w40],[w41,w0,w2,w1,w42],[w41,w2,w4,w42,w93],[w94,w41,w2,w4,w42],[w0,w95,w1,w5,w40],[w96,w2,w4,w5,w40],[w43,w0,w2,w1,w40],[w44,w0,w2,w1,w5],[w0,w2,w1,w69,w40],[w54,w0,w2,w1,w42],[w96,w2,w1,w5,w40],[w97,w2,w1,w5,w40],[w98,w0,w2,w1,w42],[w0,w1,w5,w99,w40],[w0,w1,w42,w99,w40],[w100,w0,w1,w42,w40],[w0,w2,w67,w42,w40],[w101,w0,w2,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_3 : LevelN true s26_T 4 s26_d_4_3 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 15 [16990679214144600064,372736]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4_4 : List (List Nat) := [[w0,w2,w102,w4,w40],[w0,w103,w2,w4,w42],[w54,w0,w4,w42,w99],[w100,w54,w0,w4,w42],[w0,w52,w4,w42,w40],[w0,w104,w4,w42,w40],[w0,w2,w105,w42,w40],[w0,w86,w4,w42,w40],[w106,w0,w4,w42,w40],[w0,w2,w87,w42,w40],[w0,w2,w107,w42,w40],[w53,w2,w4,w42,w40],[w108,w2,w4,w42,w40],[w0,w2,w109,w42,w40],[w100,w55,w0,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4_4 : LevelN true s26_T 4 s26_d_4_4 := levelStep_fast (nl := 15) (nx := s26_x_3) (decHints s26_P 7 [2736382547374219]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := ((s26_d_4_0 ++ s26_d_4_1) ++ (s26_d_4_2 ++ (s26_d_4_3 ++ s26_d_4_4)))
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append (LevelN_append s26_l_4_0 s26_l_4_1) (LevelN_append s26_l_4_2 (LevelN_append s26_l_4_3 s26_l_4_4)))
def s26_x_4 := toC16 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4 : 95 = s26_d_4.length := by decide +kernel
def s26_d_5_0 : List (List Nat) := [[w0,w2,w4,w56,w5,w40],[w0,w2,w56,w5,w40],[w110,w0,w2,w4,w40],[w58,w0,w2,w4,w5,w40],[w58,w0,w2,w4,w5],[w6,w0,w2,w4,w42,w40],[w60,w2,w18,w4,w5,w40],[w33,w2,w18,w4,w5,w40],[w62,w2,w18,w4,w5,w40],[w41,w2,w18,w4,w5,w40],[w0,w2,w18,w1,w5,w40],[w0,w18,w4,w1,w5,w40],[w0,w18,w1,w5,w40],[w3,w0,w18,w4,w5,w40],[w8,w0,w2,w18,w5,w40],[w0,w30,w18,w4,w5,w40],[w61,w0,w18,w4,w5,w40],[w0,w111,w18,w4,w5,w40],[w54,w0,w18,w4,w5,w40],[w0,w2,w4,w112,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 73 [12795539452348539445,5330867446869322604,12949118528288504523,908375972435932596,12383540099730342330,12759558710997773163,32765310681330]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w17,w0,w2,w4,w5,w40],[w0,w2,w63,w18,w4,w40],[w0,w2,w63,w4,w5,w40],[w0,w2,w63,w4,w40],[w65,w0,w2,w18,w4,w40],[w113,w0,w2,w4,w5,w40],[w0,w2,w114,w4,w5,w40],[w73,w0,w2,w4,w5,w40],[w0,w2,w18,w4,w42,w40],[w66,w0,w2,w18,w4,w40],[w0,w2,w18,w4,w5,w40],[w0,w2,w4,w10,w5,w40],[w0,w2,w115,w4,w5,w40],[w0,w2,w75,w4,w5,w40],[w7,w33,w2,w4,w5,w40],[w7,w41,w2,w4,w5,w40],[w7,w0,w2,w1,w5,w40],[w7,w8,w0,w2,w5,w40],[w7,w0,w2,w4,w42,w40],[w66,w7,w0,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 38 [5834342737184862492,14780552709638224684,1424511866629895603,948024316085843727,20415015756]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w0,w2,w4,w76,w5,w40],[w0,w2,w76,w5,w40],[w0,w77,w2,w4,w5,w40],[w14,w0,w4,w1,w5,w40],[w14,w0,w1,w5,w40],[w54,w14,w0,w4,w5,w40],[w14,w0,w2,w4,w42,w40],[w0,w2,w23,w1,w5,w40],[w79,w0,w2,w4,w5,w40],[w38,w0,w2,w23,w5,w40],[w0,w2,w4,w116,w5,w40],[w117,w0,w2,w4,w5,w40],[w0,w2,w81,w4,w5,w40],[w0,w2,w4,w118,w5,w40],[w19,w0,w2,w1,w5,w40],[w0,w2,w83,w4,w5,w40],[w0,w2,w4,w119,w5,w40],[w84,w0,w2,w4,w5,w40],[w60,w0,w2,w1,w5,w40],[w8,w60,w0,w2,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 43 [16077629337747463458,14182911459525447779,11597450982754468405,8940211473214551745,41821]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_3 : List (List Nat) := [[w60,w0,w30,w2,w4,w40],[w60,w0,w2,w4,w42,w40],[w0,w2,w85,w4,w5,w40],[w0,w2,w4,w120,w5,w40],[w121,w0,w2,w4,w5,w40],[w0,w88,w2,w4,w5,w40],[w33,w0,w2,w1,w5,w40],[w8,w33,w0,w2,w5,w40],[w61,w33,w0,w2,w4,w40],[w38,w33,w0,w2,w4,w40],[w33,w0,w2,w4,w42,w40],[w0,w2,w89,w4,w5,w40],[w122,w0,w2,w4,w5,w40],[w62,w0,w2,w1,w5,w40],[w0,w2,w91,w4,w5,w40],[w41,w0,w2,w92,w5,w40],[w0,w2,w92,w5,w40],[w123,w0,w2,w4,w5,w40],[w41,w0,w2,w1,w5,w40],[w54,w41,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 48 [3402147428080814971,5920882970171265313,3015222421410600916,854856671265893391,5421722292975370445,0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_4 : List (List Nat) := [[w41,w0,w2,w4,w42,w5],[w41,w0,w2,w4,w42],[w64,w0,w2,w4,w5,w40],[w38,w0,w2,w1,w5,w40],[w0,w2,w4,w124,w5,w40],[w125,w0,w2,w4,w5,w40],[w11,w0,w2,w1,w5,w40],[w0,w2,w1,w112,w5,w40],[w126,w0,w2,w1,w5,w40],[w64,w0,w2,w1,w5,w40],[w54,w0,w2,w1,w5,w40],[w0,w2,w124,w1,w5,w40],[w125,w0,w2,w1,w5,w40],[w0,w2,w127,w1,w5,w40],[w98,w0,w2,w1,w5,w40],[w0,w2,w1,w42,w5,w40],[w0,w2,w1,w42,w40],[w66,w0,w2,w1,w40],[w0,w128,w2,w4,w5,w40],[w0,w2,w1,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 82 [14774854400925241789,16001161933979586816,2266196754298422029,3947160937948061440,43965021212704962,15925816486252200432,8367422921105612544,154084461794850672,0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_5 : List (List Nat) := [[w0,w2,w25,w4,w5,w40],[w0,w2,w4,w67,w5,w40],[w0,w2,w67,w5,w40],[w101,w0,w2,w4,w5,w40],[w38,w0,w30,w2,w4,w40],[w0,w30,w2,w4,w42,w40],[w55,w0,w2,w4,w5,w40],[w61,w0,w2,w4,w42,w40],[w0,w2,w129,w4,w5,w40],[w0,w2,w68,w5,w40],[w0,w103,w2,w4,w5,w40],[w0,w130,w2,w4,w5,w40],[w54,w0,w2,w4,w42,w5],[w54,w0,w2,w4,w42],[w0,w131,w2,w4,w5,w40],[w0,w2,w95,w4,w5,w40],[w0,w2,w4,w5,w93,w40],[w0,w2,w4,w5,w99,w40],[w132,w0,w2,w4,w42,w40],[w0,w2,w4,w42,w93,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_5 : LevelN true s26_T 5 s26_d_5_5 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 59 [15180534819927035771,4679664370180703247,67572690134770179,1067438650540704828,5905383065084567296,21546948]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_6 : List (List Nat) := [[w94,w0,w2,w4,w42,w40],[w121,w0,w2,w4,w42,w40],[w0,w133,w2,w4,w42,w40],[w0,w2,w4,w42,w99,w40],[w100,w0,w2,w4,w42,w40],[w55,w0,w2,w4,w42,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_6 : LevelN true s26_T 5 s26_d_5_6 := levelStep_fast (nl := 95) (nx := s26_x_4) (decHints s26_P 30 [18306873027077403951,13880648001723576178,18099864584622924282,17730947845431836866,177]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := ((s26_d_5_0 ++ (s26_d_5_1 ++ s26_d_5_2)) ++ ((s26_d_5_3 ++ s26_d_5_4) ++ (s26_d_5_5 ++ s26_d_5_6)))
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append s26_l_5_0 (LevelN_append s26_l_5_1 s26_l_5_2)) (LevelN_append (LevelN_append s26_l_5_3 s26_l_5_4) (LevelN_append s26_l_5_5 s26_l_5_6)))
def s26_x_5 := toC16 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5 : 126 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w0,w2,w18,w4,w5,w40],[w7,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w0,w2,w4,w23,w5,w40],[w19,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w5,w40],[w33,w0,w2,w4,w5,w40],[w62,w0,w2,w4,w5,w40],[w41,w0,w2,w4,w5,w40],[w0,w2,w4,w1,w5,w40],[w0,w2,w1,w5,w40],[w3,w0,w2,w4,w5,w40],[w8,w0,w2,w5,w40],[w0,w30,w2,w4,w5,w40],[w61,w0,w2,w4,w5,w40],[w0,w111,w2,w4,w5,w40],[w54,w0,w2,w4,w5,w40],[w38,w0,w2,w4,w5,w40],[w0,w2,w4,w42,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 126) (nx := s26_x_5) (decHints s26_P 637 [1383206766416900947,18152660190578303761,1948707567390305845,14535567585052022827,18141180631952048576,4966586458079235888,2244498314337680380,6044380753105605213,2111077172854715701,3737740516211618605,3833492663182635555,11598672721173607875,3403229443452457510,491203585640244512,5932174397323345988,183840895446056209,2710361386632941570,15353075744908789013,3671296936712720634,17602531703352271836,17364122118522870752,15223312565073412593,12994062576307413854,3595001835641110610,27567307488216095,580828386672348194,9363065831242875984,2942489225398059252,8229169649202191029,2373701770242298098,1094609677230015552,8852158782112752377,3977279890946914759,18099816969290055734,8074443765124628674,284344861883055919,154005892239483155,3803768852018314784,447600055155059983,1232810972405822366,4833244430019870514,4545241641991250932,3612157523129034002,7350421469085876721,3185650168015819027,1239088084449174595,4901099761148560438,13975232749477090293,17342314114403155729,6049534915860496545,2373484094520816964,1292858274760237587,1161966164855693583,17591606725684040949,4594220434916716417,1153486945443377426,18778370081793]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w0,w2,w4,w42,w40],[w66,w0,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 126) (nx := s26_x_5) (decHints s26_P 50 [5707452574860433338,17293839260525221108,5734481245697474786,16213772426075385418,16437582481650499615,103628986839041]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := (s26_d_6_0 ++ s26_d_6_1)
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append s26_l_6_0 s26_l_6_1)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 22 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 22) (nx := s26_x_6) (decHints s26_P 44 [1228122581697870267,12851948679082552091,2387686539145583032,847030135608722139]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 8917263328833731520
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,3,2],false) := mkSlice (w := 2) s27_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (18374966859414961920,4,[0,2,1],true) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,3,2],false),(18374966859414961920,4,[0,2,1],true)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[6,7,8,11,12,13,14],[0,2,4,10,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,256,2048,4096,8192,16384]
def s27_QM : List Nat := [1,4,16,1024,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 31 7 5 32 1108378657 34359738367 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 11 [135809554014724112]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 4025648864380713552
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,17,19),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s28_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (17361376567555522560,4,[0,1,3],true) := mkSlice (w := 20) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (4919131752989213764,4,[3,2,4],false) := mkSlice (w := 2) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,4,3],false) := mkSlice (w := 1) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (11574427654092267680,4,[1,4,3],false) := mkSlice (w := 5) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (14757395258967641292,7,[0,3,2,4],false) := mkSlice (w := 2) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (13889313184910721216,4,[0,3,4],true) := mkSlice (w := 6) s28_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_9 : SliceProp true s28_R s28_T (18446462603027742720,6,[2,1,3,0],true) := mkSlice (w := 16) s28_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_10 : SliceProp true s28_R s28_T (281470681808895,3,[0,3,2],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_11 : SliceProp true s28_R s28_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s28_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_12 : SliceProp true s28_R s28_T (217020518514230019,3,[0,3,4],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_13 : SliceProp true s28_R s28_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s28_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_14 : SliceProp true s28_R s28_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s28_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_15 : SliceProp true s28_R s28_T (56294136361779,3,[0,3,2],false) := mkSlice (w := 0) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_16 : SliceProp true s28_R s28_T (14699973487531969536,4,[4,0,2],false) := mkSlice (w := 10) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_17 : SliceProp true s28_R s28_T (1085086035472220160,4,[1,3,0],true) := mkSlice (w := 16) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,6,[1,0,3,4],false),(17361376567555522560,4,[0,1,3],true),(6124988953138320640,4,[1,2,4],false),(4919131752989213764,4,[3,2,4],false),(12297829382473034410,4,[1,4,3],false),(11574427654092267680,4,[1,4,3],false),(14757395258967641292,7,[0,3,2,4],false),(13889313184910721216,4,[0,3,4],true),(6148914691236517205,5,[1,3,2,4],false),(18446462603027742720,6,[2,1,3,0],true),(281470681808895,3,[0,3,2],false),(723401728380766730,4,[1,4,3],false),(217020518514230019,3,[0,3,4],false),(1080880403494997760,4,[1,0,4],false),(71777214294589695,4,[0,1,2,4],false),(56294136361779,3,[0,3,2],false),(14699973487531969536,4,[4,0,2],false),(1085086035472220160,4,[1,3,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_17
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,3),(3,4,1)]),(0,[(0,0,1),(0,4,3)]),(1,[(1,0,2),(2,3,1)]),(2,[(0,0,2)]),(3,[(3,0,2)]),(4,[(0,0,1)]),(5,[(0,0,1)]),(1,[(1,0,2)]),(6,[(1,0,2),(1,0,1)]),(4,[]),(7,[(2,0,1)]),(3,[]),(2,[]),(1,[(2,0,2)]),(8,[]),(0,[]),(6,[(2,0,1),(1,0,2)]),(3,[(0,0,2)]),(1,[(2,0,1)]),(6,[(1,0,2),(3,1,3)]),(9,[]),(6,[]),(1,[]),(10,[]),(11,[(0,0,1)]),(12,[]),(9,[(1,1,3),(0,4,2)]),(6,[(1,0,2)]),(7,[]),(13,[]),(0,[(0,1,2)]),(6,[(3,0,2)]),(9,[(1,0,3)]),(6,[(1,0,2),(0,1,3)]),(0,[(0,0,3)]),(9,[(2,0,3)]),(0,[(0,2,3)]),(9,[(0,2,3)]),(14,[]),(9,[(1,2,3),(0,4,1)]),(15,[]),(16,[]),(9,[(3,2,3)]),(9,[(1,2,3)]),(6,[(3,0,3)]),(0,[(0,0,3),(3,1,3)]),(9,[(0,1,2)]),(6,[(2,1,3)]),(6,[(3,1,3)]),(6,[(1,1,3)]),(13,[(0,0,2)]),(6,[(0,1,3)]),(9,[(3,1,2)]),(5,[]),(6,[(1,0,1)]),(6,[(3,0,1)]),(17,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,9,11,12,13,14,15,16,18,19,20,22,23,24,25,26,28],[0,2,3,5,7,8,10,17,21,27,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,64,512,2048,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,16777216,33554432,67108864,268435456]
def s28_QM : List Nat := [1,4,8,32,128,256,1024,131072,2097152,134217728,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 57 57 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[12,22,3,14,20,15,9,21,11,24,25,27,32,5,13,28],[0,6,10,23,16,34,8,44,29,7,17,33,36,53,60,61],[62,4,57,18,35,37,51,59,45,50,58,19,63,64,31,68],[69,73,1,2,65,66,67,70,71,72,38,76,80,47,85,54],[74,78,42,79,81,82,88,55,30,40,75,77,83,84,48,49],[86,87,52,94,26,39,41,43,46,89,90,91,92,93,56,95],[96]]
def s28_d_4 : List (List Nat) := [[w134,w111,w23,w5,w40],[w134,w23,w5,w40],[w111,w135,w23,w5,w40],[w136,w133,w111,w23,w40],[w137,w111,w23,w40],[w0,w133,w138,w4,w40],[w71,w0,w111,w102,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 23 [7791835217014914395,13170428233040179746,438962]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 7 = s28_d_4.length := rfl
def s28_d_5_0 : List (List Nat) := [[w111,w23,w5,w21,w40],[w2,w139,w23,w5,w40],[w136,w140,w23,w5,w40],[w136,w111,w23,w5,w40],[w136,w2,w116,w23,w40],[w136,w2,w23,w42,w40],[w111,w129,w23,w5,w40],[w141,w111,w23,w5,w40],[w0,w133,w111,w23,w5,w40],[w142,w0,w111,w23,w5,w40],[w2,w23,w42,w5,w93,w40],[w142,w29,w0,w111,w5,w40],[w84,w0,w111,w4,w5],[w0,w111,w138,w4,w5,w40],[w60,w111,w129,w4,w5,w40],[w60,w0,w133,w111,w4,w40],[w0,w143,w4,w5,w40],[w134,w0,w111,w4,w5,w40],[w134,w0,w4,w5,w40],[w0,w111,w4,w5,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_0 : LevelN true s28_T 5 s28_d_5_0 := levelStep_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 185 [13527616747764640747,4253571128655750126,13131122150995276603,12950021248446261251,12842897022184547939,4295197247537394219,7384631667863905202,4252442838677076795,136163243825807024,2501101673610654240,2500093915369357867,2938741868537701004,3612645621017742891,5286137620791260224,11809120082463340215,4481020960530279051,75015398041]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5_1 : List (List Nat) := [[w0,w111,w135,w4,w5,w40],[w136,w0,w133,w111,w4,w40],[w141,w41,w111,w4,w5],[w142,w41,w0,w111,w4,w5],[w0,w111,w102,w4,w5,w40],[w0,w111,w102,w4,w40],[w137,w0,w111,w4,w40],[w0,w145,w111,w4,w5,w40],[w0,w133,w4,w146,w40],[w147,w111,w4,w5,w40],[w148,w111,w4,w5,w40],[w149,w142,w0,w111,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5_1 : LevelN true s28_T 5 s28_d_5_1 := levelStep_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 61 [2965944451823051468,10570707129460115650,10728305614632501177,3043916125705462348,4479578297233746106,43656]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_d_5 : List (List Nat) := (s28_d_5_0 ++ s28_d_5_1)
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := (LevelN_append s28_l_5_0 s28_l_5_1)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 32 = s28_d_5.length := rfl
def s28_d_6_0 : List (List Nat) := [[w0,w140,w4,w5,w40],[w0,w2,w4,w116,w5,w40],[w0,w2,w4,w116,w40],[w150,w0,w2,w4,w40],[w2,w23,w5,w21,w40],[w136,w2,w23,w5,w40],[w0,w140,w23,w5,w40],[w0,w111,w23,w5,w40],[w0,w2,w116,w23,w5,w40],[w0,w2,w116,w23,w40],[w150,w0,w2,w23,w40],[w0,w2,w23,w42,w5,w40],[w29,w0,w111,w5,w40],[w29,w0,w2,w42,w5,w40],[w0,w2,w119,w5,w40],[w84,w0,w2,w4,w5,w40],[w60,w0,w111,w4,w5,w40],[w60,w0,w2,w4,w42,w40],[w0,w22,w4,w5,w40],[w0,w111,w4,w5,w21,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_0 : LevelN true s28_T 6 s28_d_6_0 := levelStep_fast (nl := 32) (nx := s28_x_5) (decHints s28_P 561 [10980075717584031243,5407427944705548696,13055935525393484667,5437165105559438173,3482130583712171191,72361338451602945,1121502985886304176,13237401884203539213,17284953977039755188,13509879132110372368,3595566851450495006,2175295778488442931,2164455278301858971,4259847520732789915,16577199501970793398,5439023498669223109,3108013026710905211,2864888859151487517,2494218018664591932,1950869751296035757,6917634937295622942,13141702383705803776,1953172867916476420,434034483099217409,8884300655861481574,2166231687387052875,2163555237884203494,7768763241441661926,867800621899449091,16148502406619667211,12347651210882384306,12365786995109864027,12876120169732842162,81374617340289698,3472778621668315589,1360115441911504896,16234966703714680368,135422453506711041,4634509163122410270,2450108132643562244,3077561706766544082,15484181862689293342,3315401853057468462,18086734408882062404,2206851643486219515,12825706012143886816,14893999931913904608,2670390956312637111,2493043753279536911,148619]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6_1 : List (List Nat) := [[w0,w2,w4,w5,w151,w40],[w0,w2,w152,w5,w40],[w0,w2,w4,w5,w144,w40],[w136,w0,w111,w4,w5,w40],[w136,w0,w2,w4,w42,w40],[w33,w0,w111,w4,w5,w40],[w0,w2,w153,w5,w40],[w123,w0,w2,w4,w5,w40],[w41,w0,w111,w4,w5],[w154,w0,w111,w4,w5,w40],[w0,w111,w129,w4,w5,w40],[w141,w0,w111,w4,w5,w40],[w155,w0,w111,w4,w5,w40],[w0,w133,w111,w4,w5,w40],[w0,w111,w4,w5,w146,w40],[w156,w0,w111,w4,w5,w40],[w142,w0,w111,w4,w5,w40],[w149,w0,w111,w4,w5],[w0,w2,w4,w42,w5,w93,w40],[w0,w2,w157,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6_1 : LevelN true s28_T 6 s28_d_6_1 := levelStep_fast (nl := 32) (nx := s28_x_5) (decHints s28_P 564 [12064452496110666208,7740303566845999287,16380494810917647412,1288047352201879061,9764705815871217694,4630071332461054855,1308893959793356800,10026213566789825041,12853543688537317391,3315336480627530169,13813068218853772319,2966220690555629823,9719491769026089307,4473731751377516952,16149375129525268960,3500723365602346033,13878628131924738884,2144408849718985738,13262865137123580958,2144243575608750380,2387431242823417281,3326671051161741858,9378702054062738379,13338979001757739688,1565143952675020242,1293257263079724465,2963977235297749369,4910927087456620818,5630300814621964068,13166416609091784587,2243537744375720358,10140183502413531266,1147760200164911784,18040031815481938422,14565502293747743264,17447806056006328512,17010682605894496800,2243398739316908780,12831056785592754725,15178787418538126005,12760300980892508368,8211428616740043429,8210641704833949967,8174844286932138767,12889766924726125633,12595067522378340026,14848365294553799439,16221404973747799088,128880549379]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
def s28_d_6 : List (List Nat) := (s28_d_6_0 ++ s28_d_6_1)
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := (LevelN_append s28_l_6_0 s28_l_6_1)
def s28_x_6 := toC16 s28_d_6
theorem s28_n_6 : 40 = s28_d_6.length := rfl
def s28_d_7 : List (List Nat) := [[w0,w2,w4,w23,w5,w40],[w0,w2,w23,w5,w40],[w19,w0,w2,w4,w5,w40],[w29,w0,w2,w5,w40],[w60,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w21,w40],[w136,w0,w2,w4,w5,w40],[w33,w0,w2,w4,w5,w40],[w62,w0,w2,w4,w5,w40],[w41,w0,w2,w4,w5,w40],[w0,w111,w4,w5,w40],[w0,w2,w4,w5,w158,w40],[w38,w0,w2,w4,w5,w40],[w149,w0,w2,w4,w5,w40],[w0,w2,w4,w42,w5,w40],[w66,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_7 : LevelN true s28_T 7 s28_d_7 := levelStep_fast (nl := 40) (nx := s28_x_6) (decHints s28_P 894 [4445110991203933707,815350909551456475,1012026475794860885,3842099008710078647,6147894343372178773,16229848256862994705,793108596792181169,1959167219538941214,2164873996537760611,15427954732961934749,9472041105602124548,3688504376926713141,3843036496725619764,16518660137520784131,3906373382690905605,6718666973073780784,8350528857756763096,6133407711243764595,712673974524522547,16748185390482884067,3219137890765049601,15780666077859565808,229124136591426380,292503128647645443,1099149918515695375,373240284730948528,16155316458309616896,8319242526900879858,3842101962626782083,13034403528834233091,11207691587490297293,620240767255961728,17355725559056949467,360295696882327696,289359300574642432,3459661728196866096,1089317417823437571,10511613704904679676,3977580363064457579,6133393752061196343,16482669084219212595,4746862459908855859,6470489007930985358,2446230716180435425,3474126208327234612,9226952123138065216,16433645134573161652,1927012535465103861,17370103347941126445,2281937063151592608,1925138357683159807,5899748806964953515,4468415268938667269,16244484338223022565,85010824649784915,1238509530141164548,4688562017436529009,6147788747077325121,1706869420872176352,1158926018757875006,8174333701093331728,3670716275380999345,6130899615772620117,12818685203559396037,16465710316805994420,13838437835198451282,14136571412835782923,10443853097902002946,917815184089423424,16432509949714353095,1153415275992928707,14320245680637412,5976558524932583536,2183647960334946784,4746862459901252076,3031086]) s28_cfg s28_l_6 s28_n_6 rfl (by decide +kernel)
def s28_x_7 := toC16 s28_d_7
theorem s28_n_7 : 16 = s28_d_7.length := rfl
def s28_d_8 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_8 : LevelN true s28_T 8 s28_d_8 := levelStep_fast (nl := 16) (nx := s28_x_7) (decHints s28_P 33 [14178393536092459495,13649982572796760533,15982523380235325927,60740]) s28_cfg s28_l_7 s28_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T : Nat := 8611013881176815488
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s29_B s2_B s2_L (by decide +kernel)
def s29_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[7,9,10,13,14],[1,3,5,6,11,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [128,512,1024,8192,16384]
def s29_QM : List Nat := [2,8,32,64,2048,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 5 6 64 17043521 1073741823 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [2272]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 9039155462795266048
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,17,21),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (12249977906276641280,4,[2,4,1],false) := mkSlice (w := 9) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18374966859414961920,6,[2,0,1,4],false) := mkSlice (w := 8) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (14757395258967641292,6,[2,0,4,3],false) := mkSlice (w := 2) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (71776119077928960,4,[2,0,1],true) := mkSlice (w := 16) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s30_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (14699973487531969536,4,[2,0,4],false) := mkSlice (w := 10) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s30_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (18374686483949813760,4,[1,2,0],true) := mkSlice (w := 24) s30_B s4_B s4_L (by decide +kernel)
def s30_Z : List SliceD := [(18446462603027742720,6,[3,2,1,0],true),(12249977906276641280,4,[2,4,1],false),(13889313184910721216,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(18374966859414961920,6,[2,0,1,4],false),(14757395258967641292,6,[2,0,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(12297641735351828480,4,[1,3,2],false),(71776119077928960,4,[2,0,1],true),(1085102592571150095,5,[0,1,3,4],false),(17294086455919964160,4,[0,1,4],false),(14699973487531969536,4,[2,0,4],false),(1080880403494997760,3,[0,1,4],false),(14757170082422194176,3,[0,2,3],false),(18374686483949813760,4,[1,2,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(0,2,3)]),(0,[(3,1,2),(3,4,3)]),(1,[(0,0,1)]),(2,[]),(2,[(1,1,2)]),(3,[(0,0,1)]),(4,[(3,0,3),(0,1,2)]),(5,[]),(5,[(2,1,2)]),(0,[]),(3,[]),(6,[]),(7,[]),(5,[(3,1,2),(0,0,2)]),(4,[]),(8,[]),(1,[]),(5,[(0,0,2),(1,1,2)]),(4,[(0,1,2),(0,0,3)]),(5,[(3,0,2)]),(9,[]),(10,[]),(9,[(3,0,3)]),(9,[(0,1,2)]),(7,[(0,0,1)]),(0,[(3,0,2)]),(9,[(1,0,3)]),(4,[(3,1,3),(0,0,3)]),(5,[(3,1,2)]),(0,[(1,0,1),(0,4,2)]),(11,[(0,0,2)]),(4,[(0,0,3)]),(4,[(3,0,3),(0,0,3)]),(2,[(2,1,2)]),(9,[(2,1,2)]),(0,[(3,0,2),(1,4,1)]),(0,[(3,1,3),(1,0,1)]),(4,[(3,0,3)]),(12,[]),(0,[(0,2,3)]),(13,[]),(5,[(0,1,2)]),(10,[(0,0,1)]),(5,[(0,0,2)]),(14,[]),(14,[(0,0,2)]),(3,[(2,0,1)]),(11,[]),(0,[(3,1,2)]),(7,[(2,1,2)]),(0,[(1,0,1)]),(0,[(0,1,2)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[11,15,16,21,22,24,26,27,29,30],[0,3,5,6,7,9,10,12,13,14,17,18,19,23,25,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2048,32768,65536,2097152,4194304,16777216,67108864,134217728,536870912,1073741824]
def s30_QM : List Nat := [1,8,32,64,128,512,1024,4096,8192,16384,131072,262144,524288,8388608,33554432,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 52 52 65535 10 16 65536 (ofL [281479271743489,4503668347895824,16777472]) (ofL [1152921504606846975,1152921504606846975,1099511627775]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[10,15,11,3,7,9,14,20,2,12,16,19,39,23,21,31],[32,43,24,0,37,25,34,6,22,47,52,53,55,57,13,30],[18,41,54,58,62,64,66,68,28,40,56,59,63,65,67,70],[71,72,82,60,61,73,80,69,74,75,76,108,4,8,77,78],[79,81,84,86,5,33,83,44,87,88,91,92,94,97,99,48],[49,27,85,89,90,93,95,96,98,100,101,107,1,29,35,42],[102,103,104,105,106,109,110,111,50,112,51,17,26,36,38,45],[46,113,114]]
def s30_d_2 : List (List Nat) := [[w41,w159,w160],[w41,w161,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_2 : LevelN true s30_T 2 s30_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 1) rfl rfl (by decide +kernel)
def s30_x_2 := toC16 s30_d_2
theorem s30_n_2 : 2 = s30_d_2.length := rfl
def s30_d_3 : List (List Nat) := [[w163,w164,w58,w5],[w163,w58,w2,w165],[w166,w41,w2,w160],[w41,w6,w159,w167],[w0,w159,w160,w40],[w41,w161,w30,w167],[w163,w41,w2,w162],[w0,w161,w162,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 2) (nx := s30_x_2) (decHints s30_P 4 [235671291]) s30_cfg s30_l_2 s30_n_2 rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 8 = s30_d_3.length := rfl
def s30_d_4_0 : List (List Nat) := [[w31,w58,w6,w62,w4],[w31,w58,w6,w0,w167],[w163,w58,w2,w4,w5],[w164,w58,w0,w4,w5],[w166,w58,w0,w2,w4],[w163,w58,w2,w167,w5],[w164,w58,w0,w167,w5],[w58,w0,w2,w167,w165],[w166,w58,w0,w2,w167],[w41,w2,w167,w160,w5],[w168,w41,w2,w167,w5],[w164,w41,w6,w167,w5],[w166,w41,w6,w2,w167],[w6,w0,w4,w169,w40],[w31,w163,w6,w4,w40],[w6,w0,w167,w169,w40],[w31,w163,w6,w167,w40],[w6,w0,w159,w4,w40],[w166,w0,w2,w160,w40],[w163,w164,w6,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4_0 : LevelN true s30_T 4 s30_d_4_0 := levelStep_fast (nl := 8) (nx := s30_x_3) (decHints s30_P 23 [9308795349991488395,4021647983354823107,64387]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4_1 : List (List Nat) := [[w163,w6,w2,w165,w40],[w6,w0,w159,w167,w40],[w163,w41,w30,w2,w167],[w41,w0,w2,w167,w162],[w41,w161,w2,w167,w5],[w41,w0,w159,w2,w167],[w0,w161,w30,w4,w40],[w0,w161,w30,w167,w40],[w163,w0,w2,w162,w40],[w7,w0,w167,w169,w40],[w164,w0,w2,w169,w40],[w163,w0,w170,w2,w40],[w7,w0,w159,w167,w40],[w166,w0,w2,w75,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4_1 : LevelN true s30_T 4 s30_d_4_1 := levelStep_fast (nl := 8) (nx := s30_x_3) (decHints s30_P 18 [13911491895063511240,10092831544617059016,136]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_d_4 : List (List Nat) := (s30_d_4_0 ++ s30_d_4_1)
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := (LevelN_append s30_l_4_0 s30_l_4_1)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 34 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w31,w171,w6,w0,w4,w40],[w6,w172,w0,w2,w4,w40],[w31,w173,w6,w0,w4,w40],[w58,w154,w0,w2,w4,w5],[w31,w154,w6,w0,w4,w40],[w58,w6,w62,w2,w4,w5],[w31,w58,w6,w0,w4,w40],[w58,w6,w0,w111,w4,w5],[w58,w6,w0,w2,w167,w5],[w58,w0,w2,w167,w4,w5],[w58,w0,w2,w167,w5],[w58,w0,w2,w4,w42,w5],[w31,w6,w62,w4,w40],[w41,w6,w2,w167,w5],[w31,w6,w0,w167,w4,w40],[w31,w6,w0,w167,w40],[w31,w149,w6,w0,w40],[w0,w2,w4,w160,w5,w40],[w168,w0,w2,w4,w5,w40],[w163,w6,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 34) (nx := s30_x_4) (decHints s30_P 116 [18095731807968890755,14394103369391126708,4362928301143318465,13309344854515191100,216177111684842303,1025726958964350208,4049787802418333832,10030376584413469713,808549552444196876,12731875996568636177,3307863621851320]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w164,w6,w0,w4,w5,w40],[w166,w6,w0,w2,w4,w40],[w0,w2,w167,w160,w5,w40],[w168,w0,w2,w167,w5,w40],[w163,w6,w2,w167,w5,w40],[w164,w6,w0,w167,w5,w40],[w6,w0,w2,w167,w165,w40],[w166,w6,w0,w2,w167,w40],[w9,w0,w30,w111,w4,w40],[w141,w9,w2,w4,w5,w40],[w0,w2,w167,w174,w5],[w175,w13,w0,w2,w4,w40],[w13,w0,w30,w4,w40],[w175,w13,w0,w4,w40],[w41,w0,w30,w2,w167],[w163,w41,w2,w167,w5],[w164,w41,w0,w2,w167,w5],[w166,w41,w0,w2,w167],[w176,w0,w2,w4,w177,w40],[w154,w0,w30,w111,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 34) (nx := s30_x_4) (decHints s30_P 132 [16123295395795991728,14254670423421768921,941768924131493596,3082944244752959597,13298481133312606211,3133233654029381053,3110715738125677363,4328296867053644667,13840672082920069180,11302869091960754137,3526619615993405200,15842408730461281713,2078030614]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w0,w178,w30,w111,w4,w40],[w163,w0,w30,w2,w4,w40],[w163,w0,w30,w2,w167,w40],[w0,w2,w167,w162,w40],[w0,w2,w4,w169,w40],[w31,w163,w0,w2,w4,w40],[w0,w2,w167,w169,w40],[w31,w163,w0,w2,w167,w40],[w0,w161,w2,w4,w5,w40],[w179,w0,w2,w4,w5,w40],[w180,w164,w0,w2,w4,w40],[w181,w164,w0,w2,w4,w40],[w0,w159,w2,w4,w40],[w0,w161,w2,w167,w5,w40],[w163,w0,w2,w167,w174,w5],[w163,w164,w0,w2,w5,w40],[w163,w0,w2,w165,w40],[w179,w0,w2,w167,w5,w40],[w180,w164,w0,w2,w167,w40],[w181,w164,w0,w2,w167,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 34) (nx := s30_x_4) (decHints s30_P 115 [5833060097416958511,14032884099345931569,1093549041147819188,5430016313113910922,12819602939790431023,5418670059536062427,13502183175782340667,1877945297215886001,15578804353657470238,9837781230684280693,17316722695035454015,14398765758185954066,4]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w0,w170,w2,w167,w40],[w0,w159,w2,w167,w40],[w166,w7,w0,w2,w167,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 34) (nx := s30_x_4) (decHints s30_P 34 [12760304923435805576,18075673258688180914,11597150893424832880,8210467776933990075]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := ((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ s30_d_5_3))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 s30_l_5_3))
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 63 = s30_d_5.length := rfl
def s30_d_6_0 : List (List Nat) := [[w171,w6,w0,w2,w4,w5,w40],[w173,w6,w0,w2,w4,w5,w40],[w182,w6,w0,w2,w4,w5,w40],[w110,w6,w0,w2,w4,w5,w40],[w154,w6,w0,w2,w4,w5,w40],[w154,w0,w2,w4,w5,w40],[w58,w6,w0,w2,w4,w5,w40],[w58,w0,w2,w4,w5,w40],[w6,w62,w2,w4,w5,w40],[w41,w6,w2,w4,w5,w40],[w31,w6,w0,w4,w40],[w6,w0,w111,w4,w5,w40],[w6,w0,w2,w183,w4,w5,w40],[w6,w0,w2,w167,w4,w5,w40],[w6,w0,w2,w167,w5,w40],[w149,w6,w0,w2,w5,w40],[w6,w0,w2,w4,w42,w5,w40],[w9,w0,w30,w2,w4,w5,w40],[w9,w0,w30,w2,w4,w40],[w31,w9,w0,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 63) (nx := s30_x_5) (decHints s30_P 416 [8127313151268421682,1172802497185038384,11443578215950513578,7789850862917134233,13957152225636326252,8089595595004631234,15860430705355265826,2097300408763226894,14218340180935595035,12440853586903647378,1945559454497906203,1993028497963290880,12446450392153305115,14673638782825827505,18193473748945521547,10064604115050990475,4957399632314149003,14483810948463220048,4957279016166568718,4823480629858474779,6278712006551421684,12375899283670814877,6563976517238599853,11248739891870282075,12885273530443825968,1962826628785189110,4468135980686380827,5886657278240623387,12745380575480644021,1279299435808013516,7354501449607552342,1347914614002923297,3715734755198317635,3115315781965165235,2177544174498626403,2178145664804029252,3912504]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w9,w0,w111,w2,w4,w5,w40],[w9,w0,w2,w4,w42,w5,w40],[w0,w2,w4,w174,w5,w40],[w0,w2,w4,w174,w5],[w19,w0,w2,w167,w5,w40],[w13,w0,w2,w4,w5,w40],[w13,w0,w4,w5,w40],[w0,w184,w2,w4,w40],[w29,w0,w30,w2,w4,w40],[w60,w0,w16,w2,w4,w5,w40],[w32,w0,w2,w4,w5,w40],[w32,w0,w4,w5,w40],[w0,w2,w120,w5,w40],[w185,w0,w2,w5,w40],[w62,w0,w16,w2,w4,w5,w40],[w62,w0,w30,w2,w4,w40],[w31,w62,w0,w2,w4,w40],[w186,w0,w2,w4,w5,w40],[w41,w0,w30,w2,w4,w40],[w41,w0,w2,w167,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 63) (nx := s30_x_5) (decHints s30_P 450 [504892610069923591,3616918611299533682,2891914754073179188,11041456390943942617,16299210960069853960,9816484197644271153,2388511380928070203,8206453538525697362,4899920939764380600,672603589420626160,4123391269073298334,137828766616022535,16275448204106335230,1161385408183001250,3110838680002179552,3654406333081596689,4013695948713300267,1238330997150507,16146901186593755170,16158381212527943699,1648344814742806038,2873329693105197536,135422591654945566,3708399428581589422,3687176253736882807,8867895214959852331,13970635151808273073,14603919818596205638,6101158691191040710,4907540824853577797,63536974006444059,12876691550205621217,1923566436339159319,4469071738901205233,941074213381349501,17427770520772927504,15818364901310545024,33265]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w0,w16,w2,w4,w42,w5,w40],[w0,w2,w4,w177,w5,w40],[w3,w0,w2,w167,w5,w40],[w0,w30,w111,w4,w40],[w0,w30,w2,w167,w4,w40],[w0,w30,w2,w167,w40],[w149,w0,w30,w2,w40],[w31,w0,w2,w167,w4,w40],[w31,w0,w2,w167,w40],[w31,w149,w0,w2,w40],[w154,w0,w111,w2,w4,w5,w40],[w141,w0,w2,w4,w5,w40],[w0,w178,w111,w2,w4,w5,w40],[w163,w0,w2,w4,w5,w40],[w164,w0,w2,w4,w5,w40],[w166,w0,w2,w4,w40],[w149,w0,w2,w167,w5],[w163,w0,w2,w167,w5,w40],[w164,w0,w2,w167,w5,w40],[w0,w2,w167,w165,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 63) (nx := s30_x_5) (decHints s30_P 585 [3761389559301027633,16315174019730316852,4260987516047735569,2388511380924924475,1308140885088693077,12915153570809974558,2255761566162370071,3103845533069787952,1086127490477989755,3545228041052558105,1382802109461574708,8875305359248331571,1490999405112897823,3536288015123067377,3683394044407525681,836274379584221921,13021649377692791265,5418775156027212283,3727716188578626574,807008426013199032,1246190101108830515,6578434538441323953,7724585316904539313,12802355744145455979,12912686182679407498,11172193772683075120,13885920577894605598,135313258640957628,4922925664227335625,2374616642905121397,2995473336455749881,15019539336248865823,7355881370018772036,41342037207109665,346908022311874672,5977780030866452976,3950294733399717393,7931810095820123703,2279090927852984111,155340233043418741,1721393213515060450,9435954739408123739,10589463566274113792,1121406683984156633,69932371506376573,17525610817233158263,5914552030497280434,17590781931210995381,7728729700166744032,1089440429898675063,1737597031936641904,5430034806051301256,11202441378944331595,5968203]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w166,w0,w2,w167,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 63) (nx := s30_x_5) (decHints s30_P 23 [17658365748367849185,2246752949314731857,6222323320]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ s30_d_6_3))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 s30_l_6_3))
def s30_x_6 := toC16 s30_d_6
theorem s30_n_6 : 61 = s30_d_6.length := rfl
def s30_d_7_0 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w9,w0,w2,w4,w5,w40],[w0,w2,w4,w23,w5,w40],[w19,w0,w2,w4,w5,w40],[w29,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w5,w40],[w33,w0,w2,w4,w5,w40],[w62,w0,w2,w4,w5,w40],[w41,w0,w2,w4,w5,w40],[w0,w16,w2,w4,w5,w40],[w3,w0,w2,w4,w5,w40],[w0,w30,w2,w4,w5,w40],[w0,w30,w2,w4,w40],[w31,w0,w2,w4,w40],[w0,w111,w2,w4,w5,w40],[w0,w2,w183,w4,w5,w40],[w38,w0,w2,w4,w5,w40],[w0,w2,w167,w4,w5,w40],[w0,w2,w167,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 61) (nx := s30_x_6) (decHints s30_P 1127 [14342874237221732836,5886996091239033367,3472275580078572827,16473324869792080032,13971324124533154817,14716921015899589130,2314850483854514971,10398899500803449568,856842855493329924,4643248744859306286,5796133134354604096,2483981631667560528,10623206279399460096,11155451628913426947,145208111727313849,2874213702099460702,2963973449970493790,2603678865487439141,6133376190259274532,3324184500729881170,2172955063807762464,2574251054245683771,1094638609492992034,22782982056463876,16149945801237352528,257711954458182182,1614011120822452738,7427000939243115537,3317475145006780768,12683841962199024614,76612191588868462,289428707702038785,146102151090862032,1175527465291292416,7018261954428954080,2189277253712601374,2340070021435004245,10738008030966806816,5839199568156201101,12308603227770777662,49065294372871695,16149943450302693440,1648490108502958178,9880635762021519840,6849781870836470184,2810778331962700654,3388975228114759730,3690196529595032591,2566561535391774007,17506529824551891747,2442116489520751163,2244240817829324322,2620534103385981002,2178367972369640676,3732672926901666065,2526878118991257962,4689677750074896675,3342060030706083438,1612682710003822867,1134119087480368107,16279161440740438301,2448866512352521793,5036790482119815955,13456209930286654620,17558195875937117354,676382997108568049,2213828400494035412,17015482811937014245,17396913977273790743,9102877868678374577,2305907949137047724,4257081492830807554,7139069514224902979,2586774076921045534,2459002925533499921,2477576156164137504,16574968609425740370,7053514853585133057,3269928210201194082,2810255167315210288,8083486664253570345,17468098684937794615,5994841631896990481,212075346377773390,2586493864565085477,10923118863761866997,17362191390560320047,17632914287673669303,3393395200446321121,776998750]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w149,w0,w2,w4,w5,w40],[w149,w0,w2,w5,w40],[w0,w2,w4,w42,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 61) (nx := s30_x_6) (decHints s30_P 159 [3621529764191404578,16164071236876510549,16299123342704517153,1305569672530440370,7948870188549124642,17659347664047833602,16503915892426659072,16504551314143649553,1232081509329640645,17430371336380485392,13902965069886208769,8151815622438032961,7374053222976185889]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ s30_d_7_1)
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 s30_l_7_1)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 23 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 23) (nx := s30_x_7) (decHints s30_P 44 [10100725263555642619,4743588507087080806,14719245538103143852,15973543666758045030,1622]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 6293701384597911568
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (18374966859414961920,7,[1,0,2,4],false) := mkSlice (w := 8) s31_B s13_B s13_L (by decide +kernel)
def s31_Z : List SliceD := [(18374966859414961920,7,[1,0,2,4],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[4,11,13,16,25,26],[0,3,5,6,27,29])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [16,2048,8192,65536,33554432,67108864]
def s31_QM : List Nat := [1,8,32,64,134217728,536870912]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 6 6 64 1090785345 68719476735 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_7 : LevelN true s31_T 7 s31_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [118752]) s31_cfg (LevelN_nil true s31_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T : Nat := 15983612631329092352
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,8,10),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (3472328296227680304,3,[0,4,3],false) := mkSlice (w := 4) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (1080880403494997760,4,[4,0,1],true) := mkSlice (w := 8) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (17294086455919964160,4,[4,0,1],true) := mkSlice (w := 12) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s32_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (11574427654092267680,4,[3,1,4],false) := mkSlice (w := 5) s32_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (71776119077928960,3,[2,1,0],true) := mkSlice (w := 16) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (1085086035472220160,3,[3,1,0],true) := mkSlice (w := 16) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false),(6148914691236517205,5,[1,2,3,4],false),(3472328296227680304,3,[0,4,3],false),(1080880403494997760,4,[4,0,1],true),(17294086455919964160,4,[4,0,1],true),(12297829382473034410,6,[2,1,4,3],false),(11574427654092267680,4,[3,1,4],false),(71776119077928960,3,[2,1,0],true),(1085086035472220160,3,[3,1,0],true)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(3,4,2)]),(0,[(3,0,2),(1,4,1)]),(1,[(0,1,3)]),(0,[(2,0,1)]),(2,[]),(3,[(2,1,2)]),(0,[(2,0,1),(0,4,2)]),(3,[(0,0,1)]),(0,[(0,0,2)]),(4,[(2,0,1)]),(4,[(0,0,1)]),(3,[]),(5,[(3,1,2),(3,4,3)]),(5,[(3,1,2),(1,4,3)]),(5,[(1,0,3),(0,4,1)]),(6,[(2,0,2)]),(7,[]),(0,[(3,1,2),(3,4,3)]),(5,[]),(0,[(2,0,1),(3,4,2)]),(1,[]),(5,[(0,0,1)]),(5,[(3,0,1)]),(1,[(2,0,1)]),(4,[(2,1,2)]),(5,[(1,0,3)]),(1,[(1,1,2)]),(1,[(3,1,3)]),(0,[(0,0,2),(1,4,1)]),(8,[]),(5,[(3,0,1),(3,4,2)]),(0,[]),(4,[]),(0,[(3,1,2)]),(5,[(1,0,3),(0,4,2)]),(5,[(3,1,3)]),(5,[(0,1,2)]),(0,[(0,1,2)]),(5,[(1,1,2)]),(5,[(3,1,2)]),(5,[(3,0,2)]),(5,[(0,2,3)]),(5,[(3,2,3)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[9,12,16,20,22,23,24,26,27,30,31],[0,1,2,4,5,6,7,11,14,17,18,19,21,25,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [512,4096,65536,1048576,4194304,8388608,16777216,67108864,134217728,1073741824,2147483648]
def s32_QM : List Nat := [1,2,4,16,32,64,128,2048,16384,131072,262144,524288,2097152,33554432,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 43 43 32767 11 15 32768 (ofL [35185445863425,35185445863425,1073774593]) (ofL [1152921504606846975,1152921504606846975,35184372088831]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[4,11,16,31,18,20,3,8,32,22,25,27,45,44,5,7],[15,29,46,47,48,49,33,43,10,24,26,54,50,51,23,52],[53,55,60,14,17,19,56,28,59,68,69,71,0,12,21,57],[58,61,62,63,64,65,30,70,72,74,75,39,1,2,6,13],[66,67,73,77,78,34,37,40,9,76,35,36,38,41,42]]
def s32_d_3 : List (List Nat) := [[w2,w75,w177,w5],[w3,w75,w5,w187],[w130,w2,w75,w4],[w188,w2,w75,w158],[w2,w75,w5,w189],[w75,w4,w5,w99],[w35,w89,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 0 []) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
theorem s32_n_3 : 7 = s32_d_3.length := rfl
def s32_d_4_0 : List (List Nat) := [[w3,w2,w75,w5,w40],[w2,w75,w4,w5,w187],[w54,w2,w75,w4,w5],[w190,w2,w75,w5,w40],[w2,w75,w5,w158,w40],[w149,w2,w75,w5,w40],[w2,w75,w4,w42,w5],[w188,w2,w75,w4,w5],[w7,w2,w177,w5,w40],[w3,w7,w5,w40,w187],[w7,w130,w2,w4,w40],[w188,w7,w2,w158,w40],[w7,w2,w5,w189,w40],[w7,w4,w5,w99,w40],[w191,w2,w4,w5,w40],[w3,w2,w89,w5,w40],[w111,w89,w4,w5,w40],[w54,w89,w4,w5,w40],[w192,w2,w89,w5,w40],[w2,w89,w5,w158,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4_0 : LevelN true s32_T 4 s32_d_4_0 := levelStep_fast (nl := 7) (nx := s32_x_3) (decHints s32_P 26 [2373874959145487133,4253310225586293627,17993578946258603819,43824]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4_1 : List (List Nat) := [[w149,w2,w89,w5,w40],[w62,w2,w177,w5,w40],[w62,w35,w2,w5,w40],[w193,w2,w177,w5,w40],[w176,w0,w2,w177,w40],[w3,w0,w130,w2,w40],[w194,w2,w195,w5,w40],[w194,w2,w4,w196,w40],[w194,w130,w2,w4,w40],[w0,w130,w2,w195,w40],[w0,w197,w2,w5,w40],[w54,w0,w35,w5,w40],[w54,w0,w2,w5,w189],[w198,w0,w2,w5,w40],[w188,w0,w35,w2,w40],[w0,w2,w199,w158,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4_1 : LevelN true s32_T 4 s32_d_4_1 := levelStep_fast (nl := 7) (nx := s32_x_3) (decHints s32_P 18 [17496996769345022795,14247632294592125760,9]) s32_cfg s32_l_3 s32_n_3 rfl (by decide +kernel)
def s32_d_4 : List (List Nat) := (s32_d_4_0 ++ s32_d_4_1)
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := (LevelN_append s32_l_4_0 s32_l_4_1)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 36 = s32_d_4.length := rfl
def s32_d_5_0 : List (List Nat) := [[w2,w75,w4,w5,w40],[w3,w7,w2,w5,w40],[w7,w61,w2,w4,w5,w40],[w7,w2,w4,w5,w40,w187],[w7,w54,w2,w4,w5,w40],[w7,w2,w5,w158,w40],[w149,w7,w2,w5,w40],[w7,w2,w4,w42,w5,w40],[w188,w7,w2,w4,w5,w40],[w2,w89,w4,w5,w40],[w3,w62,w2,w5,w40],[w62,w111,w2,w4,w5,w40],[w54,w62,w2,w4,w5,w40],[w62,w2,w5,w158,w40],[w149,w62,w2,w5,w40],[w0,w2,w177,w5,w40],[w3,w0,w2,w5,w40,w187],[w3,w54,w0,w2,w5,w40],[w61,w0,w2,w158,w40],[w0,w2,w4,w200,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5_0 : LevelN true s32_T 5 s32_d_5_0 := levelStep_fast (nl := 36) (nx := s32_x_4) (decHints s32_P 205 [6159706148058147908,15262730660535381131,915286885805569635,14146562956753652971,46658557637316708,13890146207236094971,12685344941442861830,14268896069303318960,15908910458405736641,8344528943055361094,11041803318976006973,14000422080231234644,5453055107798120407,15136442383332401783,15840583949171601592,27286655228656601,13948710969779469192,2450242008764195102,37391985418241]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5_1 : List (List Nat) := [[w194,w54,w2,w4,w5,w40],[w54,w0,w2,w195,w5,w40],[w54,w0,w2,w4,w196,w40],[w54,w0,w130,w2,w4,w40],[w0,w130,w2,w4,w40],[w54,w0,w2,w5,w158,w40],[w149,w54,w0,w2,w5,w40],[w0,w35,w2,w5,w40],[w188,w0,w2,w158,w40],[w0,w2,w5,w189,w40],[w0,w201,w2,w5,w40],[w0,w2,w4,w5,w99,w40],[w0,w2,w199,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5_1 : LevelN true s32_T 5 s32_d_5_1 := levelStep_fast (nl := 36) (nx := s32_x_4) (decHints s32_P 138 [18162398482588088260,2444118677576921947,2720968201873730829,1085960126074756126,2403527380388670759,1231957492934675456,2220275792593552179,14245185936507938831,2480534452283961888,3548785929397269083,483769585906094386,4628511502125568256,151986229]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_d_5 : List (List Nat) := (s32_d_5_0 ++ s32_d_5_1)
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := (LevelN_append s32_l_5_0 s32_l_5_1)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 33 = s32_d_5.length := rfl
def s32_d_6 : List (List Nat) := [[w7,w2,w4,w5,w40],[w62,w2,w4,w5,w40],[w3,w0,w2,w5,w40],[w0,w30,w2,w4,w5,w40],[w61,w0,w2,w4,w5,w40],[w0,w111,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w187],[w202,w0,w2,w4,w5,w40],[w54,w0,w2,w4,w5,w40],[w0,w2,w5,w158,w40],[w149,w0,w2,w5,w40],[w0,w2,w4,w42,w5,w40],[w188,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 33) (nx := s32_x_5) (decHints s32_P 499 [16630507366358869060,10018169526181454513,12881334843403049830,6637870738585208147,14372888706753973031,4075925896141037179,421095914952593459,2203889217694775705,4978756309143814416,9296292893553919296,76843906130522897,2526893521814753568,2013374986671296897,1255678709119090978,864767017310556705,1225964261918900255,12749690683061746434,6076009177705024271,3326948471634048036,360307840889586467,3675078046313153604,153124619941908736,4615984390829376046,15146655614976074324,67560656526577946,144721893814922379,701059676828843714,15090768580875953633,15123425368291155484,9226475615087874320,230786520283410432,12831048953897946971,148913522771436752,6075850811002518530,9372871674787533348,4778639029952189203,1261327866382340676,2887408532533088819,300312989585681]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 13 = s32_d_6.length := rfl
def s32_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 13) (nx := s32_x_6) (decHints s32_P 30 [2175770970450342372,13964177797511885595,1639605330196611890]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T : Nat := 15985545641490649360
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s33_B s14_B s14_L (by decide +kernel)
def s33_Z : List SliceD := [(71777214294589695,5,[0,1,4,2],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[4,8,19,22,26],[0,3,5,6,9,10,17,18])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,256,524288,4194304,67108864]
def s33_QM : List Nat := [1,8,32,64,512,1024,131072,262144]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 5 8 256 4311810305 1099511627775 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_5 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [2272]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 6 := lowSearch s33_B s33_l_5 (by decide +kernel)

def s34_T : Nat := 6580190065678452736
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,18,22),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (17294086455919964160,4,[0,1,4],false) := mkSlice (w := 12) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (14757170082422194176,4,[0,3,2],false) := mkSlice (w := 18) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (12249977906276641280,3,[2,4,1],false) := mkSlice (w := 9) s34_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (14699973487531969536,4,[2,4,0],false) := mkSlice (w := 10) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (18374686483949813760,4,[1,0,2],true) := mkSlice (w := 24) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s34_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (14757395258967641292,5,[2,4,0,3],false) := mkSlice (w := 2) s34_B s20_B s20_L (by decide +kernel)
def s34_Z : List SliceD := [(17294086455919964160,4,[0,1,4],false),(14757170082422194176,4,[0,3,2],false),(12249977906276641280,3,[2,4,1],false),(14699973487531969536,4,[2,4,0],false),(18374686483949813760,4,[1,0,2],true),(1085102592571150095,5,[1,0,3,4],false),(14757395258967641292,5,[2,4,0,3],false)]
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
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[(0,1,2)]),(6,[]),(4,[(2,0,1)]),(1,[]),(5,[]),(0,[(0,0,1)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[11,15,16,22,24,25,27,28,30],[0,3,6,7,9,10,12,13,14,17,18,19,21,23,26,29,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2048,32768,65536,4194304,16777216,33554432,134217728,268435456,1073741824]
def s34_QM : List Nat := [1,8,64,128,512,1024,4096,8192,16384,131072,262144,524288,2097152,8388608,67108864,536870912,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 11 11 131071 9 17 131072 (ofL [2251816993685505,576465150383489280,65536]) (ofL [1152921504606846975,1152921504606846975,8589934591]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0,8,4,9,6,3,2,5,1,11,12,13,15,16,17,18],[19,20,14,7,10,21,22,23]]
def s34_d_4 : List (List Nat) := [[w203,w60,w0,w4,w40],[w204,w60,w0,w4,w40],[w204,w60,w62,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 3 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w6,w60,w0,w2,w4,w40],[w0,w205,w2,w4,w40],[w182,w60,w0,w2,w4,w40],[w132,w60,w0,w2,w4,w40],[w60,w62,w0,w2,w4,w40],[w60,w62,w2,w4,w40],[w41,w60,w2,w4,w40],[w60,w0,w2,w167,w40],[w149,w60,w0,w2,w40],[w60,w0,w2,w4,w40],[w204,w62,w0,w4,w5,w40],[w204,w0,w4,w5,w40],[w123,w0,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 3) (nx := s34_x_4) (decHints s34_P 63 [29931546111141888,153793514128324706,2306405994188646256,79017550962368514,544]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 13 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w40],[w136,w0,w2,w4,w40],[w33,w0,w2,w4,w5,w40],[w62,w0,w2,w4,w5,w40],[w41,w0,w2,w4,w5,w40],[w0,w2,w167,w5,w40],[w149,w0,w2,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 13) (nx := s34_x_5) (decHints s34_P 279 [4747163465435792964,4904773604250850884,16259507584236520262,76917783683941473,148935872257279056,144711144858330670,2861475121473461762,2462091720543000930,2327082436472632246,136516454738560432,4468135863867531806,2383084827151914053,12341061313561231366,12759086972044065713,1459977036236991265,1255574521518370819,3666249923065786977,1433022169629372958,4242408511469052160,16149364969094373683,31464977]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 10 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 10) (nx := s34_x_6) (decHints s34_P 44 [1945690327004456009,4631178449586830123,7711013253396250945,258]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 4456365777109922064
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (12297829382473034410,5,[2,3,1,4],false) := mkSlice (w := 1) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (56294136361779,4,[0,2,3],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (12249977906276641280,4,[1,4,2],false) := mkSlice (w := 9) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (17361376567555522560,4,[0,1,3],true) := mkSlice (w := 20) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (18374686483949813760,4,[0,1,2],true) := mkSlice (w := 24) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (71777214294589695,5,[0,1,4,2],false) := mkSlice (w := 0) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s35_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (12297641735351828480,4,[2,3,1],false) := mkSlice (w := 17) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (11574427654092267680,4,[1,4,3],false) := mkSlice (w := 5) s35_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (67555025218437360,3,[4,1,0],true) := mkSlice (w := 4) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (1080880403494997760,3,[4,1,0],true) := mkSlice (w := 8) s35_B s6_B s6_L (by decide +kernel)
def s35_Z : List SliceD := [(12297829382473034410,5,[2,3,1,4],false),(6148820867675914240,4,[1,2,3],false),(56294136361779,4,[0,2,3],false),(12249977906276641280,4,[1,4,2],false),(3689292520605548544,4,[0,2,3],false),(17361376567555522560,4,[0,1,3],true),(18374686483949813760,4,[0,1,2],true),(71777214294589695,5,[0,1,4,2],false),(1085086035472220160,3,[0,1,3],false),(1085102592571150095,5,[0,1,4,3],false),(12297641735351828480,4,[2,3,1],false),(11574427654092267680,4,[1,4,3],false),(67555025218437360,3,[4,1,0],true),(1080880403494997760,3,[4,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)]),(1,[]),(2,[]),(3,[(0,0,1)]),(0,[(2,2,3)]),(4,[]),(5,[]),(6,[]),(7,[(0,1,2)]),(5,[(1,0,2)]),(7,[(2,1,2)]),(8,[]),(9,[(2,1,2)]),(9,[(0,1,2)]),(10,[]),(3,[]),(11,[(0,0,1)]),(1,[(3,0,1)]),(11,[]),(9,[]),(7,[]),(12,[]),(13,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[],[2]],[4,8,13,19,20,22,23,24,26,27,28],[0,3,5,6,7,9,10,11,14,15,16,17,18,21,25,30,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,256,8192,524288,1048576,4194304,8388608,16777216,67108864,134217728,268435456]
def s35_QM : List Nat := [1,8,32,64,128,512,1024,2048,16384,32768,65536,131072,262144,2097152,33554432,1073741824,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 23 23 131071 11 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,127]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[5,6,7,1,0,8,14,3,2,13,15,20,16,19,18,21],[10,11,9,56,4,24,25,29,30,32,41,50,22,23,64,31],[33,35,36,37,38,42,43,44,45,48,49,55,57,58,12,26],[66,28,34,40,27,46,47,51,53,54,59,60,65,76,17,74],[39,69,52,61,63,67,72,75,77,78,79,80,82,91,92,96],[101,108,95,114,103,97,99,105,62,123,124,110,116,127,130,68],[131,70,71,135,73,136,117,81,83,84]]
def s35_d_5_0 : List (List Nat) := [[w0,w2,w4,w206,w5,w40],[w0,w2,w75,w183,w4,w5],[w7,w111,w2,w4,w23,w5],[w0,w2,w4,w207,w5,w40],[w9,w0,w2,w208,w4,w5],[w79,w0,w2,w209,w4,w5],[w79,w0,w111,w2,w4,w5],[w141,w111,w2,w4,w23,w5],[w210,w0,w111,w2,w4,w5],[w0,w111,w2,w211,w4,w5],[w0,w111,w211,w4,w5],[w0,w2,w212,w211,w4,w5],[w0,w111,w2,w4,w213],[w0,w111,w2,w214,w5],[w0,w111,w2,w135,w4,w5],[w0,w111,w2,w215,w4,w5],[w0,w2,w216,w215,w4,w5],[w0,w111,w2,w217,w4,w5],[w218,w0,w2,w4,w5],[w8,w61,w0,w111,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 38 [2441241288892756804,3618379754459243063,89667600930]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w0,w2,w4,w219,w5,w40],[w0,w2,w4,w68,w5,w146],[w111,w2,w4,w220,w5],[w221,w111,w2,w4,w5],[w0,w111,w2,w4,w219,w5],[w0,w2,w4,w219,w5],[w0,w111,w2,w4,w222,w5],[w0,w111,w2,w183,w158],[w223,w0,w111,w2,w4,w5],[w224,w0,w111,w2,w4,w5],[w224,w0,w111,w4,w5],[w0,w111,w2,w225,w4,w5],[w0,w111,w2,w226,w4,w5],[w0,w2,w227,w228],[w0,w2,w229,w4,w5],[w202,w0,w2,w4,w222,w5],[w0,w2,w4,w230,w222,w5],[w231,w0,w2,w4,w222,w5],[w224,w0,w2,w232,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 55 [6150510120766256389,152577120048320881,7718630863682003230,2513326352462238059,1069137]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := (s35_d_5_0 ++ s35_d_5_1)
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append s35_l_5_0 s35_l_5_1)
def s35_x_5 := toC16 s35_d_5
theorem s35_n_5 : 39 = s35_d_5.length := rfl
def s35_d_6_0 : List (List Nat) := [[w6,w0,w2,w183,w4,w5,w40],[w0,w111,w2,w18,w4,w5],[w0,w2,w114,w4,w5],[w233,w0,w2,w4,w5],[w0,w2,w4,w5,w234],[w0,w2,w75,w4,w5],[w7,w2,w4,w23,w5,w40],[w7,w8,w0,w2,w4,w5,w40],[w7,w0,w111,w2,w4,w5],[w7,w0,w2,w183,w4,w5,w40],[w9,w0,w30,w2,w4,w5,w40],[w8,w60,w0,w2,w4,w5,w40],[w9,w0,w111,w2,w4,w5],[w79,w0,w2,w4,w5,w40],[w0,w111,w2,w4,w23,w5],[w0,w2,w211,w4,w5,w40],[w0,w2,w4,w213,w40],[w0,w2,w214,w5,w40],[w136,w0,w111,w2,w4,w5],[w0,w2,w215,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 39) (nx := s35_x_5) (decHints s35_P 453 [16188192593599070912,234187679296651329,297892957811383044,302924473689190452,13159641806687895648,18303112096960111025,16149369366119571718,135392753774370321,3761688987509470318,9255038087765962756,8518897627003794915,3721849279089738547,220535878338035987,23120054086557744,3806386332385345600,12106724967263316245,15155236663949537712,3765063920517841173,76635965087630626,9326110408003702801,15799157232640304708,72364638046604212,3540200328344375372,2720995639564447795,146410762767241618,16221440158945915680,3721068260142161445,16326308107315785251,16942544598552422338,14492936480256696924,4765444075739640359,3935188692479574276,27169280032396032,6]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w29,w0,w111,w2,w4,w5],[w62,w0,w2,w183,w4,w5,w40],[w2,w235,w4,w5,w40],[w236,w2,w4,w5,w40],[w0,w2,w4,w1,w5,w37,w40],[w0,w111,w2,w4,w1,w5],[w0,w2,w4,w127,w5],[w237,w0,w2,w4,w5],[w0,w2,w4,w5,w238],[w0,w2,w208,w4,w5],[w8,w61,w0,w2,w4,w5,w40],[w8,w0,w111,w2,w4,w5],[w202,w8,w0,w2,w4,w5],[w202,w0,w111,w4,w5],[w0,w111,w2,w183,w4,w5,w40],[w0,w111,w2,w129,w4,w5],[w141,w0,w111,w2,w4,w5],[w202,w0,w2,w4,w5],[w0,w111,w2,w4,w68,w5],[w239,w0,w111,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 39) (nx := s35_x_5) (decHints s35_P 356 [2608715152220540945,10471822921605321810,12977967842145089106,16148632357283776321,363396633425108537,9259718640527289182,72074847693574448,13105765302700953601,4504703462519220,18304283650923628545,16149369366119571718,135390554751114769,6290255271151306638,2341954278203065634,5919227447428298832,4876413858946880021,123042291816399156,6777833673036136766,6566911262238292403,16293478780718035184,5859389837922098689,522897141480298496,297892957806003200,289675379532292160,16215771223789132574,16159217957919006241,4913745325460295698,2162009318165372947]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w0,w111,w2,w183,w4,w5],[w0,w111,w2,w4,w5,w158],[w240,w0,w111,w2,w4,w5],[w241,w2,w4,w5,w40],[w242,w2,w4,w5,w40],[w0,w2,w4,w228,w40],[w0,w2,w243,w5,w40],[w202,w241,w2,w4,w5],[w202,w242,w2,w4,w5],[w0,w111,w2,w4,w5],[w202,w0,w2,w4,w228],[w202,w0,w2,w243,w5],[w202,w0,w2,w183,w4,w5],[w54,w0,w2,w183,w4,w5,w40],[w2,w4,w220,w5,w40],[w221,w2,w4,w5,w40],[w0,w2,w4,w222,w5,w40],[w0,w2,w4,w5,w244],[w245,w0,w2,w4,w5],[w0,w2,w183,w158,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 39) (nx := s35_x_5) (decHints s35_P 418 [1520940462456554819,5835544736446135553,1243295940364800290,15931218703833419792,17078533936639970337,2384410902333018114,16154444994237563409,135704035257618447,2441406203931001646,2311155978517602334,16213237942575830496,16213519423389117953,18303473439779855905,16149369366119571713,1513770243480359221,1288068940741337106,112029108187292190,382267070695465342,6600925620807521713,3244195082017135414,3913769162167625136,8599135756727587200,1964725464412707941,5135541165641914229,13331497360611900230,2178285713302590644,2186942046973300917,9871063554780704252,2171264014468776176,13288862323110318048,2384956308610003078,10455478331218927237,825700771400340005,5814346259828184334,1203552963571794657,30]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w224,w0,w2,w4,w5,w40],[w0,w2,w226,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 39) (nx := s35_x_5) (decHints s35_P 61 [1225577237534815299,1090453483791904768,2493061541009677591,586787438609863181,8194]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ s35_d_6_1) ++ (s35_d_6_2 ++ s35_d_6_3))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 s35_l_6_1) (LevelN_append s35_l_6_2 s35_l_6_3))
def s35_x_6 := toC16 s35_d_6
theorem s35_n_6 : 62 = s35_d_6.length := rfl
def s35_d_7_0 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w0,w2,w18,w4,w5,w40],[w7,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w9,w0,w2,w4,w5,w40],[w0,w2,w4,w23,w5,w40],[w136,w0,w2,w4,w5,w40],[w29,w0,w2,w4,w5,w40],[w62,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w246],[w247,w0,w2,w4,w5,w40],[w41,w0,w2,w4,w5,w40],[w0,w16,w2,w4,w5,w40],[w0,w2,w4,w1,w5,w40],[w31,w0,w2,w4,w5,w40],[w8,w0,w2,w4,w5,w40],[w0,w111,w2,w4,w5,w40],[w0,w111,w2,w4,w5],[w0,w2,w4,w5,w40,w187],[w202,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 62) (nx := s35_x_6) (decHints s35_P 1064 [2305890288234529536,424233382168276992,3474210709425619198,11773592754771406339,4251873257214445108,4805816203923726448,16591949599466590641,13220989938075438001,7147213089775747169,3617009743577682739,7868685792652047115,2246800004409733888,11590862121272880690,13451882857286873584,1432250247508328499,16143997297829785600,71499266345152570,4264962797781235578,806762478786773811,16361879897347522867,3755907928798343444,3536220817747808620,4834119501702968899,12087944047480621622,1204398052938095223,2531654179247493649,2674876366077467680,3611922352496095777,3324551678654604195,16010211884531399452,4842221053811900689,7350157596045754998,3761685675572937539,1278013456436532241,509295854573693286,3905149961069880110,3473228603030969891,1167276741356565265,2435324799191359616,2441265466952450065,2166336837312851998,2513046937857430240,2305860601817084640,3315179419548524544,28204320119967235,208043157474107748,230847087924753252,36204858466894592,9009467015436803,1818898029769244768,3129442853096726417,13691362883600916480,3666215633468528921,1153232920258503393,12735336605755113728,1154013448519085060,4436396828855057,27021666501594113,16149911218689400880,2585114427689248681,1381313583359844382,12876514998180904977,9418909239770548368,13247639092738066463,1153220606137971139,1801668613000462784,6917669801653469465,578187217775878192,2305890288234530862,2386063978569707520,3244894143552292865,10518375458946089213,10019418436875722684,1017546467739369487,3386758660463791903,1288067912166052081,18303523901755482654,3314981383323115776,15212596655728766466,229425061024701957,2162905543589556510,216702875917636338,1161386509531480878,149789086432]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w202,w0,w2,w4,w5],[w54,w0,w2,w4,w5,w40],[w0,w2,w183,w4,w5,w40],[w0,w2,w4,w5,w158,w40],[w240,w0,w2,w4,w5,w40],[w0,w2,w167,w4,w5,w40],[w0,w2,w4,w5,w40,w248],[w249,w0,w2,w4,w5,w40],[w66,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 62) (nx := s35_x_6) (decHints s35_P 476 [12752136352649588528,661783133540593424,7071602574190748402,2432219978095710224,72066656519586561,16190707704820402944,1081424687842857265,12923901165030085138,6777648268174101344,13886044274997436822,13042634592195289372,1265777392997699984,1203887244971146255,14048991591788572683,11678154758594621969,1598235885292099495,2102917216475406942,6778654185520095548,2315732180575260688,2454761629122965039,16316850938765771009,1221287561790558882,2383000215995146769,2463998285949502304,1227248495207972886,1288047120108095504,1224980227703247115,3315179419498188801,72586480572378627,4468184366467383614,562956362514435,1157390049279561218,2460691779588120606,12834715916736929795,2815084254900387842,585505369330155566,2886842619086774280,131074]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (s35_d_7_0 ++ s35_d_7_1)
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append s35_l_7_0 s35_l_7_1)
def s35_x_7 := toC16 s35_d_7
theorem s35_n_7 : 29 = s35_d_7.length := rfl
def s35_d_8 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 29) (nx := s35_x_7) (decHints s35_P 42 [15793399990639635244,9033353668506361227,17924624744907111532,14757111597517574048,2237441205992151773,226434938294512]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 18326552424675081812
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
def s36_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,16,512]
def s36_QM : List Nat := [1,2,8,256]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 15 3 4 16 273 4095 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[0]]
def s36_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T : Nat := 8885962981562730560
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (18374686483949813760,4,[0,2,1],true) := mkSlice (w := 24) s37_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (17294086455919964160,3,[0,1,4],false) := mkSlice (w := 12) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (6124988953138320640,3,[1,2,4],false) := mkSlice (w := 8) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_4 : SliceProp true s37_R s37_T (12249977906276641280,3,[2,1,4],false) := mkSlice (w := 9) s37_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_5 : SliceProp true s37_R s37_T (1085102592571150095,5,[1,0,3,4],false) := mkSlice (w := 0) s37_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_6 : SliceProp true s37_R s37_T (23925738098196565,3,[1,2,4],false) := mkSlice (w := 0) s37_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_7 : SliceProp true s37_R s37_T (14757170082422194176,4,[0,3,2],false) := mkSlice (w := 18) s37_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_8 : SliceProp true s37_R s37_T (1080880403494997760,3,[1,0,4],false) := mkSlice (w := 8) s37_B s12_B s12_L (by decide +kernel)
def s37_Z : List SliceD := [(225176545447116,4,[0,3,2],false),(18374686483949813760,4,[0,2,1],true),(17294086455919964160,3,[0,1,4],false),(6124988953138320640,3,[1,2,4],false),(12249977906276641280,3,[2,1,4],false),(1085102592571150095,5,[1,0,3,4],false),(23925738098196565,3,[1,2,4],false),(14757170082422194176,4,[0,3,2],false),(1080880403494997760,3,[1,0,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_8
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[(0,1,2)]),(2,[]),(3,[]),(4,[]),(0,[(2,0,1)]),(1,[]),(0,[(0,0,1)]),(0,[]),(5,[(0,1,2)]),(6,[]),(1,[(3,1,2)]),(7,[(0,0,1)]),(5,[(2,1,2)]),(5,[]),(7,[]),(5,[(1,0,3)]),(5,[(3,0,3)]),(8,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[6,11,14,16,20,22,25,27,28,29],[0,2,3,4,7,9,10,12,13,15,17,18,21,23,26,31])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [64,2048,16384,65536,1048576,4194304,33554432,134217728,268435456,536870912]
def s37_QM : List Nat := [1,4,8,16,128,512,1024,4096,8192,32768,131072,262144,2097152,8388608,67108864,2147483648]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 19 19 65535 10 16 65536 (ofL [281479271743489,4503668347895824,16777472]) (ofL [1152921504606846975,1152921504606846975,1099511627775]) s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[8,6,3,14,4,7,2,5,1,11,9,10,13,19,21,23],[24,0,20,22,25,26,27,28,29,30,31,32,33,17,34,35],[36,37,38,39,40,41,42,43,16,46,12,44,45,15,18]]
def s37_d_4 : List (List Nat) := [[w54,w0,w140,w4,w5],[w0,w2,w4,w116,w187],[w54,w0,w2,w4,w116],[w0,w250,w4,w5,w187],[w3,w60,w128,w2,w40],[w3,w251,w60,w2,w40],[w0,w252,w2,w40],[w3,w0,w253,w2,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 8 [118226363640683]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 8 = s37_d_4.length := rfl
def s37_d_5_0 : List (List Nat) := [[w136,w6,w2,w4,w40],[w0,w205,w2,w4,w40],[w136,w14,w2,w4,w40],[w0,w140,w2,w4,w5,w40],[w0,w2,w4,w23,w5,w187],[w54,w0,w2,w4,w23,w5],[w0,w2,w4,w116,w40],[w0,w250,w2,w4,w5,w40],[w19,w0,w2,w4,w5,w187],[w19,w54,w0,w2,w4,w5],[w60,w0,w16,w2,w5,w40],[w3,w60,w0,w2,w5,w40],[w54,w60,w0,w2,w4,w5],[w60,w0,w16,w2,w40],[w3,w60,w0,w2,w4,w40],[w3,w60,w0,w2,w40],[w60,w0,w2,w4,w187],[w54,w60,w0,w2,w4],[w60,w0,w2,w4,w40],[w136,w0,w16,w2,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5_0 : LevelN true s37_T 5 s37_d_5_0 := levelStep_fast (nl := 8) (nx := s37_x_4) (decHints s37_P 111 [2185394885817943778,6922066111943140436,13159818531299228459,9849525629772432311,5846892062790289433,16237052668171105466,5842665243609748819,13219165084141847829,125941905]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5_1 : List (List Nat) := [[w136,w3,w0,w2,w40],[w136,w54,w0,w2,w4],[w33,w0,w16,w2,w5,w40],[w3,w33,w0,w2,w5,w40],[w54,w33,w0,w2,w4,w5],[w3,w0,w128,w2,w5,w40],[w3,w251,w0,w2,w5,w40],[w38,w54,w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_5_1 : LevelN true s37_T 5 s37_d_5_1 := levelStep_fast (nl := 8) (nx := s37_x_4) (decHints s37_P 34 [8752597998760450457,6142471287288713489,24589847397]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_d_5 : List (List Nat) := (s37_d_5_0 ++ s37_d_5_1)
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := (LevelN_append s37_l_5_0 s37_l_5_1)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 28 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w0,w2,w4,w23,w5,w40],[w19,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w40],[w136,w0,w2,w4,w40],[w33,w0,w2,w4,w5,w40],[w0,w16,w2,w5,w40],[w3,w0,w2,w4,w5,w40],[w3,w0,w2,w5,w40],[w0,w30,w2,w4,w5,w40],[w0,w2,w4,w5,w187],[w54,w0,w2,w4,w5],[w38,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 28) (nx := s37_x_5) (decHints s37_P 405 [1161965065900065280,5057584026264413408,16145475562290353219,18542418001395745,290682511547376432,1243445689617439563,1311298458596937988,13502673710812827681,1158043318605713867,1518007657022284033,4774469050207116027,1315686893761925698,1495570267925170769,71519662622463429,12817598866702615218,16256919408549984193,1226880305683628099,136176833489080608,3666119747538049822,226379471295364656,7363913226668545536,16168928913021493699,29719812214492513,849150166424674349,3463561959042056446,7926720177553539942,16149368136661683164,13092739271928713247,9082856379631252172,1427647834687803692,12782078529467646771,73871387664]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
def s37_x_6 := toC16 s37_d_6
theorem s37_n_6 : 15 = s37_d_6.length := rfl
def s37_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_7 : LevelN true s37_T 7 s37_d_7 := levelStep_fast (nl := 15) (nx := s37_x_6) (decHints s37_P 46 [6578414025166225451,14630984631599209233,864967105891447003,18692519871251]) s37_cfg s37_l_6 s37_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 8 := lowSearch s37_B s37_l_7 (by decide +kernel)

def s38_T : Nat := 2238323168904224528
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
def s38_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [16,256,512,4096]
def s38_QM : List Nat := [1,32,64,8192,16384]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 1 1 31 4 5 32 33825 1048575 s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[0]]
def s38_d_3 : List (List Nat) := [[w0,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_3 : LevelN true s38_T 3 s38_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T : Nat := 8598981444394924048
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (17294086455919964160,4,[0,4,1],true) := mkSlice (w := 12) s39_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_1 : SliceProp true s39_R s39_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s39_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_2 : SliceProp true s39_R s39_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_3 : SliceProp true s39_R s39_T (281470681808895,5,[1,0,3,2],false) := mkSlice (w := 0) s39_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_4 : SliceProp true s39_R s39_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s39_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_s_5 : SliceProp true s39_R s39_T (280375465148160,3,[1,0,2],false) := mkSlice (w := 8) s39_B s12_B s12_L (by decide +kernel)
def s39_Z : List SliceD := [(17294086455919964160,4,[0,4,1],true),(1080880403494997760,4,[0,1,4],false),(13889313184910721216,4,[0,3,4],false),(281470681808895,5,[1,0,3,2],false),(868082074056920076,4,[0,3,4],false),(280375465148160,3,[1,0,2],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_5
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(3,1,2)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(0,[(0,0,2)]),(2,[]),(0,[(3,1,2)]),(2,[(0,0,1)]),(3,[(3,0,3)]),(4,[]),(0,[]),(4,[(0,0,1)]),(0,[(3,0,2)]),(2,[(2,0,1)]),(3,[]),(1,[(3,0,1)]),(3,[(0,1,2)]),(1,[]),(5,[]),(3,[(1,0,3)]),(2,[(2,1,2)])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[4,11,12,13,15,16,18,22,24,25,26,29,30],[0,3,5,6,8,9,10,14,17,19,21,27,31])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [16,2048,4096,8192,32768,65536,262144,4194304,16777216,33554432,67108864,536870912,1073741824]
def s39_QM : List Nat := [1,8,32,64,256,512,1024,16384,131072,524288,2097152,134217728,2147483648]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 20 20 8191 13 13 8192 (ofL [4504149450301441,144132782409646112,68727866368]) (ofL [1152921504606846975,1152921504606846975,562949953421311]) s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[4,9,8,13,6,16,3,11,2,10,20,5,15,17,21,1],[24,27,22,25,26,12,0,28,29,30,23,7,36,42,31,32],[33,34,37,39,40,44,65,35,38,45,64,84,14,41,43,46],[51,52,53,54,55,56,57,58,59,60,61,66,67,69,76,77],[18,85,47,48,49,50,62,63,68,70,71,72,73,74,75,78],[79,80,81,82,83,86,87,88,19]]
def s39_d_3 : List (List Nat) := [[w6,w60,w0,w238],[w6,w254,w5,w238],[w255,w6,w5,w238],[w182,w60,w0,w238],[w60,w254,w2,w238],[w255,w60,w2,w238],[w0,w256,w5,w238],[w0,w2,w257,w238],[w0,w2,w258,w238],[w259,w0,w2,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 4 [3142302651]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
def s39_x_3 := toC16 s39_d_3
theorem s39_n_3 : 10 = s39_d_3.length := rfl
def s39_d_4_0 : List (List Nat) := [[w136,w14,w6,w4,w40],[w8,w6,w60,w0,w40],[w202,w136,w6,w4,w40],[w6,w0,w78,w5,w40],[w6,w0,w5,w40,w238],[w6,w0,w5,w238],[w0,w2,w4,w260,w40],[w236,w60,w2,w4,w40],[w8,w182,w60,w0,w40],[w237,w60,w0,w2,w40],[w60,w0,w2,w40,w238],[w60,w0,w2,w238],[w60,w241,w2,w4,w40],[w60,w242,w2,w4,w40],[w0,w2,w1,w257,w40],[w0,w2,w5,w238,w246],[w8,w0,w256,w5,w40],[w8,w0,w2,w257,w40],[w261,w0,w2,w4,w40],[w0,w262,w1,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4_0 : LevelN true s39_T 4 s39_d_4_0 := levelStep_fast (nl := 10) (nx := s39_x_3) (decHints s39_P 36 [10068509452815533736,820991814985300155,7712898927407987467,7052043]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_d_4_1 : List (List Nat) := [[w247,w0,w2,w5,w238],[w254,w0,w2,w5,w238],[w0,w2,w5,w238,w263],[w264,w0,w2,w5,w238],[w255,w0,w2,w5,w238],[w265,w0,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_4_1 : LevelN true s39_T 4 s39_d_4_1 := levelStep_fast (nl := 10) (nx := s39_x_3) (decHints s39_P 12 [796012044554558267,9141211]) s39_cfg s39_l_3 s39_n_3 rfl (by decide +kernel)
def s39_d_4 : List (List Nat) := (s39_d_4_0 ++ s39_d_4_1)
theorem s39_l_4 : LevelN true s39_T 4 s39_d_4 := (LevelN_append s39_l_4_0 s39_l_4_1)
def s39_x_4 := toC16 s39_d_4
theorem s39_n_4 : 26 = s39_d_4.length := rfl
def s39_d_5_0 : List (List Nat) := [[w14,w6,w0,w4,w5,w40],[w182,w0,w2,w4,w5,w40],[w110,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w266],[w267,w0,w2,w4,w5,w40],[w6,w60,w0,w2,w4,w40],[w136,w6,w0,w2,w4,w40],[w136,w6,w2,w4,w40],[w8,w6,w0,w5,w40],[w202,w6,w0,w4,w5,w40],[w268,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w27,w40],[w14,w0,w205,w2,w4,w40],[w0,w205,w2,w4,w5,w40],[w0,w205,w2,w4,w40],[w0,w2,w4,w5,w40,w269],[w270,w0,w2,w4,w5,w40],[w14,w60,w0,w2,w4,w40],[w136,w14,w0,w2,w4,w40],[w136,w14,w2,w4,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5_0 : LevelN true s39_T 5 s39_d_5_0 := levelStep_fast (nl := 26) (nx := s39_x_4) (decHints s39_P 101 [7571116157086861856,7387726784649015611,6561657273749046955,12842129114953539723,8104580972161540103,13380511292193009985,7655684485170886938,7913304535]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_1 : List (List Nat) := [[w14,w0,w30,w4,w5,w40],[w271,w0,w2,w4,w5,w40],[w33,w60,w0,w2,w4,w40],[w0,w2,w4,w5,w40,w272],[w273,w0,w2,w4,w5,w40],[w60,w0,w30,w2,w4,w40],[w188,w60,w0,w2,w4,w40],[w182,w60,w0,w2,w4,w40],[w271,w60,w0,w2,w4,w40],[w60,w0,w2,w4,w40,w272],[w273,w60,w0,w2,w4,w40],[w60,w0,w2,w4,w40,w246],[w247,w60,w0,w2,w4,w40],[w60,w0,w2,w1,w40],[w8,w60,w0,w2,w40],[w202,w60,w0,w2,w4,w40],[w60,w0,w2,w40,w248],[w249,w60,w0,w2,w40],[w60,w0,w2,w4,w40],[w136,w0,w2,w4,w40,w246]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5_1 : LevelN true s39_T 5 s39_d_5_1 := levelStep_fast (nl := 26) (nx := s39_x_4) (decHints s39_P 66 [6419511948995594017,12877921962316706483,4886040634526351634,5266331686367179028,1463129200831775201,441]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_2 : List (List Nat) := [[w247,w136,w0,w2,w4,w40],[w202,w136,w0,w2,w4,w40],[w32,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w274],[w275,w0,w2,w4,w5,w40],[w247,w0,w2,w4,w5,w246],[w0,w2,w1,w5,w40,w246],[w8,w0,w2,w5,w40,w246],[w0,w256,w2,w4,w5,w40],[w188,w0,w2,w4,w5,w246],[w0,w2,w4,w257,w5,w40],[w0,w2,w4,w257,w40,w246],[w0,w2,w4,w257,w40],[w276,w0,w2,w4,w40,w246],[w0,w262,w2,w4,w5,w40],[w0,w2,w4,w277,w5,w40],[w247,w0,w2,w1,w5,w40],[w247,w8,w0,w2,w5,w40],[w237,w0,w2,w5,w40],[w0,w2,w5,w40,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5_2 : LevelN true s39_T 5 s39_d_5_2 := levelStep_fast (nl := 26) (nx := s39_x_4) (decHints s39_P 56 [1639340509534598321,13970478443242986700,13874706521903970246,16935135495814253000,816524070048547013,181]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5_3 : List (List Nat) := [[w0,w2,w5,w238],[w0,w2,w25,w4,w5,w40],[w236,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w278],[w279,w0,w2,w4,w5,w40],[w202,w0,w30,w4,w5,w40],[w0,w241,w2,w4,w5,w40],[w242,w0,w2,w4,w5,w40],[w0,w2,w4,w200,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_5_3 : LevelN true s39_T 5 s39_d_5_3 := levelStep_fast (nl := 26) (nx := s39_x_4) (decHints s39_P 40 [15370979814368217264,5815657869567316674,2386943310797279243,24728319168]) s39_cfg s39_l_4 s39_n_4 rfl (by decide +kernel)
def s39_d_5 : List (List Nat) := ((s39_d_5_0 ++ s39_d_5_1) ++ (s39_d_5_2 ++ s39_d_5_3))
theorem s39_l_5 : LevelN true s39_T 5 s39_d_5 := (LevelN_append (LevelN_append s39_l_5_0 s39_l_5_1) (LevelN_append s39_l_5_2 s39_l_5_3))
def s39_x_5 := toC16 s39_d_5
set_option maxHeartbeats 0 in
theorem s39_n_5 : 69 = s39_d_5.length := by decide +kernel
def s39_d_6 : List (List Nat) := [[w6,w0,w2,w4,w5,w40],[w14,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w5,w40],[w60,w0,w2,w4,w40],[w136,w0,w2,w4,w40],[w33,w0,w2,w4,w5,w40],[w0,w2,w4,w5,w40,w246],[w247,w0,w2,w4,w5,w40],[w0,w2,w1,w5,w40],[w8,w0,w2,w5,w40],[w0,w30,w2,w4,w5,w40],[w202,w0,w2,w4,w5,w40],[w0,w2,w5,w40,w248],[w249,w0,w2,w5,w40],[w188,w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 69) (nx := s39_x_5) (decHints s39_P 430 [4013010398226549248,13158225884366461947,16185939318593494534,14250727400687738915,15886377319541820470,16625852926134471,1417575264117850669,13055394437005388846,10957051670300806417,5238172417627633937,4735207154956474308,15101868356079458257,11169206475598970266,15182163813956561771,13824558497398963933,3102699677885472274,14122374684877177344,4306353657308585490,3466660171528277811,18379155934563803171,12915130834719064321,2238759743254556677,3527228645849250755,1089334347863110671,17302794931660587253,441161430744305729,888635800137288494,5860837124500156687,17049518473282188209,977829775980879889,12827957081554624003,2315941177928229365,18274777912708108557,15072987468217585408,135392753774435866,811568478683694,152618059852750850,18170806319479652866,1230362316885724459,3683134245634634061,273]) s39_cfg s39_l_5 s39_n_5 rfl (by decide +kernel)
def s39_x_6 := toC16 s39_d_6
theorem s39_n_6 : 15 = s39_d_6.length := rfl
def s39_d_7 : List (List Nat) := [[w0,w2,w4,w5,w40]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_7 : LevelN true s39_T 7 s39_d_7 := levelStep_fast (nl := 15) (nx := s39_x_6) (decHints s39_P 46 [12763121844125675530,12685707779132569781,2314885650588962493,25018995844288]) s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 8 := lowSearch s39_B s39_l_7 (by decide +kernel)

def stop_T : Nat := 1126076516964020108
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,12,28),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,5,3,0],false) := mkSlice (w := 20) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,4,2],false) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3674993371882992384,6,[0,4,2,5],true) := mkSlice (w := 8) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,3,1,5],false) := mkSlice (w := 5) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (4042322160,6,[4,1,3,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966855136706560,4,[2,0,4],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297641735351828480,7,[5,2,1,3],false) := mkSlice (w := 17) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (56294136361779,5,[5,2,0,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,0,3],false) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,5,3,0],false) := mkSlice (w := 4) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (57421771435671756,3,[0,2,5],true) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14699973487531969536,5,[0,4,5,2],true) := mkSlice (w := 10) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4294901760,5,[2,0,1,3],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (2863311530,5,[2,4,1,3],false) := mkSlice (w := 1) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,2,4,5],true) := mkSlice (w := 9) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (47851476196393130,3,[5,2,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1095216660735,5,[5,2,0,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (9838263505978427528,5,[2,3,4,5],true) := mkSlice (w := 3) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14757395255531667456,5,[3,4,2,0],false) := mkSlice (w := 34) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,5,1,4,3],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12297829382473034410,9,[5,4,1,2,3],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (3689348814741910323,9,[5,2,4,0,3],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,5,1,0,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (18374966859414961920,8,[0,4,1,5,2],true) := mkSlice (w := 8) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (14757170082422194176,5,[0,3,5,2],true) := mkSlice (w := 18) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (281470681808895,6,[5,2,1,3,0],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (14714328930390887475,8,[2,5,4,0,1],false) := mkEqSlice (src := 1) (dst := 3) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (3689348813882916864,5,[3,4,2,0],false) := mkSlice (w := 32) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757226376558555955,9,[5,2,1,3,0],false) := mkEqSlice (src := 1) (dst := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (187647121205930,4,[5,1,3,2],false) := mkSlice (w := 1) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (1085102592571150095,4,[5,4,1,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (18374966855153418495,8,[2,3,4,0,1],false) := mkEqSlice (src := 3) (dst := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (71776119077928960,5,[5,2,0,1],false) := mkSlice (w := 16) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,5,4,0],false) := mkSlice (w := 12) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (361700864190383365,4,[5,4,1,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (14757395256390660915,9,[1,2,4,0,3],false) := mkEqSlice (src := 1) (dst := 5) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (2459565876494606882,6,[4,5,2,3],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (18446462598732906495,8,[2,4,1,0,3],false) := mkEqSlice (src := 4) (dst := 5) stop_B s39_B s39_L (by decide +kernel)
def stop_Z : List SliceD := [(17361376567555522560,5,[1,5,3,0],false),(12297829379609722880,4,[3,4,2],false),(3674993371882992384,6,[0,4,2,5],true),(11574427654092267680,5,[4,3,1,5],false),(4042322160,6,[4,1,3,0],false),(18374966855136706560,4,[2,0,4],false),(12297641735351828480,7,[5,2,1,3],false),(56294136361779,5,[5,2,0,3],false),(18446462598732840960,4,[2,0,3],false),(3472328296227680304,6,[4,5,3,0],false),(57421771435671756,3,[0,2,5],true),(14699973487531969536,5,[0,4,5,2],true),(4294901760,5,[2,0,1,3],false),(2863311530,5,[2,4,1,3],false),(12249977906276641280,6,[1,2,4,5],true),(47851476196393130,3,[5,2,1],false),(1095216660735,5,[5,2,0,1],false),(9838263505978427528,5,[2,3,4,5],true),(14757395255531667456,5,[3,4,2,0],false),(6148914691236517205,8,[2,5,1,4,3],false),(12297829382473034410,9,[5,4,1,2,3],false),(3689348814741910323,9,[5,2,4,0,3],false),(18446462603027742720,8,[2,5,1,0,3],false),(18374966859414961920,8,[0,4,1,5,2],true),(14757170082422194176,5,[0,3,5,2],true),(281470681808895,6,[5,2,1,3,0],false),(14714328930390887475,8,[2,5,4,0,1],false),(3689348813882916864,5,[3,4,2,0],false),(14757226376558555955,9,[5,2,1,3,0],false),(187647121205930,4,[5,1,3,2],false),(1085102592571150095,4,[5,4,1,3],false),(18374966855153418495,8,[2,3,4,0,1],false),(71776119077928960,5,[5,2,0,1],false),(17294086455919964160,4,[1,5,4,0],false),(361700864190383365,4,[5,4,1,3],false),(14757395256390660915,9,[1,2,4,0,3],false),(2459565876494606882,6,[4,5,2,3],false),(18446462598732906495,8,[2,4,1,0,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(3,2,3)]),(1,[(0,0,1)]),(2,[(3,1,2),(3,4,3)]),(3,[(0,0,1),(1,2,3)]),(4,[(0,0,2),(1,1,2)]),(5,[(1,1,2),(0,3,0)]),(5,[(2,0,1),(1,3,2)]),(6,[(1,1,3),(1,0,2)]),(2,[(0,0,2),(1,4,1)]),(5,[(0,0,1)]),(2,[(2,0,1),(0,4,2)]),(7,[(0,1,2)]),(4,[(0,0,2)]),(5,[(2,1,2)]),(6,[(1,0,2),(1,0,1)]),(8,[]),(0,[(1,0,1)]),(4,[(3,1,2),(0,0,2)]),(5,[]),(9,[(0,0,2),(1,1,2)]),(10,[]),(11,[(0,0,3)]),(4,[(0,0,2),(3,4,3)]),(4,[(0,0,2),(1,4,3)]),(6,[(1,0,2),(1,0,3)]),(2,[(2,0,1),(3,4,2)]),(2,[(0,0,2)]),(12,[(2,1,3),(3,4,0)]),(13,[(0,0,1),(0,4,3)]),(5,[(1,1,2)]),(14,[(1,1,3),(2,4,2)]),(3,[(0,0,1)]),(15,[]),(16,[(0,1,2)]),(0,[(3,2,3)]),(16,[(2,1,2)]),(6,[(0,1,3),(1,0,2)]),(7,[(2,1,2)]),(14,[(2,1,2),(1,4,3)]),(14,[(1,0,3),(0,4,1)]),(17,[(0,1,2)]),(14,[(1,0,3),(1,2,3)]),(18,[(2,2,3),(0,0,1)]),(19,[(1,1,2)]),(20,[(1,0,2)]),(19,[(1,1,2),(0,3,4)]),(19,[(0,3,4),(3,1,2)]),(4,[]),(21,[(0,1,3)]),(3,[(1,2,3)]),(22,[(0,0,3),(1,1,2)]),(23,[(0,0,4),(1,2,3)]),(24,[(0,0,3)]),(20,[(0,1,4),(1,0,2)]),(21,[(0,1,3),(0,2,4)]),(14,[(1,0,3)]),(20,[]),(6,[(1,0,2),(2,1,3)]),(6,[(2,1,3),(1,1,3)]),(6,[(0,0,3)]),(25,[(2,1,4)]),(26,[(0,0,3),(0,2,4)]),(19,[(3,2,4),(0,3,4)]),(19,[(3,1,4),(0,3,4)]),(18,[(0,2,3),(0,0,1)]),(6,[(3,0,3),(1,4,2)]),(27,[(0,2,3),(0,0,1)]),(21,[]),(23,[(1,2,3)]),(25,[(1,0,2)]),(25,[(3,0,2)]),(22,[(1,1,2)]),(8,[(0,0,1)]),(6,[(2,0,1),(1,0,2)]),(19,[(3,0,1),(1,1,2)]),(1,[]),(22,[(3,0,1),(1,1,2)]),(4,[(3,1,2)]),(4,[(2,1,2)]),(4,[(0,1,2)]),(4,[(0,0,1)]),(24,[(3,0,3)]),(11,[(3,0,3)]),(4,[(3,0,2)]),(19,[(3,3,4),(1,1,2)]),(1,[(2,0,1)]),(28,[(1,0,2)]),(16,[(1,0,3)]),(6,[(2,0,3),(1,0,2)]),(7,[]),(24,[(2,0,1),(3,1,2)]),(22,[(2,3,4),(1,1,2)]),(2,[(2,0,1)]),(22,[(2,0,4),(1,1,2)]),(2,[(3,1,2)]),(23,[(1,2,3),(0,5,1)]),(6,[(0,1,3),(0,0,1)]),(6,[(0,0,1),(1,4,3)]),(6,[(0,0,1),(1,4,2)]),(22,[]),(29,[]),(19,[(0,3,4),(1,0,1)]),(30,[]),(6,[(0,1,3)]),(6,[(2,0,3),(1,4,2)]),(23,[(2,0,1),(1,2,3)]),(6,[(0,0,1),(3,1,3)]),(14,[(2,1,2)]),(6,[(2,1,3)]),(6,[(1,0,3),(0,4,1)]),(23,[]),(14,[(1,2,3)]),(6,[(1,0,3)]),(18,[(0,0,1)]),(6,[(3,0,3)]),(28,[(0,1,4),(1,0,2)]),(4,[(2,0,2)]),(6,[(1,0,2)]),(3,[]),(0,[]),(22,[(0,0,3),(1,5,4)]),(23,[(0,0,4),(1,5,1)]),(19,[(0,3,4)]),(19,[(0,3,4),(1,5,1)]),(27,[(0,2,3)]),(23,[(3,1,4),(0,0,4)]),(9,[(0,0,2)]),(31,[(0,0,3),(0,1,2)]),(28,[(0,1,4),(1,2,3)]),(32,[(1,0,3)]),(33,[(1,0,1)]),(23,[(1,2,3),(1,3,4)]),(22,[(1,1,2),(1,0,1)]),(19,[(1,1,2),(1,0,1)]),(21,[(0,2,4),(0,0,1)]),(23,[(2,3,4),(1,2,3)]),(21,[(3,2,4),(0,0,1)]),(21,[(0,0,4),(0,0,1)]),(21,[(3,0,4),(0,0,1)]),(23,[(1,2,3),(0,5,4)]),(4,[(2,0,1)]),(23,[(3,1,4),(1,2,3)]),(21,[(0,2,4),(3,5,0)]),(23,[(3,1,3),(1,2,3)]),(21,[(0,2,4),(1,0,4)]),(34,[]),(28,[(0,2,3),(1,2,3)]),(31,[(0,1,2)]),(6,[(3,1,3)]),(11,[]),(2,[(0,2,3)]),(16,[]),(35,[(0,2,4),(3,5,3)]),(22,[(2,3,4),(0,0,1)]),(6,[(0,0,1),(1,0,3)]),(22,[(0,0,1),(1,1,4)]),(18,[]),(27,[]),(23,[(0,3,4),(1,1,3)]),(19,[(0,0,1),(0,3,4)]),(23,[(2,0,1),(0,3,4)]),(23,[(0,3,4),(1,5,1)]),(27,[(0,0,1)]),(6,[(1,0,1)]),(6,[(1,0,1),(2,4,3)]),(23,[(1,3,4),(2,5,1)]),(23,[(2,0,1),(1,3,4)]),(23,[(1,3,4),(0,5,1)]),(6,[(3,0,1),(2,4,3)]),(22,[(2,0,1),(2,5,4)]),(22,[(2,0,1),(2,3,4)]),(6,[(3,0,1),(1,0,3)]),(22,[(2,0,1),(1,1,4)]),(20,[(3,0,3),(0,1,4)]),(23,[(3,3,4),(2,0,1)]),(6,[(2,0,1),(1,4,3)]),(19,[(3,0,1),(0,3,4)]),(23,[(2,0,1),(2,3,4)]),(23,[(2,0,1),(3,5,4)]),(6,[(2,0,3)]),(6,[(2,1,3),(1,4,0)]),(22,[(2,0,4),(1,5,1)]),(23,[(2,0,1),(0,5,4)]),(4,[(0,0,2),(3,0,2)]),(19,[(2,0,2),(0,3,4)]),(23,[(2,0,1),(3,2,4)]),(20,[(2,0,2),(0,1,4)]),(23,[(2,0,1),(3,1,4)]),(23,[(2,0,1),(1,1,3)]),(22,[(2,3,4)]),(13,[(0,1,3)]),(36,[(0,0,3)]),(20,[(3,0,2),(0,1,4)]),(23,[(3,0,4),(1,1,3)]),(31,[(2,0,3),(0,1,2)]),(2,[(3,1,3)]),(21,[(0,1,4),(0,1,3)]),(23,[(0,0,4)]),(20,[(1,0,2),(0,3,4)]),(21,[(0,1,2),(0,1,3)]),(22,[(0,0,3)]),(20,[(0,1,3),(1,0,2)]),(23,[(0,1,4),(0,0,4)]),(31,[(0,0,3)]),(21,[(3,2,4),(0,1,3)]),(20,[(3,1,4),(1,0,2)]),(19,[(3,3,4)]),(21,[(0,1,3),(3,0,4)]),(19,[(3,1,3)]),(21,[(0,1,3),(3,0,2)]),(21,[(0,1,4)]),(23,[(0,1,4),(1,2,3)]),(20,[(1,0,2),(1,0,3)]),(21,[(0,0,1)]),(20,[(2,0,3),(1,0,2)]),(28,[(2,0,1),(1,0,2)]),(21,[(1,0,1)]),(21,[(1,0,4)]),(37,[]),(20,[(0,3,4),(1,5,0)]),(23,[(1,3,4)]),(32,[]),(23,[(3,2,4)]),(28,[(1,2,3)]),(31,[]),(21,[(0,1,2),(3,5,4)]),(20,[(0,1,3),(0,1,4)]),(23,[(0,1,4)]),(20,[(0,0,3),(3,5,4)]),(23,[(0,3,4)]),(22,[(0,0,1)]),(20,[(0,0,3),(0,1,4)]),(20,[(0,0,3),(3,1,4)]),(19,[(0,0,1)]),(35,[(0,2,4)]),(35,[(3,2,4)]),(19,[(1,0,1)]),(20,[(1,0,3),(0,1,4)]),(20,[(3,1,4),(1,0,3)]),(21,[(3,2,4),(1,0,1)]),(19,[(2,0,1)]),(22,[(2,0,1)]),(23,[(3,3,4)]),(21,[(3,2,4),(3,0,1)]),(20,[(2,0,3),(3,5,4)]),(23,[(2,3,4)]),(20,[(2,0,3),(0,1,4)]),(19,[(3,0,1)]),(20,[(3,1,4),(2,0,3)]),(21,[(3,2,4),(2,0,1)]),(23,[(2,0,1)]),(6,[(1,1,3)]),(23,[(3,1,4)]),(21,[(0,2,4),(3,5,1)]),(23,[(1,1,3)]),(21,[(0,2,4),(3,0,4)]),(28,[(0,2,3)]),(20,[(3,0,1),(0,1,4)]),(23,[(1,1,4)]),(20,[(3,0,4),(0,1,4)]),(20,[(3,0,4),(3,5,3)]),(21,[(3,0,4),(3,5,1)]),(22,[(3,1,4),(3,5,0)]),(20,[(3,0,1),(3,5,3)]),(21,[(3,0,2),(3,5,1)]),(23,[(2,1,3),(3,5,4)]),(21,[(3,0,2),(3,5,4)]),(23,[(2,1,3)]),(19,[]),(20,[(0,3,4)]),(21,[(3,1,4)]),(20,[(0,1,3)]),(28,[]),(21,[(0,1,2)]),(20,[(2,1,3)]),(21,[(3,1,2)]),(35,[]),(21,[(3,0,1)]),(21,[(2,0,1)]),(20,[(0,1,4)]),(21,[(0,2,4)]),(20,[(3,1,4)]),(21,[(3,2,4)]),(20,[(0,0,4)]),(21,[(0,0,4)]),(20,[(3,0,4)]),(21,[(3,0,4)]),(20,[(0,0,1)]),(21,[(0,0,2)]),(21,[(3,0,2)]),(20,[(3,0,1)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,7,8,9,10,11,13,15,18,19,23,24,25,26,27,28,29,37,39,45,47,53,55,56,57,58],[0,1,5,6,12,14,16,17,20,21,22,30,31,35,38,40,41,42,43,44,49,50,52,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,128,256,512,1024,2048,8192,32768,262144,524288,8388608,16777216,33554432,67108864,134217728,268435456,536870912,137438953472,549755813888,35184372088832,140737488355328,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,2,32,64,4096,16384,65536,131072,1048576,2097152,4194304,1073741824,2147483648,34359738368,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,562949953421312,1125899906842624,4503599627370496,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 291 291 67108863 27 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,18014398777917444,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,288230380446679104,1125899923619840,65536]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4398046511103]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[12,47,89,83,20,18,69,22,110,99,45,53,68,9,23,87],[151,43,71,21,54,1,55,24,51,119,15,7,13,50,67,11],[16,56,3,10,126,19,44,36,33,75,108,31,8,92,52,122],[112,114,25,26,72,17,60,103,100,105,86,49,48,79,91,59],[63,77,80,46,132,37,131,14,116,197,200,229,162,76,118,34],[32,57,117,149,73,134,35,129,135,136,124,88,94,241,302,65],[84,113,109,291,82,242,93,127,211,297,210,213,62,115,123,173],[203,220,230,293,304,321,331,157,255,280,0,292,295,298,299,307],[296,300,303,305,64,145,163,243,294,306,309,198,212,214,216,301],[316,333,335,336,40,121,179,208,245,4,311,317,326,328,332,341],[354,97,205,232,308,310,318,320,324,337,347,349,350,356,358,361],[362,367,70,142,201,218,313,314,315,319,327,330,334,338,339,340],[344,345,346,351,357,363,364,368,370,371,102,138,167,206,250,268],[323,329,342,343,352,365,366,377,42,384,386,81,388,398,96,150],[188,189,260,348,353,359,360,374,66,381,404,407,409,414,433,147],[148,159,178,252,2,312,322,325,355,369,39,375,376,74,380,385],[390,392,393,396,400,401,405,406,417,422,423]]
def stop_d_2 : List (List Nat) := [[w280,w281,w282]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 1 = stop_d_2.length := rfl
def stop_d_3 : List (List Nat) := [[w283,w4,w284,w285],[w286,w42,w287,w288],[w289,w42,w5,w287],[w290,w42,w5,w288],[w286,w281,w289,w42],[w281,w5,w282,w288],[w280,w281,w289,w42],[w281,w291,w42,w288],[w292,w293,w42,w288],[w294,w281,w42,w288],[w280,w94,w4,w282],[w293,w295,w42,w285],[w296,w281,w295,w42],[w297,w281,w289,w42],[w298,w290,w5,w288],[w296,w2,w281,w299],[w300,w281,w301,w42],[w302,w281,w299,w285],[w303,w61,w304,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 1) (nx := stop_x_2) (decHints stop_P 3 [4092651567]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 19 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w4,w305,w284,w285,w306],[w280,w307,w4,w284,w285],[w296,w4,w42,w284,w288],[w283,w9,w4,w42,w285],[w307,w61,w4,w284,w285],[w303,w304,w5,w40,w288],[w303,w304,w42,w5,w288],[w303,w304,w5,w288],[w4,w42,w5,w287,w288],[w308,w303,w4,w5,w288],[w309,w4,w42,w5,w288],[w292,w281,w42,w5,w288],[w303,w281,w4,w5,w288],[w281,w5,w310,w40,w288],[w281,w42,w5,w310,w288],[w311,w4,w5,w310,w288],[w280,w307,w0,w4,w310],[w312,w0,w4,w310,w288],[w313,w0,w4,w42,w288],[w280,w314,w0,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 19) (nx := stop_x_3) (decHints stop_P 5 [171501176285231]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w307,w289,w4,w5,w93],[w292,w42,w5,w287,w288],[w281,w42,w5,w287,w288],[w315,w281,w42,w5,w288],[w292,w281,w42,w316,w288],[w292,w286,w281,w42,w288],[w292,w281,w289,w42,w5],[w281,w289,w42,w5,w288],[w292,w281,w42,w317,w288],[w292,w281,w42,w288,w306],[w280,w292,w281,w42,w288],[w94,w286,w289,w4,w42],[w94,w4,w5,w282,w288],[w280,w94,w289,w4,w42],[w94,w4,w291,w42,w288],[w94,w294,w4,w42,w288],[w292,w318,w42,w5,w288],[w0,w4,w291,w305,w42],[w283,w292,w0,w4,w42],[w307,w294,w0,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 19) (nx := stop_x_3) (decHints stop_P 26 [15345962126991708075,17676370118895267919,5756434093784059874,2662858708049941745,10718560302671]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w280,w0,w4,w42,w282],[w281,w5,w319,w285,w288],[w281,w295,w42,w285,w306],[w296,w94,w295,w4,w42],[w296,w298,w0,w295,w42],[w281,w4,w42,w285,w320],[w321,w281,w4,w5,w288],[w281,w5,w322,w288,w323],[w281,w42,w5,w324,w288],[w298,w325,w281,w5,w288],[w281,w5,w299,w285,w288],[w326,w281,w42,w5,w285],[w281,w289,w42,w5,w285],[w292,w281,w42,w288,w327],[w297,w292,w281,w42,w288],[w328,w281,w42,w5,w288],[w293,w4,w42,w285,w288],[w296,w281,w4,w42,w288],[w94,w298,w329,w5,w288],[w297,w94,w289,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 19) (nx := stop_x_3) (decHints stop_P 13 [13717811595528303711,3671365618197591034,9697103]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w308,w329,w42,w5,w288],[w308,w298,w329,w5,w288],[w328,w42,w5,w330,w288],[w2,w281,w37,w299,w285],[w296,w2,w281,w301,w42],[w61,w2,w281,w299,w285],[w2,w281,w317,w299,w285],[w302,w281,w301,w42,w285],[w331,w2,w281,w299,w285],[w296,w94,w2,w4,w299],[w94,w303,w61,w4,w288],[w303,w61,w4,w93,w288],[w303,w61,w2,w304,w285],[w303,w2,w304,w5,w288],[w332,w303,w61,w4,w288],[w333,w303,w61,w4,w288],[w292,w281,w42,w37,w288],[w292,w61,w281,w42,w288],[w94,w334,w4,w42,w288],[w281,w295,w42,w37,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 19) (nx := stop_x_3) (decHints stop_P 14 [17604541249321499983,16137804083384381334,128639906936064]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w2,w281,w5,w319,w285],[w335,w281,w4,w42,w285],[w300,w281,w4,w42,w285],[w61,w4,w330,w288,w323],[w2,w295,w5,w330,w323],[w297,w2,w336,w330,w323],[w2,w337,w4,w330,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 19) (nx := stop_x_3) (decHints stop_P 2 [1611527247]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := ((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ (stop_d_4_3 ++ stop_d_4_4)))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 (LevelN_append stop_l_4_3 stop_l_4_4)))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 87 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w4,w5,w284,w40,w288,w323],[w4,w5,w284,w338,w285,w288],[w308,w4,w5,w40,w288,w323],[w339,w4,w5,w284,w285,w288],[w298,w4,w5,w284,w285,w288],[w4,w42,w5,w284,w288,w323],[w325,w4,w42,w5,w284,w288],[w4,w305,w5,w284,w285,w288],[w307,w4,w5,w284,w285,w288],[w4,w42,w284,w285,w288,w327],[w297,w4,w42,w284,w285,w288],[w4,w42,w284,w285,w288,w306],[w280,w4,w42,w284,w285,w288],[w308,w4,w42,w5,w288,w323],[w4,w42,w5,w340,w285,w288],[w9,w4,w305,w42,w285,w306],[w280,w307,w9,w4,w42,w285],[w280,w308,w4,w42,w285,w288],[w8,w4,w42,w284,w37,w285],[w61,w4,w42,w284,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 19 [17883518077508746364,5700856671951981699,1509225680839103741]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w298,w61,w2,w4,w284,w285],[w341,w4,w42,w284,w37,w285],[w4,w42,w284,w37,w285,w288],[w307,w2,w4,w5,w284,w285],[w298,w2,w4,w284,w37,w285],[w2,w337,w4,w42,w284,w285],[w308,w2,w337,w4,w42,w285],[w94,w303,w4,w5,w40,w288],[w303,w4,w5,w93,w40,w288],[w332,w303,w4,w5,w40,w288],[w333,w303,w4,w5,w40,w288],[w303,w62,w0,w4,w5,w288],[w342,w0,w4,w42,w5,w288],[w303,w132,w0,w4,w5,w288],[w304,w42,w5,w288,w343],[w303,w4,w42,w5,w93,w288],[w303,w4,w5,w93,w288],[w94,w303,w0,w4,w5,w288],[w308,w4,w42,w5,w288,w343],[w281,w4,w42,w5,w288,w343]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 41 [6121886219837652812,13455647108141400512,13452902434711521226,8983462431256535802,13454445302471872380,8427131305271964922]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w94,w292,w4,w42,w5,w288],[w94,w303,w4,w42,w5,w288],[w94,w303,w4,w5,w288],[w332,w303,w4,w42,w5,w288],[w333,w303,w4,w42,w5,w288],[w332,w303,w0,w4,w5,w288],[w332,w303,w4,w5,w288],[w333,w303,w4,w5,w288],[w303,w344,w0,w4,w5,w288],[w4,w5,w310,w93,w40,w288],[w94,w4,w5,w310,w40,w288],[w4,w5,w310,w345,w40,w288],[w346,w4,w5,w310,w40,w288],[w0,w4,w5,w347,w40,w288],[w314,w0,w4,w5,w40,w288],[w0,w4,w5,w310,w338,w288],[w292,w281,w42,w5,w40,w288],[w307,w0,w289,w4,w5,w40],[w4,w42,w5,w310,w93,w288],[w94,w4,w42,w5,w310,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 36 [14361808751978595119,5696627042179072481,2196662037656663286,13454434526032282191,18155135169153200586,2127]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w4,w42,w5,w310,w345,w288],[w346,w4,w42,w5,w310,w288],[w0,w4,w305,w5,w310,w288],[w307,w0,w4,w5,w310,w288],[w0,w4,w42,w310,w288,w306],[w280,w0,w4,w42,w310,w288],[w0,w4,w42,w5,w347,w288],[w314,w0,w4,w42,w5,w288],[w0,w348,w4,w42,w5,w288],[w289,w4,w42,w5,w93,w288],[w292,w4,w305,w5,w93,w288],[w307,w292,w4,w5,w93,w288],[w292,w0,w281,w42,w5,w288],[w292,w349,w4,w42,w5,w288],[w346,w292,w4,w42,w5,w288],[w308,w292,w4,w42,w5,w288],[w94,w292,w105,w42,w5,w288],[w94,w292,w281,w42,w5,w288],[w292,w281,w4,w42,w5,w288],[w292,w281,w42,w5,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 37 [10877406258651266639,12030327762728581567,17721922641367333311,17523280700272472879,9207600984455036724,17581630418995598845,2751229710]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w315,w94,w4,w42,w5,w288],[w94,w292,w4,w42,w316,w288],[w94,w292,w286,w4,w42,w288],[w94,w292,w289,w4,w42,w5],[w94,w289,w4,w42,w5,w288],[w94,w292,w4,w42,w288,w306],[w280,w94,w292,w4,w42,w288],[w350,w292,w4,w42,w5,w288],[w292,w0,w4,w305,w42,w306],[w307,w0,w289,w4,w42,w5],[w280,w307,w292,w0,w4,w42],[w294,w0,w4,w42,w288],[w280,w0,w289,w4,w42],[w351,w29,w295,w42,w285,w288],[w295,w5,w330,w40,w285,w288],[w307,w29,w295,w5,w40,w285],[w295,w42,w5,w330,w285,w288],[w307,w29,w295,w42,w5,w285],[w281,w295,w5,w40,w285,w288],[w307,w295,w4,w5,w93,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 51 [17325272954066959487,13819011161325793211,11240843756238214908,7637928343563317871,15768727117248262287,6181970080781761210,13434154114551098797,66064104429370074]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w281,w295,w42,w5,w285,w288],[w94,w4,w5,w319,w285,w288],[w94,w295,w4,w42,w285,w306],[w298,w307,w0,w295,w5,w285],[w298,w0,w295,w42,w285,w306],[w298,w281,w5,w40,w285,w288],[w281,w4,w5,w40,w288,w323],[w308,w4,w5,w40,w352,w288],[w4,w5,w353,w40,w285,w288],[w281,w4,w42,w317,w285,w288],[w331,w281,w4,w42,w285,w288],[w281,w4,w42,w5,w288,w354],[w355,w281,w4,w42,w5,w288],[w281,w42,w5,w322,w285,w288],[w298,w281,w42,w5,w285,w288],[w281,w301,w42,w5,w285,w288],[w292,w281,w42,w5,w285,w288],[w356,w281,w42,w5,w285,w288],[w281,w4,w42,w5,w288,w323],[w325,w281,w4,w42,w5,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 39 [5070832137229497199,18329522576230027148,4577344418712123253,14407735607091475199,17843036274085655439,2953432471853961097,19592116111]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w281,w4,w42,w285,w288,w327],[w297,w281,w4,w42,w285,w288],[w281,w4,w42,w285,w288,w306],[w280,w281,w4,w42,w285,w288],[w94,w4,w5,w322,w288,w323],[w94,w4,w42,w5,w324,w288],[w94,w298,w325,w4,w5,w288],[w94,w4,w5,w299,w285,w288],[w94,w326,w4,w42,w5,w285],[w349,w4,w42,w5,w285,w288],[w94,w289,w4,w42,w5,w285],[w94,w292,w4,w42,w288,w327],[w297,w94,w292,w4,w42,w288],[w357,w4,w42,w5,w285,w288],[w94,w328,w4,w42,w5,w288],[w94,w325,w4,w42,w288,w327],[w308,w325,w4,w42,w5,w288],[w94,w4,w329,w42,w5,w288],[w297,w308,w4,w42,w285,w288],[w308,w4,w42,w5,w352,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 28 [17753127056505894287,17550469649743707530,9941589829475048520,17838502996772188543,454647078966562696]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w308,w4,w42,w5,w324,w288],[w308,w298,w325,w4,w5,w288],[w298,w304,w42,w5,w285,w288],[w298,w4,w5,w330,w285,w288],[w0,w4,w42,w358,w285,w306],[w298,w0,w4,w305,w285,w306],[w4,w42,w5,w330,w288,w323],[w4,w5,w330,w288,w323],[w304,w4,w42,w5,w288,w323],[w359,w0,w4,w42,w288],[w4,w42,w5,w353,w285,w288],[w304,w4,w305,w5,w285,w288],[w360,w0,w4,w42,w285,w306],[w307,w304,w4,w5,w285,w288],[w2,w281,w5,w299,w40,w285],[w2,w281,w301,w5,w40,w323],[w94,w4,w361,w5,w40,w323],[w4,w361,w5,w93,w40,w323],[w2,w281,w301,w42,w37,w285],[w61,w2,w281,w301,w42,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 39 [12365185072309646223,16914598462499826491,15550011123586350257,5020859696062060753,6267621859249622699,2620863]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w2,w281,w301,w42,w317,w285],[w331,w2,w281,w301,w42,w285],[w2,w281,w301,w42,w5,w354],[w2,w281,w42,w5,w299,w285],[w2,w281,w5,w299,w285],[w2,w281,w301,w42,w5,w323],[w94,w61,w2,w4,w299,w285],[w94,w2,w281,w5,w299,w285],[w94,w2,w4,w37,w299,w285],[w0,w2,w281,w5,w299,w285],[w2,w4,w42,w362,w37,w285],[w94,w61,w4,w42,w288,w343],[w94,w303,w61,w2,w4,w285],[w94,w303,w2,w4,w5,w288],[w94,w303,w2,w4,w37,w285],[w303,w2,w304,w42,w5,w285],[w303,w61,w2,w4,w93,w285],[w303,w2,w4,w5,w93,w288],[w303,w2,w304,w5,w285],[w332,w303,w2,w4,w37,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 40 [16123183511295752591,12653135224232147728,17685398205582335866,17421189018018938810,6340242403205939170,4303464939815566223,127142786496705103]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w332,w303,w61,w2,w4,w285],[w332,w303,w2,w4,w5,w288],[w333,w303,w61,w2,w4,w285],[w333,w303,w2,w4,w5,w288],[w363,w2,w304,w42,w5,w285],[w364,w2,w304,w42,w5,w323],[w2,w281,w5,w310,w40,w285],[w2,w281,w42,w5,w310,w285],[w349,w2,w4,w42,w37,w285],[w292,w2,w281,w42,w37,w285],[w292,w61,w2,w281,w42,w285],[w292,w2,w281,w42,w5,w288],[w292,w2,w281,w42,w317,w285],[w94,w292,w61,w4,w42,w288],[w94,w292,w4,w42,w37,w288],[w8,w281,w4,w42,w37,w285],[w61,w281,w4,w42,w285,w288],[w281,w4,w42,w37,w285,w288],[w2,w281,w295,w42,w5,w285],[w365,w331,w281,w4,w42,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 27 [10356584313053629087,17892682553493622267,10369534359898984295,9207881974225041612,2161323033232398582,71]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w2,w302,w281,w4,w42,w285],[w302,w281,w4,w42,w285],[w2,w281,w4,w42,w285,w366],[w321,w2,w281,w4,w5,w285],[w298,w2,w281,w42,w285,w327],[w2,w281,w336,w42,w5,w285],[w2,w337,w281,w4,w42,w285],[w94,w367,w2,w4,w5,w285],[w308,w61,w4,w42,w285,w288],[w94,w295,w4,w42,w37,w285],[w94,w2,w4,w5,w319,w285],[w94,w2,w4,w42,w352,w327],[w298,w2,w281,w5,w284,w285],[w308,w368,w4,w42,w37,w285],[w308,w2,w4,w42,w352,w327],[w2,w304,w42,w5,w285,w352],[w298,w61,w2,w4,w330,w285],[w0,w4,w42,w358,w37,w285],[w298,w0,w295,w42,w37,w285],[w2,w336,w42,w5,w330,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 34 [4755173519969351775,17590840221233183519,8939891443506618245,10311264871202210247,2368677535646023118,129735385152502]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w61,w2,w4,w330,w285,w323],[w2,w4,w5,w330,w288,w323],[w2,w336,w5,w330,w285,w323],[w297,w2,w4,w330,w323],[w29,w2,w295,w42,w5,w323],[w369,w29,w2,w336,w42,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 87) (nx := stop_x_4) (decHints stop_P 16 [12651189667942300447,18203300082061610236,981742872085778353]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 226 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w4,w42,w5,w284,w40,w285,w288],[w4,w5,w284,w40,w285,w288],[w9,w4,w42,w5,w40,w288,w323],[w9,w4,w5,w40,w288,w323],[w9,w4,w305,w5,w40,w285,w288],[w307,w9,w4,w5,w40,w285,w288],[w9,w4,w42,w5,w338,w285,w288],[w4,w42,w5,w284,w285,w288],[w9,w4,w42,w5,w288,w323],[w9,w4,w305,w42,w5,w285,w288],[w307,w9,w4,w42,w5,w285,w288],[w280,w9,w4,w42,w285,w288],[w370,w9,w4,w5,w338,w285,w288],[w371,w9,w4,w5,w338,w40,w285],[w298,w2,w4,w5,w284,w40,w285],[w2,w4,w5,w284,w40,w285,w323],[w2,w4,w5,w284,w40,w285,w288],[w365,w4,w5,w284,w40,w285],[w9,w2,w4,w42,w372,w285],[w8,w2,w4,w42,w5,w284,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 171 [14104090686818627435,5727589895907035072,12791340247904481472,12879362623522213052,1110982768416845836,13668511803265199121,12732045397595512242,3410626386162337728,3671664483397215486,17350994429125052239,13599938522215169876,11212778909717234354,5704664020927096911,4968230493427518910,13536654504359570476,12478257595288080315,14319391502722903339,4272897837685458610,886115239273836767,17874537885708040733,17489927910219583360,3182966502662591245,16832717933644]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w61,w2,w4,w42,w284,w285],[w341,w2,w4,w42,w5,w284,w285],[w2,w4,w42,w5,w284,w285,w288],[w365,w4,w42,w5,w284,w285],[w2,w339,w4,w5,w284,w285],[w298,w2,w4,w42,w5,w284,w285],[w298,w2,w4,w5,w284,w285],[w2,w4,w42,w5,w284,w285,w323],[w297,w2,w4,w42,w284,w285],[w373,w2,w4,w42,w5,w284,w285],[w308,w298,w2,w4,w42,w5,w285],[w308,w2,w4,w42,w5,w285,w323],[w9,w2,w4,w42,w5,w288,w323],[w374,w2,w4,w42,w5,w285],[w9,w2,w337,w4,w42,w285],[w375,w0,w4,w5,w40,w285,w288],[w376,w0,w183,w295,w5,w40,w285],[w351,w0,w183,w295,w40,w285,w288],[w0,w4,w377,w5,w40,w285,w288],[w0,w4,w377,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 139 [8006640220798455325,4579240860347318746,9172739144068082673,5484886958354055644,5497834243016363805,12742895890638584635,5493067783352856787,18060473285284081887,12741736418993201111,14222099470649454819,8913436965388469181,10661071247959246095,15896463079892815068,3110663859783535515,6910197686964313164,10055846983041222389,15779977291767713163,4342285610870644319,377916]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w166,w0,w4,w42,w285,w288],[w378,w0,w4,w42,w5,w285,w288],[w307,w0,w167,w4,w5,w285,w288],[w379,w0,w295,w5,w40,w288],[w94,w4,w42,w5,w40,w288,w343],[w303,w0,w4,w42,w5,w40,w288],[w303,w0,w4,w5,w40,w288],[w132,w0,w4,w42,w5,w288,w343],[w4,w42,w5,w93,w288,w343],[w94,w0,w4,w42,w5,w288,w343],[w94,w4,w42,w5,w288,w343],[w303,w0,w4,w42,w5,w288],[w303,w0,w4,w5,w288],[w0,w4,w42,w5,w310,w40,w288],[w0,w4,w5,w310,w40,w288],[w94,w292,w4,w42,w5,w40,w288],[w292,w0,w4,w305,w5,w40,w288],[w307,w292,w0,w4,w5,w40,w288],[w292,w0,w4,w42,w5,w338,w288],[w0,w4,w42,w5,w310,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 244 [14462619006347713307,9180126442355581157,2166989515158461255,16713351878282083413,12761582618033699695,14967655907793895426,11357281469438696967,17698878319628563125,14607363598599355606,13454435493974438119,13456614382544340938,11468125938617141194,14645457620928563446,7345867348963541233,5899845192211238428,8068182718595657733,18087896497145198322,14875255382970411861,1440375519115207,8947381784389268149,3106926488189056965,13927087793434178859,6629299856755781637,17795348921379557120,13932159362902814588,10343349954355997943,9153548718085332679,25996981937604849,17473926927761209775,229272]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w292,w132,w0,w4,w42,w5,w288],[w292,w4,w42,w5,w93,w288],[w94,w292,w0,w4,w42,w5,w288],[w94,w292,w4,w42,w5,w288],[w292,w380,w0,w4,w42,w5,w288],[w292,w0,w4,w305,w42,w5,w288],[w307,w292,w0,w4,w42,w5,w288],[w280,w292,w0,w4,w42,w288],[w294,w0,w4,w5,w40,w288],[w371,w292,w0,w4,w5,w338,w40],[w29,w381,w295,w5,w40,w285,w288],[w351,w29,w295,w5,w40,w285,w288],[w29,w382,w295,w5,w40,w285,w288],[w383,w29,w295,w5,w40,w285,w288],[w29,w295,w42,w5,w40,w285,w288],[w29,w295,w42,w5,w285,w288],[w188,w29,w295,w5,w285,w288],[w384,w0,w295,w5,w40,w285,w288],[w351,w0,w295,w4,w42,w285,w288],[w351,w0,w4,w42,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 193 [9186354306356284079,17951203514876422080,13453799408915922833,13401199257974378250,8970283146466096767,17614105809199766556,10518472545339922205,11164591678810616271,8205553332655349628,17568356269303234315,2449520452836437847,12477208142106252629,11505480635734947245,13069716663419449180,16077516082732539391,18347489999095660096,6695794301361843451,792527895918462159,12322388112161352363,788130673154666411,17431938828979604147,17343242249701077138,16110206363689627474,3428069668178228560,16858410655875149625,12805188581253143253,15397153237949803217,5952602]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w385,w295,w4,w5,w40,w285,w288],[w94,w295,w4,w5,w40,w285,w288],[w0,w4,w5,w319,w40,w285,w288],[w386,w0,w4,w5,w40,w285,w288],[w298,w0,w295,w5,w40,w285,w288],[w307,w0,w295,w4,w5,w40,w285],[w295,w4,w42,w5,w93,w285,w288],[w94,w295,w4,w42,w5,w285,w288],[w0,w4,w42,w5,w319,w285,w288],[w386,w0,w4,w42,w5,w285,w288],[w298,w0,w295,w42,w5,w285,w288],[w307,w0,w295,w4,w42,w5,w285],[w281,w4,w42,w5,w40,w285,w288],[w94,w298,w4,w5,w40,w285,w288],[w94,w4,w5,w40,w288,w323],[w94,w325,w4,w5,w40,w288],[w94,w307,w4,w5,w40,w285,w288],[w298,w0,w4,w5,w40,w288,w323],[w308,w298,w4,w5,w40,w285,w288],[w298,w0,w4,w5,w40,w352,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 141 [13499572841863945708,3106107781154212939,17378262777524762545,13243596371093965817,7851887272996436666,14951090718202678198,12725900528005394870,9358383397237602490,12114108252872701195,2161568997403528021,2070403466705815512,7832266341273797623,12811810532676812572,4608297336332403148,213401460400992127,12736674271864086342,295460449061995,1063605369117921212,1]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w0,w4,w5,w358,w40,w285,w288],[w298,w0,w4,w5,w338,w285,w288],[w29,w4,w305,w5,w40,w285,w288],[w360,w0,w4,w5,w40,w285,w288],[w307,w4,w5,w93,w40,w285,w288],[w0,w387,w4,w5,w40,w285,w288],[w307,w29,w4,w5,w40,w285,w288],[w281,w4,w42,w5,w285,w288],[w94,w4,w42,w5,w322,w285,w288],[w94,w298,w4,w42,w5,w285,w288],[w94,w301,w4,w42,w5,w285,w288],[w94,w292,w4,w42,w5,w285,w288],[w94,w356,w4,w42,w5,w285,w288],[w94,w4,w42,w5,w288,w323],[w94,w325,w4,w42,w5,w285,w288],[w94,w325,w4,w42,w5,w288],[w297,w94,w4,w42,w285,w288],[w280,w94,w4,w42,w285,w288],[w308,w298,w4,w42,w5,w285,w288],[w388,w298,w4,w42,w5,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 181 [17878712936743136188,868089425877396668,13959764744482864059,12464221090071902718,13618796458042102239,18270835402020027599,13786359347705509917,14492015779889356273,18084160388403663327,841767534966206650,14771189995204103119,11664239423610069471,2158555781535505907,12151239547322047578,17422398631196529119,14337523860045414291,14275316580477443569,9165102012642931169,13411144276863205831,18204076613354295775,5151918557828488424,14055527849570786550,10511359877450886064,13962316617469377468,13527455504490311921,14744535297658976623,4304579990110084161,11579282382284300767,16672629974758335]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w298,w0,w4,w42,w5,w352,w288],[w0,w4,w42,w5,w358,w285,w288],[w298,w4,w42,w5,w93,w285,w288],[w298,w0,w4,w42,w5,w288,w323],[w298,w0,w4,w305,w5,w285,w288],[w298,w307,w0,w4,w5,w285,w288],[w280,w298,w0,w4,w42,w285,w288],[w9,w0,w4,w42,w5,w288,w323],[w29,w4,w42,w5,w288,w323],[w4,w42,w5,w93,w288,w323],[w94,w0,w4,w42,w5,w288,w323],[w325,w4,w42,w5,w93,w288],[w94,w325,w0,w4,w42,w5,w288],[w325,w380,w0,w4,w42,w5,w288],[w280,w325,w0,w4,w42,w288],[w29,w4,w305,w42,w5,w285,w288],[w4,w305,w5,w93,w285,w288],[w360,w0,w4,w42,w5,w285,w288],[w307,w29,w4,w42,w5,w285,w288],[w307,w4,w5,w93,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 183 [4403289738639745503,17562544012395786719,3146659396830837563,17344191998592753136,13526965083098294301,14631276786936896210,12339523689966318047,48321112791976624,8871522520926301099,12379019662375812299,12379211938930572203,1025636796508982187,13453483743526380468,5238213777252745978,12491528181546407253,11177358521259043757,16117163753877777163,12329807154796739249,840689564034754219,13452266087393390635,913011420380732154,13596894677330864652,12340121045583788730,78]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w280,w307,w0,w4,w42,w285],[w2,w281,w301,w42,w5,w40,w285],[w94,w2,w4,w5,w299,w40,w285],[w94,w2,w301,w4,w5,w40,w323],[w0,w4,w361,w42,w5,w40,w323],[w2,w281,w301,w42,w5,w285],[w94,w4,w361,w42,w5,w285],[w94,w61,w2,w301,w4,w42,w285],[w94,w2,w4,w42,w5,w299,w285],[w94,w2,w4,w5,w299,w285],[w94,w2,w301,w4,w42,w5,w323],[w132,w0,w2,w4,w5,w299,w285],[w2,w4,w42,w5,w93,w299,w285],[w94,w0,w2,w4,w5,w299,w285],[w61,w0,w2,w4,w42,w299,w285],[w2,w301,w4,w42,w5,w93,w323],[w0,w4,w361,w42,w5,w323],[w389,w0,w2,w4,w42,w5,w323],[w94,w303,w2,w4,w5,w40,w285],[w332,w303,w2,w4,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 143 [3118945831081795397,6822765056779154101,12817101267428095275,13145932387092508542,7259716699624960203,16102411539481412063,13970071997944558017,2159324021882887667,4247931556372537196,8336832371889848799,2158475347647050823,16089604309632977964,13970015465693968065,13555255095242907514,7417647599403516383,917458092852109175,13970044894630953439,2179746892643678393,8051042418646335488,3338106571]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w2,w4,w42,w5,w362,w285],[w94,w61,w2,w4,w42,w285,w343],[w94,w2,w4,w42,w5,w288,w343],[w94,w303,w2,w4,w42,w5,w285],[w94,w303,w2,w4,w5,w285],[w332,w303,w2,w4,w42,w5,w285],[w333,w303,w2,w4,w42,w5,w285],[w303,w132,w0,w2,w4,w5,w285],[w303,w2,w4,w42,w5,w93,w285],[w303,w2,w4,w5,w93,w285],[w94,w303,w0,w2,w4,w5,w285],[w332,w303,w0,w2,w4,w5,w285],[w332,w303,w2,w4,w5,w285],[w333,w303,w2,w4,w5,w285],[w303,w344,w0,w2,w4,w5,w285],[w364,w94,w2,w4,w5,w40,w323],[w363,w2,w4,w42,w5,w93,w285],[w363,w94,w2,w4,w42,w5,w285],[w364,w94,w61,w2,w4,w42,w285],[w364,w94,w2,w4,w42,w5,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 125 [8622735344514482655,15986948593323089885,16091011683537993591,15122961019475972033,795856680730208448,16077039174549272379,8198344745758359489,8273639875442051886,2157627792432265055,1215870445564249901,17866822960195378686,15340304668749008443,12743039655737340080,15122926049203189619,3346682974728691191,17559767715836647181,16072234617956818205,17562580455228571152,13627318772019641128,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w364,w2,w4,w42,w5,w93,w323],[w94,w2,w4,w5,w310,w40,w285],[w346,w2,w4,w5,w310,w40,w285],[w292,w2,w281,w42,w5,w40,w285],[w2,w4,w42,w5,w310,w93,w285],[w94,w2,w4,w42,w5,w310,w285],[w2,w4,w42,w5,w310,w345,w285],[w346,w2,w4,w42,w5,w310,w285],[w349,w2,w4,w42,w5,w285],[w292,w2,w281,w42,w5,w285],[w94,w390,w4,w42,w5,w285],[w94,w292,w61,w2,w4,w42,w285],[w94,w292,w2,w4,w42,w5,w288],[w2,w281,w5,w322,w40,w285],[w298,w2,w281,w5,w40,w285],[w2,w281,w4,w5,w40,w285,w323],[w94,w2,w4,w5,w40,w285,w352],[w308,w2,w368,w4,w5,w40,w285],[w308,w2,w4,w5,w40,w285,w352],[w365,w308,w298,w4,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 131 [7740804980408442683,8691785502794953839,12717956438060552671,9196560247699845323,16114103455868570545,12268359100474310353,15958313963790207755,17086082357723558943,2157754044617978599,4752390381710669614,9291124234087687950,13970692795889829700,14042750639721202760,1054111563757002232,8367530722199435197,1120542518575590238,16102534687969308122,7745487190248783233,13198629638404578363,9216243]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w2,w281,w4,w391,w42,w5,w285],[w8,w2,w281,w4,w42,w5,w285],[w61,w2,w281,w4,w42,w285],[w2,w281,w4,w42,w5,w285,w288],[w365,w281,w4,w42,w5,w285],[w331,w2,w281,w4,w42,w285],[w2,w281,w4,w42,w5,w285,w354],[w2,w281,w42,w5,w322,w285],[w298,w2,w281,w4,w42,w5,w285],[w298,w2,w281,w42,w5,w285],[w2,w281,w4,w42,w5,w285,w323],[w297,w2,w281,w4,w42,w285],[w2,w4,w392,w42,w5,w285],[w94,w2,w4,w42,w5,w285,w393],[w94,w61,w4,w42,w285,w288],[w94,w2,w295,w4,w42,w5,w285],[w365,w297,w94,w4,w42,w285],[w94,w2,w4,w42,w5,w285,w352],[w94,w2,w336,w4,w42,w5,w285],[w94,w394,w4,w42,w5,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 236 [16705788216778151199,5907349961388671472,4574951463655706493,16114154412210976961,2159724369723388609,15536888693483601278,8651275221749051895,17832582694976847163,18150033447697874336,14807128872086130205,2160266853616836556,17636622939423825326,17832666958220353345,15712850157607317021,1071027093184159995,8620088594192792535,18144898419554941607,8624951691719466400,2159319614486471135,18214768146008629132,2266470949440134941,13219489287096880251,5166182355751621115,15295487720850881860,17506018864588921927,3529621131417829149,13527559958381235212,16451119468842552348,5700981663265769665,8350175931404775903,8198587254282423324,17428780046090705948,6980429114525031926,20062242954560440]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w94,w2,w337,w4,w42,w285],[w2,w339,w4,w5,w330,w285],[w0,w2,w339,w395,w42,w5,w285],[w0,w2,w339,w4,w396,w5,w285],[w2,w304,w42,w5,w322,w285],[w308,w298,w2,w281,w42,w5,w285],[w308,w298,w2,w4,w5,w284,w285],[w308,w2,w368,w4,w42,w5,w285],[w397,w308,w2,w4,w42,w5,w285],[w308,w2,w4,w42,w5,w285,w352],[w363,w308,w2,w4,w42,w5,w285],[w308,w298,w2,w4,w42,w37,w285],[w308,w298,w61,w2,w4,w42,w285],[w365,w308,w298,w4,w42,w5,w285],[w308,w298,w2,w4,w42,w285,w327],[w297,w308,w298,w2,w4,w42,w285],[w298,w2,w304,w4,w42,w5,w285],[w298,w2,w304,w42,w5,w285],[w298,w2,w4,w42,w5,w330,w285],[w298,w2,w4,w5,w330,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 132 [15295053305634812628,5682333553940245838,13652557791263301876,14757582452675443671,12949191203245390455,17502031316852650195,11599723557034819357,16102596407050432991,10312677446351829489,13407000543353617292,8787049796735990963,12746225684300561335,15122998616910966960,2250407059876267211,13676131205328364022,10806773655293902240,6980428836767844285,14401802558483930619,7823871]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w388,w2,w4,w42,w5,w285,w352],[w363,w388,w2,w4,w42,w5,w285],[w388,w298,w61,w2,w4,w42,w285],[w365,w388,w298,w4,w42,w5,w285],[w297,w388,w298,w2,w4,w42,w285],[w298,w398,w2,w4,w42,w5,w285],[w298,w0,w368,w4,w42,w37,w285],[w298,w399,w2,w4,w42,w5,w285],[w298,w0,w2,w4,w42,w352,w327],[w2,w4,w42,w5,w93,w285,w352],[w298,w0,w2,w336,w42,w5,w285],[w298,w0,w2,w4,w396,w5,w285],[w298,w61,w0,w4,w42,w285,w288],[w386,w0,w2,w4,w42,w5,w285],[w0,w2,w4,w42,w5,w358,w285],[w298,w0,w2,w295,w42,w5,w285],[w298,w307,w0,w2,w4,w5,w285],[w298,w0,w2,w337,w4,w42,w285],[w2,w4,w42,w5,w330,w285,w323],[w2,w4,w5,w330,w285,w323]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 108 [7065571373681930719,2158570881614214959,13438115921319694271,16072126308839005680,12618517366428269041,11855496270349131579,1367644373327486458,932772479246106797,21939515635266520,10199319381544204639,18148582836023964127,18383130045520329649,17846475724889785055,15524192549328215957,8583911431634123957,53322674999905036]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w29,w2,w4,w42,w5,w288,w323],[w29,w2,w336,w42,w5,w285,w323],[w29,w2,w336,w42,w5,w285],[w2,w304,w4,w42,w5,w285,w323],[w2,w336,w4,w42,w5,w93,w285],[w0,w2,w295,w4,w42,w5,w323],[w369,w0,w2,w336,w4,w42,w285],[w400,w2,w401,w4,w42,w5,w285],[w402,w2,w401,w4,w42,w5,w285],[w403,w2,w4,w42,w5,w285],[w404,w2,w4,w5,w330,w285],[w394,w4,w42,w5,w93,w285],[w94,w0,w394,w4,w42,w5,w285],[w325,w0,w2,w337,w4,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 226) (nx := stop_x_5) (decHints stop_P 118 [3313168970138256095,770400170955370544,2159246955466775024,3834933112418287,16077295620132700895,14686765307769255857,3471702670277921725,13622052064097137744,1143189774629762250,8593699524557119738,1097542384591034895,7902598679030102996,1084035204862407727,12950207241082090424,6910198471757008371,16570059440430931790,1092]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ ((stop_d_6_7 ++ (stop_d_6_8 ++ stop_d_6_9)) ++ ((stop_d_6_10 ++ stop_d_6_11) ++ (stop_d_6_12 ++ stop_d_6_13))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append stop_l_6_7 (LevelN_append stop_l_6_8 stop_l_6_9)) (LevelN_append (LevelN_append stop_l_6_10 stop_l_6_11) (LevelN_append stop_l_6_12 stop_l_6_13))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 274 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w9,w4,w42,w5,w40,w285,w288],[w9,w4,w42,w5,w285,w288],[w188,w9,w4,w5,w285,w288],[w9,w4,w405,w5,w40,w285,w288],[w280,w9,w4,w5,w40,w285,w288],[w9,w4,w5,w338,w40,w285,w288],[w9,w2,w339,w4,w5,w40,w285],[w245,w9,w2,w4,w5,w40,w285],[w9,w2,w167,w4,w42,w5,w285],[w2,w4,w42,w5,w284,w40,w285],[w2,w4,w5,w284,w40,w285],[w298,w9,w2,w4,w42,w5,w40,w285],[w298,w9,w2,w4,w5,w40,w285],[w9,w2,w4,w42,w5,w40,w285,w323],[w9,w2,w4,w5,w40,w285,w323],[w297,w9,w2,w4,w42,w40,w285],[w406,w9,w2,w4,w42,w5,w285],[w2,w4,w42,w5,w284,w285],[w9,w2,w339,w4,w42,w5,w285],[w298,w9,w2,w4,w42,w5,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 804 [12011187630162774795,72350795016481387,1354935612423023660,4545522975168727103,990144180134028274,12884287450024787419,11695753734605439688,2223403860378966954,17293880774514362336,15781155928235805540,13250374811658694446,3112530161430946509,3425985129929159983,10030416540189453749,13526799880314270603,17442207164968515259,18282558465527820576,12758976683326581780,12879653634420421357,1085802279182857912,12844033230377957558,17490780001429672632,15794954976709520224,868221845224786907,11345960267959450987,15188124846122923791,16356427186423427321,17492310960700865836,2590346877138551056,7740645888082418988,1221813401939635020,6630635667276755519,991601227329500355,2589868212966442672,14033738783599424063,14754303639540485138,12880500389614375164,17636974977006727664,21476260723792640,6629331301211057196,13840090433505254363,5484539994962657300,3408131230754819101,795795201371456712,11583473438531992396,4273041881779263162,2127684676794387485,16085483087867005535,3598890337960249456,872908817427279389,8006561159880461324,13839345176170329017,878752523735843766,13967020219876564748,12815660194986806688,12253253679773512147,881363237748030237,15793047312671575116,13821178146991360079,1111100945832789686,13912393631835666609,17365912863680564658,16162308281024434273,13872198732980686513,14822683572482891028,17775724681680309682,4544395963968462592,418852426260091122,986371881592499420,13924353019528196571,3183161121871834130,1085046474541882332,993282653540864245,15717000908168223550,1360258111110882496,5538261286248100315,16483299923640405980,2089688146018222081,15330768535604370747,15122910652389519825,2100079849638719952,17680916460790332543,12741723285631220486,16115553901351064496,5527873575696332912,6853699810853997883,14335190374815868410,15040418158668200507,13381536779707616524,1337026620733880,5476382386221210700,863578056071176412,1347695117187595,6849147937970969388,11301517118014424821,16207306128311208960,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w9,w2,w4,w42,w5,w285,w323],[w404,w9,w2,w4,w42,w5,w285],[w297,w9,w2,w4,w42,w285],[w9,w2,w4,w5,w407,w40,w285],[w9,w2,w4,w372,w5,w40,w285],[w0,w339,w4,w5,w40,w285,w288],[w245,w0,w4,w5,w40,w285,w288],[w0,w183,w4,w5,w40,w288,w408],[w0,w4,w5,w40,w288,w408],[w0,w381,w4,w5,w40,w285,w288],[w376,w0,w183,w4,w5,w40,w285,w288],[w376,w0,w4,w5,w40,w285,w288],[w0,w183,w295,w5,w40,w285,w288],[w166,w0,w4,w5,w40,w285,w288],[w0,w4,w5,w40,w288,w409],[w0,w382,w4,w5,w40,w285,w288],[w378,w0,w4,w5,w40,w285,w288],[w0,w167,w4,w42,w5,w285,w288],[w0,w167,w4,w5,w338,w285,w288],[w0,w295,w5,w40,w288,w343]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 733 [17355199145332633693,11168985282785136532,13836700536147778443,15784466620314562052,15333151503054384940,10055301748761614064,15009641028884095131,342515790657768454,12649855979216690206,5622987336756022269,1103655484930403548,16714283029707557077,10734564873583260943,4823356038396828813,1220492451269491983,15058306326114398783,13919532502062584049,1089235252880983234,17775724682340716797,1083131046514462464,1374489777294865073,3175367780614615116,2176579976773353772,53035384602803307,6994095745009933318,14726775377140645373,1950370263170050848,15425588147078148529,6686839174726811615,1008459637373847132,15696365288588176424,5848819209524171961,16252740479843627281,15699472499860025587,1525360543591522233,11325340280296445294,3110752720120888079,4335657827750485405,13577152670111378219,7354179779226038799,1234251158954343291,5912978173550720331,5415593900197878667,1232697381375178741,16098037385667916059,17631940245933068928,1005960840538545952,14219354061014097704,4400328595190431438,6881372186122458429,5845198501212789531,8870714107938782315,3103291421846745180,11483206363010941227,6645975340657346806,3110672194055457587,3110677891233190133,6417349085303090005,3123764085813910827,3115412587941961003,1133899663186541611,7255775870940180727,6634207906009952763,13814353113420479995,7763287029645898943,12775334572296180091,4340620376286173111,18103693543996454337,838496034601262172,16262788215031726266,12967090498599387152,3961118964599555520,6994197404278855169,17348079137527432799,2292696594144235376,16120370069942284797,1112654353280651231,1115620646923795303,3121012048071151543,5769002275300183851,5959024535126616875,5843686469404564987,13389730755561247413,2115621554]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w4,w42,w5,w40,w288,w343],[w0,w4,w42,w5,w288,w343],[w188,w0,w4,w5,w288,w343],[w292,w0,w4,w42,w5,w40,w288],[w292,w0,w4,w42,w5,w288],[w188,w292,w0,w4,w5,w288],[w292,w0,w4,w405,w5,w40,w288],[w280,w292,w0,w4,w5,w40,w288],[w292,w0,w4,w5,w338,w40,w288],[w410,w0,w295,w4,w5,w40,w285,w288],[w411,w0,w295,w4,w5,w40,w285,w288],[w29,w295,w5,w40,w285,w288],[w60,w0,w295,w4,w5,w40,w285,w288],[w62,w0,w295,w4,w5,w40,w285,w288],[w0,w381,w295,w4,w5,w40,w285,w288],[w351,w0,w295,w4,w5,w40,w285,w288],[w351,w0,w4,w5,w40,w285,w288],[w0,w382,w295,w4,w5,w40,w285,w288],[w383,w0,w295,w4,w5,w40,w285,w288],[w383,w0,w4,w5,w40,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 598 [13902629371158204160,17855663649344845663,23045832706129040,23277439273351632,1125103752790274321,12877372007902149081,14019509968573599986,14632050358542612727,6692485572484121271,5959024513643508960,1093015206012515296,11321497177125769915,1121662266907416847,10446612502927875337,3110774537754192691,3653179288689793807,3328919565897509683,2162493986172137003,2260245168554086145,2234059328805007370,2268848805599213817,17677749068643764162,18424824189911258614,152934405197772065,10321698526622482318,2268783942680836040,16175900502800488397,11021806369314382329,18424757498308009813,2446051762166037281,14857973284923727792,2292883465613229599,17442193236068267353,2171000144179964704,14037474787552923125,6986510252872006743,6534548202169524079,17681397214115298428,6986788733875893536,1108150075467442987,8139991611858746198,18095024535105543581,13245007103563724559,1112654575349857999,18428642261336454903,17058785831314740666,71721997083610901,13839296588508413164,1580419042068836590,10589228532080123585,17343092761290078511,18131397489749397944,17014064133650296722,17010411267021586222,18155694488464112491,13042694223804808299,7475637346315448518,1552364492605624315,12805177353401417951,8025684280145286424,13599863413005008722,2374723079526648683,1968375070827460534,6104083253983317787,1098418229150344719,8049552474840403798,5871542720311791611,7781089157995785103,1242427710028966854,1109206785077411323,1004719960379566871,16119463866634657736,2232461585918840755]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w0,w295,w4,w42,w5,w40,w285,w288],[w0,w295,w4,w42,w5,w285,w288],[w188,w0,w295,w4,w5,w285,w288],[w94,w4,w42,w5,w40,w285,w288],[w298,w0,w4,w42,w5,w40,w285,w288],[w298,w0,w4,w5,w40,w285,w288],[w0,w4,w42,w5,w40,w288,w323],[w0,w4,w5,w40,w288,w323],[w325,w0,w4,w42,w5,w40,w288],[w0,w4,w305,w5,w40,w285,w288],[w307,w0,w4,w42,w5,w40,w285,w288],[w307,w0,w4,w5,w40,w285,w288],[w0,w4,w42,w5,w338,w285,w288],[w94,w4,w42,w5,w285,w288],[w0,w339,w4,w42,w5,w285,w288],[w298,w0,w4,w42,w5,w285,w288],[w0,w4,w42,w5,w288,w323],[w325,w0,w4,w42,w5,w288],[w0,w4,w305,w42,w5,w285,w288],[w307,w0,w4,w42,w5,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 951 [6277444240930687647,11198120992052047023,12812548894617554704,11460165718965465023,2158922668238162427,6827191070676471735,426422360250584463,17655587941656691968,386043889762494237,1131480889214089141,17523722955959500725,12805294546358588685,12913278301877523281,11904513048824720210,1012091385362215391,6873354159264800630,2046529492721891575,17420423610545325263,12902545669700139037,1088776428940738267,13415520646425484387,17734899473202223888,2160372130532165353,13532127344972229464,1225462547440185446,17370389285275021744,1004310971286260682,805862913937006808,4524855326216776944,432819480294018294,3124568765177528523,11357281315273573675,3155717886643129291,18359769220679055792,12704877804167824640,2218969156734223618,3371890657249140267,14029473437971168437,10380265050342067,8043253214536401654,12817262202015646454,18108892222221342015,5693382632893272111,7739079471921855729,13121943259455421372,14202304507406151519,15392632091263983843,18254650094457148371,17991910728505457435,13071837915080800285,14625083323818799039,13813016918098497297,1953251309984528311,17681479841834145919,18115160777592790868,15392632091192560373,6392169156999593299,11585206991858950901,17658526619555379723,15614472290484058887,8061396477939503551,11320918329108189621,11203684098179847581,1011949764076703355,14985760704062087354,17422966728400039273,8205372645921725510,17514478305438450122,14770627126267856466,13771143148480872902,9880319028272155568,11580456285867285691,4559331700240288678,20469290650371595,4612917473065697286,13443771603869234180,8870714106131685552,10033160015603899888,14977034952637538187,12894064049678975081,18415745542433737519,2368046234029001245,11664264761661628895,12635444641066371939,12879368918590512319,361060956042414940,12682893036195172395,3098482396374585580,917807496537748779,6476224209602976555,14982614146684560864,6163771975249874175,6076872136553529391,7274890226558307829,839535084291400159,2157341554549585579,13308839897279193290,6919233937742716856,10055225337105964981,12734524291071024726,13077199373191073696,11194171882104111329,5385638709728469147,17656958225742733791,13054622482973187992,18022829451017500226,85]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w297,w0,w4,w42,w285,w288],[w280,w0,w4,w42,w285,w288],[w9,w0,w4,w405,w5,w40,w285,w288],[w29,w4,w405,w5,w40,w285,w288],[w0,w412,w4,w5,w40,w285,w288],[w0,w2,w183,w4,w5,w40,w288,w408],[w166,w0,w2,w4,w42,w285],[w0,w2,w4,w42,w5,w285,w409],[w0,w2,w413,w4,w42,w285],[w414,w0,w2,w4,w42,w285],[w94,w2,w301,w4,w42,w5,w40,w285],[w0,w2,w4,w42,w5,w299,w40,w285],[w0,w2,w4,w5,w299,w40,w285],[w0,w2,w301,w4,w42,w5,w40,w323],[w0,w2,w301,w4,w5,w40,w323],[w94,w2,w301,w4,w42,w5,w285],[w0,w2,w4,w42,w5,w299,w285],[w0,w2,w301,w4,w42,w5,w323],[w94,w2,w4,w42,w5,w40,w285,w343],[w303,w0,w2,w4,w42,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 639 [8875322996968635179,12339303197430571440,13050881623924124603,12877198734735946418,12505186353605312594,5959805520894801291,12911726733765971445,18066959265821342427,13095107808108185885,13464317920012908728,12505241981064915794,13085804630392515501,7734136288323144536,7762834609411156875,13599671151708892092,17442179737766014651,899870822285437984,3367305005162376972,17014876189086167567,17032884338161335403,1953191116018730511,5959704555816990223,1103693186747207467,6985845169919874006,1005628044790303627,1492020600233844520,5030157733237152335,16555868143760569067,6650689331415861314,14253539543531568175,18290735888766779061,4784025969658879323,16959467842405804863,13412282804115139420,13310863709227322272,77564981487339705,17709381339566895662,14829309879952738498,12402357167674768900,480841456771443748,5905465968641460382,5562191040657773044,5399957240471131104,2259489747510828868,413733161413920181,3281169143808777984,1094645515416976374,7420121150445969251,12684557153165906879,12954163866195375814,10993287794218546120,1153353653613391624,12817010472277565184,17297078081668036099,433668142649962594,15969780294035250239,7779038029703772026,3276586096660876347,8511370852100083188,8369508396901577183,1005401521065291195,538069233387495321,14636131105404296688,837874637356904927,11208223463044128991,9880341708035973259,16941967717964380544,16069119576461914591,6575255868284272272,1007558229100338672,8502191618784231657,7138041921923839606,5336194471682614031,1059930169200984543]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w303,w0,w2,w4,w5,w40,w285],[w94,w2,w4,w42,w5,w285,w343],[w0,w2,w4,w415,w5,w285],[w303,w0,w2,w4,w42,w5,w285],[w303,w0,w2,w4,w5,w285],[w0,w2,w4,w5,w416,w285],[w417,w0,w2,w4,w5,w285],[w363,w0,w2,w4,w42,w5,w40,w285],[w364,w94,w2,w4,w42,w5,w40,w285],[w364,w0,w2,w4,w42,w5,w40,w323],[w363,w0,w2,w4,w42,w5,w285],[w364,w94,w2,w4,w42,w5,w285],[w364,w0,w2,w4,w42,w5,w323],[w0,w2,w286,w4,w42,w285],[w0,w2,w4,w42,w5,w310,w40,w285],[w0,w2,w4,w5,w310,w40,w285],[w94,w292,w2,w4,w42,w5,w40,w285],[w0,w2,w4,w42,w5,w310,w285],[w94,w292,w2,w4,w42,w5,w285],[w2,w281,w4,w42,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 666 [5336192466833031647,1169963433339874412,10416972864100534529,15321491123675957257,14613823216699891376,16135248947906021833,8825431348807075232,16098695158570122714,8197799389316379841,7732598044868789388,8629424062170359591,775827256448957255,16159371817341822526,165157962768992965,12160246201188614398,13383021387176603834,17573213461218441400,14708188768151383069,15546953044112294367,549159783203719872,16135304498249460574,15122820495978848193,714697997552306881,16189486343026247936,60131049901526515,44082361542683742,1131793494798102684,13905795403150767356,13904243793328143183,16959532461662533091,14895033319638962147,2179377580871110325,11476266020337758244,71549500987283953,1007204921029204353,7137977769309206170,6947542256736919355,1004633798679256832,11208205598173739722,316214970679583,10734698379447882207,11664492419702906624,16102188962038984151,4895948582386164945,2025596315817271099,2161341753675608551,6935543838535022445,10733997519691183072,16125716740197972303,5387513301506722976,2259414223233031949,17630638486142862773,11386415194979750669,11592175315392137545,13367062999971208703,18018329017396533646,12954259879570140012,72064805452166088,686815094558498305,12474402369981907337,8705985170317041467,8716207949315620566,12452980448000214047,12597095514204397323,11280280715593030667,9880350844788938736,16104267802514209152,17801337308627578833,16275806245951966749,8994215566237026113,17831356743219394374,17815710104933047053,17858870524960302934,14807168145730403744,14819834542803631485,15913306606260653005,16122179524801387485,13652066196524692705,14748477274321812695,15545702563738123724,2268679365280455879,129879419]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w94,w2,w4,w5,w322,w40,w285],[w94,w298,w2,w4,w5,w40,w285],[w94,w2,w4,w5,w40,w285,w323],[w94,w325,w2,w4,w5,w40,w285],[w308,w298,w2,w4,w42,w5,w40,w285],[w0,w2,w4,w42,w5,w40,w285,w352],[w298,w0,w2,w4,w5,w40,w285,w323],[w308,w298,w2,w4,w5,w40,w285],[w298,w0,w2,w4,w5,w40,w285,w352],[w0,w2,w336,w4,w42,w5,w40,w285],[w0,w2,w336,w4,w5,w40,w285],[w418,w0,w2,w4,w42,w285],[w0,w2,w419,w4,w42,w5,w285],[w0,w2,w4,w42,w372,w285],[w2,w281,w4,w42,w5,w285],[w94,w2,w4,w1,w42,w5,w285],[w94,w8,w2,w4,w42,w5,w285],[w94,w61,w2,w4,w42,w285],[w94,w2,w4,w42,w5,w285,w288],[w365,w94,w4,w42,w5,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 825 [13166110018895338871,2936947346420840112,8513602872841216652,8593416449186017526,12839335586863836514,7809787896276631494,18185005328836189692,18139286290372372674,16104544753685084976,7256621617552619489,7934765572334298663,13164222591779730013,2937063983662701600,8813312602436394791,13488549940956396111,13478408534259841804,17829951794855700236,2923081519117226677,8915921149988362434,15429544287442891535,8606980294847637102,802317376970601906,14043577994010185661,17657391352591879679,6998412461376344305,76827210168924425,2261352373474564848,18185005328837965510,14469941968315666319,8614502683461678276,16102251990825367071,16275824464077847009,18204663256256990666,2233867938574753655,8282161287366594335,11026439238037337903,7812457187350564614,12954801996200095488,1628336622937436168,4913216118081978624,37299696133358701,2172492049706680448,11529265487846727174,13382650467423664651,9817849388301688872,2306126765354948864,2746704288033075780,2180010779457046046,10439152914961678914,5053712036624745794,1292849181407599451,2747873374727811295,2159436643261747010,14852299651039460798,8932845725131870077,17158142687700811133,13666920729075503791,8932852301598362589,2242219833799720829,4548058319364544477,17831958571226821087,1066524208625306397,17852125401151643127,11863791451549851515,3282063157599532253,5063287092542694540,15727366239207865275,1007928766851052717,13494548550297863307,10108548479742592187,4815549334310478893,10107357707960074964,17443552817535181119,10108545889804754451,3282078231058110660,13999655548476769716,3282173179451949784,17636623266916606532,3360321126996598045,15288909985501602271,13541686285137364546,2057069211789688532,17573572807708918829,7225233064539238173,12974568967897011300,15619020136177007541,15193107553769937090,15114881656182851778,9295396504590151858,9161016490069010447,15500295297091289815,10095981580817214754,9672029314093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w94,w420,w2,w4,w42,w5,w285],[w94,w2,w4,w42,w5,w322,w285],[w94,w298,w2,w4,w42,w5,w285],[w94,w2,w4,w42,w5,w285,w323],[w94,w325,w2,w4,w42,w5,w285],[w297,w94,w2,w4,w42,w285],[w9,w0,w2,w339,w4,w42,w5,w285],[w29,w2,w339,w4,w42,w5,w285],[w421,w0,w2,w339,w4,w42,w5,w285],[w0,w2,w4,w42,w5,w285,w422],[w2,w4,w42,w5,w93,w322,w285],[w94,w0,w2,w4,w42,w5,w322,w285],[w308,w298,w0,w2,w4,w42,w5,w285],[w308,w298,w2,w4,w42,w5,w285],[w388,w298,w2,w4,w42,w5,w285],[w298,w423,w0,w2,w4,w42,w5,w285],[w298,w0,w2,w368,w4,w42,w5,w285],[w397,w298,w0,w2,w4,w42,w5,w285],[w298,w0,w2,w4,w42,w5,w285,w352],[w0,w2,w4,w42,w5,w285,w352]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 620 [12987162026927500762,15831355849718579376,5243395893313686462,15958297273859255692,11581703785779502583,2830728471882282763,2842406824177854306,12267704125653842868,15987114506639686155,5243030332947821023,8411522547945203908,11309144826449818079,12745031897747695458,4550278233336313275,17421086691912463347,2157915317328944378,2159439866135437211,6553989209506260813,3530494108642948532,8122817687315484509,2158482921222813175,8290883815309321455,2172536773261651387,8528453712017674100,1100302476064014886,13003094667802047557,15055203911070315589,5834260550924817474,1114312219580363231,4815161834658550005,5023559496986972351,11581669947043693031,13744089660305837323,14817050378622457040,12402575824480099536,13619057469463120175,13835266198002905088,17323917361897409740,6627622317211979821,361451303433019904,410458723240688048,17618223317016633440,4878438682090811354,15254734529322421819,15135485771666959856,15254742730840226592,4254559194108449716,837899028169347102,18208000245744316602,16086609327848098812,10090021804886062321,5497923658547856095,9236310937429662839,12695077814873424607,15874193958099612095,3313808059628584156,206900586233199840,3310447954308967935,17969245939459619873,13527419354283359648,12975678878725158687,12186165628145896947,12825077132771594975,1005344736625687327,18032409200211189686,1359976634486054957,3313174449295851464,3312400683415199600,16139952383262322737,3310157901795953553,11610175519117664193,10734698095778511371,628736730656473375,1292633208570044222,9511622137141393120,1175680]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w363,w298,w0,w2,w4,w42,w5,w285],[w298,w7,w0,w2,w4,w42,w5,w285],[w298,w9,w0,w2,w4,w42,w5,w285],[w298,w29,w2,w4,w42,w5,w285],[w298,w2,w4,w42,w5,w93,w285],[w94,w298,w0,w2,w4,w42,w5,w285],[w421,w298,w0,w2,w4,w42,w5,w285],[w298,w61,w0,w2,w4,w42,w285],[w298,w0,w2,w4,w42,w5,w285,w288],[w365,w298,w0,w4,w42,w5,w285],[w298,w0,w2,w4,w42,w5,w285,w323],[w297,w298,w0,w2,w4,w42,w285],[w0,w2,w4,w42,w5,w424],[w0,w2,w4,w425,w42,w5],[w29,w2,w4,w42,w5,w285,w323],[w2,w4,w42,w5,w93,w285,w323],[w0,w2,w4,w42,w5,w288,w323],[w420,w0,w2,w4,w42,w5,w323],[w0,w2,w336,w4,w42,w5,w285,w323],[w0,w2,w336,w4,w42,w5,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 575 [1359964139477347824,18090396413348286964,13447942802848287658,15037730054824894640,10590548414715044852,13906075514541489580,13974601555061583359,2236915724978227657,12949645823316091382,13887599589780598979,16123218665696964799,4279221318595097553,1360083720982513211,4268282312525860800,15924932841570001119,18080560500640362682,1292737800103258893,4589218566448994480,10807430823473255409,16921230757659783487,17447528774983718128,17378812492685007634,11172211157470391618,12691951895801727883,3313946596385618104,3615812158235734769,16069937051435643183,7002528664072027138,2110516608688043,1364591202257002747,1294172735978680096,6557471052684587744,410991807170917104,18303437031764340480,7907038013089451856,13093899570030105871,14144328710402097157,4980714307699752458,5386950321443096032,4948468642527378946,5904452628358095020,12404228848251338244,17712759804858982436,15038053338637619757,3313979843656667317,14496994842503934066,2512870250907734778,17501195963078487561,14749501948194320561,13015930324720013312,2158871439703425610,16085646404584857579,7185032702242042833,15831379037685812795,15408463252512885685,11514381201402732724,7225533030644985333,11169035877109541700,5486192803714806450,17430056759666133760,476144789180231618,9107529697067092,17582057618341999076,17298871940341400109,837874533507657745,12839192040869146368,7131654212982534623,16107270165199062575,58878791311379746,8060598063]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w0,w2,w401,w4,w42,w5,w285],[w404,w9,w0,w2,w4,w42,w5,w285],[w404,w29,w2,w4,w42,w5,w285],[w325,w2,w4,w42,w5,w93,w285],[w94,w325,w0,w2,w4,w42,w5,w285],[w297,w325,w0,w2,w4,w42],[w426,w0,w2,w4,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 274) (nx := stop_x_6) (decHints stop_P 226 [2512739902054084090,2934579739905491135,7124844431313732128,982312623315877952,15039441169235884710,795938378660837083,18146094355410661292,18146920915304451904,11596784904976536365,16194104436127173135,2572595743722550193,4255544560192775090,2572598620569891316,17307155504479581214,4675781203661812226,15040346736222231355,12885698894892153357,12705203192151896571,3665723740484924421,18172004723450993476,5905413203109886989,16149417745295155035,14463507869351724721,9311341974571201715,3700609460921907251,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ stop_d_7_6) ++ (stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 stop_l_7_6) (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 187 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w9,w4,w5,w40,w285,w288],[w9,w2,w183,w4,w5,w40,w285],[w9,w2,w167,w4,w5,w40,w285],[w9,w2,w4,w42,w5,w40,w285],[w9,w2,w4,w42,w5,w285],[w188,w9,w2,w4,w5,w285],[w297,w9,w2,w4,w5,w40,w285],[w406,w9,w2,w4,w5,w40,w285],[w0,w183,w4,w5,w40,w285,w288],[w0,w167,w4,w5,w40,w285,w288],[w0,w4,w5,w40,w288,w343],[w292,w0,w4,w5,w40,w288],[w0,w295,w4,w5,w40,w285,w288],[w427,w0,w4,w5,w40,w285,w288],[w0,w4,w42,w5,w40,w285,w288],[w0,w4,w42,w5,w285,w288],[w188,w0,w4,w5,w285,w288],[w297,w0,w4,w5,w40,w285,w288],[w0,w4,w405,w5,w40,w285,w288],[w280,w0,w4,w5,w40,w285,w288]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 1357 [12759096941660016316,3171932918339473894,18283857052960309036,13996954910237776660,1005640683187400978,15811259742146235724,13695182992446611307,14833786239909093629,13897845635947814093,1008174164140101108,10222005178389287244,2170089477623369101,18285403673637826524,16212412880358334756,17637751850155249627,6659681408111402801,1837212227672419436,14920386722028265436,13970502490621014258,17636394507519660276,15874199185956921635,1352454213099245327,13100325686702124876,5760374270861639198,13438212491447550659,17641961734904978345,5570226294389759844,14920193202932530618,43639949984993186,11173695561994836891,13972907924343337535,13271997055107254706,5706888721057188281,5760368750484320519,1021259449906234051,4561166728659209947,3233851450940637445,16212413142083157775,18379173529717161551,11592469651977677892,18283974903372279629,12964086558027471584,12704543539908688317,13695176463971453369,1013293415148686781,16212413141863890783,14208624762754546559,3238361716380135666,3214427733038789315,5979866471620333327,1142748079744053133,16108593922455019326,1006792963599686848,16209523844218109900,15914561088493181915,5833040972966346603,14970210712999136619,4601709123192312829,12810486678196243909,15099814185025899805,7916449625425186582,10222005179463353615,16208472521648729485,1144193287098531343,5498364841412328894,14263778856929091435,5484555266069318763,6049677769908208191,2170031182011227100,2239639626425090348,14920386833402551319,2093598532533547714,16280779571455843404,17362153661877252111,7711834993001897743,4475394640226270395,17429418520898969115,5411939038430345989,501227479977739615,17632685352394617105,1432632588244215238,12817735038151270302,13890991255214409044,885870040627721675,14519356785916168575,13097979963558121392,17391844157141293921,16122851144180687307,8907583182933063119,18157188915195785839,1290200614348660015,1087038832663322913,1580780056103294448,1193398994644365327,6886277673991749454,12817720583755510006,13912680146956292351,17464746119463632403,6845737923454852864,68221402034929906,17446700827792701921,2245322727705354117,17446800980306770173,14899794809205844808,14220291169520991771,6827986918026467582,5887830850121572037,18092921987653930779,17370691559443135355,1558067435032820739,1249151900216064862,2167809218702866575,16264765401701867349,7749291917975052209,6390978867758676933,16129841674494614411,6851417402831845299,4412959568367545875,1571217009080918523,10024476987273991470,13309212089596294539,12889504645727196120,6266390251971526838,8866315660653497195,18284350973540174638,16695529343192600615,616739093232943106,11021733384555272965,13471974761199646709,3322345857746821077,18099434718341331835,10308312184512346907,796745138743338938,2169340534536056911,2169340423214947851,362996573866782464,14479167906800958235,13731226893828841151,8867195257798652641,17667478930404875102,14059705284356672643,888036806233969392,12647782543390875163,13699917035446416697,16243177372974298802,12877965984691589557,16263556744322464215,11365954191324222402,2169533439593800123,4475426839618239457,13389730686572945841,15345296509287125682,14462947136757698491,13020436194397698235,13095107805746806715,17693262758656325816,1151550365051760928,6804693788773785842,13471703898042370955,4327426359802821515,1968884158077549611,13309580500515557147,10069128937467095896,5875814394003633596,8880532814145106127,15050842127116106635,13118909938401337785,18137081740720717515,13526764571476044640,13118810839901516257,17922273904652397394,16263749361146207072,15263458582120504151,5852762781875]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w406,w0,w4,w5,w40,w285,w288],[w0,w4,w5,w338,w40,w285,w288],[w0,w2,w339,w4,w5,w40,w285],[w245,w0,w2,w4,w5,w40,w285],[w0,w2,w183,w4,w5,w40,w285,w408],[w0,w2,w4,w5,w40,w285,w408],[w0,w95,w4,w5,w40,w285],[w0,w2,w4,w428,w5,w40,w285],[w166,w0,w2,w4,w5,w40,w285],[w0,w2,w4,w5,w40,w285,w409],[w0,w2,w167,w4,w42,w5,w285],[w0,w2,w413,w4,w5,w40,w285],[w149,w0,w2,w4,w42,w5,w285],[w414,w0,w2,w4,w5,w40,w285],[w429,w0,w2,w4,w5,w40,w285],[w0,w2,w301,w4,w42,w5,w40,w285],[w0,w2,w301,w4,w42,w5,w285],[w188,w0,w2,w301,w4,w5,w285],[w0,w2,w4,w42,w5,w40,w285,w343],[w0,w2,w4,w42,w5,w285,w343]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 1632 [1636420802499603243,5958740258265049950,4336538989555593697,16221538200027157473,6318567736447011921,8867888806613819003,8211488318196003089,14174832490466821455,7727539297174883408,15044010587320990732,8139324781633712329,18103647867347103989,8138540773180905231,4466226089238068125,4403180934048190269,1089444125510579707,6043746954259323351,8869760025715757279,8886982714171628860,14050100116312554798,12856693697184975916,14699998759300262694,14757289707512286157,4336916122945047558,489991184547065814,7976490400835851762,17314950950568464418,14754465146365567186,7836263677286182108,7400096326501185024,11297389354385658428,2477305700596220566,14712347465926308374,5462247121036136397,14776148529190325708,2480582647129885916,7256914247960109167,14006736966605655234,7858582730264337612,15050956347350501068,18138898116532835771,8003406006622498801,12751977037530976539,6048698311222079761,7201679670489707489,13021227592413025855,14834028126911907253,2242619948959659185,6585383124957806398,17429313037881168095,4570012289236691907,18090872837955786444,17372001279177334627,2250939934957892035,1738374010642596351,17744010944005085390,4548102426606321584,12779841456308755989,3395607602371772197,14213098311784452319,2259467918509027833,18356308912142749171,6601321638145679665,17703667595777665948,1566919380525903117,14323072675949437534,5463707677524518581,18256533397724054982,7333485401196608604,14009539012474279137,14250067490479310469,14325588356570902197,18356306793233036997,4389653620213211009,3612614538273840188,1375225776492272659,13772358085821652971,13744620194850036725,3628876712616383220,15200470297197934015,17429175965314720946,3404357049735049942,6567342666774494909,15200531561567799794,5746859426015556427,13041315890818302203,2021994157098204175,17777333683849259806,17463593963932970176,2071405410810138512,18353230402900181534,2157806486227313025,16941999651173240743,2513447016794184795,11974544818556736737,3815359082910064818,13122968343448854272,1006307146954953460,9686363013865518,153807521556341346,2738479293358303641,17438159814271723554,1162527963471062813,7066316671460503627,411151244406747152,15477964498929507522,14829310403066775228,2891129799619718860,2644276132292807484,1736446723507801292,2921953013233201681,14659743615061261842,792809860309507276,9007532651622411,2308104162939345328,824685788728951264,7053309783027395678,14027690313673809739,16152687978062457962,13170133572610202006,9364588657647138500,16249410841556507467,1230128750361519282,1005675866450106392,16149727167496105806,6779250183683486896,18167322207363014475,6557791569982868417,1161729700657411023,14297564075677628030,10489183957320924451,1818915156009297425,13095857160504353049,7053303416943157860,7439702656093656610,2264167123595798497,18352005721324654067,8356217366482230797,13466008120401506527,2234904851222928137,18334680753408705770,614741512361735965,171305052221233995,1081413577765617920,8354476396588736285,4467605413406654443,49715565174057503,17861522322795970366,135143083233746795,12725777132996403022,9358372307529055753,2233926737283121155,3981028070514506992,18354543338302058240,1072410040037416838,4572266205468160915,3513708342011880199,16365666477955364143,10176975032398330066,9935819158717719027,1004302785136685955,6344992843394715480,13037938298909458911,52366771177253645,16981964360980933643,43629394226093228,12750694364306477212,1225278304873880335,13335071598749615567,9260720295338807550,651051659939570144,6980366163503012544,7851288040009756885,3314890186184605453,49551733490208010,14632103503260855326,3958835598900113657,12686605636717884128,17501125522780864190,7202628785453180957,8388736]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w188,w0,w2,w4,w5,w285,w343],[w0,w2,w4,w430,w5,w40,w285],[w0,w2,w4,w5,w431,w40,w285],[w0,w2,w4,w5,w431,w285],[w364,w0,w2,w4,w42,w5,w40,w285],[w364,w0,w2,w4,w42,w5,w285],[w364,w188,w0,w2,w4,w5,w285],[w0,w2,w286,w4,w5,w40,w285],[w0,w2,w432,w4,w5,w40,w285],[w292,w0,w2,w4,w42,w5,w40,w285],[w292,w0,w2,w4,w42,w5,w285],[w188,w292,w0,w2,w4,w5,w285],[w94,w2,w4,w42,w5,w40,w285],[w0,w2,w4,w42,w5,w322,w40,w285],[w298,w0,w2,w4,w42,w5,w40,w285],[w298,w0,w2,w4,w5,w40,w285],[w0,w2,w4,w42,w5,w40,w285,w323],[w0,w2,w4,w5,w40,w285,w323],[w325,w0,w2,w4,w42,w5,w40,w285],[w297,w0,w2,w4,w42,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 1731 [13335089197611022607,13741014540493061822,10606983802191033102,18162997565984816819,18365924738805526029,17533343359315939248,16390555127585489705,16203864576653921777,15196101666291970879,2297959570763232056,17997285174500615152,7731341465838739249,17633497680027501343,13555766660156821424,14539905873679703572,12751449424198481075,16234282570388036427,2716990126185058692,1318315933325113295,17634705687881199128,13903387147376463715,13168801630389580769,17783605982365794550,13906756177394463424,6700613235007184402,7102443316719900220,6640203715474722322,1147169900904494536,6780501400470318777,17704742141648908786,16226116180013850417,71514307973717797,16225767831221533938,2164013747587976101,12754691066775535910,5623184596593019012,17878710958834185279,3396545621248766175,3414566097097868274,27859160135394042,15058400250452512784,12839499757641571569,11880674978073092862,2233796069379735728,3386718803957267976,4896608634878298122,17478996949883674780,14280804870988115779,3430796211573777145,3616147441060963066,17524512675744308992,3678368611123303202,17429930273020262611,16943384792395908002,2521648756894380591,2175277043587887663,6787463602051869775,17518892616458038351,13169404281051959053,18239379745915844277,16234282570388032465,5421380133434148017,13023600684039266651,3321490576148251124,2646229358075384088,6617464323860168977,6904578289471455151,14318792536287772189,12961760576714163909,17446823980615569908,14976091391566356257,2447176578396677061,6640156198167470623,16003850505431664744,756066986587463462,16203841509418601995,13614399334609694730,12720557895197924559,16151607630259684788,17464799985618857201,1004319755272765228,16117429429233978635,14540661648563750864,2260245166793264905,18239314615877836594,11880726708843703073,16162750562516536064,700786795583764929,9808279237626552126,15762599773789421696,17352563837123611072,6849161328873926413,11289501723713851901,11300087599444303020,12691109072105898140,3716572748493897406,12835137932126974495,13741014540485787326,14084709613075903246,16083353942831067952,16282995228834397152,1005204135840285667,4483649603299254159,17718165875352272223,1005214623587966933,3288366736755520415,16193415798430422234,11578959858628273856,7074348887259849322,15198853959435231789,3256368822635340510,17448671384421149990,17098803055474948381,17514335068030913517,9358295436549367402,2805159143303744511,17144407675503189490,7399186535698985743,7986488197786717165,481657502814908658,16081211735862807584,12685409473873890193,12836011187618123040,171136969494765577,13889910655081033985,13301540928929906720,612489749857218766,17950774034472472729,2493763499671467226,10414619804819285659,12612926625318281161,18229487307076087554,17934174825988300274,7082837465553576667,14916532397244742658,10084399797685645357,7722017495358357595,7812896951263174507,17879254296701332476,698887121047920548,12896339568978563832,4555986894106181417,3442473191971202300,3457916111482736636,194493913851958001,2391175831802070559,2485950770287878447,12687467375416439007,17446384208505209381,12767426752976465803,2727280319306596357,3223893295865647819,17694115969416453469,995016420785595800,5340699404509666562,2747303716979747568,2728255433827483650,10979082492065832267,9403553842660280779,15902886005412763097,6727756621452532917,6703006269668285899,174738147549956971,14684872457931875056,17316965045887770370,17434492978423120579,57141643706742815,11664256998759728335,17356627825405325573,6049976626968313022,579217802831660351,10299978097237347074,795908026225142219,700784777801703434,9802524979895849518,212265154305919376,17438767610012349938,1153109455029362613,6922316451641810960,17307151961442803488,2333392763479917237,17704975112392078512,5429934099380521939,13560139537622602059,9634529583311853268,1099710704928493448,4824682123258553589,2256572470292451181,3388629643761415900,13023634970213634292,2264679448680117685,15276136539440330460,17295428613520535803,6582873458846232001,13021837398291886155,5]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w0,w2,w4,w42,w5,w433,w285],[w406,w0,w2,w4,w42,w5,w285],[w94,w2,w4,w42,w5,w285],[w0,w2,w339,w4,w42,w5,w285],[w0,w2,w4,w42,w5,w322,w285],[w298,w0,w2,w4,w42,w5,w285],[w434,w0,w2,w4,w42,w5,w285],[w0,w2,w4,w435,w42,w5,w285],[w0,w2,w4,w42,w5,w285,w323],[w404,w0,w2,w4,w42,w5,w285],[w325,w0,w2,w4,w42,w5,w285],[w297,w0,w2,w4,w42,w285],[w436,w0,w2,w4,w5,w40,w285],[w0,w2,w437,w4,w5,w40,w285],[w0,w2,w4,w5,w407,w40,w285],[w418,w0,w2,w4,w5,w40,w285],[w0,w2,w419,w4,w5,w40,w285],[w0,w2,w4,w372,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 187) (nx := stop_x_7) (decHints stop_P 1533 [8211388261210128866,16144008287319247707,2157259406925242981,11065572848030035968,16149917060388913152,4469838912481689733,11198799389653625241,18226663637633869346,9377162998231602726,16328249745012892294,16100914044123225585,13093968850228240641,2477542882747555588,5404889121965489702,2333463882039690672,11878813240766978817,13376217892837972525,15337656851391815904,2511779197105085938,16081770677754057261,17499738944046292129,17343889035652753949,18010915179020808763,12626388833640773327,4259827089562282486,5412750192367555487,11676462410551804653,68950038617482450,15200882267295702989,11196084042368830767,5063281832811410468,17446983069771908132,17438159814273269899,288267905041599261,27585428792937775,15762699042890437360,11177354635978131904,17353972499959427551,11532316564897210397,14027633968707993776,16184540448181307850,13321747950928267714,10412484931110321854,12443973240156315776,12735530896838097997,18424753408082386416,2461694942494449537,674274610243420160,4331885331086056944,16079189737371339471,2792759517382112705,2575931572217831420,2161658535043215195,13768334065918812316,13555255075482447656,2440988436222389151,18166964200649284443,1364590883619405838,12684952314557348031,17446387340829982896,157073730162393117,18166943518841238960,16189390266235220704,6774629834269254243,16151223437168919724,163299330361778217,12703821121951828558,16160357201727316576,43639272911007784,2364354775728022598,144999195673058048,1107661148703281806,3251024788811806160,4565862712422036287,6747305949911647699,7129200457966370571,445675107694342882,17317017820182999327,11180220237011373341,6561113395712618783,4115709524508170992,1292540591520685552,16150473416582892239,5473480694478599603,15569498456410752191,802386349256170901,7082392333565605387,563476764985563970,1004910342559179776,48405801293071087,17785948453458796397,5062048185009898577,433793896527578212,2307763043747693570,54874752563544578,17906063671758424842,16104320010681363981,689059575588523760,6855569522330956288,4259837701381758459,414191390169101746,9162714145247912542,18306163852007475192,12961398074036411138,14048650348245147397,18171976106113168655,14048063147667701715,7877069011434010971,17784727569933194511,1094407655424733213,17316611942286826997,13636851249096622291,12741806221694942981,5473209720418459397,7404598852472212527,14050509361212994156,16231239716566359571,5421790665934737793,2729570765774058511,17447613527708804638,17847619039629547072,13235917105246220106,6565687453723425526,4344550740756985775,2158284904519238111,17704178034423635792,1531028253461925917,10809165933643831326,1736156426894967263,6779008291060064017,3445531959159607778,2789499951849453268,18234901333413376620,18240641023565851970,12896939762861827010,2387581484183538479,1109805403298713823,15141779663667421677,10818329167353564006,13020511722921952898,14009411377755341558,10237740075307890099,1308443939934250418,16223888006666786841,2288376491450496179,16221443256287093036,7875471854437867567,17469495887023169826,8078884626894647325,17559353794368876395,2167053765867171869,16085776084819112898,134863764657928193,6582875406848908072,6583005921470382559,2657565315160969489,1329686410219694049,15561079260021060222,14127628527040991027,17586357998398947574,4680132952677567296,12953091528765617167,4347032457459368437,16082884556699622219,17703990660389034497,2247918208186309917,17633926886786739772,4128556277759641664,1102057590402210600,6049665816182075940,13736473395]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ stop_d_8_3))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 stop_l_8_3))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 78 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w9,w2,w4,w5,w40,w285],[w0,w4,w5,w40,w285,w288],[w0,w2,w183,w4,w5,w40,w285],[w38,w0,w2,w4,w5,w40,w285],[w0,w2,w167,w4,w5,w40,w285],[w149,w0,w2,w4,w5,w40,w285],[w0,w2,w301,w4,w5,w40,w285],[w0,w2,w4,w5,w40,w285,w343],[w364,w0,w2,w4,w5,w40,w285],[w292,w0,w2,w4,w5,w40,w285],[w0,w2,w4,w42,w5,w40,w285],[w0,w2,w4,w42,w5,w285],[w188,w0,w2,w4,w5,w285],[w0,w2,w4,w438,w5,w40,w285],[w297,w0,w2,w4,w5,w40,w285],[w0,w2,w4,w5,w433,w40,w285],[w406,w0,w2,w4,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 78) (nx := stop_x_8) (decHints stop_P 1200 [7714222031846313835,17777008912289414671,1085667614246170953,1220774029058578145,17361803113374221553,18379155931353379553,1085898565976198996,215817102915871999,1259625049635271503,10660430380778210801,1964967680214533361,12029606426169504177,18265381769433297179,18387922397141286011,14996413640308644613,1175386854879420267,6903207394799453681,2090196918688152784,17235060333873450799,17374591533251227920,1290315584041603058,9177101124970739128,1012735650574102812,16730341351229745169,7788631145890696471,134845463586106129,9304018756988634878,17998039661709201681,12819564619861450545,11249576121470992053,16226048910884072427,17302259667851902597,7793125897485118242,2159897209506562527,11060627439586597872,2576656029716050206,16073681125060383199,1290662977873060113,10453169137016443359,16717001352738763417,1272252356245920025,10583809392829657435,10474033587981031999,1255403439041617553,1225293495553793899,13542747945825833921,2454988952384182553,8210644722037142497,10786738062195823081,11498218913780982046,1288098893956980373,1005394996187196433,11389032188347969438,17382819344227235951,16229868877878522115,15488303022695384051,17298292959800824081,2244753316191895318,1581712442019241488,6873602850078716897,12889607792152786161,7788624886155747094,6850923986360332769,1395856129446915604,4606033467646345470,9300356778499859451,10453295746418864865,1231384218113794449,2167288399834190140,1909263562209026271,10439137212207339801,18027644385988035836,2518126883358654370,18180929425265005631,1004917494165522701,2519868951660323273,7812793288890970671,17371440711113709249,4340377212426338589,10489183874670756833,17356633243525396721,17464817577868994039,18352836430787665877,1287920461283713317,16073735326517868998,17622306057679214097,13105991650141530950,5551765113602887865,16099255322787569419,13015273140812957457,5551582182496962240,16427370296204021003,10363412332774833307,11233088980744290094,17502112126037458495,16722561366737915831,11463619965548642193,8003493063774139894,10585729064598932223,17985557192081620617,5714235927738161561,814431481030299825,15125352108684415455,4583507707330613428,4552732677167643070,4603797839882222014,2200447294870869758,17913145550426406783,9159904376250871607,8061990793307220357,8571844507545315831,11465752411188425375,2161199466921555698,16281049906611625889,11609714824685687263,8049043518108864991,17586442255565617662,12784714498013376797,14330768753554910230,4329104791756201747,4681914983406179265,6778454817275216095,12577022247343036440,15476293243441649793,17564213832163653318,1287840369137934621,16216914655186782718,17671985899225615857,9838851551665941927,2157399942010163359,16776223032839385041,11465339877660419793,7857077007436083472,11499658051247779999,1644195525553102320,16722965305768249390,17374314650540928274,2301653831783235090,1290681612940087575,17382792516027150942,4329015877374640669,1290590260271638801,2204669901059070030,2263948942017401313,17454868846277830343,16260231319958721053,9405128452102662129,6877544319077355355,2159228704842866476,16821503570069970722,2440688359810998033,16073885122669174561,1563050465513828641,11094932219278066143,16796480178189439465,2]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 17 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w5,w40,w285]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 17) (nx := stop_x_9) (decHints stop_P 36 [18150577314317938284,5752495888116104196,17532272548511021457,4577715061353897828,41745837910937481]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1126076516964020108
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 7) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127322__k13

theorem PEqualNP.Outside.V_meta_127322__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1126076516964020108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1126076516964020108 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127322__k13.upper, PEqualNP.Outside.V_meta_127322__k13.lower⟩
