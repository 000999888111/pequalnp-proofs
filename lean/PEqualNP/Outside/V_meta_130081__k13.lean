import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130081__k13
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false
def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n
theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]
theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩
def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)
def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b
theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs
theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss
abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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
def suffEx : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => [(0, 0)]
  | (_, _, _, kw) :: ws => match suffEx ws with
    | [] => [(kw, 0)]
    | (so, sd) :: sfs => (Nat.lor kw so, Nat.lor sd (Nat.land kw so)) :: (so, sd) :: sfs
def hasTwoPair1 (only uw kw : Nat) : Bool :=
  let own := Nat.land only kw
  let yes := Nat.land own uw
  !(Nat.beq yes 0) && !(Nat.beq own yes)
def hasTwoPairWI (only : Nat) : List (Nat × Nat × Nat × Nat) → Bool
  | [] => false
  | (_, uw, _, kw) :: ws =>
    let own := Nat.land only kw
    let yes := Nat.land own uw
    if !(Nat.beq yes 0) && !(Nat.beq own yes) then true
    else hasTwoPairWI only ws
def fastAuto (u : Bool) (k rlen o oR dR o0 kz uz ua kaM ub kbM : Nat) (ja jb : Bool)
    (prefWI bsWI : List (Nat × Nat × Nat × Nat)) : Bool :=
  if !u || !(Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))) then false else
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  let d := bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
  let only := Nat.xor o d
  hasTwoPair1 only uz kz ||
  (ja && hasTwoPair1 only ua kaM) ||
  (jb && hasTwoPair1 only ub kbM) ||
  hasTwoPairWI only prefWI ||
  hasTwoPairWI only bsWI
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat))
    (a b z uz kz ua kaM ub kbM oR dR o0 o : Nat) (ka kb : Bool) (hs : List Nat) : Option (List Nat) :=
  if !(Nat.beq o allM) then some hs
  else if fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ka kb prefWI bsWI then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a ua kaM b ub kbM z uz kz oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k rlen then some hs else
  let o0 := Nat.lor oR kz
  if Nat.blt k (Nat.add rlen 1) then
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs
  else
    let oA := Nat.lor o0 kaM
    match (if Nat.blt k (Nat.add rlen 2) then some hs
      else chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM oR dR : Nat)
    (prefWs bsWs : List Nat) (prefWI bsWI : List (Nat × Nat × Nat × Nat)) (hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else
        let uz0 := Nat.land ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else
        let uz1 := Nat.lor ua ub
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else
        let uz2 := Nat.sub ua (Nat.land ua ub)
        chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z2 uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else
      let uz3 := Nat.sub ub (Nat.land ub ua)
      chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z3 uz3 (Nat.xor uz3 (Nat.sub vb (Nat.land vb va))) oR dR prefWs bsWs prefWI bsWI hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z0 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a ua kaM b ub kbM z1 0 (Nat.land (Nat.lor ua ub) (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefO, prefD, hs =>
    let sf := match sfs with | x :: _ => x | [] => (0, 0)
    let oR := Nat.lor prefO sf.1
    let dR := Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) ((b, ub, vb, kbM) :: prefWI) bs bsWs sfs (Nat.lor prefO kbM) (Nat.lor prefD (Nat.land prefO kbM)) hs'
  | _, _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat)) :
    List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat) → Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefO, prefD, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI as asWs sfs prefO prefD hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) ((a, ua, va, kaM) :: prefWI) as asWs sfs (Nat.lor prefO kaM) (Nat.lor prefD (Nat.land prefO kaM)) hs'
  | _, _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] [] winfo s (suffEx winfo) 0 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
def ExCov (u : Bool) (P Q : List Nat) (o d : Nat) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  (∀ x ∈ l, WInv u P Q x) ∧
  o < 2 ^ (P.length * Q.length) ∧
  d < 2 ^ (P.length * Q.length) ∧
  (∀ e < P.length * Q.length,
    (o.testBit e = false → ∀ x ∈ l, x.2.2.2.testBit e = false) ∧
    (o.testBit e = true → d.testBit e = false →
      ∀ x ∈ l, ∀ y ∈ l, x.2.2.2.testBit e = true → y.2.2.2.testBit e = true → x.1 = y.1))
theorem exCov_nil (u : Bool) (P Q : List Nat) : ExCov u P Q 0 0 [] :=
  ⟨fun _ h => (by cases h), Nat.two_pow_pos _, Nat.two_pow_pos _,
   fun _ _ => ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩⟩
theorem exCov_single {u P Q x} (hx : WInv u P Q x) : ExCov u P Q x.2.2.2 0 [x] := by
  refine ⟨fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, hx.2.2.1, Nat.two_pow_pos _, fun e _ => ⟨?_, ?_⟩⟩
  · intro ho y hy; rw [List.mem_singleton.mp hy]; exact ho
  · intro _ _ y hy z hz _ _; rw [List.mem_singleton.mp hy, List.mem_singleton.mp hz]
theorem exCov_merge {u P Q o1 d1 o2 d2 l1 l2}
    (h1 : ExCov u P Q o1 d1 l1) (h2 : ExCov u P Q o2 d2 l2) :
    ExCov u P Q (Nat.lor o1 o2) (Nat.lor (Nat.lor d1 d2) (Nat.land o1 o2)) (l1 ++ l2) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (h1.1 x) (h2.1 x),
    Nat.or_lt_two_pow h1.2.1 h2.2.1,
    Nat.or_lt_two_pow (Nat.or_lt_two_pow h1.2.2.1 h2.2.2.1) (Nat.and_lt_two_pow _ h2.2.1),
    fun e he => ⟨?_, ?_⟩⟩
  · intro ho x hx
    rw [tb_lor, Bool.or_eq_false_iff] at ho
    rcases List.mem_append.mp hx with hx | hx
    · exact (h1.2.2.2 e he).1 ho.1 x hx
    · exact (h2.2.2.2 e he).1 ho.2 x hx
  · intro ho hd x hx y hy hxb hyb
    rw [tb_lor, Bool.or_eq_true] at ho
    rw [tb_lor, tb_lor, tb_land, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hd
    obtain ⟨⟨hd1, hd2⟩, hdisj⟩ := hd
    rcases ho with ho1 | ho2
    · have ho2f : o2.testBit e = false := hdisj.resolve_left (by rw [ho1]; decide)
      have hx1 : x ∈ l1 := (List.mem_append.mp hx).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f x h).symm.trans hxb)
      have hy1 : y ∈ l1 := (List.mem_append.mp hy).resolve_right fun h => Bool.noConfusion (((h2.2.2.2 e he).1 ho2f y h).symm.trans hyb)
      exact (h1.2.2.2 e he).2 ho1 hd1 x hx1 y hy1 hxb hyb
    · have ho1f : o1.testBit e = false := hdisj.resolve_right (by rw [ho2]; decide)
      have hx2 : x ∈ l2 := (List.mem_append.mp hx).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f x h).symm.trans hxb)
      have hy2 : y ∈ l2 := (List.mem_append.mp hy).resolve_left fun h => Bool.noConfusion (((h1.2.2.2 e he).1 ho1f y h).symm.trans hyb)
      exact (h2.2.2.2 e he).2 ho2 hd2 x hx2 y hy2 hxb hyb
theorem exCov_snoc {u P Q o d l x} (hl : ExCov u P Q o d l) (hx : WInv u P Q x) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (l ++ [x]) := by
  have hm := exCov_merge hl (exCov_single hx)
  have hd0 : Nat.lor d 0 = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
  rwa [hd0] at hm
theorem exCov_cons {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor x.2.2.2 o) (Nat.lor d (Nat.land x.2.2.2 o)) (x :: l) := by
  have hm := exCov_merge (exCov_single hx) hl
  have hd0 : Nat.lor 0 d = d := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.false_or]
  rw [hd0, List.singleton_append] at hm; exact hm
theorem exCov_cons_comm {u P Q o d l x} (hx : WInv u P Q x) (hl : ExCov u P Q o d l) :
    ExCov u P Q (Nat.lor o x.2.2.2) (Nat.lor d (Nat.land o x.2.2.2)) (x :: l) := by
  have hm := exCov_cons hx hl
  rwa [show Nat.lor x.2.2.2 o = Nat.lor o x.2.2.2 from Nat.or_comm _ _,
       show Nat.land x.2.2.2 o = Nat.land o x.2.2.2 from Nat.and_comm _ _] at hm
theorem exCov_kmCov {u P Q o d l} (h : ExCov u P Q o d l) : KMaskCov u P Q o (l.map Prod.fst) := by
  refine ⟨h.2.1, fun i j hi hj w hw hm => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  have hlt : i * Q.length + j < P.length * Q.length := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  have h0 := (h.2.2.2 (i * Q.length + j) hlt).1 hm x hx
  have htb := ((h.1 x hx).2.2.2.2 i j hi hj).2.2
  rw [h0] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
  · cases h1 : x.1.testBit P[i] <;> cases h2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at htb; exact htb))
theorem suffEx_ne_nil : ∀ l : List (Nat × Nat × Nat × Nat), suffEx l ≠ []
  | [] => by decide
  | _ :: tl => by unfold suffEx; cases suffEx tl <;> exact List.cons_ne_nil _ _
theorem suffEx_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    ExCov u P Q ((suffEx ws).headD (0, 0)).1 ((suffEx ws).headD (0, 0)).2 ws
  | [], _ => exCov_nil u P Q
  | x :: xs, hxs => by
    have ih := suffEx_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := hxs x (List.mem_cons_self ..)
    unfold suffEx
    cases hs : suffEx xs with
    | nil => exact False.elim (suffEx_ne_nil xs hs)
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      exact exCov_cons hx ih
theorem exists_tb_of_ne_zero {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m 0 = false) :
    ∃ e < K, m.testBit e = true := by
  by_contra h
  have hm0 : m = 0 := Nat.eq_of_testBit_eq fun e => by
    rw [Nat.zero_testBit]
    by_cases he : e < K
    · cases hb : m.testBit e
      · rfl
      · exact False.elim (h ⟨e, he, hb⟩)
    · exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm0, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem exists_tb_of_and_ne {K own uw : Nat} (ho : own < 2 ^ K)
    (hne : Nat.beq own (Nat.land own uw) = false) :
    ∃ e < K, own.testBit e = true ∧ uw.testBit e = false := by
  by_contra h
  have heq : own = Nat.land own uw := Nat.eq_of_testBit_eq fun e => by
    rw [tb_land]
    by_cases he : e < K
    · cases hb : own.testBit e
      · rfl
      · cases hu : uw.testBit e
        · exact False.elim (h ⟨e, he, hb, hu⟩)
        · rfl
    · have h0 : own.testBit e = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h0, Bool.false_and]
  rw [← heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
theorem hasTwoPair1_sound {T k o d : Nat} {P Q ws : List Nat} {l : List (Nat × Nat × Nat × Nat)} {x : Nat × Nat × Nat × Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hex : ExCov true P Q o d l) (hx : x ∈ l)
    (hnd : (ws.map W).Nodup) (hlen : ws.length = k + 1)
    (hfin : ((l.map Prod.fst).map W).toFinset = (ws.map W).toFinset)
    (hit : hasTwoPair1 (Nat.xor o d) x.2.1 x.2.2.2 = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  unfold hasTwoPair1 at hit
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
  obtain ⟨hyes_ne, hown_ne⟩ := hit
  have hxinv := hex.1 x hx
  set K := P.length * Q.length
  set own := Nat.land (Nat.xor o d) x.2.2.2
  have hown_lt : own < 2 ^ K := Nat.and_lt_two_pow _ hxinv.2.2.1
  have hyes_lt : Nat.land own x.2.1 < 2 ^ K := Nat.and_lt_two_pow _ hxinv.1
  obtain ⟨e1, he1, hyes1⟩ := exists_tb_of_ne_zero hyes_lt hyes_ne
  rw [tb_land, Bool.and_eq_true] at hyes1
  obtain ⟨e2, he2, hown2, huw2⟩ := exists_tb_of_and_ne hown_lt hown_ne
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
  obtain ⟨sg, cover⟩ := signedTight run tight
  have forced : ∀ e, e < K → own.testBit e = true → sg (W x.1) = !(x.2.1.testBit e) := by
    intro e he hown
    have hown' := hown
    dsimp only [own] at hown'
    rw [tb_land, Bool.and_eq_true] at hown'
    obtain ⟨hxd, hkw⟩ := hown'
    have ho_t : o.testBit e = true := by
      cases ho0 : o.testBit e
      · exact False.elim (Bool.noConfusion (((hex.2.2.2 e he).1 ho0 x hx).symm.trans hkw))
      · rfl
    have hd_f : d.testBit e = false := by
      rw [tb_xor, ho_t] at hxd
      cases hd0 : d.testBit e
      · rfl
      · rw [hd0] at hxd; exact False.elim (Bool.noConfusion hxd)
    have hQpos : 0 < Q.length := by
      by_contra hq0
      have he0 : Q.length = 0 := by omega
      dsimp only [K] at he; rw [he0, Nat.mul_zero] at he; omega
    let i := e / Q.length
    let j := e % Q.length
    have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    have hj : j < Q.length := Nat.mod_lt e hQpos
    have eidx : i * Q.length + j = e := by rw [Nat.mul_comm]; exact Nat.div_add_mod e Q.length
    have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
    have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
    let p : Row := ⟨P[i], hpi.1⟩
    let n : Row := ⟨Q[j], hqj.1⟩
    obtain ⟨v, hv, cut⟩ := cover p n ((bit_W p T).trans hpi.2) ((bit_W n T).trans hqj.2)
    rw [← hfin, List.mem_toFinset, List.mem_map] at hv
    obtain ⟨w1, hw1, rfl⟩ := hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw1
    have hyinv := hex.1 y hy
    have hy_kw : y.2.2.2.testBit e = true := by
      rw [← eidx, (hyinv.2.2.2.2 i j hi hj).2.2]
      simp only [↓reduceIte]
      cases hs : sg (W y.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1, cut.2] <;> rfl
    have hyx : y.1 = x.1 := (hex.2.2.2 e he).2 ho_t hd_f y hy x hx hy_kw hkw
    rw [hyx] at cut
    have hxu : x.2.1.testBit e = x.1.testBit P[i] := by rw [← eidx]; exact (hxinv.2.2.2.2 i j hi hj).1
    rw [hxu]
    cases hs : sg (W x.1) <;> simp only [SignedPair, hs, ↓reduceIte, Bool.false_eq_true, bit_W, p, n] at cut <;> rw [cut.1] <;> rfl
  have f1 := forced e1 he1 hyes1.1
  have f2 := forced e2 he2 hown2
  rw [hyes1.2] at f1
  rw [huw2] at f2
  exact Bool.noConfusion (f1.symm.trans f2)
theorem hasTwoPairWI_mem {only : Nat} : ∀ {ws : List (Nat × Nat × Nat × Nat)},
    hasTwoPairWI only ws = true → ∃ x ∈ ws, hasTwoPair1 only x.2.1 x.2.2.2 = true
  | [], h => by cases h
  | x :: xs, h => by
    unfold hasTwoPairWI at h
    cases hc : !(Nat.beq (Nat.land (Nat.land only x.2.2.2) x.2.1) 0) && !(Nat.beq (Nat.land only x.2.2.2) (Nat.land (Nat.land only x.2.2.2) x.2.1))
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, hit⟩ := hasTwoPairWI_mem h
      exact ⟨y, List.mem_cons_of_mem _ hy, hit⟩
    · exact ⟨x, List.mem_cons_self .., hc⟩
def lazyD (oR dR o0 kz kaM kbM : Nat) (ja jb : Bool) : Nat :=
  let d0 := Nat.lor dR (Nat.land oR kz)
  let o1 := bif ja then Nat.lor o0 kaM else o0
  let d1 := bif ja then Nat.lor d0 (Nat.land o0 kaM) else d0
  bif jb then Nat.lor d1 (Nat.land o1 kbM) else d1
theorem fastAuto_sound {u : Bool} {R : List Nat} {t : Tabs} {T k rlen o oR dR o0 a b z uz kz ua kaM ub kbM : Nat} {ja jb : Bool}
    {prefWs bsWs : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t)
    (nd : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup)
    (rlen_eq : rlen = (prefWs ++ bsWs).length)
    (hex : u = true → ExCov true t.mts t.xts o (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfin : ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b z ja jb).toFinset)
    (hz_m : ∃ vz, (z, uz, vz, kz) ∈ kidWI)
    (ha_m : ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : ∀ x ∈ bsWI, x ∈ kidWI)
    (h : fastAuto u k rlen o oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI = true) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
  cases hu : u with
  | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at h; cases h
  | true =>
    subst hu
    simp only [fastAuto, Bool.not_true, Bool.false_or] at h
    cases hlen_b : Nat.beq k (Nat.add rlen (Nat.add (bl ja) (bl jb)))
    · simp only [hlen_b, Bool.not_false, ↓reduceIte] at h; cases h
    · simp only [hlen_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hkeq : k = (prefWs ++ bsWs).length + (bl ja + bl jb) := by
        have e := Nat.eq_of_beq_eq_true hlen_b; rw [← rlen_eq]; exact e
      have hkid_len : (kidRaw (prefWs ++ bsWs) a b z ja jb).length = k + 1 := by
        cases ja <;> cases jb <;>
          simp only [kidRaw, bl, Bool.cond_true, Bool.cond_false, List.length_cons] at hkeq ⊢ <;> omega
      have hfin' : ((kidWI.map Prod.fst).map W).toFinset = ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset := by
        rw [hfin, kidRaw_fin]
      rw [← kidRaw_fin]
      have run1 : ∀ x ∈ kidWI, hasTwoPair1 (Nat.xor o (lazyD oR dR o0 kz kaM kbM ja jb)) x.2.1 x.2.2.2 = true →
          Impossible true (W T) k ((kidRaw (prefWs ++ bsWs) a b z ja jb).map W).toFinset :=
        fun x hx hit => hasTwoPair1_sound ht.2.2.2.1 ht.2.2.2.2 (hex rfl) hx (kidRaw_nd nd) hkid_len hfin' hit
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((hz | ⟨hja, ha⟩) | ⟨hjb, hb⟩) | hp) | hs
      · obtain ⟨vz, hzm⟩ := hz_m; exact run1 _ hzm hz
      · obtain ⟨va, ham⟩ := ha_m hja; exact run1 _ ham ha
      · obtain ⟨vb, hbm⟩ := hb_m hjb; exact run1 _ hbm hb
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hp; exact run1 x (hp_m x hx) hit
      · obtain ⟨x, hx, hit⟩ := hasTwoPairWI_mem hs; exact run1 x (hs_m x hx) hit
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o uz kz ua kaM ub kbM oR dR o0 oM : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI kidWI : List (Nat × Nat × Nat × Nat)} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length)
    (hmc : KMaskCov u t.mts t.xts oM ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hex : u = true → ExCov true t.mts t.xts oM (lazyD oR dR o0 kz kaM kbM ja jb) kidWI)
    (hfinWI : u = true → ((kidWI.map Prod.fst).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hz_m : u = true → ∃ vz, (nb o a b, uz, vz, kz) ∈ kidWI)
    (ha_m : u = true → ja = true → ∃ va, (a, ua, va, kaM) ∈ kidWI)
    (hb_m : u = true → jb = true → ∃ vb, (b, ub, vb, kbM) ∈ kidWI)
    (hp_m : u = true → ∀ x ∈ prefWI, x ∈ kidWI)
    (hs_m : u = true → ∀ x ∈ bsWI, x ∈ kidWI)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs prefWI bsWI a b (nb o a b) uz kz ua kaM ub kbM oR dR o0 oM ja jb hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.beq oM (2 ^ (t.mts.length * t.xts.length) - 1)
  · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hc hmc.2
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : fastAuto u k (s.length - 2) oM oR dR o0 kz uz ua kaM ub kbM ja jb prefWI bsWI with
    | true =>
      cases hu : u with
      | false => simp only [fastAuto, hu, Bool.not_false, Bool.true_or, ↓reduceIte] at hauto; cases hauto
      | true =>
        subst hu
        exact fastAuto_sound ht nk rlen_eq hex (hfinWI rfl) (hz_m rfl) (ha_m rfl) (hb_m rfl) (hp_m rfl) (hs_m rfl) hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM o uz kz oR dR : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs' : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_w : WInv u t.mts t.xts (a, ua, va, kaM)) (hb_w : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hfresh : W (nb o a b) ∉ s.map W)
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hwz : u = true → ∃ vz, WInv true t.mts t.xts (nb o a b, uz, vz, kz))
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      a ua kaM b ub kbM (nb o a b) uz kz oR dR prefWs bsWs prefWI bsWI hs = some hs') :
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
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_w.2.2.2.1
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_w.2.2.2.1 hb_w.2.2.2.1 | exact Nat.xor_lt_two_pow ha_w.2.2.2.1 la | exact Nat.xor_lt_two_pow hb_w.2.2.2.1 la
    · exact ha_w.2.2.2.1
    · exact hb_w.2.2.2.1
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  have hkR : KMaskCov u t.mts t.xts oR (prefWs ++ bsWs) := by
    have h := exCov_kmCov hexR; rwa [List.map_append, ← hpWs, ← hbWs] at h
  have hka := kmCov_single ha_w
  have hkb := kmCov_single hb_w
  have hfstR : (prefWI ++ bsWI).map Prod.fst = prefWs ++ bsWs := by rw [List.map_append, hpWs, hbWs]
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  have mkFin : ∀ (ex : List (Nat × Nat × Nat × Nat)),
      (((prefWI ++ bsWI) ++ ex).map Prod.fst).map W = ((prefWs ++ bsWs) ++ ex.map Prod.fst).map W := by
    intro ex; rw [List.map_append, hfstR]
  have hblt0 : Nat.blt k (s.length - 2) = false := by
    rw [rlen_eq]; cases h0 : Nat.blt k (prefWs ++ bsWs).length
    · rfl
    · rw [Nat.blt_eq] at h0; omega
  unfold chkOpKill at hchk
  simp only [hblt0, Bool.false_eq_true, ↓reduceIte] at hchk
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set o0 := Nat.lor oR kz
  have doFF : ∀ {hs0 hs1 : List Nat}, ja = false → jb = false →
      chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 o0 false false hs0 = some hs1 →
      Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b z ja jb).toFinset := by
    intro hs0 hs1 hja hjb hbr; subst hja hjb
    cases hu : u
    · subst hu
      exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
        (fun hh => Bool.noConfusion hh) hbr
    · subst hu
      obtain ⟨vz, hvz⟩ := hwz rfl
      let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
      exact chkBr_ok (kidWI := (prefWI ++ bsWI) ++ [zWI]) ht hn opk nk sub rlen_eq
        (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => exCov_snoc hexR hvz)
        (fun _ => by rw [mkFin [zWI]]; exact kidW_append_fin (prefWs ++ bsWs) a b z false false)
        (fun _ => ⟨vz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
        (fun _ hh => Bool.noConfusion hh) (fun _ hh => Bool.noConfusion hh)
        (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ hx))
        (fun _ x hx => List.mem_append_left _ (List.mem_append_right _ hx)) hbr
  cases hblt1 : Nat.blt k (Nat.add (s.length - 2) 1)
  · simp only [hblt1, Bool.false_eq_true, ↓reduceIte] at hchk
    set oA := Nat.lor o0 kaM
    cases h1 : (if Nat.blt k (Nat.add (s.length - 2) 2) = true then some hs
        else chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor oA kbM) true true hs) with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 oA true false hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs prefWI bsWI a b z uz kz ua kaM ub kbM oR dR o0 (Nat.lor o0 kbM) false true hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact doFF rfl rfl hchk
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h3
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) hb_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [bWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z false true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h3
          · cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h2
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              exact chkBr_ok (kidWI := ((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => exCov_snoc (exCov_snoc hexR hvz) ha_w)
                (fun _ => by rw [List.append_assoc, mkFin ([zWI] ++ [aWI])]; exact kidW_append_fin (prefWs ++ bsWs) a b z true false)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨va, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ hh => Bool.noConfusion hh)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))) h2
          · have hblt2 : Nat.blt k (Nat.add (s.length - 2) 2) = false := by
              rw [rlen_eq]; simp only [bl, Bool.cond_true] at hfit
              cases h2b : Nat.blt k (Nat.add (prefWs ++ bsWs).length 2)
              · rfl
              · rw [Nat.blt_eq] at h2b; change k < (prefWs ++ bsWs).length + 2 at h2b; omega
            simp only [hblt2, Bool.false_eq_true, ↓reduceIte] at h1
            cases hu : u
            · subst hu
              exact chkBr_ok (kidWI := []) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh) (fun hh => Bool.noConfusion hh)
                (fun hh => Bool.noConfusion hh) h1
            · subst hu
              obtain ⟨vz, hvz⟩ := hwz rfl
              let zWI : Nat × Nat × Nat × Nat := (z, uz, vz, kz)
              let aWI : Nat × Nat × Nat × Nat := (a, ua, va, kaM)
              let bWI : Nat × Nat × Nat × Nat := (b, ub, vb, kbM)
              exact chkBr_ok (kidWI := (((prefWI ++ bsWI) ++ [zWI]) ++ [aWI]) ++ [bWI]) ht hn opk nk sub rlen_eq
                (by have h := kmCov_lor (kmCov_lor (kmCov_lor hkR hkz) hka) hkb; rwa [List.append_assoc, List.append_assoc] at h)
                (kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => exCov_snoc (exCov_snoc (exCov_snoc hexR hvz) ha_w) hb_w)
                (fun _ => by rw [List.append_assoc, List.append_assoc, mkFin ([zWI] ++ ([aWI] ++ [bWI]))]; exact kidW_append_fin (prefWs ++ bsWs) a b z true true)
                (fun _ => ⟨vz, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩)
                (fun _ _ => ⟨va, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩)
                (fun _ _ => ⟨vb, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))))
                (fun _ x hx => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))) h1
  · simp only [hblt1, ↓reduceIte] at hchk
    rw [Nat.blt_eq, rlen_eq] at hblt1
    change k < (prefWs ++ bsWs).length + 1 at hblt1
    cases ja <;> cases jb
    · exact doFF rfl rfl hchk
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_false, Bool.cond_true] at hfit; omega
    · simp only [bl, Bool.cond_true] at hfit; omega
theorem wInv_true_mk {P Q : List Nat} {z uz vz : Nat}
    (hz_lt : z < 2 ^ 64)
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    WInv true P Q (z, uz, vz, Nat.xor uz vz) := by
  refine ⟨hu_lt, hv_lt, Nat.xor_lt_two_pow hu_lt hv_lt, hz_lt, fun i j hi hj => ?_⟩
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  refine ⟨eu, by simp only [↓reduceIte]; exact ev, by simp only [↓reduceIte, tb_xor, eu, ev]⟩
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM oR dR o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat} {prefWI bsWI : List (Nat × Nat × Nat × Nat)}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hpWs : prefWs = prefWI.map Prod.fst) (hbWs : bsWs = bsWI.map Prod.fst)
    (hexR : ExCov u t.mts t.xts oR dR (prefWI ++ bsWI))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM oR dR prefWs bsWs prefWI bsWI hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 uz kz hkz hwz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha hb hfresh hpWs hbWs hexR (uz := uz) (kz := kz) hkz hwz (hs := hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a ua kaM b ub kbM (Nat.land a b) 0 (Nat.land (Nat.land ua ub) (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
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
          exact chk1 hs hs1 0 _ hkz (fun hh => Bool.noConfusion hh) hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out 0 _ hkz (fun hh => Bool.noConfusion hh) hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else
          let uz0 := Nat.land ua ub
          chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a ua kaM b ub kbM (Nat.land a b) uz0 (Nat.xor uz0 (Nat.land va vb)) oR dR prefWs bsWs prefWI bsWI hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else
            let uz1 := Nat.lor ua ub
            chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
              a ua kaM b ub kbM (Nat.lor a b) uz1 (Nat.xor uz1 (Nat.lor va vb)) oR dR prefWs bsWs prefWI bsWI hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else
              let uz2 := Nat.sub ua (Nat.land ua ub)
              chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
                t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
                a ua kaM b ub kbM (Nat.xor a (Nat.land a b)) uz2 (Nat.xor uz2 (Nat.sub va (Nat.land va vb))) oR dR prefWs bsWs prefWI bsWI hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.land ua ub).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.mts[i] ∧
                (Nat.land va vb).testBit (i * t.xts.length + j) = (nb 0 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_land, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) hbit
            exact chk1 hs hs1 (Nat.land ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.land va vb, hw⟩) hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.lor ua ub).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.mts[i] ∧
                (Nat.lor va vb).testBit (i * t.xts.length + j) = (nb 1 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [tb_lor, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩
            have hw := wInv_true_mk (Nat.or_lt_two_pow ha.2.2.2.1 hb.2.2.2.1) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) hbit
            exact chk1 hs1 hs2 (Nat.lor ua ub) _ (kmCov_single hw) (fun _ => ⟨Nat.lor va vb, hw⟩) hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ua (Nat.land ua ub)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.mts[i] ∧
                (Nat.sub va (Nat.land va vb)).testBit (i * t.xts.length + j) = (nb 2 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow ha.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) hbit
            exact chk1 hs2 hs3 (Nat.sub ua (Nat.land ua ub)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub va (Nat.land va vb), hw⟩) hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hbit : ∀ i j (_hi : i < t.mts.length) (_hj : j < t.xts.length),
                (Nat.sub ub (Nat.land ub ua)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.mts[i] ∧
                (Nat.sub vb (Nat.land vb va)).testBit (i * t.xts.length + j) = (nb 3 a b).testBit t.xts[j] := fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩
            have hw := wInv_true_mk (Nat.xor_lt_two_pow hb.2.2.2.1 (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.2.2.1)) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) hbit
            exact chk1 hs3 hs_out (Nat.sub ub (Nat.land ub ua)) _ (kmCov_single hw) (fun _ => ⟨Nat.sub vb (Nat.land vb va), hw⟩) hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
      ExCov u P Q oR dR (pWI ++ bWI) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffEx_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ExCov u P Q sf.1 sf.2 tl := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hexR := exCov_merge hexP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
            (Nat.lor prefO sf.1) (Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1)) prefWs tlWs prefWI tl hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, prefWI, tl, Nat.lor prefO sf.1, Nat.lor (Nat.lor prefD sf.2) (Nat.land prefO sf.1), hs, hs1, ?_, hpWs, htlWs, hexR, hpk_eq⟩
            rw [htlWs, List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ :=
              ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo'' w hw
            refine ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefWI : List (Nat × Nat × Nat × Nat))
    (prefO prefD : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst → prefWs = prefWI.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → ExCov u P Q prefO prefD prefWI →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs prefWI ws wsWs (suffEx ws) prefO prefD hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (pWI bWI : List (Nat × Nat × Nat × Nat)) (oR dR : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        pW = pWI.map Prod.fst ∧ bW = bWI.map Prod.fst ∧
        ExCov u P Q oR dR (pWI ++ bWI) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 oR dR pW bW pWI bWI hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefWI prefO prefD hs hs_out hwsWs hpWs hws hexP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffEx tl with
      | nil => exact False.elim (suffEx_ne_nil tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffEx (hd :: tl) = (Nat.lor hd.2.2.2 sf.1, Nat.lor sf.2 (Nat.land hd.2.2.2 sf.1)) :: sf :: sfs := by
          unfold suffEx; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (sf :: sfs) prefO prefD hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs prefWI tl tlWs (suffEx tl) prefO prefD hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk y hy'
            refine Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ := goBK_ok tl tlWs prefWs prefWI prefO prefD hs hs1 htlWs hpWs htl hexP hbk x hx'
            refine Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hp1, hb1, hex', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hexP' := exCov_cons_comm hhd hexP
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) (hd :: prefWI) tl tlWs (suffEx tl)
                (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (hd :: prefWI) (Nat.lor prefO hd.2.2.2) (Nat.lor prefD (Nat.land prefO hd.2.2.2)) hs1 hs_out htlWs (by rw [List.map_cons, hpWs]) htl hexP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp', hp1, hb1, hex', hpk'⟩
            · exact Or.inl ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
            · exact Or.inr ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hp'.trans hm, hp1, hb1, hex', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] [] winfo s (suffEx winfo) 0 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] [] 0 0 hs hs_out hfst.symm rfl hwinfo (exCov_nil u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        pW = pWI.map Prod.fst → bW = bWI.map Prod.fst →
        ExCov u t.mts t.xts oR dR (pWI ++ bWI) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 oR dR pW bW pWI bWI hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW pWI bWI oR dR hs' hs_r o ja jb hp1 hp2 hperm hp1w hb1w hexR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hp1w hb1w hexR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩ | ⟨pW, bW, pWI, bWI, oR, dR, hs', hs_r, hperm, hp1w, hb1w, hexR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hp1w hb1w hexR hpk hd (W_nb d a c) fits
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
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hp1w hb1w hexR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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
def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)
def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))
def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))
def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩
theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e
theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav
theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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
def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2
end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)

def wBank : List (List Nat) := [[0xf000f000f000f000,0x5500550055005500,0xffffffffffff0000,0xc0c0c0c0c0c0c0c0,0xa0a0a0a0a0a0a0a0,0xcc00cc00cc00cc00,0x8888888888888888,0xffff0000,0xffffffffcccccccc,0xaa00aa00aa00aa00,0x5050505050505050,0xccc0ccc0ccc0ccc,0x88cc88cc88cc88cc,0xf000f000f000f0,0xa0a0a0a0a0a0a0a,0xc000c000c000c000],[0xfaaafaaafaaafaaa,0xa0f0a0f0a0f0a0f0,0x2a2a2a2a2a2a2a2a,0x5000500050005000,0xcccccccc,0xfafafafafafafafa,0x4444444444444444,0xd0d0d0d0d0d0d0d0,0xf500f500f500f500,0xf000f000f000f00,0xddccddccddccddcc,0x2222222222222222,0xaaa0aaa0aaa0aaa,0xa000a000a000a000,0xc0c0c0c0c0c0c0c,0x8080808080808080],[0x5f005f005f005f00,0xfa00fa00fa00fa00,0x50f050f050f050f0,0xaaaaaaaa,0xc8c8c8c8c8c8c8c8,0xdd00dd00dd00dd00,0xf0f00000f0f00000,0xf300f300f300f300,0x3030303030303030,0xeeeeeeeeeeeeeeee,0xdddd0000dddd0000,0x3333000033330000,0x30f030f030f030f0,0x5f5f00005f5f0000,0xf0f0f0f0,0x3300330033003300],[0x7070707070707070,0x3f003f003f003f00,0x8800880088008800,0x4c4c4c4c4c4c4c4c,0xffffffffaaaaaaaa,0xd500d500d500d500,0xfcccfcccfcccfccc,0xaaaa0000aaaa0000,0x8ccc8ccc8ccc8ccc,0xeaeaeaeaeaeaeaea,0xc0f0c0f0c0f0c0f0,0xc0ccc0ccc0ccc0cc,0x7700770077007700,0xd000d000d000d000,0x8a8a8a8a8a8a8a8a,0xffffa0a0ffffa0a0],[0x8c8c8c8c8c8c8c8c,0xff000000ff000000,0xc4c4c4c4c4c4c4c4,0xcc00cc00cc00cc,0x2aaa2aaa2aaa2aaa,0xf0f0f0f0c0c0c0c0,0x44cc44cc44cc44cc,0xb0b0b0b0b0b0b0b0,0x5555000055550000,0xfaaafaaafaaa0000,0xffffffff88888888,0xffffffffc0c0c0c0,0x5050f0f05050f0f0,0xaaaaaaaa88888888,0xa2a2a2a2a2a2a2a2,0x3000300030003000],[0xffffffff44444444,0x5a5a5a5a5a5a5a5a,0x5fff00005fff0000,0xf000ff00f000ff00,0xfafafafa,0xaaaaaaaa0a0a0a0a,0xf0f0f0f050505050,0xff000000ff0000,0xf0f00000f0f0000,0x3333333300000000,0x5f5f5f5f5f5f0000,0x5f0f00005f0f0000,0x8cc08cc08cc08cc,0x80c080c080c080c0,0xfc00fc00fc00fc00,0xdcccdcccdcccdccc],[0x4040404040404040,0xf0f0f0f0a0a0a0a0,0xfffffffff000f000,0xc0ccccc0c0ccccc,0x70f070f070f070f0,0xfafafafafafa0000,0xffffffff80808080,0xbb00bb00bb00bb00,0xaaaaaaaafafafafa,0xfffffffff0f0f0f0,0xfcfcfcfcfcfcfcfc,0xfff00000fff0000,0xcccc0000cccc0000,0x3fff3fff0ccc0ccc,0x5f0f5f0f5f0f0000,0x3aaa3aaa3aaa3aaa],[0xd0c0d0c0d0c0d0c0,0xcf00cf00cf00cf00,0x88888888c8c8c8c8,0xaaaaaaaaa0a0a0a0,0x4400440044004400,0xbabababababababa,0x5555555544444444,0xc0c0f0f0c0c0f0f0,0xaf00af00af00af00,0xf5f0f5f0f5f0f5f0,0xcfcccfcccfcccfcc,0xf0f00000f0f0,0xff000000ff00,0x7f007f007f007f00,0x6666666666666666,0xd5c0d5c0d5c0d5c0],[0xf2f2f2f2f2f2f2f2,0xf222f222f222f222,0xffffffff55005500,0xfcfc0000fcfc0000,0xfff0fff0ccc0ccc,0x5ccc5ccc5ccc5ccc,0xfaaa0000faaa0000,0x88888888,0xe0e0e0e0e0e0e0e0,0xc0c0c0c0,0xaeaeaeaeaeaeaeae,0x8888aaaa8888aaaa,0xa222a222a222a222,0x4f444f444f444f44,0xaa00aa00aa00aa,0x8000800080008000],[0x8888cccc8888cccc,0xaaaaeeeeaaaaeeee,0xaa00ff00aa00ff00,0xffffffffddcc0000,0xfaaa0000faaa,0xffffffff5f5f0000,0x2a0a2a0a2a0a2a0a,0xddcc0000ddcc0000,0xdf00df00df00df00,0xffffa0f0ffffa0f0,0x5dcc5dcc5dcc5dcc,0xfccc0000fccc0000,0x5aaa5aaa5aaa5aaa,0xffffa000ffffa000,0x5555555550005000,0xf8f8f8f8f8f8f8f8],[0xcccccccc44444444,0x2020202020202020,0xffffffffa0a0a0a0,0xa0a0a0a0,0xc800c800c800c800,0xffffffff50505050,0xfaf0faf0faf0faf0,0x5500ff005500ff00,0xa0aaaaa0a0aaaaa,0x22aa22aa22aa22aa,0xcc00ff00cc00ff00,0xa0a0f0f0a0a0f0f0,0xcccccccc88888888,0xeaaaeaaaeaaaeaaa,0xcccccccc0c0c0c0c,0xbbbbaaaabbbbaaaa],[0xc888c888c888c888,0xaeeeaeeeaeeeaeee,0xafaaafaaafaaafaa,0xa0aaa0aaa0aaa0aa,0xce0ace0ace0ace0a,0xa8a0a8a0a8a0a8a0,0xfcf0fcf0fcf0fcf0,0xeaeeeaeeeaeeeaee,0xf4f4f4f4f4f4f4f4,0xaaa0aa00aaa0aa00,0xfff0ff00fff0ff00,0xf0000000f00000,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xcccc0000cccc,0xaa0aaa0aaa0aaa0a],[0x7333733350005000,0x7f7f7f7f7f7f0000,0x3afa3afa3afa3afa,0x2afa2afa2afa2afa,0x7f7f00007f7f0000,0x7f7f7f7f00000000,0x80f080f080f080f0,0x7272727272727272,0xd8d8d8d8d8d8d8d8,0x7777777744444444,0x22f222f222f222f2,0xb0f0b0f0b0f0b0f0,0x40f040f040f040f0,0x5fff5fff5fff0000,0x3a3a3a3a3a3a3a3a,0xffffffffc8c8c8c8],[0xfafafafac8c8c8c8,0xdcdc0000dcdc0000,0xdcc0dcc0dcc0dcc,0xf800f800f800f800,0xf700f700f700f700,0xffffffff88cc88cc,0x20f020f020f020f0,0x5d0c5d0c5d0c5d0c,0x8a0a8a0a8a0a8a0a,0xaaffaaff88cc88cc,0x5100510051005100,0x3f3f3f3f0c0c0c0c,0xeafaeafaeafaeafa,0x3ccc3ccc3ccc3ccc,0x5d005d005d005d00,0xcccccccc00000000],[0xffffffff0ccc0ccc,0x808080808080808,0x7000700070007000,0xf888f888f888f888,0x888088808880888,0x5555555550505050,0xccccccccc0c0c0c0,0xe000e000e000e000,0xee00ee00ee00ee00,0xeee0eee0eee0eee,0xd000d000d000d0,0x2f002f002f002f00,0xb000b000b000b000,0x44444444,0xf444f444f444f444,0xecececececececec],[0x4ccc4ccc4ccc4ccc,0x80cc80cc80cc80cc,0x3232323232323232,0xfafa0000fafa0000,0x3700370037003700,0x4cc04cc04cc04cc,0xc400c400c400c400,0xdcdcdcdcdcdcdcdc,0x50505050,0xeecceecceecceecc,0x2200220022002200,0xa000a000a000a00,0xa800a800a800a800,0xa200a200a200a200,0xfafaaaaafafaaaaa,0xa000aa00a000aa00],[0xaaff0000aaff0000,0x7030703070307030,0x5000f0005000f000,0xffffffffaaaa0000,0xfaaaf000faaaf000,0xa000f000a000f000,0xffffffff55550000,0xf555f000f555f000,0xfff0fff0aaa0aaa,0xf000f000faaafaaa,0x8aa08aa08aa08aa,0xffffffff0c0c0c0c,0xeeaaeeaaeeaaeeaa,0xbbaabbaabbaabbaa,0x88aa88aa88aa88aa,0xc000f000c000f000],[0xf333f000f333f000,0xc444c444c444c444,0x8aaa8aaa8aaa8aaa,0xf0000000f0000000,0xaaa0a0a0aaa0a0a,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0xfff00000fff00000,0xf0ff0000f0ff0000,0xcc00cccccc00cccc,0xf000f0f0f000f0f0,0xff0f0000ff0f0000,0xf0f0f000f0f0f000,0xf0f000f0f0f000f0,0xff003300ff003300,0xaa22aa22aa22aa22],[0xf030f030f030f030,0xf050f050f050f050,0x4444cccc4444cccc,0xaaaa2222aaaa2222,0xffffaaaaffffaaaa,0xaaaa0000aaaa,0x7f3f7f3f00000000,0x2232223222322232,0x88888888aaaaaaaa,0x7878787878787878,0x7a7a7a7a7a7a7a7a,0xd800d800d800d800,0x80d080d080d080d0,0xf722f722f722f722,0xffffffff04440444,0x6c6c6c6c6c6c6c6c],[0x5a5a00005a5a0000,0x5a5a00005a5a,0xfecc0000fecc0000,0xfdcc0000fdcc0000,0x66cc66cc66cc66cc,0x5af05af05af05af0,0xffffffff80c080c0,0xf8fc0000f8fc0000,0x6a6a6a6a6a6a6a6a,0x3a2a3a2a3a2a3a2a,0x5d5d5d5d5d5d0000,0xd500f500d500f500,0xc0d0c0d0c0d0c0d0,0xfffffffffaaa0000,0x50d050d050d050d0,0x888888888ccc8ccc],[0x8ccc88cc8ccc88cc,0xffff8080ffff8080,0x8f008f008f008f00,0xf0f0f0f080808080,0xf0f0f0f070707070,0xb8b8b8b8b8b8b8b8,0x8f888f888f888f88,0x8088808880888088,0x8888888880808080,0x7777777770707070,0x88888888f8f8f8f8,0x8888888808080808,0x4e4e4e4e4e4e4e4e,0xe4e4e4e4e4e4e4e4,0x1f001f001f001f00,0xe0eee0eee0eee0ee],[0xd000d000d000d00,0xe2e2e2e2e2e2e2e2,0x2f222f222f222f22,0xbf00bf00bf00bf00,0xf400f400f400f400,0x4f004f004f004f00,0xf0f0f0f040404040,0xf0f0f0f0b0b0b0b0,0x4000400040004000,0x444044404440444,0xbbbbbbbbb0b0b0b0,0x44444444f4f4f4f4,0xdfdf0000dfdf0000,0x4c004c004c004c00,0xb300b300b300b300,0xdfccdfccdfccdfcc],[0xffffa0a0,0x5f5f0000,0xffff00005f5f0000,0xb3a0b3a0b3a0b3a0,0x80a080a080a080a0,0xb3b3a0a0b3b3a0a0,0x8080a0a08080a0a0,0xa0a0a0a080808080,0x5f5f5f5f4c4c4c4c,0xa0a0a0a0ffffa0a0,0x3737000037370000,0xc8c8c8c8,0xc8fac8fac8fac8fa,0xc8c8fafac8c8fafa,0xfeccfeccfeccfecc,0x3200320032003200],[0xfa000000fa000000,0x5ff000005ff0000,0xfffffffffa00fa00,0xfffffffffafa0000,0xfafa0000,0xfafa,0x3b003b003b003b00,0xfdccfdccfdccfdcc,0x3100310031003100,0xf5000000f5000000,0xaff00000aff0000,0xfffffffff500f500,0x3b0a3b0a3b0a3b0a,0x3b3b0a0a3b3b0a0a,0xf5f5f5f5c4c4c4c4,0xdc00dc00dc00dc00],[0x8c008c008c008c00,0x7300730073007300,0x40cc40cc40cc40cc,0x5c5c5c5c5c5c5c5c,0x7350735073507350,0x7373505073735050,0xafafafaf8c8c8c8c,0xf2f0f2f0f2f0f2f0,0xd0f0d0f0d0f0d0f0,0xddff0000ddff0000,0x40c040c040c040c0,0xb030b030b030b030,0x8c0c8c0c8c0c8c0c,0xeac0eac0eac0eac0,0x2a002a002a002a00,0x54fc54fc54fc54fc],[0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0x8a008a008a008a00,0xbb33aa00bb33aa00,0x8800aa008800aa00,0x55ff55ff44cc44cc,0xaf0faa00af0faa00,0x55ff55ff50f050f0,0xaa00aa00faf0faf0,0xddcc0000ddcc,0xf8fcf8fcf8fcf8fc,0x80c080c080c080c,0x7733000077330000,0x88cc88cc,0xc4c0c4c0c4c0c4c0,0x2030203020302030],[0x4c0c4c0c4c0c4c0c,0xa8fca8fca8fca8fc,0x7530753075307530,0x7733550077335500,0x5f0f55005f0f5500,0xaaffaaffa0f0a0f0,0x55005500f5f0f5f0,0xaf000f00af000f00,0xf0f0f0f0a0a00000,0xafaa0f00afaa0f00,0x5f000f005f000f00,0xf0f0f0f050500000,0x5f550f005f550f00,0xc0c0c0c080808080,0x3f3f3f3f2a2a2a2a,0xf3f3f3f3a2a2a2a2],[0xfffffffffaaafaaa,0xf0fff0ffa0aaa0aa,0xc0c0c0c4c4c4c4c,0xfffff0f0ffffa0a0,0xf0f00005f5f0000,0xf000f000f500f500,0xc0c0c0c040404040,0xc0c0c0c0c8c8c8c8,0xf000f000fa00fa00,0xc0c0c0c8c8c8c8c,0xc0c0c0c0eaeaeaea,0xc0c0c0caeaeaeae,0xaaa0aaa,0xf000f00afaaafaa,0xea00ea00ea00ea00,0xff2aff2aff2aff2a],[0x80aa80aa80aa80aa,0xaaaaaaaa80808080,0xaaaaaaaa2a2a2a2a,0x5700570057005700,0xab00ab00ab00ab00,0x5400540054005400,0xae00ae00ae00ae00,0xffffa2a2ffffa2a2,0x5d5d00005d5d0000,0xfbaafbaafbaafbaa,0xfffffffff300f300,0xaaaaaaaa08080808,0xba00ba00ba00ba00,0x7500750075007500,0xe0a0e0a0e0a0e0a0,0xd050d050d050d050],[0xa2aaa2aaa2aaa2aa,0xb0a0b0a0b0a0b0a0,0x7050705070507050,0xb0b0a0a0b0b0a0a0,0xbb00aa00bb00aa00,0x7070505070705050,0x7700550077005500,0x2a2a0a0a2a2a0a0a,0x3f000f003f000f00,0x3f330f003f330f00,0x5050505070707070,0xa0a0a0a0b0b0b0b0,0xf0fff0ffc0ccc0cc,0xa0a0a0a2a2a2a2a,0xccc0ccc,0x3222322232223222],[0xfaaafaaa,0xffffffff0aaa0aaa,0xa888a888a888a888,0x5444544454445444,0xbaaabaaabaaabaaa,0xfaaaaaaafaaaaaaa,0xaaaaaaa0aaaaaaa,0xafffaaaaafffaaaa,0xa000aaaaa000aaaa,0xffffffff0fff0000,0xaaaaaaaaa000a000,0xccccccccc000c000,0x8c888c888c888c88,0x4c444c444c444c44,0x2a222a222a222a22,0xfa00aa00fa00aa00],[0xf5005500f5005500,0xaaaaaaaaa0a00000,0xaf00aa00af00aa00,0x5f0055005f005500,0x5000550050005500,0xaaaaaaaa0a0a0000,0x444444444c4c4c4c,0xffffaaaaffffa0a0,0x555500005f5f0000,0x888888888c8c8c8c,0xaa00aa00fa00fa00,0x44444444c4c4c4c4,0xa0a00000a0a00000,0xffffffff0a0a0a0a,0xafaf0000afaf0000,0xaa000000aa000000],[0x55ff000055ff0000,0xffffffffaa00aa00,0xf0f0f0f0a0a0a0a,0xf0f0f0f0fafafafa,0xa8a8a8a8a8a8a8a8,0x5454545454545454,0xc000c000c000c00,0xf00ff000f00ff00,0xfffffffff0f00000,0xafafaaaaafafaaaa,0xa0a0aaaaa0a0aaaa,0xffffffff0f0f0000]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[(n0_T,[])],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 1 3 2 2 4 (mkRep 2 2) (2^(2*2)-1) n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := Packed.states n0_I wBank 10 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x1a1a1a1a1a1a1a1a
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[(n1_T,[])],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,8,0x10]
def n1_QM : List Nat := [1,4,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := Packed.states n1_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x2828282828282828
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[(n2_T,[])],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [8,0x20]
def n2_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 1 63 2 6 64 (mkRep 6 2) (2^(2*6)-1) n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := Packed.states n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[(n3_T,[])],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 1 31 3 5 32 (mkRep 5 3) (2^(3*5)-1) n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := Packed.states n3_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[(n5_T,[])],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := Packed.states n5_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
def n5_d3 : List (List Nat) := n5_d3_0
theorem n5_l3 : LevelN true n5_T 3 n5_d3 := n5_l3_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 4 := lowSearch n5_B n5_l3 (by decide +kernel)

def n6_T : Nat := 0x6a6a6a6a6a6a6a6a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n6_B n0_B n0_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[(n6_T,[])],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40]
def n6_QM : List Nat := [1,4,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 2 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := Packed.states n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 1 [0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x6e6e6e6e6e6e6e6e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[(n7_T,[])],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x20,0x40]
def n7_QM : List Nat := [1,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 1 7 5 3 8 (mkRep 3 5) (2^(5*3)-1) n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := Packed.states n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n10_T : Nat := 0x8e8e8e8e8e8e8e8e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[(n10_T,[])],[[],[0]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x80]
def n10_QM : List Nat := [1,0x10,0x20,0x40]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 1 15 4 4 16 (mkRep 4 4) (2^(4*4)-1) n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n10_d3_0 := Packed.states n10_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n13_T : Nat := 0xbebebebebebebebe
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[(n13_T,[])],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n13_QM : List Nat := [1,0x40]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 1 3 6 2 4 (mkRep 2 6) (2^(6*2)-1) n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n13_d3_0 := Packed.states n13_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 := lowSearch n13_B n13_l3 (by decide +kernel)

def n15_T : Nat := 0x288028802880288
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[(n15_T,[])],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,0x80,0x200]
def n15_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 1 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := Packed.states n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 0 []) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n17_T : Nat := 0x8a008a008a008a0
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[(n17_T,[])],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [0x20,0x80,0x800]
def n17_QM : List Nat := [1,2,4,8,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 1 8191 3 13 8192 (mkRep 13 3) (2^(3*13)-1) n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := Packed.states n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 := lowSearch n17_B n17_l4 (by decide +kernel)

def n24_T : Nat := 0xaee0aee0aee0aee
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[(n24_T,[])],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800]
def n24_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d3_0 := Packed.states n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 := lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xee00ee00ee00ee0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n25_B n2_B n2_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[(n25_T,[])],[[],[0],[0,2],[2]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x20,0x40,0x80,0x200,0x400,0x800]
def n25_QM : List Nat := [1,2,4,8,0x10,0x100,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 2 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := Packed.states n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 1 [0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n31_T : Nat := 0x28ac28ac28ac28ac
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xcccccccccccccccc,4,[2,3,0],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xaa00aa00aa00aa00,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 2) n31_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 1) n31_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 9) n31_B n0_B n0_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[(n31_T,[])],[[]],[2,3,5,7,11,13],[0,1,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [4,8,0x20,0x80,0x800,0x2000]
def n31_QM : List Nat := [1,2,0x10,0x40,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 3 4 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0,2,5,4,7,8,9,1,6,14,10,11,12,13,15,16],[17,18,19]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d2_0 := Packed.states n31_I wBank 10 2 [0x52d41e302d01e21,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 0 []) n31_cfg (LevelN_nil true n31_T 1) rfl rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxHeartbeats 0 in
theorem n31_len2 : 2 = n31_d2.length := by decide +kernel
def n31_d3_0 := Packed.states n31_I wBank 10 7 [0x1e038c4050101e31,0x8580f149682e028,0x42c078c4b60141e3,0x296a4c02]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 := levelStep_fast (nl := 2) (nx := n31_x2) (decHints n31_P 4 [0x2233]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxHeartbeats 0 in
theorem n31_len3 : 7 = n31_d3.length := by decide +kernel
def n31_d4_0 := Packed.states n31_I wBank 10 16 [0x78b404018b8301f,0x80f15806021580c,0x38ac181701404270,0x2071383c07158060,0x141e2d00c1e2d01,0x2938583e0283c4a,0x142c272d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 7) (nx := n31_x3) (decHints n31_P 20 [0xa465230042823030,0x6005]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxHeartbeats 0 in
theorem n31_len4 : 16 = n31_d4.length := by decide +kernel
def n31_d5_0 := Packed.states n31_I wBank 10 10 [0x47c0e1f0107c061f,0xa2e028f83c3e01,0x191f0007c4317]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5_0 : LevelN true n31_T 5 n31_d5_0 := levelStep_fast (nl := 16) (nx := n31_x4) (decHints n31_P 60 [0xba1065420018023,0x900092e090b42b1b,0x4b3b1e091b508000,0xb6b012b613b05b00,0x2e010104b1e07]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_d5 : List (List Nat) := n31_d5_0
theorem n31_l5 : LevelN true n31_T 5 n31_d5 := n31_l5_0
def n31_x5 := toC16 n31_d5
set_option maxHeartbeats 0 in
theorem n31_len5 : 10 = n31_d5.length := by decide +kernel
def n31_d6_0 := Packed.states n31_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 10) (nx := n31_x5) (decHints n31_P 26 [0x504717178727003,0x2b111b00b10a6]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n34_T : Nat := 0x28ec28ec28ec28ec
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n34_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n34_B n2_B n2_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[(n34_T,[])],[[]],[2,3,5,6,7,11,13],[0,1,4,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,0x20,0x40,0x80,0x800,0x2000]
def n34_QM : List Nat := [1,2,0x10,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 2 3 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[3,0,4,5,1]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n34_d3_0 := Packed.states n34_I wBank 10 1 [0x121e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4_0 := Packed.states n34_I wBank 10 3 [0x5170a07c031f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 1) (nx := n34_x3) (decHints n34_P 1 [0]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 3 = n34_d4.length := by decide +kernel
def n34_d5_0 := Packed.states n34_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 3) (nx := n34_x4) (decHints n34_P 6 [0x432011]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 := lowSearch n34_B n34_l5 (by decide +kernel)

def n36_T : Nat := 0x2ac82ac82ac82ac8
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n36_B n3_B n3_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[(n36_T,[])],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000]
def n36_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 2 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[2,0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n36_d4_0 := Packed.states n36_I wBank 10 1 [0x31b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 0 []) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
def n36_d5_0 := Packed.states n36_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := levelStep_fast (nl := 1) (nx := n36_x4) (decHints n36_P 2 [0x10]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 := lowSearch n36_B n36_l5 (by decide +kernel)

def n40_T : Nat := 0x2bee2bee2bee2bee
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0x505050505050505,3,[1,3],false),(0xff00ff00ff00ff00,4,[1,2,0],true)]
set_option maxHeartbeats 0 in
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n40_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n10_B n10_L (by decide +kernel)
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[(n40_T,[])],[[]],[1,2,3,5,6,7,8,9,11,13],[0,4,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x800,0x2000]
def n40_QM : List Nat := [1,0x10,0x400,0x1000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 3 4 63 10 6 64 (mkRep 6 10) (2^(10*6)-1) n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[2,1,4,5,0,7,9,6,8,10,14,11,13,12,15,16],[17,18,19]]
def n40_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n40_d2_0 := Packed.states n40_I wBank 10 2 [0x3701419300148d21,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 0 []) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxHeartbeats 0 in
theorem n40_len2 : 2 = n40_d2.length := by decide +kernel
def n40_d3_0 := Packed.states n40_I wBank 10 7 [0x16064c4290141931,0x8f4029291a36028,0x43b064c47a014193,0x5b8325402]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 := levelStep_fast (nl := 2) (nx := n40_x2) (decHints n40_P 4 [0x3322]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxHeartbeats 0 in
theorem n40_len3 : 7 = n40_d3.length := by decide +kernel
def n40_d4_0 := Packed.states n40_I wBank 10 16 [0x2d0a4052d0a4012e,0x703614832561485e,0x30582f2d014162d2,0x200938343e0b0325,0x1419270142f2701,0xc958f43e0283246,0xec192b1e8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 := levelStep_fast (nl := 7) (nx := n40_x3) (decHints n40_P 20 [0x8500326853730202,0x6090]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxHeartbeats 0 in
theorem n40_len4 : 16 = n40_d4.length := by decide +kernel
def n40_d5_0 := Packed.states n40_I wBank 10 10 [0x7c011f0587c291f,0x5e3e028f83c3e35,0x191b0647c001b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 := levelStep_fast (nl := 16) (nx := n40_x4) (decHints n40_P 61 [0x22b0b96018500732,0xa1e0a001b063101b,0xe0a970a004b03b00,0x6b103b5b011e0112,0x1e04b00b5117b]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxHeartbeats 0 in
theorem n40_len5 : 10 = n40_d5.length := by decide +kernel
def n40_d6_0 := Packed.states n40_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 := levelStep_fast (nl := 10) (nx := n40_x5) (decHints n40_P 26 [0x1851740414143424,0x1b2b100b19006]) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_d6 : List (List Nat) := n40_d6_0
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := n40_l6_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 := lowSearch n40_B n40_l6 (by decide +kernel)

def n47_T : Nat := 0x2ef02ef02ef02ef0
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,3,1],false),(0x5555555555555555,4,[1,2,3],false),(0x4444444444444444,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 1) n47_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n47_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n47_B n0_B n0_L (by decide +kernel)
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[(n47_T,[])],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t := mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n47_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 3 4 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_P : List (List Nat) := [[0,1,4,2]]
def n47_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n47_d4_0 := Packed.states n47_I wBank 10 1 [0x51d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4_0 : LevelN true n47_T 4 n47_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n47_P 0 []) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_d4 : List (List Nat) := n47_d4_0
theorem n47_l4 : LevelN true n47_T 4 n47_d4 := n47_l4_0
def n47_x4 := toC16 n47_d4
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
def n47_d5_0 := Packed.states n47_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5_0 : LevelN true n47_T 5 n47_d5_0 := levelStep_fast (nl := 1) (nx := n47_x4) (decHints n47_P 6 [0x320110]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_d5 : List (List Nat) := n47_d5_0
theorem n47_l5 : LevelN true n47_T 5 n47_d5 := n47_l5_0
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 := lowSearch n47_B n47_l5 (by decide +kernel)

def n49_T : Nat := 0x2efe2efe2efe2efe
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
def n49_Z : List SliceD := []
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by simp [n49_Z]
def n49_C : List (Nat × List (Nat × Nat × Nat)) := []
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[(n49_T,[])],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t := mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n49_QM : List Nat := [1,0x100,0x1000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 0 1 31 11 5 32 (mkRep 5 11) (2^(11*5)-1) n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_P : List (List Nat) := [[0]]
def n49_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n49_d4_0 := Packed.states n49_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n49_P 0 []) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 := lowSearch n49_B n49_l4 (by decide +kernel)

def n50_T : Nat := 0x3cec3cec3cec3cec
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 1) n50_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n50_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 4) n50_B n5_B n5_L (by decide +kernel)
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[(n50_T,[])],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t := mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000]
def n50_QM : List Nat := [1,2,0x10,0x100,0x200,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 3 4 127 9 7 128 (mkRep 7 9) (2^(9*7)-1) n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_P : List (List Nat) := [[0,1,2]]
def n50_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n50_d5_0 := Packed.states n50_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n50_P 8 [0x22100110]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 := lowSearch n50_B n50_l5 (by decide +kernel)

def n51_T : Nat := 0x6ac86ac86ac86ac8
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false),(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf000f000f000f000,3,[0,1],false),(0xcc00cc00cc00cc00,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n51_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 1) n51_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n51_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 12) n51_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 10) n51_B n0_B n0_L (by decide +kernel)
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[(n51_T,[])],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t := mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000]
def n51_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 6 511 7 9 512 (mkRep 9 7) (2^(7*9)-1) n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_P : List (List Nat) := [[1,2,3,0,6,8,7,4,9,11,12,13]]
def n51_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n51_d3_0 := Packed.states n51_I wBank 10 1 [0x30240630]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n51_P 0 []) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
def n51_d4_0 := Packed.states n51_I wBank 10 2 [0xc09230240626]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 := levelStep_fast (nl := 1) (nx := n51_x3) (decHints n51_P 2 [0x44]) n51_cfg n51_l3 n51_len3 rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxHeartbeats 0 in
theorem n51_len4 : 2 = n51_d4.length := by decide +kernel
def n51_d5_0 := Packed.states n51_I wBank 10 4 [0x5c09170247c061f,0x47]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5_0 : LevelN true n51_T 5 n51_d5_0 := levelStep_fast (nl := 2) (nx := n51_x4) (decHints n51_P 17 [0x7210216100402254,1]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_d5 : List (List Nat) := n51_d5_0
theorem n51_l5 : LevelN true n51_T 5 n51_d5 := n51_l5_0
def n51_x5 := toC16 n51_d5
set_option maxHeartbeats 0 in
theorem n51_len5 : 4 = n51_d5.length := by decide +kernel
def n51_d6_0 := Packed.states n51_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 := levelStep_fast (nl := 4) (nx := n51_x5) (decHints n51_P 28 [0xa908205601010334,0x1212323730b13]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6 : List (List Nat) := n51_d6_0
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := n51_l6_0
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 7 := lowSearch n51_B n51_l6 (by decide +kernel)

def n53_T : Nat := 0x6ee06ee06ee06ee0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := [(0x8888888888888888,3,[2,3],false),(0xf000f000f000f000,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 3) n53_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 12) n53_B n0_B n0_L (by decide +kernel)
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[(n53_T,[])],[[],[0],[0,2],[2],[1,2,0,1],[0,1,2,0,1],[0,1,2,0,1,0],[1,2,0,1,0]],[5,6,7,9,10,11,13,14],[0,1,2,3,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t := mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n53_QM : List Nat := [1,2,4,8,0x10,0x100,0x1000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 2 3 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_P : List (List Nat) := [[0,1,3,6,4,5]]
def n53_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n53_d5_0 := Packed.states n53_I wBank 10 1 [0x41f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n53_P 0 []) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
def n53_d6_0 := Packed.states n53_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 := levelStep_fast (nl := 1) (nx := n53_x5) (decHints n53_P 20 [0x50104010301021e0,0x1e1010]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_d6 : List (List Nat) := n53_d6_0
theorem n53_l6 : LevelN true n53_T 6 n53_d6 := n53_l6_0
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 7 := lowSearch n53_B n53_l6 (by decide +kernel)

def n55_T : Nat := 0x6eee6eee6eee6eee
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
def n55_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n55_B n7_B n7_L (by decide +kernel)
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[(n55_T,[])],[[],[0],[0,2],[2]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t := mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n55_QM : List Nat := [1,0x10,0x100,0x1000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 1 2 31 11 5 32 (mkRep 5 11) (2^(11*5)-1) n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_P : List (List Nat) := [[0]]
def n55_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n55_d4_0 := Packed.states n55_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n55_P 1 [0]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 := lowSearch n55_B n55_l4 (by decide +kernel)

def n62_T : Nat := 0x8aa88aa88aa88aa8
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
def n62_Z : List SliceD := []
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by simp [n62_Z]
def n62_C : List (Nat × List (Nat × Nat × Nat)) := []
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[(n62_T,[])],[[],[2]],[3,5,7,9,11,15],[0,1,2,4,6,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t := mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [8,0x20,0x80,0x200,0x800,0x8000]
def n62_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x400,0x1000,0x2000,0x4000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 0 1 1023 6 10 1024 (mkRep 10 6) (2^(6*10)-1) n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_P : List (List Nat) := [[0]]
def n62_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n62_d4_0 := Packed.states n62_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n62_P 0 []) n62_cfg (LevelN_nil true n62_T 3) rfl rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 5 := lowSearch n62_B n62_l4 (by decide +kernel)

def n71_T : Nat := 0xeac8eac8eac8eac8
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
def n71_Z : List SliceD := []
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by simp [n71_Z]
def n71_C : List (Nat × List (Nat × Nat × Nat)) := []
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[(n71_T,[])],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t := mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n71_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 0 1 255 8 8 256 (mkRep 8 8) (2^(8*8)-1) n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_P : List (List Nat) := [[0]]
def n71_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n71_d3_0 := Packed.states n71_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n71_P 0 []) n71_cfg (LevelN_nil true n71_T 2) rfl rfl (by decide +kernel)
def n71_d3 : List (List Nat) := n71_d3_0
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := n71_l3_0
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 4 := lowSearch n71_B n71_l3 (by decide +kernel)

def n76_T : Nat := 0x8a0c8c008a0c8c0
def n76_R : List Nat := [0,1,2,3,4]
def n76_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,5,21)]
theorem n76_B : baseOK n76_T n76_R n76_E = true := by decide +kernel
def n76_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n76_Z_ok : ∀ s ∈ n76_Z, SliceProp true n76_R n76_T s := by
  simp only [n76_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n76_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 2) n76_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 16) n76_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 17) n76_B n3_B n3_L (by decide +kernel)
def n76_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(3,[]),(1,[(0,1,3)])]
def n76_t : Tabs := (n76_C.map (mkCut true n76_Z),[(n76_T,[])],[[]],[6,7,11,14,15,21,23,27],[0,1,2,3,4,5,8,9,10,12,13,16,17,18,19,20,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_tp : TabsP true n76_R n76_T n76_t := mkTabsP (cutsGood n76_Z_ok (by decide +kernel)) (by decide +kernel)
def n76_PM : List Nat := [0x40,0x80,0x800,0x4000,0x8000,0x200000,0x800000,0x8000000]
def n76_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n76_C16 := toC16 n76_t.cuts
def n76_K16 := toC16 (n76_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_cfg : DagCfg true n76_R n76_T n76_E n76_t 6 7 16777215 8 24 16777216 (mkRep 24 8) (2^(8*24)-1) n76_PM n76_QM n76_C16 n76_K16 := mkDagCfg n76_B n76_tp (by decide +kernel)
def n76_P : List (List Nat) := [[0,1,2,7,8,9,3,4,10,11,13,15,5,12,14,16],[17,18,19,20]]
def n76_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n76_d3_0 := Packed.states n76_I wBank 10 1 [0x5c8c64c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l3_0 : LevelN true n76_T 3 n76_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n76_P 0 []) n76_cfg (LevelN_nil true n76_T 2) rfl rfl (by decide +kernel)
def n76_d3 : List (List Nat) := n76_d3_0
theorem n76_l3 : LevelN true n76_T 3 n76_d3 := n76_l3_0
def n76_x3 := toC16 n76_d3
set_option maxHeartbeats 0 in
theorem n76_len3 : 1 = n76_d3.length := by decide +kernel
def n76_d4_0 := Packed.states n76_I wBank 10 5 [0x34ba18c9a318ae4d,0x7c131724e18cbb2,0x8a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l4_0 : LevelN true n76_T 4 n76_d4_0 := levelStep_fast (nl := 1) (nx := n76_x3) (decHints n76_P 2 [0x33]) n76_cfg n76_l3 n76_len3 rfl (by decide +kernel)
def n76_d4 : List (List Nat) := n76_d4_0
theorem n76_l4 : LevelN true n76_T 4 n76_d4 := n76_l4_0
def n76_x4 := toC16 n76_d4
set_option maxHeartbeats 0 in
theorem n76_len4 : 5 = n76_d4.length := by decide +kernel
def n76_d5_0 := Packed.states n76_I wBank 10 14 [0x7a8a8f86b1f8383e,0x72ba302f45c5e8b0,0x130ae4f18c7a0c8a,0x72e8262784c31934,0x4687e8c8f4262ec9,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l5_0 : LevelN true n76_T 5 n76_d5_0 := levelStep_fast (nl := 5) (nx := n76_x4) (decHints n76_P 8 [0x95485433]) n76_cfg n76_l4 n76_len4 rfl (by decide +kernel)
def n76_d5 : List (List Nat) := n76_d5_0
theorem n76_l5 : LevelN true n76_T 5 n76_d5 := n76_l5_0
def n76_x5 := toC16 n76_d5
set_option maxHeartbeats 0 in
theorem n76_len5 : 14 = n76_d5.length := by decide +kernel
def n76_d6_0 := Packed.states n76_I wBank 10 10 [0x7e068fcbc1f8003f,0x31784c2f0987e0c8,0x15c7e208fc581f8f,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l6_0 : LevelN true n76_T 6 n76_d6_0 := levelStep_fast (nl := 14) (nx := n76_x5) (decHints n76_P 40 [0x3b1a2b2291805430,0xb221b1b4b1b660b2,0x7b161e72262226b5,0xba8b]) n76_cfg n76_l5 n76_len5 rfl (by decide +kernel)
def n76_d6 : List (List Nat) := n76_d6_0
theorem n76_l6 : LevelN true n76_T 6 n76_d6 := n76_l6_0
def n76_x6 := toC16 n76_d6
set_option maxHeartbeats 0 in
theorem n76_len6 : 10 = n76_d6.length := by decide +kernel
def n76_d7_0 := Packed.states n76_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n76_l7_0 : LevelN true n76_T 7 n76_d7_0 := levelStep_fast (nl := 10) (nx := n76_x6) (decHints n76_P 18 [0x22b985439e100fe0,0x4b220b3ba2]) n76_cfg n76_l6 n76_len6 rfl (by decide +kernel)
def n76_d7 : List (List Nat) := n76_d7_0
theorem n76_l7 : LevelN true n76_T 7 n76_d7 := n76_l7_0
set_option maxHeartbeats 0 in
theorem n76_L : LowN true n76_R n76_T 8 := lowSearch n76_B n76_l7 (by decide +kernel)

def n77_T : Nat := 0xaeaee000aeaee00
def n77_R : List Nat := [0,1,2,3,4]
def n77_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,18,22),(3,1,9),(4,1,17)]
theorem n77_B : baseOK n77_T n77_R n77_E = true := by decide +kernel
def n77_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x5050505050505050,4,[1,3,4],false),(0x2222222222222222,4,[3,4,2],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n77_Z_ok : ∀ s ∈ n77_Z, SliceProp true n77_R n77_T s := by
  simp only [n77_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n77_B n47_B n47_L (by decide +kernel)
  · exact mkSlice (w := 0) n77_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 4) n77_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n77_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 1) n77_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n77_B n24_B n24_L (by decide +kernel)
def n77_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(0,1,3)])]
def n77_t : Tabs := (n77_C.map (mkCut true n77_Z),[(n77_T,[])],[[]],[9,10,11,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,6,7,8,12,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_tp : TabsP true n77_R n77_T n77_t := mkTabsP (cutsGood n77_Z_ok (by decide +kernel)) (by decide +kernel)
def n77_PM : List Nat := [0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n77_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n77_C16 := toC16 n77_t.cuts
def n77_K16 := toC16 (n77_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_cfg : DagCfg true n77_R n77_T n77_E n77_t 7 8 524287 13 19 524288 (mkRep 19 13) (2^(13*19)-1) n77_PM n77_QM n77_C16 n77_K16 := mkDagCfg n77_B n77_tp (by decide +kernel)
def n77_P : List (List Nat) := [[0,2,4,1,8,3,5,10,11,13,6,9,12,14,15,16],[17,18]]
def n77_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n77_d4_0 := Packed.states n77_I wBank 10 1 [0x358f847]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l4_0 : LevelN true n77_T 4 n77_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n77_P 0 []) n77_cfg (LevelN_nil true n77_T 3) rfl rfl (by decide +kernel)
def n77_d4 : List (List Nat) := n77_d4_0
theorem n77_l4 : LevelN true n77_T 4 n77_d4 := n77_l4_0
def n77_x4 := toC16 n77_d4
set_option maxHeartbeats 0 in
theorem n77_len4 : 1 = n77_d4.length := by decide +kernel
def n77_d5_0 := Packed.states n77_I wBank 10 8 [0x571ac7e1302c59,0x51b1f8003e15cbd0,0x1d1da383b0347c2b,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l5_0 : LevelN true n77_T 5 n77_d5_0 := levelStep_fast (nl := 1) (nx := n77_x4) (decHints n77_P 3 [0x644]) n77_cfg n77_l4 n77_len4 rfl (by decide +kernel)
def n77_d5 : List (List Nat) := n77_d5_0
theorem n77_l5 : LevelN true n77_T 5 n77_d5 := n77_l5_0
def n77_x5 := toC16 n77_d5
set_option maxHeartbeats 0 in
theorem n77_len5 : 8 = n77_d5.length := by decide +kernel
def n77_d6_0 := Packed.states n77_I wBank 10 11 [0x7e068fc001f82c3d,0x1d8f63f09876130,0x1f07e5e8fc411f8b,0x15c7e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l6_0 : LevelN true n77_T 6 n77_d6_0 := levelStep_fast (nl := 8) (nx := n77_x5) (decHints n77_P 35 [0x14a1961b870b5400,0x6702232055a2e1a1,0x983b112b]) n77_cfg n77_l5 n77_len5 rfl (by decide +kernel)
def n77_d6 : List (List Nat) := n77_d6_0
theorem n77_l6 : LevelN true n77_T 6 n77_d6 := n77_l6_0
def n77_x6 := toC16 n77_d6
set_option maxHeartbeats 0 in
theorem n77_len6 : 11 = n77_d6.length := by decide +kernel
def n77_d7_0 := Packed.states n77_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n77_l7_0 : LevelN true n77_T 7 n77_d7_0 := levelStep_fast (nl := 11) (nx := n77_x6) (decHints n77_P 31 [0x23232323531342e0,0x2b1911b81710b9e0,0x6b5b4b3b]) n77_cfg n77_l6 n77_len6 rfl (by decide +kernel)
def n77_d7 : List (List Nat) := n77_d7_0
theorem n77_l7 : LevelN true n77_T 7 n77_d7 := n77_l7_0
set_option maxHeartbeats 0 in
theorem n77_L : LowN true n77_R n77_T 8 := lowSearch n77_B n77_l7 (by decide +kernel)

def n78_T : Nat := 0xaeafaea0aeafaea
def n78_R : List Nat := [0,1,2,3,4]
def n78_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,12,28)]
theorem n78_B : baseOK n78_T n78_R n78_E = true := by decide +kernel
def n78_Z : List SliceD := []
theorem n78_Z_ok : ∀ s ∈ n78_Z, SliceProp true n78_R n78_T s := by simp [n78_Z]
def n78_C : List (Nat × List (Nat × Nat × Nat)) := []
def n78_t : Tabs := (n78_C.map (mkCut true n78_Z),[(n78_T,[])],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,2,4,8,10,16,18,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_tp : TabsP true n78_R n78_T n78_t := mkTabsP (cutsGood n78_Z_ok (by decide +kernel)) (by decide +kernel)
def n78_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n78_QM : List Nat := [1,4,0x10,0x100,0x400,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n78_C16 := toC16 n78_t.cuts
def n78_K16 := toC16 (n78_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_cfg : DagCfg true n78_R n78_T n78_E n78_t 0 1 16383 18 14 16384 (mkRep 14 18) (2^(18*14)-1) n78_PM n78_QM n78_C16 n78_K16 := mkDagCfg n78_B n78_tp (by decide +kernel)
def n78_P : List (List Nat) := [[0]]
def n78_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n78_d5_0 := Packed.states n78_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n78_l5_0 : LevelN true n78_T 5 n78_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n78_P 0 []) n78_cfg (LevelN_nil true n78_T 4) rfl rfl (by decide +kernel)
def n78_d5 : List (List Nat) := n78_d5_0
theorem n78_l5 : LevelN true n78_T 5 n78_d5 := n78_l5_0
set_option maxHeartbeats 0 in
theorem n78_L : LowN true n78_R n78_T 6 := lowSearch n78_B n78_l5 (by decide +kernel)

def n79_T : Nat := 0xaeefafa0aeefafa
def n79_R : List Nat := [0,1,2,3,4]
def n79_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,18,26),(4,2,18)]
theorem n79_B : baseOK n79_T n79_R n79_E = true := by decide +kernel
def n79_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,4,3],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n79_Z_ok : ∀ s ∈ n79_Z, SliceProp true n79_R n79_T s := by
  simp only [n79_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 2) n79_B n49_B n49_L (by decide +kernel)
  · exact mkSlice (w := 16) n79_B n24_B n24_L (by decide +kernel)
def n79_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n79_t : Tabs := (n79_C.map (mkCut true n79_Z),[(n79_T,[])],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,19,21,22,23,25,27],[0,2,8,10,16,20,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_tp : TabsP true n79_R n79_T n79_t := mkTabsP (cutsGood n79_Z_ok (by decide +kernel)) (by decide +kernel)
def n79_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n79_QM : List Nat := [1,4,0x100,0x400,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n79_C16 := toC16 n79_t.cuts
def n79_K16 := toC16 (n79_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_cfg : DagCfg true n79_R n79_T n79_E n79_t 2 3 4095 20 12 4096 (mkRep 12 20) (2^(20*12)-1) n79_PM n79_QM n79_C16 n79_K16 := mkDagCfg n79_B n79_tp (by decide +kernel)
def n79_P : List (List Nat) := [[1,3,4,0,5,6,7,8,9]]
def n79_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n79_d4_0 := Packed.states n79_I wBank 10 2 [0x2615c8e130d84d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l4_0 : LevelN true n79_T 4 n79_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n79_P 0 []) n79_cfg (LevelN_nil true n79_T 3) rfl rfl (by decide +kernel)
def n79_d4 : List (List Nat) := n79_d4_0
theorem n79_l4 : LevelN true n79_T 4 n79_d4 := n79_l4_0
def n79_x4 := toC16 n79_d4
set_option maxHeartbeats 0 in
theorem n79_len4 : 2 = n79_d4.length := by decide +kernel
def n79_d5_0 := Packed.states n79_I wBank 10 7 [0x7e360f4431e82c3d,0x71b882371607e130,0xa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l5_0 : LevelN true n79_T 5 n79_d5_0 := levelStep_fast (nl := 2) (nx := n79_x4) (decHints n79_P 6 [0x22101]) n79_cfg n79_l4 n79_len4 rfl (by decide +kernel)
def n79_d5 : List (List Nat) := n79_d5_0
theorem n79_l5 : LevelN true n79_T 5 n79_d5 := n79_l5_0
def n79_x5 := toC16 n79_d5
set_option maxHeartbeats 0 in
theorem n79_len5 : 7 = n79_d5.length := by decide +kernel
def n79_d6_0 := Packed.states n79_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n79_l6_0 : LevelN true n79_T 6 n79_d6_0 := levelStep_fast (nl := 7) (nx := n79_x5) (decHints n79_P 12 [0x876005342313]) n79_cfg n79_l5 n79_len5 rfl (by decide +kernel)
def n79_d6 : List (List Nat) := n79_d6_0
theorem n79_l6 : LevelN true n79_T 6 n79_d6 := n79_l6_0
set_option maxHeartbeats 0 in
theorem n79_L : LowN true n79_R n79_T 7 := lowSearch n79_B n79_l6 (by decide +kernel)

def n82_T : Nat := 0x2eeef0e02eeef0e0
def n82_R : List Nat := [0,1,2,3,4]
def n82_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,4,12),(4,1,17)]
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
def n82_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x4444444444444444,4,[4,2,3],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaa00aa00aa00aa00,4,[2,4,1],false)]
set_option maxHeartbeats 0 in
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by
  simp only [n82_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n82_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 4) n82_B n49_B n49_L (by decide +kernel)
  · exact mkSlice (w := 2) n82_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n82_B n47_B n47_L (by decide +kernel)
  · exact mkSlice (w := 9) n82_B n7_B n7_L (by decide +kernel)
def n82_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,1,2)]),(4,[])]
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[(n82_T,[])],[[]],[5,6,7,12,13,14,15,17,18,19,21,22,23,25,26,27,29],[0,1,2,3,4,8,9,10,11,16,20,24,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t := mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [0x20,0x40,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000]
def n82_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x10000000,0x40000000,0x80000000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 6 7 32767 17 15 32768 (mkRep 15 17) (2^(17*15)-1) n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_P : List (List Nat) := [[0,3,2,1,5,7,8,9,11,10,4,12,13]]
def n82_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n82_d5_0 := Packed.states n82_I wBank 10 5 [0x58291b0b8148065c,0x7b29a3c37000292,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l5_0 : LevelN true n82_T 5 n82_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n82_P 0 []) n82_cfg (LevelN_nil true n82_T 4) rfl rfl (by decide +kernel)
def n82_d5 : List (List Nat) := n82_d5_0
theorem n82_l5 : LevelN true n82_T 5 n82_d5 := n82_l5_0
def n82_x5 := toC16 n82_d5
set_option maxHeartbeats 0 in
theorem n82_len5 : 5 = n82_d5.length := by decide +kernel
def n82_d6_0 := Packed.states n82_I wBank 10 7 [0x7e360fc031f8523e,0x31f84c3f0006e5f0,0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l6_0 : LevelN true n82_T 6 n82_d6_0 := levelStep_fast (nl := 5) (nx := n82_x5) (decHints n82_P 27 [0x6045044726242500,0x88331a79104]) n82_cfg n82_l5 n82_len5 rfl (by decide +kernel)
def n82_d6 : List (List Nat) := n82_d6_0
theorem n82_l6 : LevelN true n82_T 6 n82_d6 := n82_l6_0
def n82_x6 := toC16 n82_d6
set_option maxHeartbeats 0 in
theorem n82_len6 : 7 = n82_d6.length := by decide +kernel
def n82_d7_0 := Packed.states n82_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l7_0 : LevelN true n82_T 7 n82_d7_0 := levelStep_fast (nl := 7) (nx := n82_x6) (decHints n82_P 29 [0x2721212336ce0500,0xe131b30b31138129,1]) n82_cfg n82_l6 n82_len6 rfl (by decide +kernel)
def n82_d7 : List (List Nat) := n82_d7_0
theorem n82_l7 : LevelN true n82_T 7 n82_d7 := n82_l7_0
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 8 := lowSearch n82_B n82_l7 (by decide +kernel)

def n94_T : Nat := 0x7ac87ac07ac87ac0
def n94_R : List Nat := [0,1,2,3,4]
def n94_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
def n94_Z : List SliceD := [(0xcccccccccccccccc,6,[4,2,0,3],false),(0xaaaaaaaaaaaaaaaa,6,[4,3,1,2],false),(0xffff0000ffff0000,7,[2,0,1,3],false),(0xffff0000ffff,7,[2,3,0,1],false),(0xff000000ff00,4,[2,0,1],false),(0xcc000000cc00,3,[0,2],false),(0xf0f00000f0f0,4,[1,3,0],false),(0xff000000ff000000,4,[2,0,1],false),(0xa0a00000a0a0,3,[1,3],false),(0xa0a00000a0a00000,3,[1,3],false),(0x8888888888888888,4,[4,2,3],false),(0x888800008888,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n94_B n50_B n50_L (by decide +kernel)
  · exact mkSlice (w := 1) n94_B n50_B n50_L (by decide +kernel)
  · exact mkSlice (w := 16) n94_B n53_B n53_L (by decide +kernel)
  · exact mkSlice (w := 0) n94_B n51_B n51_L (by decide +kernel)
  · exact mkSlice (w := 8) n94_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 10) n94_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n94_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 24) n94_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n94_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 21) n94_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 3) n94_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 3) n94_B n0_B n0_L (by decide +kernel)
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(3,[(0,0,1)]),(6,[]),(7,[]),(8,[]),(9,[]),(2,[(0,0,3)]),(3,[(0,1,2),(0,0,1)]),(10,[]),(2,[(0,1,3)]),(3,[(0,1,2)]),(2,[(0,1,2)]),(11,[])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[(n94_T,[])],[[],[0,2]],[6,7,9,11,12,13,14,19,22,23,25,27,28,29,30],[0,1,2,3,4,5,8,10,15,16,17,18,20,21,24,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t := mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n94_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x80000000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 18 19 131071 15 17 131072 (mkRep 17 15) (2^(15*17)-1) n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_P : List (List Nat) := [[4,1,2,0,3,7,8,13,9,19,21,22,20,24,23,6],[25,15,11,28,29,14,36,27,40,30,10,34,5,32,37,38],[41,16,17,26,33,12,42,51,52,50,35,44,58,54,57,39],[31]]
def n94_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n94_d4_0 := Packed.states n94_I wBank 10 3 [0xc09019203e88655,0x88122d0000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n94_P 0 []) n94_cfg (LevelN_nil true n94_T 3) rfl rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxHeartbeats 0 in
theorem n94_len4 : 3 = n94_d4.length := by decide +kernel
def n94_d5_0 := Packed.states n94_I wBank 10 12 [0x3e21974641f91e3f,0x4063e00c070867c0,0x7800024063b00604,0x432e8883f0181c2,0x121895c09048bc09,0x1812730]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l5_0 : LevelN true n94_T 5 n94_d5_0 := levelStep_fast (nl := 3) (nx := n94_x4) (decHints n94_P 7 [0x1b2ba1b1b90b]) n94_cfg n94_l4 n94_len4 rfl (by decide +kernel)
def n94_d5 : List (List Nat) := n94_d5_0
theorem n94_l5 : LevelN true n94_T 5 n94_d5 := n94_l5_0
def n94_x5 := toC16 n94_d5
set_option maxHeartbeats 0 in
theorem n94_len5 : 12 = n94_d5.length := by decide +kernel
def n94_d6_0 := Packed.states n94_I wBank 10 21 [0xc5e018432e83e3f,0x41d1f8000317c090,0x7e020865f014042f,0x2070865f4807e8f8,0x188fc121f8062197,0x7000092b8060497c,0x238ae908fc09034a,0x7c7c5f8fc1c1f800,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l6_0 : LevelN true n94_T 6 n94_d6_0 := levelStep_fast (nl := 12) (nx := n94_x5) (decHints n94_P 74 [0xb73b030ba1a422c9,0x9424c9bb3c2b5b92,0x243cba550b42042a,0x8b5cdb99b425cb8b,0x201ebac2b1eb9b3b,0x6606060245b2464,0]) n94_cfg n94_l5 n94_len5 rfl (by decide +kernel)
def n94_d6 : List (List Nat) := n94_d6_0
theorem n94_l6 : LevelN true n94_T 6 n94_d6 := n94_l6_0
def n94_x6 := toC16 n94_d6
set_option maxHeartbeats 0 in
theorem n94_len6 : 21 = n94_d6.length := by decide +kernel
def n94_d7_0 := Packed.states n94_I wBank 10 8 [0x7e218fc041f80c3f,0x41f8003f2387e048,0xd1f97]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l7_0 : LevelN true n94_T 7 n94_d7_0 := levelStep_fast (nl := 21) (nx := n94_x6) (decHints n94_P 288 [0x447707db75593133,0x111a5c1133342272,0x6c7c6c0b331b33bc,0x48003b118339157c,0xb2b1115114482228,0x308c1108fb88fb85,0xb4220244033cb550,0x62e3039b608b5b31,0xdc553bcc33db11e0,0xc11a446b222ab411,0xb772c116b011011e,0x6bab6bab0c9cab6,0x44011fc5501c3301,0xbb60772e1042202,0xbb9c13c13b0b0006,0x4b3d2d31d30d7b4b,0x444b2227b455007b,0x15184b7b4b7b5005,0x3e505fb53531c85,0x1110044522254505,0x4554b01c3304d4c0,0x50606000c4402220,0x605]) n94_cfg n94_l6 n94_len6 rfl (by decide +kernel)
def n94_d7 : List (List Nat) := n94_d7_0
theorem n94_l7 : LevelN true n94_T 7 n94_d7 := n94_l7_0
def n94_x7 := toC16 n94_d7
set_option maxHeartbeats 0 in
theorem n94_len7 : 8 = n94_d7.length := by decide +kernel
def n94_d8_0 := Packed.states n94_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l8_0 : LevelN true n94_T 8 n94_d8_0 := levelStep_fast (nl := 8) (nx := n94_x7) (decHints n94_P 42 [0x13b10b19b11b1339,0xa38b35d3eb122142,0x20c8c5b2b3223423,0x42e242e]) n94_cfg n94_l7 n94_len7 rfl (by decide +kernel)
def n94_d8 : List (List Nat) := n94_d8_0
theorem n94_l8 : LevelN true n94_T 8 n94_d8 := n94_l8_0
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 9 := lowSearch n94_B n94_l8 (by decide +kernel)

def n99_T : Nat := 0x7afa10c07afa10c0
def n99_R : List Nat := [0,1,2,3,4]
def n99_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
theorem n99_B : baseOK n99_T n99_R n99_E = true := by decide +kernel
def n99_Z : List SliceD := [(0xcccccccccccccccc,6,[4,2,0,3],false),(0xf0f0f0f0f0f0f0f0,7,[4,1,0,3],false),(0xff00ff00ff00ff00,7,[4,2,0,1],false),(0x5555555555555555,5,[2,4,1,3],false),(0xffff0000ffff0000,5,[2,0,1,3],false),(0xff000000ff000000,4,[2,0,1],false),(0x555500005555,4,[2,1,3],false),(0x5050505050505050,4,[4,1,3],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xffff0000ffff,5,[2,1,0,3],false),(0x505000005050,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n99_Z_ok : ∀ s ∈ n99_Z, SliceProp true n99_R n99_T s := by
  simp only [n99_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n99_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 4) n99_B n40_B n40_L (by decide +kernel)
  · exact mkSlice (w := 8) n99_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n99_B n62_B n62_L (by decide +kernel)
  · exact mkSlice (w := 16) n99_B n55_B n55_L (by decide +kernel)
  · exact mkSlice (w := 24) n99_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n99_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n99_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 18) n99_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n99_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 4) n99_B n0_B n0_L (by decide +kernel)
def n99_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(3,0,1)]),(5,[]),(6,[]),(7,[]),(1,[(3,0,1),(1,2,4)]),(8,[]),(9,[]),(10,[]),(2,[(2,0,2)]),(2,[(0,0,2)]),(1,[(2,1,2)]),(2,[(3,2,3)]),(2,[(0,2,3)])]
def n99_t : Tabs := (n99_C.map (mkCut true n99_Z),[(n99_T,[])],[[]],[6,7,12,17,19,20,21,22,23,25,27,28,29,30],[0,1,2,3,4,5,8,9,10,11,13,14,15,16,18,24,26,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_tp : TabsP true n99_R n99_T n99_t := mkTabsP (cutsGood n99_Z_ok (by decide +kernel)) (by decide +kernel)
def n99_PM : List Nat := [0x40,0x80,0x1000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n99_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x40000,0x1000000,0x4000000,0x80000000]
def n99_C16 := toC16 n99_t.cuts
def n99_K16 := toC16 (n99_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_cfg : DagCfg true n99_R n99_T n99_E n99_t 18 19 262143 14 18 262144 (mkRep 18 14) (2^(14*18)-1) n99_PM n99_QM n99_C16 n99_K16 := mkDagCfg n99_B n99_tp (by decide +kernel)
def n99_P : List (List Nat) := [[0,3,1,2,4,8,12,11,7,10,6,15,19,5,9,16],[14,20,21,13,22,23,24,25,17,26]]
def n99_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n99_d5_0 := Packed.states n99_I wBank 10 1 [0x489205c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l5_0 : LevelN true n99_T 5 n99_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n99_P 0 []) n99_cfg (LevelN_nil true n99_T 4) rfl rfl (by decide +kernel)
def n99_d5 : List (List Nat) := n99_d5_0
theorem n99_l5 : LevelN true n99_T 5 n99_d5 := n99_l5_0
def n99_x5 := toC16 n99_d5
set_option maxHeartbeats 0 in
theorem n99_len5 : 1 = n99_d5.length := by decide +kernel
def n99_d6_0 := Packed.states n99_I wBank 10 7 [0x6e480f4901fa443f,0x31f1223e2447e490,0x24]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l6_0 : LevelN true n99_T 6 n99_d6_0 := levelStep_fast (nl := 1) (nx := n99_x5) (decHints n99_P 17 [0x3b81b785e681b841,0x1e5a3b9]) n99_cfg n99_l5 n99_len5 rfl (by decide +kernel)
def n99_d6 : List (List Nat) := n99_d6_0
theorem n99_l6 : LevelN true n99_T 6 n99_d6 := n99_l6_0
def n99_x6 := toC16 n99_d6
set_option maxHeartbeats 0 in
theorem n99_len6 : 7 = n99_d6.length := by decide +kernel
def n99_d7_0 := Packed.states n99_I wBank 10 8 [0x7e1b8fc161f80c3f,0x41f8903f4947e920,0xbe1f8d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l7_0 : LevelN true n99_T 7 n99_d7_0 := levelStep_fast (nl := 7) (nx := n99_x6) (decHints n99_P 213 [0x141db33152210100,0xb010055800510007,0x174474b334b0b220,0xb001110b0b00b000,0x5119715b33152211,0x4741413e511415b1,0x3438242866040896,0x41a33152219002e1,0xb700077443e54111,0xb8b73337762277b6,0xe641418b86889119,0x933792270471811,0x4bbab41660400060,0xa3342b22404cb14,0xa2b00040a02b080]) n99_cfg n99_l6 n99_len6 rfl (by decide +kernel)
def n99_d7 : List (List Nat) := n99_d7_0
theorem n99_l7 : LevelN true n99_T 7 n99_d7 := n99_l7_0
def n99_x7 := toC16 n99_d7
set_option maxHeartbeats 0 in
theorem n99_len7 : 8 = n99_d7.length := by decide +kernel
def n99_d8_0 := Packed.states n99_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n99_l8_0 : LevelN true n99_T 8 n99_d8_0 := levelStep_fast (nl := 8) (nx := n99_x7) (decHints n99_P 30 [0x9b7b1e31e26b001b,0xcb0303202022bbab,0x1e37e20eb0]) n99_cfg n99_l7 n99_len7 rfl (by decide +kernel)
def n99_d8 : List (List Nat) := n99_d8_0
theorem n99_l8 : LevelN true n99_T 8 n99_d8 := n99_l8_0
set_option maxHeartbeats 0 in
theorem n99_L : LowN true n99_R n99_T 9 := lowSearch n99_B n99_l8 (by decide +kernel)

def n113_T : Nat := 0x7afa7afa58c800c0
def n113_R : List Nat := [0,1,2,3,4,5]
def n113_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,6,14),(4,3,19),(5,1,33)]
theorem n113_B : baseOK n113_T n113_R n113_E = true := by decide +kernel
def n113_Z : List SliceD := [(0xff00ff00ff00ff00,8,[5,4,1,2,0],false),(0xffff0000ffff0000,8,[5,1,2,3,0],false),(0xffffffff,8,[4,1,2,0,3],false),(0x3333cccc3333cccc,9,[0,1,2,3,5],false),(0xff00ff0000ff00ff,9,[0,1,2,3,4],false),(0xcccc0000cccc,6,[5,2,0,3],false),(0xffff0000,6,[1,2,3,0],false),(0xcccccccc,6,[4,2,0,3],false),(0xff0000000000,4,[2,0,1],false),(0xf0f00000f0f00000,5,[5,1,3,0],false),(0xf0f0f0f0f0f0f0f0,7,[5,4,1,0,3],false),(0xff000000ff000000,6,[5,1,2,0],false),(0xff000000,4,[1,2,0],false),(0xcc00cc00,4,[4,0,2],false),(0xff000000ff,4,[2,5,0,1],false),(0xcc0000000000,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,6,[5,4,1,2,3],false),(0xf000f000f000f000,4,[5,4,1,0],false),(0xcccc0000,4,[0,2,3],false),(0xff00000000000000,4,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem n113_Z_ok : ∀ s ∈ n113_Z, SliceProp true n113_R n113_T s := by
  simp only [n113_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 8) n113_B n77_B n77_L (by decide +kernel)
  · exact mkSlice (w := 16) n113_B n82_B n82_L (by decide +kernel)
  · exact mkSlice (w := 0) n113_B n76_B n76_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,5] 4 1 true) n99_B n99_L (by decide +kernel)
  · exact mkMapSlice (tieRow [0,1,2,3,4] 5 3 false) n94_B n94_L (by decide +kernel)
  · exact mkSlice (w := 2) n113_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 16) n113_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 2) n113_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 40) n113_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 20) n113_B n49_B n49_L (by decide +kernel)
  · exact mkSlice (w := 4) n113_B n79_B n79_L (by decide +kernel)
  · exact mkSlice (w := 24) n113_B n47_B n47_L (by decide +kernel)
  · exact mkSlice (w := 24) n113_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 10) n113_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n113_B n71_B n71_L (by decide +kernel)
  · exact mkSlice (w := 42) n113_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 1) n113_B n78_B n78_L (by decide +kernel)
  · exact mkSlice (w := 12) n113_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 18) n113_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 56) n113_B n7_B n7_L (by decide +kernel)
def n113_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(3,0,1)]),(8,[]),(6,[(0,1,2)]),(9,[]),(10,[(3,0,1)]),(7,[(0,1,3)]),(11,[]),(2,[(0,2,4)]),(12,[]),(13,[]),(5,[(0,1,3)]),(1,[(0,2,3)]),(14,[]),(2,[(3,3,4),(2,1,5)]),(1,[(0,1,2)]),(11,[(0,1,3)]),(0,[(3,0,1),(0,2,4)]),(2,[(0,3,4)]),(1,[(2,2,4)]),(2,[(0,2,3)]),(7,[(3,1,2)]),(2,[(2,2,3)]),(1,[(0,2,4)]),(7,[(0,1,2)]),(1,[(2,1,4)]),(1,[(0,1,4)]),(10,[]),(15,[]),(3,[(2,2,3)]),(3,[(0,2,3)]),(4,[(0,2,3)]),(2,[(3,2,4)]),(2,[(2,2,4)]),(1,[(0,2,3),(1,0,1)]),(2,[(0,2,4),(2,1,5)]),(4,[(0,2,3),(1,3,4)]),(2,[(0,2,4),(3,3,5)]),(2,[(0,2,4),(1,3,5)]),(2,[(0,2,4),(2,1,5),(3,3,4)]),(2,[(3,3,4),(0,2,4)]),(1,[(1,0,1)]),(1,[(0,1,2),(1,0,1)]),(7,[(0,1,2),(2,0,4)]),(1,[(1,0,1),(0,1,4)]),(4,[(1,3,4)]),(2,[(3,3,4)]),(4,[(0,0,3),(1,3,4)]),(2,[(3,2,3),(3,3,4)]),(2,[(3,3,4),(2,2,5)]),(2,[(3,2,3)]),(2,[(3,2,3),(2,4,5)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,0,5)]),(2,[(1,2,3),(0,4,5)]),(2,[(1,2,3),(0,1,5)]),(2,[(0,2,3),(2,0,5)]),(2,[(0,2,3),(2,4,5)]),(5,[(3,1,2)]),(5,[(0,1,2)]),(4,[(2,2,3),(2,0,5)]),(0,[(3,3,4)]),(16,[]),(4,[(0,0,3)]),(4,[(0,1,3),(0,0,5)]),(4,[(3,0,3)]),(4,[(3,0,3),(2,1,5)]),(0,[(0,2,4)]),(4,[(3,0,1)]),(0,[(2,2,4)]),(4,[(0,0,1)]),(3,[(3,2,3)]),(17,[]),(0,[(0,3,4)]),(0,[(2,3,4)]),(0,[(0,2,3)]),(3,[(3,2,3),(2,1,5)]),(3,[(2,2,3),(0,1,2)]),(0,[(2,3,4),(0,2,3)]),(0,[(0,2,3),(2,4,5),(2,3,4)]),(0,[(0,2,3),(2,4,5)]),(3,[(0,1,2),(0,2,3)]),(10,[(3,3,4)]),(0,[(0,2,3),(1,3,4)]),(0,[(1,3,4)]),(10,[(3,2,4)]),(0,[(2,2,3)]),(4,[(0,2,3),(2,1,5)]),(0,[(2,2,3),(2,3,4)]),(10,[(0,2,4)]),(4,[(0,2,3),(0,1,5)]),(10,[(0,2,4),(3,3,4)]),(1,[(2,2,4),(0,2,3)]),(10,[(0,3,4)]),(0,[(2,3,4),(2,2,5)]),(4,[(0,2,3),(2,0,5)]),(4,[(0,2,3),(0,0,5)]),(0,[(3,2,4)]),(4,[(3,2,3)]),(4,[(2,0,2),(2,3,5)]),(4,[(0,1,3)]),(4,[(2,0,2),(0,1,3)]),(4,[(0,0,2),(0,1,3)]),(18,[]),(4,[(2,1,2)]),(0,[(2,2,3),(2,4,5)]),(4,[(2,1,2),(2,3,5)]),(3,[(0,1,2)]),(4,[(0,1,2)]),(3,[(3,0,2),(0,1,2)]),(3,[(0,1,2),(1,0,2)]),(4,[(0,1,2),(2,0,5)]),(19,[]),(3,[(3,0,3)]),(3,[(3,0,3),(2,1,5)]),(3,[(0,0,3)]),(4,[(2,0,2),(0,0,3)]),(4,[(0,0,3),(1,0,2)]),(4,[(0,0,3),(2,2,5)]),(4,[(0,0,3),(2,1,5)]),(3,[(3,0,2)]),(4,[(3,0,2)]),(4,[(3,0,2),(2,3,5)]),(3,[(2,0,2)]),(4,[(2,0,2)]),(3,[(2,0,2),(2,3,5)]),(3,[(2,0,2),(2,1,5)]),(3,[(1,0,2)]),(4,[(1,0,2)]),(3,[(1,0,2),(0,3,5)]),(4,[(1,0,2),(0,3,5)]),(0,[(1,3,4),(0,2,5)]),(3,[(1,0,2),(0,1,5)]),(4,[(1,0,2),(0,1,5)]),(3,[(0,0,2)]),(4,[(0,0,2)]),(10,[(2,1,3)]),(1,[(2,1,4),(2,3,5)]),(4,[(3,0,1),(2,3,5)])]
def n113_t : Tabs := (n113_C.map (mkCut true n113_Z),[(n113_T,[])],[[]],[6,7,19,22,23,27,28,30,33,35,36,37,38,39,41,43,44,45,46,49,51,52,53,54,55,57,59,60,61,62],[0,1,2,3,4,5,8,9,10,11,12,13,14,15,16,17,18,20,21,24,25,26,29,31,32,34,40,42,47,48,50,56,58,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_tp : TabsP true n113_R n113_T n113_t := mkTabsP (cutsGood n113_Z_ok (by decide +kernel)) (by decide +kernel)
def n113_PM : List Nat := [0x40,0x80,0x80000,0x400000,0x800000,0x8000000,0x10000000,0x40000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def n113_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x20000000,0x80000000,0x100000000,0x400000000,0x10000000000,0x40000000000,0x800000000000,0x1000000000000,0x4000000000000,0x100000000000000,0x400000000000000,0x8000000000000000]
def n113_C16 := toC16 n113_t.cuts
def n113_K16 := toC16 (n113_t.kws.map mkSignedM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_cfg : DagCfg true n113_R n113_T n113_E n113_t 146 147 17179869183 30 34 17179869184 (mkRep 34 30) (2^(30*34)-1) n113_PM n113_QM n113_C16 n113_K16 := mkDagCfg n113_B n113_tp (by decide +kernel)
def n113_P : List (List Nat) := [[34,9,13,0,2,1,7,17,11,14,18,69,19,5,15,35],[20,74,4,80,12,3,76,10,81,82,79,6,89,38,68,100],[30,87,91,8,37,98,23,184,96,93,26,27,29,149,31,92],[28,248,147,163,21,110,417,33,22,59,148,70,151,174,32,150],[152,153,164,173,62,41,483,48,154,165,16,57,25,162,172,178],[104,161,175,207,285,558,53,155,157,158,159,160,176,101,85,482],[40,156,42,167,170,177,179,190,61,271,310,313,315,372,470,1078],[166,168,169,171,180,182,200,202,204,205,212,63,231,232,246,260],[269,270,58,283,284,291,339,356,382,396,416,468,86,119,185,186],[193,203,208,209,210,211,216,138,220,225,229,244,247,254,90,257],[261,263,267,268,275,276,280,281,282,287,290,295,301,305,54,366],[376,377,379,380,383,384,407,408,409,420,421,422,49,430,431,433],[439,445,464,465,474,475,477,479,181,201,214,215,234,236,237,243],[249,250,264,273,277,286,289,294,296,297,298,304,308,312,314,316],[318,322,325,326,327,345,346,350,360,361,362,363,367,369,370,374],[381,385,387,389,392,393,394,398,400,411,415,418,424,428,432,436],[441,443,444,454,457,466,467,469,471,476,484]]
def n113_d3_0 := Packed.states xRoots6 wBank 10 1 [0x491b485]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l3_0 : LevelN true n113_T 3 n113_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n113_P 0 []) n113_cfg (LevelN_nil true n113_T 2) rfl rfl (by decide +kernel)
def n113_d3 : List (List Nat) := n113_d3_0
theorem n113_l3 : LevelN true n113_T 3 n113_d3 := n113_l3_0
def n113_x3 := toC16 n113_d3
set_option maxHeartbeats 0 in
theorem n113_len3 : 1 = n113_d3.length := by decide +kernel
def n113_d4_0 := Packed.states xRoots6 wBank 10 6 [0x1b4c5020051b8c5,0xa040920798a0102,0x1640b3140204c6d3,0x46001662892]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l4_0 : LevelN true n113_T 4 n113_d4_0 := levelStep_fast (nl := 1) (nx := n113_x3) (decHints n113_P 2 [0xe7d]) n113_cfg n113_l3 n113_len3 rfl (by decide +kernel)
def n113_d4 : List (List Nat) := n113_d4_0
theorem n113_l4 : LevelN true n113_T 4 n113_d4 := n113_l4_0
def n113_x4 := toC16 n113_d4
set_option maxHeartbeats 0 in
theorem n113_len4 : 6 = n113_d4.length := by decide +kernel
def n113_d5_0 := Packed.states xRoots6 wBank 10 32 [0x1420414083048d,0x1a08008161e40101,0x4c23c8080145a3,0x4980103280664806,0x40e5100c1900103,0x49818468040400a0,0x5b23c11030643c4,0x38040400a08a0a93,0xf0206e23c051b8a,0x1000824860dc2c9,0x50080803c0141402,0x69396a010101a98,0x400f414101b4b53,0x2040920018e01010,0x200f04d0504c6d2d,0x794e37928538040,0x5050412802cf4124,0x481653804080b205,0xb2d4490005931c4,0x4098b205a0a600]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l5_0 : LevelN true n113_T 5 n113_d5_0 := levelStep_fast (nl := 6) (nx := n113_x4) (decHints n113_P 17 [0xdfdfde20df0e7dac,0x10ffd2d40f40f2d2,0x50f40f50f0e]) n113_cfg n113_l4 n113_len4 rfl (by decide +kernel)
def n113_d5 : List (List Nat) := n113_d5_0
theorem n113_l5 : LevelN true n113_T 5 n113_d5 := n113_l5_0
def n113_x5 := toC16 n113_d5
set_option maxHeartbeats 0 in
theorem n113_len5 : 32 = n113_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n113_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 32) (nx := n113_x5) hs n113_cfg n113_l5 n113_len5 rfl
def n113_d6_0 := Packed.states xRoots6 wBank 10 32 [0x74a47b00850018cd,0x4b98a6211e1a8e,0x201f3352a1ec660,0x4040606698237804,0x203233400190b300,0x1e19a0018c598040,0x4021280333402020,0xfc5a8042500063,0x331cb91f80d2d40,0x17a958ee640065c8,0x50180102cf51fc06,0xc6499a010960319,0x41445000063c4020,0x406a0a010100000c,0x54000e0b50080801,0x98167a820030167,0x4332e480030b9018,0xb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_0 : LevelN true n113_T 6 n113_d6_0 := n113_g6 (decHints n113_P 2 [0x7d7d]) (by decide +kernel)
def n113_d6_1 := Packed.states xRoots6 wBank 10 32 [0x305c242e417080bb,0x760c02e598420b96,0x17004f305c112,0x21e8165a8201e96e,0x400005cf305c0b2e,0x59e20002e099e60,0x4b305c7d2ec0005c,0x482e008247d06a0b,0x7305d2c2ec17030b,0x2e1e9e60b87a009,0x33c4170f4133cc10,0x4a0081c7b02e1e81,0x940c2d425118b50,0x2128165a84a0896e,0x2425090b50943b2d,0x150485682a150067,0x2a108ad0842a29c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_1 : LevelN true n113_T 6 n113_d6_1 := n113_g6 (decHints n113_P 0 []) (by decide +kernel)
def n113_d6_2 := Packed.states xRoots6 wBank 10 32 [0x200c0a3a4180a8a7,0x54019ca150185685,0x2b42a00c0d394000,0x20196a968ee15076,0x6c0b3d403328b520,0x6616600196598200,0x9700850000c7000,0x78fa100245f25c00,0x673346f0f8202f92,0xa101ea1f80a101,0x39c05080143d408,0x404040678040284,0xfc512ac2002cb70,0x24a8005385a28956,0x2c514c0ab0302d2b,0x558042895628a625,0x5101c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_2 : LevelN true n113_T 6 n113_d6_2 := n113_g6 (decHints n113_P 2 [0xefd]) (by decide +kernel)
def n113_d6_3 := Packed.states xRoots6 wBank 10 32 [0x50110d000040b0f3,0x20028087b0040400,0x205a23c05168af0,0x78087b0260596e,0x680d29c00168a704,0x99c7d0ca0495c2,0x1500c0f0053200c,0x4806611763280257,0x32ac020201500d0,0x19a010101219a328,0x30843a2cc0233c24,0x404042638422296,0x206523c023408f0,0x40408466a641094e,0x601a2d418088b300,0x8b85b8300616a0,0x418130b30605229c,0x9983053]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_3 : LevelN true n113_T 6 n113_d6_3 := n113_g6 (decHints n113_P 14 [0xf40f2dac40ffd2d,0x10f10f2dac230df4,0xe50f]) (by decide +kernel)
def n113_d6_4 := Packed.states xRoots6 wBank 10 32 [0x4038fc00808060c7,0x3412802072680d01,0x4d00503001039340,0x207268060640081c,0x40e051340200500,0x100a0081c9300a0,0x10e0140103807498,0x281c868040400207,0x5100c0a3a4020200,0x705680404080669,0x3048be0e0072b402,0x24069e4098585b82,0x400000c0a4c80a0,0x6052120189a051f0,0x3a028f30080800,0x51ec1d0144b1f40,0x5351ed341f41003c,0x1844091740884459,0x10000223c827088b,0x447980011038790,0xd800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_4 : LevelN true n113_T 6 n113_d6_4 := n113_g6 (decHints n113_P 8 [0x15fac15f1ed0f60f,0x20e]) (by decide +kernel)
def n113_d6_5 := Packed.states xRoots6 wBank 10 32 [0x88e30002202cf3,0x7a00044039c60100,0x2b470030bd0685d2,0x200034061ea4b818,0x40112ec1a014113d,0x91e0d002091f83,0xb70680102cf524c,0x2834380227c80269,0x1a044f106825044f,0x1ea498340099a000,0x50440c3d41a004d2,0x2091f83f8185e80,0x3d40c0040b3d40c0,0x2060b65682206064,0x80c334000440c3c,0x7a818320027a8044,0x40c048bc03001170,0x29060615a2f0185a,0x27030b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_5 : LevelN true n113_T 6 n113_d6_5 := n113_g6 (decHints n113_P 7 [0x62f62fc1fc1f2c1f,0x60f]) (by decide +kernel)
def n113_d6_6 := Packed.states xRoots6 wBank 10 32 [0x60309d00808030cd,0x6e0615a698185aa6,0x3540c334d4030b54,0x6728040001872804,0x7853030b50000c01,0x5f0ba2d95e088245,0x4e7260112dc110f8,0x4800089c64c80a08,0x5b38c050445b39c9,0x16e078225b800088,0x42dc11358b71c411,0x6a0400a089ea0885,0x141139c05044143,0x26780a0880e73804,0x481102cb70080804,0x883879020000227,0x4e30001102cf3000,0x22039c60100008,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_6 : LevelN true n113_T 6 n113_d6_6 := n113_g6 (decHints n113_P 8 [0xfe1ff1fe1fac9d1f,0xe1f02]) (by decide +kernel)
def n113_d6_7 := Packed.states xRoots6 wBank 10 32 [0x60e40f004f61b86f,0x2091ec07802091e,0x3f005004123d8350,0x2090287e01000824,0x48ee00001048f600,0x824039dc010020,0x4013d4030040b3d4,0x381e008287a81007,0x30050d0080f004e,0x1ec029ae5b804040,0x5360012d8000f801,0x32478040400a00a0,0x507004842dc023,0x6001345b80404000,0x5c9a004b72680b2d,0x1002059ce6d0165,0x5381f80102c0739c,0x28242e17a090165e,0x6835048f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_7 : LevelN true n113_T 6 n113_d6_7 := n113_g6 (decHints n113_P 16 [0xf21f21f61f02ff1f,0x1f28d21f8d8de20d,0xe20df8d8dd0fe]) (by decide +kernel)
def n113_d6_8 := Packed.states xRoots6 wBank 10 32 [0x20d4b50d412170f5,0x101a96a1a8b85a83,0x83529c35050b50,0x4040246686a0394e,0x48f500013048f600,0x24059ea1b0000,0x4cd1100b2f4c31dc,0x68200796e0101007,0x4b000c7008080c4c,0x20a010066d99a010,0x3035050080800003,0x6a002725b8040400,0x33940304c0b3,0x4138705aa7437936,0x780b3d4000f8133d,0x161e6080585b8001,0x4000b01c3cc10000,0xa828001601678,0x20200]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_8 : LevelN true n113_T 6 n113_d6_8 := n113_g6 (decHints n113_P 13 [0x15f21f70f270f70f,0x75b2d72f8de0f6c]) (by decide +kernel)
def n113_d6_9 := Packed.states xRoots6 wBank 10 32 [0x3a3ccdc03cb7,0x763b8001d0167882,0x1070201003cf54,0x78267a80404020,0x1341c13210b702,0x400007a0a010100,0xf5008080eccd008,0x78260a1ea0801e0a,0x6f1fc851fc9c1f80,0x165b9ba3e892378,0x238c9d0002238cde,0x385b1383b8002904,0x334a7000852dc002,0x6161e6000de5b800,0x3cb703c6f2dc1003,0x738204301e738203,0x1003ce70400f250,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_9 : LevelN true n113_T 6 n113_d6_9 := n113_g6 (decHints n113_P 15 [0xf73f63f82f82f53f,0xf72f792f82f92f92,0x31f82f83f83]) (by decide +kernel)
def n113_d6_10 := Packed.states xRoots6 wBank 10 32 [0x702cf50400f01ce7,0x4e080b2059ea081b,0x2c0739c020400b3,0x538200027879820,0x60f51240029d3d00,0x2f826059ea000be1,0x40b3d40017c113c4,0x2800088707887009,0x3801ce5008000e0e,0x1ce08826059e6000,0x72140b2dc0203c13,0x3e098167a90a0996,0x2ce704c5902cf53,0x209816039ce01026,0x30443cc001100b3d,0x5a86c000887a8001,0x4f303c9e2dc00374,0x11c00018e0027c05,0x4fcb52780b2dc0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_10 : LevelN true n113_T 6 n113_d6_10 := n113_g6 (decHints n113_P 16 [0xf71f20f20f80f53f,0x3f92f12f63f71f31,0xfb5b41f41fa2f7]) (by decide +kernel)
def n113_d6_11 := Packed.states xRoots6 wBank 10 3 [0x51c80d2d4001c8b5,0xa6a016]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l6_11 : LevelN true n113_T 6 n113_d6_11 := n113_g6 (decHints n113_P 0 []) (by decide +kernel)
def n113_d6 : List (List Nat) := (((n113_d6_0 ++ (n113_d6_1 ++ n113_d6_2)) ++ (n113_d6_3 ++ (n113_d6_4 ++ n113_d6_5))) ++ ((n113_d6_6 ++ (n113_d6_7 ++ n113_d6_8)) ++ (n113_d6_9 ++ (n113_d6_10 ++ n113_d6_11))))
theorem n113_l6 : LevelN true n113_T 6 n113_d6 := (LevelN_append (LevelN_append (LevelN_append n113_l6_0 (LevelN_append n113_l6_1 n113_l6_2)) (LevelN_append n113_l6_3 (LevelN_append n113_l6_4 n113_l6_5))) (LevelN_append (LevelN_append n113_l6_6 (LevelN_append n113_l6_7 n113_l6_8)) (LevelN_append n113_l6_9 (LevelN_append n113_l6_10 n113_l6_11))))
def n113_x6 := toC16 n113_d6
set_option maxHeartbeats 0 in
theorem n113_len6 : 355 = n113_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n113_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 355) (nx := n113_x6) hs n113_cfg n113_l6 n113_len6 rfl
def n113_d7_0 := Packed.states xRoots6 wBank 10 32 [0x5140062f447018bd,0x2c069ea0000c0b1e,0x3b402018163b4060,0x45b88e3f80c0b00e,0x4cbd018122f80005,0xf9763300c4f80c1,0x4122f81f0c0bb27c,0x783e1997a090fe0f,0x7f23c7f0c07f0cc7,0x18857a820f95e3e8,0x71985f1981f27c1f,0x760a83e5d83e6293,0x2f41f004bf07c0a2,0x65b83e0a17a0403e,0x7c0d2dc0007]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_0 : LevelN true n113_T 7 n113_d7_0 := n113_g7 (decHints n113_P 49 [0x3233fd3357d5337d,0x25fab47bab536c2d,0x110f4125f40f15cb,0x46c3d250f40fcb1e,0x1183b10f9c1b460f,7]) (by decide +kernel)
def n113_d7_1 := Packed.states xRoots6 wBank 10 32 [0x107c072bc0207caf,0x480317a4f806031f,0x2f81f1fcd3018b70,0x45b8840317a2700c,0x40f90c0e12ecd401,0x710fe200fe0180c1,0xbb010302ed421fc,0x7176018605d86007,0x142f4080c0bd0c01,0x1a5b8001816e180,0x1caf008302bc30,0x641e16e0308c5e86,0x2dc641fc32118bd0,0x5e8101917a19002,0x322dc3205]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_1 : LevelN true n113_T 7 n113_d7_1 := n113_g7 (decHints n113_P 30 [0xb5411cb60fd0f541,0xf350f322ffd3341a,0x4d1f262f1e3c1fc1,0x62f0]) (by decide +kernel)
def n113_d7_2 := Packed.states xRoots6 wBank 10 32 [0x70c8072bc020c8af,0x1c5f8081e17e630f,0xf0b70243c2dc3c0,0xa17a040785e80a,0x83c2bc000f0b70f,0x30286e8780395e0,0x4bd0084a018cf128,0x18fe250005b89401,0x20018bd0084a23d4,0x16e0190e5ea883f9,0x61f4061f8bd00087,0x52031ea4400c5e8f,0x2fc290180d3d4000,0x6031f2638fe03040,0x509f084062dc1500,0xc2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_2 : LevelN true n113_T 7 n113_d7_2 := n113_g7 (decHints n113_P 45 [0x6b33e1f1533d1f41,0x9df1fbce1f06bf1f,0xb02f1e1561f02f64,0x8d21f0311161f444,0x70f70f008d21f66]) (by decide +kernel)
def n113_d7_3 := Packed.states xRoots6 wBank 10 32 [0x60040e3f818018b7,0x6030147c9903f80,0x18013f411018bf0,0x45f000030027b806,0x703900c063f03901,0x2580c5e806030247,0x3018f5018892f4,0x31da0180c069ea00,0x3018073b40200c0,0x60317a4500c5f0,0x5514062f427018b7,0x50069ea0000c141e,0x18f5018c92f4060,0x20400c069ea04000,0x808018cd114062f,0xa1ea0000c0a1ea0,0x4e41fce31fc06034,0x30165e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_3 : LevelN true n113_T 7 n113_d7_3 := n113_g7 (decHints n113_P 46 [0xe0f51353f2e0f05d,0x80090f73f63f282f,0xf83f92f09b73f02f,0xc1f60f2283f80f31,0xe330df692ff1fd1f,0x2f051073b80f31f1,0x63f2]) (by decide +kernel)
def n113_d7_4 := Packed.states xRoots6 wBank 10 32 [0x738c002dc0023cb7,0x6e001c45b8007216,0x18133dc10000063,0x67a86c0000c7a800,0x800018e70000602,0x316e0000c039ce0,0x4e700806034e7000,0x38fea30fe0301a03,0x7f5207f0ec062f54,0x1ca5f0e60317ca48,0x75287f398062f406,0x6ea68fea60fea58f,0x5387f39c7f060292,0x64401a5b8004416e,0x3a47f000e82d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_4 : LevelN true n113_T 7 n113_d7_4 := n113_g7 (decHints n113_P 35 [0xf1ba3b2c9c1b62f,0x1f20f12f271fe1f2,0xf7131f3b61f12f7,0x740df90f001ab508,0x70513]) (by decide +kernel)
def n113_d7_5 := Packed.states xRoots6 wBank 10 32 [0x7000e92dc0039cb7,0x25d90004976a78f,0x5cbb05c042ec800,0x6051760b81c5d82a,0x5c3d2dc17004bf05,0x7516e1e8ee1e8fe0,0x40005cb73ac7f05c,0x38000b9660002e5d,0x3b05c0d2cc17034b,0x1760b83e5d82e0c9,0x12ec17024bb05c12,0x7a5982e1e9760b80,0x3acbb05cea2cc170,0x20717e128085f82e,0x25024b709]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_5 : LevelN true n113_T 7 n113_d7_5 := n113_g7 (decHints n113_P 103 [0xfaadb2f341fa2f27,0x3f74b2ada7d8f293,0x5b73cc5b6c7b0dfa,0x2772245f25b35f72,0xdf33bb0dfcc734e,0x73222c2f2db0dfcb,0x1f23e722e7223223,0xdf724baadfb0df4,0x3c0df2c0df255f0c,0xdf24c0df4c0df55f,0xf26c0df5c0df7bb0,0xe727772277227c0d,0x3e8fb3f5b23]) (by decide +kernel)
def n113_d7_6 := Packed.states xRoots6 wBank 10 32 [0x7000252dc25004b7,0x6e128645b84a0c96,0x2dc15094b7094042,0x25b84a0516e1281c,0x5877095502dc250f,0xa854578540215e6,0x42a028af0a80e2bc,0x68540095e1501257,0x270002a2bc2a00ca,0x15e1501a53800151,0x33d44706cbd0a819,0x2c0d81a7a8000b03,0x801b2fc3306cbd0,0xd97a0a8060d9f2,0x81b2f42106cb709,0x300d96e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_6 : LevelN true n113_T 7 n113_d7_6 := n113_g7 (decHints n113_P 112 [0xd3f25bb3f65fc3f2,0xaad5be8f22e3f702,0x2ada753f2ec0df3d,0xd3f25b5db3f2d74b,0x183e727772e3f272,0x12185fad1275f81f,0xd0df2f3fa5f195f2,0x9ff8f6622f3f81f5,0x709f24e1222f8f10,0xf41f8d21f2b5f211,0x5f93f081fe0f5bb2,0x7cd8f075f8ec0dfc,0xfa3f095f085f853f,0xa5f82d9d0d]) (by decide +kernel)
def n113_d7_7 := Packed.states xRoots6 wBank 10 32 [0x206cf90041b038fe,0x365e88c0d97a0181,0x6cfd0441b2fc0c0,0x2000020d9ee01802,0x306cf5544032f,0x408fe01836069ea0,0x481000b706c0b2f4,0x59ee0007a5b9023b,0x4c1b3dc100001,0x1943b8000d8167a8,0x31fc3b06cbd5487f,0x400696e000c05baa,0x180072bc02180af1,0x23f9d83faa80b16e,0x1c1e2ec0311cbb55,0x2396e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_7 : LevelN true n113_T 7 n113_d7_7 := n113_g7 (decHints n113_P 70 [0x2fe8ff3f70fb3f6c,0xdfbcc3f6b2c0dfa,0xf0cc5b65f7b0df5d,0x9f0bd0dff8f0ad0d,0x307d3fbb0df30700,0xb35f2273232ad0df,0xfcb0df35f7745f25,0xfc2f45fdb0df5bd5,0xe7bd0df1e724e7d5,0x341b5fe3f02322]) (by decide +kernel)
def n113_d7_8 := Packed.states xRoots6 wBank 10 32 [0x7008472bc47034b7,0x685b9963f88e0395,0x1caf008742bc001,0x6028ce5b9983f8e8,0x3c0219caf000672d,0x10a00b19e3380e5,0x8f5587f140002dc,0x1da5baae3f80428,0x16048be060162dc0,0x4e0b16e2702c5f0,0x2dc00560b73b87f,0x585b800ac96e7700,0x39c020001639c003,0x40b01a738000b00e,0x347f0580d01ce700,4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_8 : LevelN true n113_T 7 n113_d7_8 := n113_g7 (decHints n113_P 40 [0xbcdd0df06bdd0df3,0xdf03ed0df339d41,0x114b7dfd0df47ded,0xdf20f0111fd0df44,0xdf3b0e0df9c1bdd0,0x713bfd0dfed0]) (by decide +kernel)
def n113_d7_9 := Packed.states xRoots6 wBank 10 32 [0x31fc73058be5687f,0x83e97e020245f2b,0x3bc1f2f4660109f0,0x61f83e5783e1017e,0x7c040f8be07c2d2b,0x579300216e4c0085,0x4bf0cca12f55c010,0x195e050665d84050,0x5d1fc2d0ccaf0fc3,0x17a0a8665dabc3fa,0x32dc330a0bd00c33,0x66578660696e0006,0x28af0cc072bc020,0x279800020147985a,0x7c04028eb0100a03,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_9 : LevelN true n113_T 7 n113_d7_9 := n113_g7 (decHints n113_P 36 [0xf2e0df125f5be5f3,0xadcb25fab040dfe5,0xb5ba3e0df304f15b,0xdf41f2e0df15aad5,0x60df34135bb2f3e0,0x533]) (by decide +kernel)
def n113_d7_10 := Packed.states xRoots6 wBank 10 32 [0x4028eb0102d028eb,0x7602014039d60100,0x2ec04070be00c0a2,0x5b8082915e02044,0x34af0fc1d2bc1d08,0x780fe0e8385f03a1,0x49d074af074222ec,0x383a0096e0e8a457,0x2f0081d2bc00074b,0x15e1f8405783a039,0x701404080f70b420,0x7e788405fabe1017,0x80bf024202dcf11,0x21016e100505f806,0x142fc08080bf01,0x1016e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_10 : LevelN true n113_T 7 n113_d7_10 := n113_g7 (decHints n113_P 51 [0x513391315332551,0x5f1cb4e0df5a1bdb,0xe5f35b5bf5fac5bf,0xac8b25b5b3e0df5b,0xb24f14f6e0df5bac,0xb314f9e0df6e0df5,0x19f5b8]) (by decide +kernel)
def n113_d7_11 := Packed.states xRoots6 wBank 10 32 [0x3080072bc02080af,0x560205a578082617,0x14043bc3f054043,0x7387e0205e7787e,0x7c04034e70fc0001,0x4a80857808b015e1,0x4040b4eb011612bc,0x69ce02808169de0a,0x40b40d39c000102,0x15e0485a5792a378,0x529c000b4af0b401,0x5b85a0694e0005,0x10bb154042f8a20,0x5196eb1008578ac,0x68511ec04144bb00,0xa8087582a020467,0x540401ceb008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_11 : LevelN true n113_T 7 n113_d7_11 := n113_g7 (decHints n113_P 59 [0x35b040df9e0df24f,0x1a360dff5fbe0df5,0xfcb5c504f1cb11cb,0x1139fa11181b5b29,0xa4e1a39f1ee0dfa1,0xdfa1b15313a1b11,0xf0f0dffe0df29fbe,0xdf1f0df2f0df1f0d,0x2f0]) (by decide +kernel)
def n113_d7_12 := Packed.states xRoots6 wBank 10 32 [0x70100c2f41a010bd,0x720217c02808009e,0x10312fc0f010bf0,0x6388085f8ea0217c,0x2005010fd0102c2f,0x21ee028080a1fa0,0x402014043bc00014,0x7ac63f80a0200e77,0x2f3dc3a010bf5907,0x2cc3faca3f800020,0x5010be5a07f59c7f,0x100219e020ec5f09,0x2cbf040042f8020,0x21ec000265b808,0x5c000101c3d81000,0x87b800078087,0xd8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_12 : LevelN true n113_T 7 n113_d7_12 := n113_g7 (decHints n113_P 55 [0xacee0dfbc3daad3d,0xf6e0df49fdc5ba5b,0x24f49f5f0df14f06,0x15ab55155b06f34f,0xf9e0df260f11041,0x5f0df1c3d06f16fa,0xf1c6d5b8b20f219f,0x49f59f5b3fb59]) (by decide +kernel)
def n113_d7_13 := Packed.states xRoots6 wBank 10 32 [0x413cf70000402cf7,0x4e01000021ce0000,0x100d39c00010073,0x5f0080680e73804,0x686f0105a2bc6801,0x120125ead20215e2,0x421024b7024f22f4,0x50122a13e7981257,0x15024ee05403024f,0x1f40a812039dc010,0x5014013d81500c01,0xe770040a8027702,0x2dc240dcbd054010,0x65b8481197a1086e,0x38bb054122ec2108,0x7d82a0181e7d8066,0x4030acf9054030c4,0x402a019f20a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_13 : LevelN true n113_T 7 n113_d7_13 := n113_g7 (decHints n113_P 45 [0xdf8acb69f1bfb6d,0x88115c88511f0fbf,0x9f04f16f230df34f,0xdf9cf0df91bf0df6,0xeac3ac36f26fdf0,0x6fdf0df029ff0df9,0x46f001df2]) (by decide +kernel)
def n113_d7_14 := Packed.states xRoots6 wBank 10 32 [0x500ceb05403050f9,0x7e0a806039d60102,0x14242f4f41fca41,0x2120565e8481797a,0x3c24050bd020242f,0x5e8480395e010485,0xbd090f42f424290,0x597a678485e848b5,0x242b441090bd0916,0xe568480397a010,0x50e8bb084052dc24,0x761085e5bad83f82,0xacb75b47f054772,0x1096e0a88a5d842,0x808054cf3407f02,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_14 : LevelN true n113_T 7 n113_d7_14 := n113_g7 (decHints n113_P 57 [0x1df302201df46f22,0x44f90f301df41430,0xb1e89b8890f44f88,0xf3056f236f5d09b9,0xf11601df25012056,0x46f79f4066f0601d,0xdf279f166f2301df,0xa0f901]) (by decide +kernel)
def n113_d7_15 := Packed.states xRoots6 wBank 10 32 [0x12dcf51fc21050b7,0xe578041095e2084,0x84b7084a42dc210,0x2b796e109ea5badc,0x5712dc215c0b708,0x104253ae41096e1,0x42101ca7084072dc,0x211e010a847ae637,0x7523c545d08f01c5,0x8405176328de2a2,0x61fcf61fc42004bf,0x102117a210565eae,0x8422bc42050bd0,0x60c0125b8840395e,0x60012d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_15 : LevelN true n113_T 7 n113_d7_15 := n113_g7 (decHints n113_P 71 [0x6f8856f08a01df50,0x891b1e89b81bd2f6,0x8514e81228188a18,0x14b881819b8819b5,0x1dfff0dfcf0df3e8,0x2e8c30df901df820,0x76f41476f5b5b6c1,0xe2f5b64f54f386f]) (by decide +kernel)
def n113_d7_16 := Packed.states xRoots6 wBank 10 32 [0x72dc18014b71707f,0x30578820c16e0c05,0x74b7060072bc020,0x1b96e0c0385b830,0x50182dc18120b706,0xc1ec5b8301196e1,0x418170b75dc182dc,0x38301596e0c2f05b,0x37060142dc08060b,0x16e0c2f45b830bc9,0x72dc02060a75ec18,0x1c758300394e0c00,0x280e01ceb0080a0,0x20081c7b04407176,0x38ee02422038fa02,0x481c039dc010120,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_16 : LevelN true n113_T 7 n113_d7_16 := n113_g7 (decHints n113_P 32 [0x11df886f500e2f0,0xfe2f8211df5b89f0,0x89b81b74f96f8896,0xf2f0df1f0df91b1e,0x99386]) (by decide +kernel)
def n113_d7_17 := Packed.states xRoots6 wBank 10 32 [0x70300e2f41a038bd,0x2071fc02802071e,0x3f81a0040e3f01a0,0x81c7e0180081c,0x38fe01401038f603,0x81c0a1fc040020,0x73b8020040e3b8,0x71762601c5d80207,0x7d02005038fd1580,0xa071de0281c0a1,0x41fc05038073bc02,0x1c67afc3fafa3faf,0x3dc03028f9008080,0x26881457afe0516e,0x7d801fc031000a3e,0x1417a018805eb023,0x142f408100bd100,0x20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_17 : LevelN true n113_T 7 n113_d7_17 := n113_g7 (decHints n113_P 61 [0xb8b64f6b5d5d54f7,0x6f99fa6f7b3fa6f5,0x711dfa6f6b611dfa,0x11dfb3fac7ac8bac,0x4fd6fc6fb6f1eac6,0x4fd6f9c6f94fb6f8,0xb6f89f84f9730df9,0x384f91fd6fc6f91f,0x5d91f94f96f176f2,0x4e6f322fa9fa9f]) (by decide +kernel)
def n113_d7_18 := Packed.states xRoots6 wBank 10 32 [0x71000d2dc00100b7,0x7e2000e578042015,0xc132fc381f4381,0x6010265780a0996e,0x60b76087f04c072b,0x395e010f0578003,0xf82dca5000b71e0,0x78145f8140917c00,0x3028fb028312fc0,0x1e600006051e6000,0x100c0a3e8030280d,0x14091f4050245d87,0x3ec0303c0a3ec030,0x6050567c80605062,0x50f902003028f900,0x1006051d6018140,0x3028073ac]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_18 : LevelN true n113_T 7 n113_d7_18 := n113_g7 (decHints n113_P 43 [0x21df22f20fe6f41,0xac8b232f5bf6fb9f,0x9f241021df2a4f5b,0xb421df15ff6fdb3b,0x1df71e32f521df25,0xfc9f215f15f50f42,0x207f2207]) (by decide +kernel)
def n113_d7_19 := Packed.states xRoots6 wBank 10 32 [0x31380a2ed83028bb,0x3c039d6010140f1d,0xb0bf0f80a2f80a0,0x3f800028147b814,0x680a2ec3a028bf61,0x428fe00014179ee1,0xbe6187f1dc0a2ed,0x519e228145d89a05,0x3f0281c2f8020200,0x20000147b014059,0x7028f70000a070f6,0x6e1b000051ee0001,0x284f3dc000280b3,0x4738000505c79800,0xa01ce70080002,0x39ce01014069ce0,0xbd1540a2f80a034,0x1f219]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_19 : LevelN true n113_T 7 n113_d7_19 := n113_g7 (decHints n113_P 29 [0xe9f232fd9fdca4f0,0xfe6f22c9f2d9f32f,0x21dffbf9f36d4c07,0xbd9ffb6df9f5b4c5,0xb21df3]) (by decide +kernel)
def n113_d7_20 := Packed.states xRoots6 wBank 10 32 [0x7620092ed87024bb,0x6e231f45eb120495,0x62c7f6287f004462,0x60108c578002316e,0x6c09148af118072b,0x53000049e65303a5,0x401088b7088fb2ec,0x3b183f8000484479,0x3b00c222ec2204cb,0x166000445b8440f1,0x72bc02088af00022,0x2738120896e1100,0x240101ce7008090,0x43fb1a3f8125396e,0x24122f839024be63,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_20 : LevelN true n113_T 7 n113_d7_20 := n113_g7 (decHints n113_P 54 [0xc21df413e8fb21df,0x317f3386fc21dfdb,0x5b5be21df2db17f3,0xf33db0e4c33f21df,0x31df231df5b27f0a,0x1af89531df1af5b3,0x37f517f33531df99,0x6ce21df32d235]) (by decide +kernel)
def n113_d7_21 := Packed.states xRoots6 wBank 10 32 [0x6024b763c7f3f07f,0x7ec80fe41812578b,0x6447f09c092dcfd1,0x45f0ea0497cc90fe,0x7d941fd931fc090f,0x3b17c268125f32a3,0x4f600808024cf024,0x120e1ec0800004,0xb3dc36000093dc0,0x40001273800048,0x6024be0000901ce7,0x7ecb0fe049505f1f,0x65c7f14c092dcff1,0x25f0d00497ccc0fe,0x5502]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_21 : LevelN true n113_T 7 n113_d7_21 := n113_g7 (decHints n113_P 32 [0xf3430f21df150303,0xd231df27f30af2d1,0x31df9b1af8331df6,0x33d2f31b01335]) (by decide +kernel)
def n113_d7_22 := Packed.states xRoots6 wBank 10 32 [0x5068112fc1a030bd,0xa009ea0d006009f,0x4af1c0012fc1a0,0x45e8000d0027b92e,0x4fd068112f47906,0xd04a009ea0d0e00,0x5993b41a25c013b4,0x68000d0027a83400,0x101ced0081a004e,0x185f8000d16a0d0,0x4004fd174012fc11,0x6e02818009ea0181,0x1e40c2f400030013,0x2800185e8220617a,0x305d004fd2080c2f,0x9ea06064009ea0,0x402030013b400030,0xba3f8180080e76]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_22 : LevelN true n113_T 7 n113_d7_22 := n113_g7 (decHints n113_P 116 [0xfc3f731dfa6f2f2f,0x13f3aff2f03fbc2a,0xb3af25b4aff2f65f,0xaf25b6c13f731df5,0x5b5af5b03fd31df2,0xad7f2f7754ff31df,0x6af141df041df0ba,0x4af041df731dff2f,0xf5b99f141dfc3f5b,0x4f6b03fbc341df2a,0x24bbc441df5b6af5,0xcf2f7af22772e29d,0xf7afc3f5b9af8af6,0xdf5be2f03f5b611d,0xb6b941df6b64f841,0x1dfb41dfa41dfbc6,0xc3f5b9aff2f8afc4,0x11dfd41df5b941df,0xf5bb41df64f203f7,0xb5329dc41df2e41d,0x41a]) (by decide +kernel)
def n113_d7_23 := Packed.states xRoots6 wBank 10 32 [0x42f403030bd4047f,0x505e8180f17a3501,0x30bd0302b2f40c0,0x616e060285e810,0x30072bc02030af00,0x4d0185e8182e97a0,0x40c404bd0319b2f5,0x69aa0617a063385e,0x3d0dc0c2f40c674b,0x17a000185a818119,0x42f40c160bd0980c,0x18568181717a3481,0x1cad030072f4020,0x2009eecf0025f818,0x3c79000013cc7901,0x2d8025]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_23 : LevelN true n113_T 7 n113_d7_23 := n113_g7 (decHints n113_P 56 [0x6b051dff41df022f,0x51df6b22fbc151df,0xdf6b9db4f414b4f2,0xd451df970dfbcf41,0xbbc651df6b551df9,0xf6b6b851df751df6,0x40dfb51df6bbafaa,0xafbcbc9d851df6b9,0x10dfbaf1ebc9dbca,0xdfa8b5bac8b5b6c8,0xa41]) (by decide +kernel)
def n113_d7_24 := Packed.states xRoots6 wBank 10 32 [0x1004f301411004f7,0x3e5f8222e97e0002,0x441d2dda01fc116,0x6088b6579320895e,0x5c110a0bf00c112f,0x5f8100897e028225,0x4b3000112dc11050,0x395e010225780008,0x3f00882004cf0440,0x27f0fe3f8fe009,0x23f801048bf0e403,0x6e008245f0060082,0x3c012dc0303c013,0x6009fa02806009ee,0x5c03004143f40800,0x180277800018027,0xc0101cef008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_24 : LevelN true n113_T 7 n113_d7_24 := n113_g7 (decHints n113_P 150 [0xdf6afac7af3af65f,0x1df830dfc51dfb41,0xf33f51df13fcafd5,0x61df061df1898b17,0xdf261df1d51df151,0xdfcafc4fc51df361,0xdf7661dfac38b561,0xc4facaca261df061,0xbffafeafdaf761df,0x1b33eafc61dfdaf0,0xc8bd61dfc4f1c1ca,0x47f361df161df331,0x3bf2bf071df5b1bf,0xc61dffaf371df589,0xbf991cb2bf830df,0xaf437fc41df4b3bf,0x23f6c2d282f5b6c8,0xf36c55f571df5d5b,0xf6ff41df9af4af4b,0x67f57f771dfc51df,0x23f87f77f6ca71df,0xb2d5b5bf26f571df,0x5bacac5b5bc4f0e5,0x1df5ba7f97fd4fec,0x67f6bfd4f57f5b77,0xf5bf5b1ca71df97f,0x5b87f6bfa7f77]) (by decide +kernel)
def n113_d7_25 := Packed.states xRoots6 wBank 10 32 [0x12bc5e004b76847f,0x4e0096e6b8fe4180,0x6887f01401078f70,0x6388025b87c0097c,0x4a92dc00004283d,0x28027a8021616e0,0x4e701401050f5020,0x2802039ce0100a00,0x7f2a8012dda31fc0,0x27b89a0097c6c8,0x700808004cf02000,0x9ec000020a1e,0x70f60041c2dc100,0x61b000009ee00002,0x40b2dc000040b3d,0x39ce01000009ce0,0x4a82f800004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_25 : LevelN true n113_T 7 n113_d7_25 := n113_g7 (decHints n113_P 127 [0x151df20051df236b,0x70df281df1c5132,0x281dfec5b0251df2,0x61df27bfcaf26b5b,0x1df76b5b7bf5bac5,0xacac761dfa4f5b48,0xaf28bfd4fb6fdaf2,0xd6f4bfaf297fc6fe,0xb5b84f0bf28bfa7f,0xdfd4f2681df6b226,0x2c61dfb4f29bf781,0xbf8bf6bf94f681df,0xbf8bfb5b347f97f9,0x71df6dabfecfb5b1,0xfb81dfbbf5bfbfb0,0x1df25af5b5be4fe2,0xfbfb63fd61df6d84,0x1dfe20dfe20df5bf,0xdf2bf8aaf2cbfd8,0xf9bfd81dfa7f3bb2,0xf5b3bf9bbaf2f20d,0xcb]) (by decide +kernel)
def n113_d7_26 := Packed.states xRoots6 wBank 10 32 [0x51fc53004b76907f,0x7e2a8025f34c3fb4,0x4c2dda71fd021,0x6000985980026176,0x5c4c064bb1300d2d,0x3fa060016e0014e5,0x504000b74107f6a0,0x28fed48fe002045b,0x37000ab2ddaa1fd0,0x16e001245b956069,0x741c7f6ac7f41800,0x7e0020a5ba0e0016,0x27c340002335dac1,0x30846]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_26 : LevelN true n113_T 7 n113_d7_26 := n113_g7 (decHints n113_P 40 [0xf1e31530b51dfa13,0x151ba1b10aaa360d,0x1ba1b101a11a3010,0x3a105]) (by decide +kernel)
def n113_d7_27 := Packed.states xRoots6 wBank 10 32 [0x400cbd6b87f6b47f,0x6ed78fe1a04e5b95,0xb74207f000ac2,0x20016e002105bb60,0x7db11fc61034b718,0x5a15ed98c257b643,0x5b61fc346d4b7185,0x3b6e1197a001405b,0x32edb91fdb808cb,0x5b8ac0f1762b0,0x76e87f1580d2dc56,0x123f84e1196edd8f,0x1bc2dd09000b74,0x5c119ae]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_27 : LevelN true n113_T 7 n113_d7_27 := n113_g7 (decHints n113_P 25 [0xba0150160df31ab5,0x1ba510025118a1b1,0]) (by decide +kernel)
def n113_d7_28 := Packed.states xRoots6 wBank 10 32 [0x72f86600c9f6f47f,0x625f8720797e1c83,0x392ddbe1fc390,0x601072578720696e,0x783500cb70e4072b,0x5f81e0917e300245,0xbf6fc122dc31048,0x28fe1a8245b86a09,0x3d014122fc351dc3,0x17e090285e810091,0x52dc00048b700012,0xe578040915e0901,0xc4b700c0b2f4120,0x62217e5681e5f81e,0x1107f03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_28 : LevelN true n113_T 7 n113_d7_28 := n113_g7 (decHints n113_P 81 [0xf9b8006c23ff81df,0xd6c7dbf571dff81d,0xc191df5d4bf1e6c2,0xf291df4bf0c0df36,0x1df5b6c25b6c391d,0x2b7f691df591df49,0x1df2771dfd7fc7f7,0x7fb7f2a91df57f69,0x7c6cdbfa71dff6f6,0xcd91dfc91dfebf22,0xdf70e6c3e91df6c6,0xa91df77fc7f92421,0x35bfdbf387fd7f92,0x5b2dfbf5b5b]) (by decide +kernel)
def n113_d7_29 := Packed.states xRoots6 wBank 10 32 [0x50200f2f40f02cbd,0x5e0001e5b81e0a17,0x1fc0f01caf0080f2,0x1897a028625bb80,0x312dc31050bd02,0x1880e578041895e0,0x40333c4b00c14374,0x58005bb823f80425,0x2e00cbd0084b23c4,0x17a001125bb843f9,0x5000030acf500c8b,0x62697a01856069e,0x33d40336cbd0,0x6668100181a7a810,0x3050f50080800,0x197e0181a0a1ea0,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_29 : LevelN true n113_T 7 n113_d7_29 := n113_g7 (decHints n113_P 70 [0x4f4f72fd4f5bfbf3,0xf4f41a7f75bbd97f,0x115640cf230cf35b,0x144114b73f3a1df2,0xe7fc9f32e13a1df1,0xfa91df60f08ff7f0,0x2218f18f6bf07f46,0x18f18f6e7f0cff4f,0x5d0060e18f08ff7f,0x36fbd]) (by decide +kernel)
def n113_d7_30 := Packed.states xRoots6 wBank 10 32 [0x304cf70400000cf7,0x6a1b000019ea0000,0x339c0000c0b3,0x2738000180e73804,0xc0d01ce70080303,0x7e16ee20fee18fe0,0x5c61fc5e714b7178,0x79140395e0111457,0x482bdc7138af3787,0x9c5780a2717e273,0x74287f138072bc02,0x5e0104e5784e0296,0x2dc273f4b709c072,0x45b84e8516ee484e,0x2cb709c0f2dc2736,0xe504e5b84e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_30 : LevelN true n113_T 7 n113_d7_30 := n113_g7 (decHints n113_P 55 [0x6ffb7a1dfbd521df,0xdf32f1cf5b1cebf3,0xfbd91df39a1dfc91,0xf71f7f3b3a1df1cf,0xdf5b2051df26b08,0xbaa1df525ba51807,0x8aa8f21df037021c,0x4f75be4f5bba1df2,0xe]) (by decide +kernel)
def n113_d7_31 := Packed.states xRoots6 wBank 10 32 [0x709c0729c0209ca7,0x183f8048591ee58f,0x1d40d2dc001d4b77,0x45b8001f17ee68fe,0x44b70f80d2dc000f,0x141ee140165e8003,0x40004c283dc10000,0x3b9c3f800140167a,0x292ddcf1fc00430b,0x3a05f80a2217e001,0x30002c2dcd81fc05,0x100000a7a8001616,0x50f500808014cd0,0x608000029ee0000a,0x5070f7040052d,0x1b000029ea0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_31 : LevelN true n113_T 7 n113_d7_31 := n113_g7 (decHints n113_P 88 [0xe891b288281b2288,0x2cf7bf6b003e8441,0xf5b2cfbd73da1df2,0x81df35b5b272da1d,0xb33dc49fa4f28f34,0x2e748f75b3cf38f5,0x191f06f7d1f2b1df,0xf1117227f4f118bf,0x38fbd73112212b1d,0xf5ba28fbd5f0dffb,0x73c]) (by decide +kernel)
def n113_d7_32 := Packed.states xRoots6 wBank 10 32 [0x14e70000502cf5,0x7e0000a039ce0100,0x7487f0010d2ddd11,0x66e0745f8008716e,0x3cb72587f0e8962f,0x1d166000745b8740,0xf7040000bcf7000,0x5e059ea0005e0e,0x2f2ddd41fdd31fc0,0x3aa3f95e0696e001,0x52dc0022cb77587f,0x7e878feeb8fe4581,0x34b7000772ddd81,0x6880fe001545b8ee,0x440002d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_32 : LevelN true n113_T 7 n113_d7_32 := n113_g7 (decHints n113_P 42 [0xbb20df7248f5bfb3,0xe9f3b1df722b1df3,0xf4d733b1df6c2d32,0x5b1df2335b4cf3d9,0x6b55b1df4cfbd1e2,0x106b1df32]) (by decide +kernel)
def n113_d7_33 := Packed.states xRoots6 wBank 10 32 [0x32f5d91fc0043cb7,0x2696eed0fe1d85,0x2dddb1fc4d034b70,0x3f8ec0696e000ec,0x200033c45000bb21,0x7b810080007b8040,0x3cf50200004c,0x28005b8004216e04,0x8000c7114002cc4,0x1a6388a0696e010,0x41fc080ecbd00808,0x100c99e228325dbb,0x1de2dddd1fc020,0x60a1ee080000a1ee,0x740003c143d40004,0x2915e1d8285]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_33 : LevelN true n113_T 7 n113_d7_33 := n113_g7 (decHints n113_P 87 [0x9bf33781df0473b1,0xfb58f122b1df2f4f,0x6cfab1df5cf8b1df,0x33b7cf72f75cf58f,0x2233283fab1dffb0,0xfa0f6cf8b1df231f,0xf3b3b2f7f27cfa0,0x3b2e122a0f22112a,0x4e17708f11780f11,0x60df323b68f2268f,0x1df3bfb1dfeb1dfa,0x147fb1dfeb]) (by decide +kernel)
def n113_d7_34 := Packed.states xRoots6 wBank 10 32 [0x70d81d2fc10074be,0x5e0801e5f83a0597,0xb72c07f218002,0x395e0102057820,0x3c1c2fc13070be04,0x5ba223f89e0e17e0,0x4af0081c2bc00070,0x417a000be5e83803,0x442fc1302cbf0003,0x5786c0797a000,0x102cbf13c0b2f49b,0x6e460fe460165f96,0x2bc0202caf0000b2,0x7b0008917e0580e,0x3c0b70001d07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_34 : LevelN true n113_T 7 n113_d7_34 := n113_g7 (decHints n113_P 55 [0xff50df1c1df0c1df,0xbbd136f2c1df5b19,0x9bcb153c1df81baf,0xb82c1df5b5b0c1df,0x50df5b1c1df22f79,0x14c1df6cfbf5b5bf,0x1dff50dfe4f4c1df,0x1df4126dfb15305c,0x27f35bcbf272fd8]) (by decide +kernel)
def n113_d7_35 := Packed.states xRoots6 wBank 10 32 [0x74223cc1d04cb7,0x247393a0003a7380,0x2dc00148a70001d1,0x6080000e9ec0803a,0x740b3dc360001d3d,0xe9ce3103a5b8000,0x4000740739c02000,0x99ec080385b,0xf2dc100000f3dc1,0x9e7b8200596e080,0x7040002c0f704000,0x20003be7b8005816,0xa704086000e70,0x5b820001287390c,0x1c020400039c0078,0x2225b8200000e7,0x13070b7784002dc,0x78387b800098387b,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_35 : LevelN true n113_T 7 n113_d7_35 := n113_g7 (decHints n113_P 112 [0x8cf7c1df8cf27f33,0x11ab20df7c1df1ba,0x231df9cf0af8c1df,0xb1af331df6dac1df,0xf3531dfacbbc1df1,0xc1df38f5bfb5b347,0x5b5bf9f59f36ffbc,0xc1df28fdc1dffbfb,0x8feb1df58ffc1dfe,0xd0efbbcfacf88fa7,0xfb6dfbfbd5f71f2b,0x33ffbafbccf05f1e,0xdfbdfbbd4cfbddcf,0x11aa1bfb78ffb8d1,0xbafb88faa9d1dfaa,0x20df8b1df33facf1,0xfdcfbcfcba1b98fd,0xbdfb5b1bf9cf8c1d,0x3cf5b]) (by decide +kernel)
def n113_d7_36 := Packed.states xRoots6 wBank 10 32 [0x2070b70004f070f7,0xe7380400038738c,0x5f04cf70001c0,0x2f96a000be099ea,0x4cf50003804cf700,0x5a8001c16e000700,0x400044133cc000e0,0x3000099ee078265b,0xb2dc0004c0b3dc3,0x1ce01000099ce098,0x2b40f3dc0004c07,0x1e221ee0015a5b80,0x2cf5000442dc000,0x20001e161e60001e,0x80f2dc360000f3d,0x39ce01000079ce3,0x4b7001e22dc0003c,0x59ee4d80053800f1,0x2c40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_36 : LevelN true n113_T 7 n113_d7_36 := n113_g7 (decHints n113_P 140 [0xbecf5ba8f3bcc1df,0xcf5bb8f20fa8f6d5,0xf5b6da8f22772e2e,0x1df5bc8f2a8fed1d,0x1df0e1df22f22fed,0x2f5bc8fb8f47f31e,0xbc4f0e5b25bbd5b4,0xa4f5b6d5bacac5b5,0xf6d5bb0ffb1df5cf,0xf5bfbfb071dfac1d,0x5b5b5e1dffcff50d,0x42fed1df2ecffbfb,0xf1cffbfb12fd61df,0xdf8e1df7e1df6e1d,0x20df2bf0e1df29e1,0xdf6cf8e1dfb0f3bb,0xdf5b3bf1e1df2c20,0xae1df5bbdbd5b9e1,0x1dfce1df5b2be1df,0x8f5bfbae1df36cae,0x8f5bdc1dfbe1df34,0xe1dfde1df7ce1df4,0xf3bb20df7b0facfe,0x9a1df2e275bbcf7c,0x6dfb22112]) (by decide +kernel)
def n113_d7_37 := Packed.states xRoots6 wBank 10 32 [0x2300b3dc002c4b7,0x400016e001185b80,0x2cb70004f02cf53,0x67380400016738c4,0x5c00790b70000b01,0x5bbca0016e002245,0xb7001e72dc00798,0x516ef48005b800f4,0x6b2dc00278b7001e,0x16e31000171ae003,0x62dc00154b700068,0x1a5b8d00696e0015,0x8b22bdec1fc550,0x657bda3f9640395e,0x387f2cc072bc022c,0x41d95ef]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_37 : LevelN true n113_T 7 n113_d7_37 := n113_g7 (decHints n113_P 61 [0xdb02fbfe1df6d20f,0xe1df0f1df072ca1b,0x1df1f1df3b5b1dfd,0xf72f8e1df33f3b0f,0x1b4ea25b29e1dfdc,0xdf3b2f1df2a1bdb0,0xb23f1df31f1dfee1,0xf340df33b01ba3c3,0x8f412d3208174f1d,6]) (by decide +kernel)
def n113_d7_38 := Packed.states xRoots6 wBank 10 18 [0x1fdef1fc3b01caf,0x663fbe43fbe23fbe,0x14df42dc533fcb77,0x63995efb0fefa8fe,0x75f91fc737e0af7d,0x3fbf41716e3905c5,0x7ec7f1c87d1c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l7_38 : LevelN true n113_T 7 n113_d7_38 := n113_g7 (decHints n113_P 14 [0xf51155f1dfa11b15,0x90f90f4f1df3f1d]) (by decide +kernel)
def n113_d7 : List (List Nat) := (((((n113_d7_0 ++ n113_d7_1) ++ (n113_d7_2 ++ n113_d7_3)) ++ ((n113_d7_4 ++ n113_d7_5) ++ (n113_d7_6 ++ (n113_d7_7 ++ n113_d7_8)))) ++ (((n113_d7_9 ++ n113_d7_10) ++ (n113_d7_11 ++ (n113_d7_12 ++ n113_d7_13))) ++ ((n113_d7_14 ++ n113_d7_15) ++ (n113_d7_16 ++ (n113_d7_17 ++ n113_d7_18))))) ++ ((((n113_d7_19 ++ n113_d7_20) ++ (n113_d7_21 ++ (n113_d7_22 ++ n113_d7_23))) ++ ((n113_d7_24 ++ n113_d7_25) ++ (n113_d7_26 ++ (n113_d7_27 ++ n113_d7_28)))) ++ (((n113_d7_29 ++ n113_d7_30) ++ (n113_d7_31 ++ (n113_d7_32 ++ n113_d7_33))) ++ ((n113_d7_34 ++ n113_d7_35) ++ (n113_d7_36 ++ (n113_d7_37 ++ n113_d7_38))))))
theorem n113_l7 : LevelN true n113_T 7 n113_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n113_l7_0 n113_l7_1) (LevelN_append n113_l7_2 n113_l7_3)) (LevelN_append (LevelN_append n113_l7_4 n113_l7_5) (LevelN_append n113_l7_6 (LevelN_append n113_l7_7 n113_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n113_l7_9 n113_l7_10) (LevelN_append n113_l7_11 (LevelN_append n113_l7_12 n113_l7_13))) (LevelN_append (LevelN_append n113_l7_14 n113_l7_15) (LevelN_append n113_l7_16 (LevelN_append n113_l7_17 n113_l7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n113_l7_19 n113_l7_20) (LevelN_append n113_l7_21 (LevelN_append n113_l7_22 n113_l7_23))) (LevelN_append (LevelN_append n113_l7_24 n113_l7_25) (LevelN_append n113_l7_26 (LevelN_append n113_l7_27 n113_l7_28)))) (LevelN_append (LevelN_append (LevelN_append n113_l7_29 n113_l7_30) (LevelN_append n113_l7_31 (LevelN_append n113_l7_32 n113_l7_33))) (LevelN_append (LevelN_append n113_l7_34 n113_l7_35) (LevelN_append n113_l7_36 (LevelN_append n113_l7_37 n113_l7_38))))))
def n113_x7 := toC16 n113_d7
set_option maxHeartbeats 0 in
theorem n113_len7 : 1234 = n113_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n113_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1234) (nx := n113_x7) hs n113_cfg n113_l7 n113_len7 rfl
def n113_d8_0 := Packed.states xRoots6 wBank 10 32 [0x7018162f406058bf,0x3e3f80c0f97e0b0f,0x18e12fc9f018bf0,0x45f8603f80c1817e,0x183c2fc321fc060c,0x3f8940317e1e0fe0,0x4871fc0621cbf128,0x78080317e1480c5e,0x3f0180e2fc15018b,0x17e0480c5f80c051,0x32fc34018bf01801,0xc5e8060317e0304,0xa0bd0181e2fc030,0x317a0280c5f80c,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_0 : LevelN true n113_T 8 n113_d8_0 := n113_g8 (decHints n113_P 493 [0xb7d0b6636bbb6622,0xf40f2d660bfd6b6,0xf000b6b0b2250f1,0x114ab55abbb33bb6,0x1f066bbd0f2620b4,0xfe1f6d1f2bcd62fc,0xf1f8d21f61f02ff1,0x82fab53f33e0f70f,0xf173f4abab63f555,0xf80f31f4483f192,0xb2f41fa2f12f71f2,0xa3fd8f70f0e1f93f,0x5fcccd2b6b7b0df6,0xb0df0bb0df6b45f3,0xdfcb0dff1f60b0c,0xf1fc2f000b6002db,0x510c0df33fb0dfcc,0xdf2c0df55f411415,0xdf5c0df4c0df3c0,0xc3fe8fb3f7c0df6c,0xbe3f77d3f6b65f73,0x6bd3fec0df00e0fb,0x1f6b47b7b4ab55ab,0x6b95f85f75f6b6b8,0x6b3f3fa5f740df6b,0xbb6b3326b6bd3f6b,0xf00fb0df0e6b336b,0x7b415516bd3f5d0d,0xdf6bb5f09ff8f47b,0xd0dfad0df0e6b9d0,0xed0dfdd0df6bd5fb,0xe0df0b6fd0df416,0x4b14b4be5f424616,0x3e0df6112e0df414,0x4e0df1137b37b010,0x261f5f2411515111,0x337b6e0df0014b12,0xf4b14f11ab55ab7b,0x19f69e0df2211124,0xf666b6b6be0df60b,0x55f0200cc6639f29,0x2bcdee0df62f6f8f,0x3f0f0dffe0df031f,0xdf6cd2b6b1f0df6a,0x9f6b45f6cc0602f0,0xdf06f09f2c0df04,0x336b34f080f60b5f,0x16f6b6765f6b5f32,0x9f6b6d06f381f20f,0xc41f5f642410b625,0x1f69f3c0df00b00c,0xd8f0b000a3f1e6c,0xe5f2b850dfdb0df0,0xbcf0dfbf0df0b14f,0xb6b666d34f0f0df0,0xdfff0df26fdf0df6,0xc2f0201df46f001,0xf6b44f35f301dfcc,0xb601df64c0df056,0xa0022666b6b44f66,0x36b6679f66f4b4ba,0xf226b779d0df3bb3,0x4ad0df75f5c0df71,0xfa01df0b66901df4,0x6330df6b6b686f76,0x1e654f]) (by decide +kernel)
def n113_d8_1 := Packed.states xRoots6 wBank 10 32 [0x7000062fc06050bd,0x7e0301a5b8000316,0x2fc69018bf018192,0x6578040315e0305c,0x38bf0a4042fc0601,0x440fe148125f8520,0x4b7000292fce81fc,0x497e1481a5b80014,0x7f2007b0187f0a41,0xee128fe0b8f60b8,0x70581b2f42a1bc25,0x7e0a8365f8080d97,0x2fc0a06cbf06c0e2,0x20d97e04836]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_1 : LevelN true n113_T 8 n113_d8_1 := n113_g8 (decHints n113_P 841 [0xb626f20b6240b464,0xf6c0df12f22666b6,0xf46fd0df4bd0df85,0xf011dfe0f66e2f64,0xfd5f3395ffb0df89,0x2d220e6b211df659,0x11df99fa6f96fd0f,0xb1b9c7c0df00a2f6,0xf3b24f2e0df3b9c1,0x6fb6f711df2d2229,0x1df66fff0dfd6fc,0xb394f84f6b6b64fa,0xf776b6b91f3e6b36,0x1881b3f0041fbb40,0x1df40f7739f7117,0xe6fa9fe2f76f79f0,0x1ff6f6b9f0021df0,0x1df421df00a4f419,0x6bd40df607fc9f52,0xf22626fe9f1d9f1,0xf99a5fe8f88b2f61,0x4e0df10e0df4dd0d,0x10f226cd55cd4461,0x54f66bc6646fcdcd,0xb1cb1cd6a9f84f66,0xb9b93f650f226cdc,0x14ed0df99f3fc3f9,0xf66201df50f22641,0xdf9fe6f94f66810d,0xfbbc21df7b21dfaa,0x200e0b00b06be0d,0x551e21df3317f2e2,0x3660aff21df41141,0x17f2223230b7bb37,0xf47b7b4155122700,0x231df217f2e7a727,0xf22229f723327f2,0xdf21af2331df222d,0x223b21b1ba200f21,0x772773737722773b,0xaf777bb77739f,0xdf02077711718817,0xf00ccbb0b222531,0x114ab55ab6b336b7,0x666b6b644f0b2264,0x2f1e06226666b91f,0xb4b2a88a731df77f,0x2e282a27273e024,0x26a6822772788abe,0x3af03f2af061f0cc,0x66262620204af13f,0x3f31df5afd31df22,0x1551141df33041df,0x41df341df6af4114,0xb2ba9af8af77af74,0xdf62266624b4b2a2,0xdf13f941df03f841,0xa2b2bab41df77a41,0x2a2727262624b4b2,0x1dfc41df2626222a,0xbaf41dfe41df77d4,0x274b7a24b4b2a2b2,0xf3736b26a64b2277,0x77251df151df051d,0xf777272736723b4f,0x551227005af77251,0xdf77451df47b7b41,0x2677277274b7a551,0x51dfb4f77651df62,0xb2babafaaf851df7,0x251f762724b4b2a2,0xdf2626222a2a2626,0xf7c51df7f31dfb51,0x2ba277274b7ad51d,0x26a64b224b4b2a2b,0x1dfcaf12b2b16226,0x61df161df061dff5,0x2a212112361df112,0xb12e21276262c4f6,0x1df2616121e12b12,0xaf761df11661df56,0x619f0b621122112d,0x4b77eaf0b223e60b,0xcc002660bffaf4b,0xc751df051df8b2af,0xdd61dfc61df2caf5,0x1df7c5f0df03f0aa,0xf21bf47ff51df885,0x61f04b2ada7071d,0xf3c3af03bf72bf22,0x1df061df8aaf151d,0xbafdb13f0fe0df37,0x33223f20b161dffc,0x251df3a41dff2f6b,0xdf6b571df2261df9,0x9b4f3b41df4af731,0xdf771df4bf2361df,0x67f51f57f371]) (by decide +kernel)
def n113_d8_2 := Packed.states xRoots6 wBank 10 32 [0x70001b2fc0306cbd,0x7e0d81a5b8000d96,0x58bf1807f06c192,0x6238fe2382c5f970,0x1c7f19c162fc741f,0x3f8a03f8a00b17e3,0xe2fc04058bf3b4,0x30465f8120b17e0b,0x16078bf00c162fc1,0xb17e0282c5f8,0x70580d2dc00058b7,0x7e3482c5f82c0c97,0x2bc02058af0582e2,0x5f8080f97e0b00e,0xef01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_2 : LevelN true n113_T 8 n113_d8_2 := n113_g8 (decHints n113_P 542 [0xe60006a71df644f6,0xf47f0b0b66c4f2b3,0x77f4b4b772257f23,0xdf05af25bf26687f,0x1df1b451df332341,0xf2751f2d4f267f56,0x6bf22a7f97f1e291,0xdf6af200022f31df,0x661dfa20e1b22441,0x81df2faf223b223b,0x22277f481df27bf2,0x3e73738bf7732277,0x7af70001e76b7772,0x7761df17898718af,0x2e787f70bf77711,0xf02781df220681df,0xe0bdaf8551df39a,0xb9bf330b60f0bc2f,0xabf0b0b4114ab55a,0xf00be4fb81dfbbf,0xb0b7d0bbd81df6,0xcc0b0beaf7d206,0xf81df33cbf0b0b8d,0x191dfdbf41141551,0xf491df391df291df,0xb6b6b0b77591d,0x4ab55abbb0b691df,0xd7fc7fbbb7f47b7b,0x6b0bbb23bb3bb0b3,0xba91df00cbfbb33,0xbebf47b7b41551bb,0xb090dfbbbbc91dfb,0xe91dfd91df190dfb,0x24614bfdfbf416fd,0x161f4f4144b14b64,0xf1137b37b11010bd,0x14b122115151110c,0x5ab7b337b3a1df00,0xf111e7f4b0b11ab5,0x7fbbf9f2b30fb21d,0xdbf044fcc000b27f,0x1df0b0b08d008f0b,0x3bb191df01cfbb7a,0x9a1df0b77ebf36b3,0xbc91df33b7fcbf0b,0x1dfaa1df91f2d22b,0xf00abfda1df2cfba,0x4f3b9c1b1b9c291d,0xbbb2faf22d3be7ff,0xf1ebb3bb338f28fb,0xbbf6b40f77bbbbd0,0xf71171881391df00,0xdf048f3cf70bf740,0x1df000bd0f0b02b1,0xf1bbb40df0b4cf3b,0xf610f22410b15b1d,0x99c7f491df88b81d,0x4610cf1fbf4d91df,0xf26210f30f5530f4,0xf63cf28f6630f30,0x50f22630fcb1cb13,0xd7f591df9b9be4f6,0x6250f4114e91df99,0x55f6b1df248f38f2,0xd8b1dfd80df5c58f,0xfab1df80f21f5cf0,0xaad8d25cf7cf6c]) (by decide +kernel)
def n113_d8_3 := Packed.states xRoots6 wBank 10 32 [0x7010332fc04284bf,0x145d8080517e198f,0x101d2fc0a1fc040,0x3f8081017e0e8fe,0x7c042bc047f0bf08,0x205a578081697e1,0x7f288042fc2d1bc,0x59463f8085197e51,0x3f024042fc15010b,0x17e1b8085f808009,0x32fc34010bf01048,0x505f8060217e0204,0xbcbf014042fc040,0x217e020565f808,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_3 : LevelN true n113_T 8 n113_d8_3 := n113_g8 (decHints n113_P 574 [0xfeb1df8b2af68fcc,0xc1df20c1df5cfb1d,0x1df21f2aad2c1df1,0xc1df4c1df3c1df1c,0xf000bcc21f0bb205,0x55ab7c1df338cf60,0xdfc61df62f4114ab,0xac1df9cf3c1df8c1,0xfdc1dfcc1dfbc1df,0xf00fc1dffc00ec1d,0xdf80f1e030088f78,0xccf05fbcfacf3c1,0xb33db00bc2f220b0,0x3f0000b41141551d,0xd1dfdcf31dfc0003,0xf98f8b4c9d1df5c8,0xf22e0f3cb8fecfa8,0xf18b98fdbc8fed1d,0x42b11e1df5550e1d,0x5b42f8b4c4c47b7b,0xcf760df8b8bb0f5b,0xab1df1c3d35e1dff,0xf6e1df8b98f2c1df,0x8cf03308e1df7e1d,0xe1dfae1df229e1df,0x15518b98f8b33dbb,0xd61dfee0df47b7b4,0xde1df8bce1df1c1c,0x5b8bfe1df5bee1df,0xf1f1df0f1df040df,0x3f1df8b2f1df040d,0xf1df5f1df854f1df,0x1dfadad6cf8815c6,0xe1df99a8ffcacf4c,0xf25fcb2b5c6f1df6,0xdfacf887f1dfcb25,0x1dfaf1df9f1df8f1,0x51e5c15cf1df5cbf,0xff80dfef1dfdf1df,0xcf5c1dfaa7cff80d,0x7e1df11ecffc1dfb,0xdfff1df04f1104f,0xf002dfbcff80dff8,0xc1202df102df240d,0xe12b15c1a1a12b15,0x2baa2b12b1302df3,0xff80dff80df6f1df,0x502df11402dffc1d,0x4ba2ba2b04f1104f,0x2df602dfa114ba11,0x4ff80df802df1170,0x10d125f1e104f110,0x1404010def1df5c4,0x10d1902df2124b4b,0x1511137b37b4140d,0xdfa02df41152b115,0xd1125fc02df5cb02,0x37b1d14b22101f10,0xdf112b11555117b3,0x8c1df31f00111d02,0x7f1dff02df0e02df,0x12df0b00bff1df,0x338b212df112df5e,0x402df9ce1df34c0,0xdf312df3d3c8d1df,0x2df9342f20f1c412,0xdf0150551512df50,0x410b01f10c1585f1,0x2df4110cb02df040,0xf33f9cf60b26cc01,0x1df612df2bddde1d,0x60f2812df712df6b,0x2df3d68f912dfcc2,0xaadee1dfac1df2a1,0x8b5b8cf77e0f3cdc,0x1dffe1df5b8e1df3,0x8bdcdc4b002df98f,0xdb12df712df512df,0x12dfc12df3d8b8b3,0xb8b240df8be12dfd,0x22dff12dfd60df8,0xdf3d222df2122df2,0xf5b5b3c4d8b3d322,0xd4d4da240df99f1d,0xf23d3d8b422df0e3,0x271f15622df2522d,0x722df411c0f0f1df,0x22df922df822df22,0xb22df3dc12dfa]) (by decide +kernel)
def n113_d8_4 := Packed.states xRoots6 wBank 10 32 [0x7000042fc04050bf,0x7e0201a5b8000216,0x2fc040b8bf098042,0x65f8040215e20808,0x24bf010072bc0401,0x97c0a8125f02a0,0x4232fc150dcbf054,0x68483f82a019760a,0x15014bf3c87d0907,0x2a1597e0a85e5f8,0x7054142fc08054bf,0x7e798de108ee108f,0x104152fc5417c541,0xa80e5f8040a95e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_4 : LevelN true n113_T 8 n113_d8_4 := n113_g8 (decHints n113_P 839 [0x10c1f1df212f2121,0xb0fdb338b3dd12df,0xdf602df1b2f1df33,0x2df3d712dfdcfc22,0x8b422dfe12df3dd2,0x3b0fbc1df22a2f00,0x1baf1dfa078fa1f3,0xf3b702dfa102df0e,0xf22df3bd02df902d,0x132df78f000032df,0xb432df332df232df,0x38b3632df532df08,0x7741f008b8b03e8b,0x8bf1df1088fcc1df,0x117802df1202df89,0x32df732df88f0007,0x2df4141881515518,0x99104110ca02df93,0xf22b2f88240df151,0xdf99fcffc05fdc1d,0xdf5555c5c41143f1,0x8112dfb32df5ca32,0xf3df12df5c5c05f8,0x732df532df0db22d,0x5c1551cb1cb15c0d,0xef1df10cc32dfcb1,0x293f9b9b5c5ccb2b,0x5e1df1dccfec1df2,0x212df41144f1df99,0xdf3d022dfccf9b9b,0xdf0b4cdb832df632,0xdf3f32dfe32dfd32,0x4c4c142df11f9042,0xe4c242df7c0b4cdb,0x70df7c1e4c334c35,0xc0b0b442df342dfc,0xb37c331c1c0b1c1,0x2df0e1c542df1c4c,0x37c31c7c0e1c7c64,0xfc842df742df1e1c,0xc519a42dfa942df,0xf4bb42df012df1d1,0x2df31f140c11c42d,0xdf033f47f0f0dfd4,0xe42df00542df242,0x52df36f36ff42df,0xf152df570df60200,0x52df3e0352df252d,0xa3f0b20b6b552df4,0x3652df3e00b1bf0b,0x4114ab55ab752df3,0xdfc5fc5f852df1e0,0xfa52df88b80df952,0x90fc52dfb52df90,0xba3fe52dfd52df0,0xf0bd32df1e00b1bf,0x90f0b88942df0bc5,0x2df1e090fb42df0b,0xdf062dfc5fc5ff5,0x62df90f162df88b8,0x62dfbe090f362df2,0x80dfc5f90fc5f884,0x2df562df890f90fc,0x62e062628762df66,0xdf1e01e2a2827272,0x4b4b2a88a0b77e32,0xa6822772788abe02,0x2dfdcdc642dfdc26,0xcdc3c7852df70065,0x4d04b794b3862df7,0xf4da62df002962df,0xb62df7c4d3c2952d,0xf002c62df04b29a3,0xf2a52df152dfd62d,0xdf252df12519e62d,0x1072df0f62df2b52,0xdf020172df14c0f1,0x52df352df2001272,0x7c3140c11372df2c,0xdf0b7c7cf32dfdb3,0xc862df2472df2652,0x514e0303b62df7c7,0xc88572df47b7b415,0x2df7c980df7cd2f7,0xdf0b1f0df772df67,0xc0bf32df1e00b071,0xbd2f0b88a42df0b7,0x72df1e0d2fc42df0,0xb72dfa72df972df8,0xfd2fe62df88880df,0x30d2f372df072d,0xd72df88c72df6e03,0xd2f980dfe72dfd2f,0xdf082dff72df8d2f,0x8811e02baa2b8182,0x1c30df0b11042df1,0x14b18811e0c30df1,0x818181be0a114ba1,0x1ed41e182b1282df,0x7b337b40044b2214,0xd11ed00155152b11,0xf182e13e04b114be,0x10b18482df11382d,0xdf2e11e04b14b1ed,0x2f0df1682df88582,0x11142df1e00b4b4b,0x14b114b1e018810b,0xa462df18817e0188,0x1f0f513572df0901,0x342df8fc888112df,0x2df8452df88742df,0x2df68282562df8d5,0x72df672df2e8ed27,0x82df18844889988f,0x9b85585782df8843,0x82dfa662dfcb0018,0x814155190]) (by decide +kernel)
def n113_d8_5 := Packed.states xRoots6 wBank 10 32 [0x21fc041fc1501caf,0x7a3f8303b8303f88,0x240e2fc0a038bb7,0x40081c5f8120717c,0x7c37038bf0040e2f,0x5f8680717e2401c5,0xbf0140e2fc0e08c,0x717e1581c5f85e07,0xe2fc0e050bf0200,0xe5f8040715e208,0x7028bf038072bc0e,0x7e200fe200145f9e,0x1e07f1e00a2fc131,0x528145fbfc0517e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_5 : LevelN true n113_T 8 n113_d8_5 := n113_g8 (decHints n113_P 655 [0x880c9bcb1cb2b9b1,0x2df9b1d0e9b212df,0xdf9b552df842df44,0x9b29b2762df9be52,0x9182df772df2e9b6,0xf19b1449b9b8c99b,0xb8d22cc004482d,0xf1df5555c18b338b,0xb8b0b00041142b16,0xfbb61f2cc0d5c008,0x982df882df02bf45,0xbb82df33a82df3e0,0x580df004114ab55a,0xe82dfd82dfc82df,0x3c38b092dff82df0,0xf292df3c3c192df3,0x492df2392df2a82d,0x14e0303592df3c3c,0x88692df47b7b4155,0xdf3ca60df3c74f3c,0xc21df49f892df792,0x3c992df1e0f7f3bf,0x8b92df292dfa92df,0xdfd92df74fc92df8,0xdff92df1e074fe92,0xdf2a2df1a2df0a2,0xa2df74f3a2df8848,0xe03003074f5a2df4,0x74f7a2df886a2df6,0x74f74fa60df8a2df,0xba2dfaa2df9a2df8,0x2124b41401f101f8,0x11137b37b04041e0,0xb0f02df0b000515,0xdfca2df1e0882df0,0xf0192df38b330da2,0x3334cfa2df4cea2d,0xc0b2df0e4c331e4c,0x4c4c3c3c1cfa2df4,0xb2df1b2dfb70df3c,0x5d292df3982df8b2,0x1df06f4b2df3b2df,0x1c5b2dffa2df1c37,0xf1c3331c7c0e1c8b,0xdf8b2df7b2df6b2d,0x1c4cfa2df1c1c9b2,0xdf3c3cab2df3c1c,0x30dfcb2dfbb2df73,0xeb2dfdb2df1c1c7,0xb2df015b92df9155,0x92df151c92df95cf,0xdf10c2df041400dd,0xdc07dc08bdc41e92,0xc492dfdc33ca82df,0xdf3c5b2df3c3cdcd,0xf5d3c3c5ddcdcab2,0xdf3cdc2c2df1c2d,0x3c2dfc60df3c3c14,0x4d05c2df4d04c2df,0xd592df4d33c8b4d2,0xd3c3c4d4d3c5d4d4,0xc2df05d5d3c4d0e5,0x23a2df9c82df2206,0xdf0204a2df1d82df,0xf5d1c2dfbb2df7c2,0xf1e82df201208c2d,0x5d2c2dfcb2df5a2d,0x40df51692df31090,0x91e8f82df2285c81,0x8149a2df792df889,0x2df8ca2df8885584,0x5d3c2df88db2df1b,0xcb089b8801f8c2df,0xcb181551aa2df901,0x2df229b0d9b88cb1,0x92df9b98c91e9b09,0xdf9b9b4114ba2df8,0xfeb2df2b2df9bda2,0xc2f20b9b9b5d4c2d,0xdbac2df013f9c2df,0x80f0b0b2fcbc2df,0xcc0b0b2006bcc2df,0xc2df33dc2df70f00,0xf0b0b4114ab55abe,0xf22f22f0d2dffc2d,0xdf3d2df2d2df1d2d,0xc0b6d2df5d2df4d2,0xf7d2df0b2620b0b7,0x1551db0b8b0b8d2d,0xdfdb0b1c1c47b7b4,0xfdba1fdbad2df9d2,0xdb0b34ccd2dfbd2d,0xc2df0bdb4c4c0303,0xbdb338bdd2df22d,0xd2df47b7b41551db,0xffd2df180dfdbdbe,0x411dfc150e2d]) (by decide +kernel)
def n113_d8_6 := Packed.states xRoots6 wBank 10 32 [0x1028bf3e07f2947f,0x141197e1b8145f81,0xc0a2ec03028bf0,0x6050505f8140f176,0x7c0a0bcbf0140a2f,0x5f8100517e050565,0xb70000a2fc0a050,0x517e0501a5b80005,0xa2fc0a0b8bf0980,0xe5f8040515e208,0x10c8bf028072bc0a,0x127d17e7c8125f81,0x2fc461fc09118bf0,0x65f94c0497e0483a,0x24222fc093e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_6 : LevelN true n113_T 8 n113_d8_6 := n113_g8 (decHints n113_P 452 [0xe2df2124b04041d1,0x37b37b4141d11d11,0x4b221ed111515111,0xd1115517b337b0d1,0xb4c7c1112e2df11,0xf6cc260b14ed5183,0x3e2df0b9d2dffc2d,0xe2df05e2df4e2df0,0x8e2df32f7e2df6,0x229c2df80f26613f,0x2df9e2df80fcc2df,0xf0023f34fbe2dfae,0xfde2df32f32fce2d,0xdffe2dfee2df470d,0xdf02f2df1f2df0f2,0x1e033f04f2df03f2,0x70f26f2df5f2df22,0xdf233f7f2df0b0b2,0xdf8bdc2df770b0d2,0x8f2df4e2dfdc3ad2,0xb2af2df2db9f2df,0xf4d8bcf2dfbf2df0,0xb2ef2df2dbdf2d,0x1d2df2ee2dfff2df,0xb103df003df220b,0x303df0203dffe2df,0xb0f2df2d2df22121,0xbed2df33a1f8b33d,0x503df4e2df403df0,0xbdf2df9f2df6e2df,0xa1f3d2df22abf00d,0xba1b1ba078fb0f33,0x3df3b2e2df1e2df3,0x3df00078f703df60,0x3dfa03df903df80,0x360df00db07e2dfb,0xe03dfd03dfc03df0,0xf00dbdb03edb3db3,0x881088f4d2df77bb,0x8e2df00088f71171,0x51551013dff03df0,0x41113df0b4141881,0x1df88151991c03df,0xdf5c05f5d2df22b8,0xfc4114fd2df99bd2,0xfc8ca2df805ffc55,0x3df5f2df1f2dffc,0xc1df03dfd03df1d3,0xcb1fc1551cb1cb1f,0x22e4f9b9bfcfccb1,0x9cd2df0dccf6d2df,0xf9bccf41140e2df9,0x6f2df2f2df9bda2d,0xfb5f72013dfe03df,0x2213df81fe3f213d,0x413df313df6b6bbb,0x13df2513df9251df,0x3713df613dfe3f26,0x813df6be3f3bb2,0xb55abbb33bb913df,0xfbb571df65f4114a,0xbbba13dfbbbb713d,0xc13dfb13dfe70dfb,0xdfd13df9ce1df3c0,0xb0e13df42fc8fe13,0xf32dff13df34c4cd,0x23df0192df8b8b3,0xf023dfc8f30b34c0,0x223df0b2df123d]) (by decide +kernel)
def n113_d8_7 := Packed.states xRoots6 wBank 10 32 [0x72fc09004b70887f,0x125f8130017e04bf,0x120bf0dc092fe010,0x21197e1a0125f812,0x28092fc03024bf02,0x48505f8120f17e3,0x408024bf0242b2fc,0x78000496e048285f,0x3f024582fc26024b,0x15e0485c5f8d2049,0x72bc0901cbf00809,0x25e8340097e0480,0x30012fc1a1f41a0,0x3e8183f8180097a,0x79004bf03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_7 : LevelN true n113_T 8 n113_d8_7 := n113_g8 (decHints n113_P 564 [0x22813df33db004c3,0xb423df8bc8f323df,0x41141551db33db3d,0xdb4cea2df4c8d1df,0xb623df523df123df,0xb823dfdb723dfdbd,0x3df923dfd70df0ed,0xfb23df0e0b2e3a2,0x2f713df81f3337f0,0x3dffa2df0b123df4,0x19e23df95d23dfc2,0x37f337f47b11f915,0xf379e23df3153539,0xe0f4100f34337b37,0x813df033dff23df,0x33df133dfeb523df,0x333df5b5b242df2,0x33df3533df433df0,0xf3833df0733df096,0x3df24c623df0933d,0x3dfc33dfb33df2a3,0x5ff33df2e33df2d3,0x3df043df7b200f27,0x127b343df243df14,0x13df2295f33285f2,0x1f0b000f32dfb0fa,0x223df00f13dfb0fa,0xa1b1ba823df723df,0xf443df0b3b2c2c3b,0x43df5b4c4c0b543d,0x37f00f335b743df6,0xdf1881943df843df,0xf0c43df0b43dfa43,0xf15e43df3d43d,0x3df7b300ff43df7b,0x253df153df00f105,0xb13df22a5f99337f,0x9c23df923df88fcf,0x2df342df95594114,0x43df99c23df9991b,0x8c11f99843df11f3,0xcb191551cb1cb7b9,0xc13df22f3f1e9cb1,0xdfa23df9b9b5e1df,0xdf442df41148cd23,0x43dfd23df998c2b2,0x353df20b11f8c8c9,0x53df6b2df453df6b,0x4f753df51f653df5,0xb77953df9853df3b,0xba53df0b6b353df6,0xbada51f0bb53df0,0xb7b2df0b24b4b2a,0x1fd53dfc53df70b7,0x63dff53dfe53df5,0x226263df163df51f,0xf0b3b2df0b312df6,0xb4b2a2b2ba0b7751,0xa26a267267262624,0x1f77363df51f2e26,0x24b4b2a2b2ba51f5,0x26a64b2277274b7a,0xf463df0b353df0b2,0x3df8b2df381f563d,0xb863df6b763df66,0x63df0b6b6b6353df,0xbc0b6b0ba63df0b9,0xbc63df9db63dfbc,0xb6be63dfd63df9d,0xf63df0e6b0b9b2df,0x336b173df073df6b,0x73df00273dfbb0b2,0x114ab55ab6b336b3,0xf473df0b4bf0b6b4,0x6b773df673df573d,0x873dfbcbc970df1e,0xdf9da73df973df9d,0xbd73dfc73df6bb73,0xf73dfe73df4bf0e6,0xdf1e6b183df083df,0xdf9d283dfbcbc970,0xb412df9d483df383,0x83df1e6b0b4b2df0,0x683df0b9d0bbcbc5,0x3df1e6b783df6b9d,0x3df9d983dfbcbc88,0xc9d5e6b9db83dfa8,0xe83dfd83dfc83dfb,0xb00b963dfa53dfbc,0x93dff83df1c31c8,0x3292df193df]) (by decide +kernel)
def n113_d8_8 := Packed.states xRoots6 wBank 10 32 [0x12fc111fc11004bf,0x25f9040097e8000,0x4bf004232fc370,0x20f17e350025f806,0x14012dc010a0bf00,0x40025f8021597e0,0x400004b7004142fc,0x78022c17e130025f,0x2f0042e2fc69004b,0x15e0080e5f804009,0x729c7f1307f00407,0x6e5b8001b97e818f,0x64bf0dc0d2dc000,0x43f9243f9563f86e,0x41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_8 : LevelN true n113_T 8 n113_d8_8 := n113_g8 (decHints n113_P 756 [0x463dfb53df453df0,0xc3b23df0b0ba63df,0x293df9342f563df1,0x38b0493df393df0b,0x2273df593df01c33,0xfdb0b793df2693df,0xdf18b338b38b893d,0x142b1a93df555993,0x1c1c0b771df16f41,0xdfb93df8bb23df0b,0xdf8b8bd93df8bc93,0xdff93dfe93df830,0x8b1a3df8b0a3df83,0xdfa53a3df2a3df8b,0xf00fc63df4b91b63,0x83dfa94a3df47bb1,0x3df0b683df4b7515,0xdf563df0b6a3df5a,0xdf663df6553df273,0x20fb93df9d2df473,0xa3df8a3df0b7a3df,0x2df1c57f6daa3df9,0xca3df5bba3df1c54,0xa3dfebda3df5b3eb,0x3dfeb0b3dffa3dfe,0xb573df22b3df1b,0xb3df34b3df3b3df0,0xdf3eb0b06b3df095,0x8b3df1c673df67b3,0x3df0b0b29b3df2ec,0x773df2bb3df3ebab,0x4f33cb3df1cc93df,0xdf22653df81f267b,0x3df093dfad2df763,0x81f4b4baad93df39,0x42df512df7db3df7,0xf5b33ab2df5b2df6,0xda3dfeb3df5bca3d,0xf0c3dffb3df8b3df,0x23c3df22c3df1c3d,0xf2873df24c3df30b,0xdf7b20be93df973d,0xf0b6c3dfbb2df5c3,0xdf7c3dffb3dfea3d,0xf22127b8c3df3840,0xdfcb2dff93dfa73d,0xf339c3df0c3dffa3,0x3df2063df953dfb7,0x3dff63df863df236,0x292dfa1f783dfb7,0x193dfa1fb0f42f00,0xa3df0a3df493df00,0xf3b2c2c3ba1b1ba1,0x3dfac3df42f67f59,0x3df5b1c1ccc3dfbc,0xc3dfec3dfdc3dfca,0xdfcb3df0b3df5bf,0x20df9c3df7c3dff2,0xdfa1d3df0d3df33f,0x2d3df0b151881883,0xa4d3df30b03d3df0,0xba83df4b51983df,0x7b3840df5d3df7b0,0xb7d3df0b0b16d3df,0x3dfc7f9941b83df4,0xfc73df073df26216,0x2a3df88bd2dfc83d,0xdf14a3df49c23df,0x42df955944b1f143,0xdf2e9c23dfdb2df7,0x1f8c3df91c3df1b3,0xb1cb7b98c90d3dfb,0x1cb191551d83dfac,0x262263dfd7f1e9cb,0xfe83dfd73df173df,0x3df3a3df9b9bcd2d,0x2df842df41148cd2,0x2b3df98c9d23dfeb,0x58c1d3df8c2c3df,0x38d3df112b222b50,0xdf411415519d3df3,0xd3df2b2bfb2df5f1,0xdd3dfcd3dfbd3dfa,0xb53352bfc11ed3df,0x39911008d3df1224,0x4b9e23df47b7b493,0x10c10c11e9fd3df9,0x2124ba1145451511,0x101e3df0c110e3df,0x512b1e137b37b110,0xdf12e3df11151151,0xd3df33abd3df08d3,0xa9c229c0e1ba951f,0xaa4e3dfa3e3df,0x3b1bacd3dfad3dfa,0xbcba0e1b3ba0e3df,0x9393a1b1ba1ba99c,0x420df17188991b1e,0x8891e191dd3df001,0x1b105e3df01991e1,0x222b0550ed3df015,0x7e3df336e3df112b,0xb41142b12b555c1,0xf8e3df5c2b5c2b0b,0x532b5c12b5c19e3d,0x11006e3df1224b35,0x910b947b7b493399,0x1999199ae3df91a9,0x15451410c110c119,0xbe3df2124ba14b15,0x1010ce3df10c10c1,0x51512b1e137b37b1,0x11511]) (by decide +kernel)
def n113_d8_9 := Packed.states xRoots6 wBank 10 32 [0x7000482dc00120bf,0x3e240325f8900696,0x2fc3400cbf0d0232,0x17e560fe1a03c,0x500d2dc34000b70d,0x1a0c25f8680c97e1,0x7f0d2022fc611fc,0x30465fc061197e50,0x3f00c232fc561fc5,0x16e000465f83c119,0x32fc0d08cb700023,0x3e5f85c1193e0c84,0xe47f0e4032fc030,0x5f8243f8060917e,0x318]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_9 : LevelN true n113_T 8 n113_d8_9 := n113_g8 (decHints n113_P 582 [0xf33a6e3df1de3df1,0xc229c1b1b915ae3d,0xafe3dfaee3dfa9,0xabe3df3b1ba8e3df,0x991bacbcb0e1ba3b,0xb1e9393a1ba1ba1b,0x1420df17188991,0x1118982e1919e3df,0x41b100f3df019199,0x2f3df11f3df4431e,0xf4f3df113f3df411,0xdf0106f3df165f3d,0xdf110b4b4246b7f3,0x5ab4b334b4b003f3,0xe14b5f3df4114ab5,0xf7b12c0e4b8f3df1,0xf3b3b32c32c19f3d,0x7f28f3df0e3b1f3d,0x3df2caf3df2c112e,0x3b02e2df0cf3dfbf,0x11f3df3b1ba1ba3b,0x11152f1313113b11,0x1010df3df7114b17,0x3df7b103b1181811,0x402f3df11010cef,0xf3df2f3df0d0b0b4,0xdf332c112ff3df23,0x4df555004df1960,0x3dfcf3df41142b11,0xd204df10d0d11df,0xdf114bf5fbb42410,0x5ab4b334b4b00304,0x4b404df114114ab5,0xdf14b504df1d010e,0x4114110140c11604,0x4df0c2dfb02df040,0xdf804df2704df230,0x51960df332c11904,0xb04dfa04df411415,0x4df1c04df11d1d11,0x4df0804df0614f30,0xe04df1904df001d0,0x332c2c1f04df7b41,0x4df2224f3b3b12c,0xf2c114df014df2c4,0x1b1baa04df00d02d,0xb1f3df3b3b1f3dfa,0x3b3b214df3b113b3,0xdf0014b171713113,0x2f1e13b3e1881b04,0x1314df7b11152f15,0x10014410001413b0,0xf0b1214df44110b1,0x414df2bdd3c0df9c,0xb514df02f514df6,0xf7a3df9e2dfbf0df,0x2060714df614df61,0xb612df1e0b69f0b,0xb20200b00b133df,0x5510b33814df2006,0xfa14df914df41141,0xb60600bc14dfb14d,0xdfe14df02fd14dfe,0x4df9a3dfbe2dfcf0,0xcc02f024df6c6cf1,0x41df00d42df20220,0x3124df6c033df669,0x24df324df224df33,0x1f41141551524df4,0xdfd42df6b1df08fc,0xf6c233df3e2dfae2,0x6c624dfaa3df8a3d,0xdf824df724df5d6c,0xfb24df6ca24df924,0x4df670df6c6c140d,0xbffc2dfccd24dfc2,0xe14df0bd]) (by decide +kernel)
def n113_d8_10 := Packed.states xRoots6 wBank 10 32 [0x12fc0f1fc0303cbf,0x160197e188fe0186,0x1fc03224bf12c7f1,0x61597a028065f912,0xc142f40800cbd00,0x65b8000197e0,0x4030b8bf00c0d2dc,0x78060395e0100657,0x771787f8147f8107,0xfe450fe418de2f0,0x71dc271fc031fc4e,0x5e0283c5fa163f84,0x1e01caf0081e2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_10 : LevelN true n113_T 8 n113_d8_10 := n113_g8 (decHints n113_P 962 [0xff42dff14df614df,0x7e24df3ba3dfce2d,0xb034dfe0ff24dfeb,0x2df0b234df134df0,0xbeb5b4e2dfdcdc71,0xf77ec334dfca3df5,0xb7b4ab55abebf24d,0x3f534df434df2247,0x34df160dfebaaeb4,0x24df714df3834df7,0xf24dfde2df052df0,0x934df0b0b033dfeb,0xebf24dfeb3320330,0xd812df47b7b41551,0x34df5b5b5e2df4d4,0x4dfc34dfb34dfeba,0x16f34dfe34dfebd3,0xdf144df06044df4,0xb0b11244df614bdf,0x46161344df404014,0x44df1137b37b1142,0x2544df4115151114,0x224b1644df10b161,0x6f11ab55ab7b337b,0x624df111744df4b2,0xa34df3033ebda3df,0x50df0088844df670,0x2df152df66850df8,0xa44df944df5522ee,0xf252df724df71f66,0x26b44dfea3dffe2d,0x4df44b34df434df2,0xf00e44dfd44df6c4,0xf6662b66f44df618,0x50df200240404614,0x52df824df12f6668,0x4df22fa3df0f2df3,0xf46044df4c34df53,0x924df66154df054d,0x6e2df09d2df254df,0xf3343f233eb0b3df,0xfa2febe24df6d34d,0xf0dfabfa24df914d,0xf0454df354df77ff,0x9c0223343f007e2d,0x4df344df3b9c1b1b,0x654df554df3b74,0x44df944df850df20,0x754df020eb054dfd,0xeeb3eb30eeb854df,0xdfa14df41febeb01,0xf087f001dfbbfb24,0x7117188107008e2d,0xdfa44df450df7000,0x4df954df154dfe44,0x2f41544df64241a5,0xb81dfc24dfb14dfb,0xdf1f2df452df646f,0x734df2288dddd1b3,0xdf1144df4e34df99,0x882dd55dd4461444,0x4df6dd66f44df662,0xb1dd6dddd954df75,0x4df93f6dd62bcb1c,0x6201dfe4fd24dfc1,0xb2b3df2f2df552df,0x34df99834df229b9,0x4df6629b9b24114f,0xbb226b00a54df85,0x51b54df33333df1e,0x61e0220022411415,0x330b1e06b22bb006,0x2241141551c54df,0x77333df660006220,0x234b3df77533df0b,0x15514e0303272723,0x772772788a47b7b4,0xdf77d54df1e06226,0x1e024b4b2a88ae54,0x300302e282a2727,0x26a6822772788a6e,0x633df18811e06226,0x213e021125b3df11,0x28181be02e212728,0x301df00211226168,0xdf1e00b22c2f000b,0x411415510b33f54,0x2cc00164df064df0,0x33df04f2df2e08d2,0x55364df1264df338,0x35f41142b1464df5,0xf004f2df0007a1df,0xf003d070df3d564d,0x61f0bcc764df664d,0x200eb33f0644f0b,0x4114ab55abeb33eb,0x6600666850df2000,0xdf0b864df0b833df,0xc3eb7b3dfecec933,0xe03032ec2964df3e,0x2a88a47b7b415514,0x4dfa64df2170dfec,0x4df1e01cf2256fb6,0x64dfe64dfd64dfc6,0xe04df6f3df2a88af,0x2174df2074df1e02,0x8a6e0300302e282a,0x822170df274df2a8,0xdf162474dfa374df,0x144b14b000b11574,0x1837b37b04041e04,0x4df00515181674df,0x3df964df3eb33056,0x664df8064df8708b,0xfa64df8899882268,0x4488674df184374d,0x8228885f2df88558,0x88cb1cb189b1e866,0x9b764df9b164df9b,0x4df9b98c99b9b226,0x2df9b4114474dfb6,0xe9b229b6f]) (by decide +kernel)
def n113_d8_11 := Packed.states xRoots6 wBank 10 32 [0x71c47f0f87f1d47f,0x6e000505b8001417,0x1fc050c8bf0a00d2,0x6028e85f9523fa18,0x7c05818bf0140f2f,0xa17a0400a5e8583,0x52bc00014b7014,0x7a1a3f80a0395e01,0xbcb70e87f4387,0xee3f9163f95e3f8,0x32dc000acbf2a87f,0x325f8560696e0005,0x761fc4d1fc2b0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_11 : LevelN true n113_T 8 n113_d8_11 := n113_g8 (decHints n113_P 952 [0xdf0b912df2620b22,0x6b0b4b4baa0bc33,0x74df0b0060fbb006,0xf66411415510b337,0x6b2266974df874d,0x3b33df70f00ccbb0,0x2241141551a74df3,0x3dfd33df7f2df68f,0xfb74df664b4baaab,0xb33df66d74dfc74d,0xb3df7dca12df0b77,0x22733eb77220303b,0x7e74df47b7b41551,0x32eb332b74df2e7a,0x74df2cb3dfe74df3,0xc74df2874df27f,0x3ba1b1b20243f332,0x4df084df266f3b22,0x222a0002284df218,0xdf77703e73732207,0x8810700d74df7974,0x74b0007779f71171,0x76b779d0dfbbbb2e,0x384df2323777bb7,0xdf41141551233770,0xf00732236b1e7484,0x415516773372584d,0xdf2e7db3df1e7411,0xf77ebf6b6b2e7684,0x77a34dfec05b784d,0xb964dfebeb884df2,0x3003984df70b7705,0x1415517337327eb7,0x8f2dfdcdcb12df41,0xf7a84df3e7eb3df7,0xf775f2e74b77b84d,0xffb3df11c2dfc12d,0xc84df1744227434d,0xe1d84df1132232e1,0x785f112332433341,0xc3df12c2dfd12df,0x84df4714227534df,0x84df484df95f4e1e,0x94dff84df5bb7f6,0x12dfad2df5b194df,0x743f339f2dfdcdce,0x84df700743f22000,0x3b9c1b1b9cb84dfa,0x94df294df23b2c2c,0xaa33e84dfc84df23,0x5f594df494df4b4b,0x3c2dff12dfc7f77a,0x88734df1e91c3df9,0x94471430df174227,0x71d84df172992955,0xb1719799799494df,0x2dfd7f77f3f997ac,0xf992c3df74c2df02,0x9241142279b7834d,0xb1e2777594df1129,0x694dfbb336bbbb,0x41141551bb33bb0b,0x6b2266bb794dfbb6,0x894df00222dfbb33,0x22411415516b336b,0xf666b994df661e6b,0xb94df0ba94df222d,0xdf4d322df0bc94df,0xbcf2dfbf2df4d962,0xebd94df220330ebe,0x241141551eb33eb3,0x4dfebe94df66eb62,0xf2794df266ebebf9,0x243f20002233994d,0xb2f94dfe94df2002,0xdf5b3b2c2c3ba1b1,0xd422df5b1a4df0a4,0x2a4df222df2df4d4,0xfbb556b113e23322,0xb334a4df0b003a4d,0x4df664114ab55ab0,0xb556b22666a4df5a,0x3df7a4df00622dfb,0x4ab55ab8a4df33f3,0x4df6844df1122411,0xb622df66aa4df9a,0xf2dfc62df0bba4df,0xdf33ca4df220550f,0xf224114ab55abda4,0x1fa4dfea4df6850d,0x3df90b11f33df661,0x22100ca4df35534c,0x912247b7b4ab33ab,0xb4df21911e90b4df,0x90b4df332ca4df21,0x1b1b9a4df25a4df2,0xf0023b4df22b4df2,0xdf3b223b1b9cea4d,0x321b990e1b9c2944,0x16a4df1991b1e939,0x1fa4df00188aa4df,0x1989817a44df1e19,0x1b5b4df2204b4df0,0xf00722dfbb446b22,0x51840df3300f6b4d,0x3df922df22411415,0xf1e16c3df143df10,0x68b4df7b4df6b44d,0xb6b0b4446bb226,0x55100f330b9b4df0,0xba22df2620b41141,0xab4df1e10b243df0,0x66bb4df]) (by decide +kernel)
def n113_d8_12 := Packed.states xRoots6 wBank 10 32 [0x7020002dc08000bf,0x7e040325f8100696,0x50bf0080823c451,0x20a16e000285b800,0x1d2fc19050bf03,0x5f8203f8200017e0,0x132fc1c1fc00070,0x30005f8000797e00,0x3f02c7f0000b2fc3,0x17e002265f800279,0x2fc62000bf0006b,0x5b8001717e1300,0x1cbf008002bc410,0xe96e0000e57800,0x10000b700]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_12 : LevelN true n113_T 8 n113_d8_12 := n113_g8 (decHints n113_P 827 [0xc84df2434df7c3df,0xb4df1cb4df7b22c2,0x1dfeb4df32c32c0d,0x4df0c4dffb4df2a0,0xf21c4dfab4df227b,0x110e3b23b3b2d44d,0x23c4df2c4df2c22c,0xf3ba0f020204c4df,0x3b1b21ba3b3b5c4d,0x76f13131e13b2e12,0x4dfbb4df118b4df7,0x106c4df1711177e4,0x118181117c4df110,0xc4df7b203b8c4df2,0x686fbc4df0ac4df9,0xdf0bcc4df0b722df,0xc1e24040203dff62,0x41141551960df332,0xf4c4dfdb4df3c4df,0xf6661e1ac4df6c4d,0x272dfb22df662254,0x1343df303df8c2df,0xc0fc0f62268c3df1,0x4df6c0fc0fa0fa0f,0x6212d84df76262f4,0xdf62a0f2c0f4b444,0xf7c4df115c4dfeb4,0xfa0fc0f6226bc4d,0x1a0fa0f11221c0fa,0x2c127b62a0f2c0f1,0x534df9c3df2c332c,0x2e7f224f12e84df2,0xdf2cdc4df22c3b3b,0xb29c1b1b9c200744,0xffc4dfec4df264f3,0x3b23b2054df20d4d,0x717131133b3b113b,0x113b5e1881700171,0x1117117154df7e2f,0xbdb3b1d4df20127b,0x4df2d4df1b2f1dfd,0xd4df4d4df5bb8f3d,0xdf0b3d4df8b0e5b5,0xffb6d4dfac3df443,0x3307c3c0a4dff84d,0xb0bc22df1b7d4df0,0xdf254df0e7c0b0bd,0x37c094df20b28d4,0x7c3000b7c9d4df03,0x1141550b52b10b03,0x3307cbd4dfad4df4,0xdf543dfcd4dfb8f0,0xd4dffbfbdd4dfcc3,0xb8f3c1a4df194dfe,0x3003fd4df2289f8b,0x155100a92df333c0,0x3c3c403dfdcf4114,0x3c0e4df0e3cbc3df,0xe4df1e4df660df3c,0xf8b8b4e4df3e4df2,0x4df5bcd4df0bed2d,0xf5b6e4dfdb5b5b5e,0xf720e5bdd4df6d4d,0xeb334df7e4dfd34d,0xc3df643dffb4d4df,0x7ec2294df27e4dfd,0x33021b8e4df0330,0xdf5e4dffbfb5d4df,0x4df334dfec3df743,0x9fec2a4df394df9e,0xfbe4df0b0bae4df8,0x3003eb334dfce4d,0xab55ab00174df332,0x22dfd4f211df4114,0xdf0eec503dffbfbd,0x2ecf74dfe24dffc3,0xecde4df72f72fec2,0xdfee4dfe50dfecaa,0x74dfebeb0f4dffe4,0x4df25b5bed4df5be,0x103305911b89579e,0x2c3b147b3b1ba91b,0x8331b153531b3030,0xa1412c333b4337b9,0xba29c29caa1baa99,0x551b051b5501b331,0xc3b33a1b01e901ba,0xad4dffcfa1b3b2c2,0x9843dfbd2df1e4df,0x2734df1b1b0d3df9,0xdf292494df2ee4df,0xb43b3b488993beb4,0x1b1e3b81e981b551,0x32c2c1cb7b1b3b1e,0x1ba1b1ba915512c3,0x1b1bcbacbacb1cb1,0xf2e4dfbd4df5e1df,0x3df8c8c943dfcd2d,0xdf2fe4df2834df1d,0x3b49b9b9928c2594,0xe3b9b8c98c99b43b,0x2296f0e4df1f4df1,0x4dfa1f3f4df2f4df,0x4dfa823df723df4f,0xf4dfa6f4df0e1b5f,0xdf8f4df3b2c2c3b7,0xc4c3f4df1f4df9f4,0xb5bbf4dfaf4df5b4,0x4df760dfcf4df8b8,0x81df711dfef4dfdf,0xff4df9f4df8f4df2,0xf603dff22df005df,0x5df105df005dfa1,0xf405df305dffbfb2,0xdf505df084df354d,0xdf2705df2cf2605,0x20dfec4dffb4dfd2,0x3ff4df0e4df7c7cd,0x1b905dfa805df030,0xf3df3ba1b1ba05df,0x5dfc05df3bb05dfa,0xd0]) (by decide +kernel)
def n113_d8_13 := Packed.states xRoots6 wBank 10 32 [0x7000132dc00070b7,0x6e1b0005b8000796,0x2dc0013cb70000b2,0x5b8003596e00226,0x38b7098002dc6200,0x396e01000538001,0x4001dc0001ca7000,0x381a1716e1301a5b,0x27034072dc02034a,0x1663f9643f81a039,0x72fc02064af0ec7f,0x7c3f8320395e0c80,0x207f81c7f2a07f3,0x1050ff048ff]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_13 : LevelN true n113_T 8 n113_d8_13 := n113_g8 (decHints n113_P 1190 [0x5df2299fb0f1f4df,0x30039d4dfff4dfe0,0x4dff05df3ba1b1ba,0xdfff4df1f4df3b11,0x3df032df115df015,0x315dffbfb215df70,0xdf660df415df3c3c,0x4df005df615df515,0x15df715dfaa1df9d,0x5dfa15df2915df28,0xf4dfd15dfc15dfb1,0xdf0a3dfe15dfb0f3,0xb2c2c3ba1b1ba1a3,0x5df3f4df7bfb6f3,0xb1c1c115df015df0,0x125df025dff15df5,0x84df454df5b225df,0xfc4df0c4dfc20df1,0xdf325dfdbdbc20df,0x625df525df96f425,0xbaa1df825df725df,0x215df205df105df5,0xdcdc132dff15df5b,0x2de4df925df803df,0xb84dfa84dfa25df2,0x3b2c2c3b9c1b1b9c,0xc4df2925dfb25df2,0x25dfaaebeb0d4df1,0xe25dfd25df160dfc,0x5dffbfbaf4df2c6f,0x903dffbfb232df02,0xf2035df222f25df2,0x772e2554df22b25d,0x35dfa203032de4df,0x23b223b21b1b21b1,0xcf335df235df99f2,0x925df535df435df2,0xc1b1b9c30032243f,0xf3bdc4df635df3b9,0xdffbbf4df481dfd6,0xf225df125dffb305,0x5dfa03dffbfb332d,0xdf654df735df2292,0xfaaecec72f72f284,0xdf935dfe50df835d,0x35df22b35df22a35,0x4dfe94df243f222c,0x3b2c2c3ba1b1b2f9,0xdf5b315df405df5b,0xf222b03df4d4d432,0xd35dfa227722735d,0xa29c29c1baae35df,0x2c3b1ba9990e1baa,0x1ba1ba0e1b993b2c,0x29c045dfaf35dfaa,0x3b1ba30031b1b9c2,0xa99aaa1b3ba145df,0xfcf4dfa1b1ba0e1b,0xdfaf3df245df415d,0x5dfc25df345df114,0x112dc4df2445df83,0x3545df1e3b2c3b3b,0xc3b1ba1ba3b3b030,0xba29c29c1baa88a2,0x1ba1b0931b31b1,0xfa1b01b003ba83b0,0xdf2e2df645dfd02d,0xb845df22744df745,0xa1b1ba03b3b333,0xf01214df3bc03df0,0xf3b3b0003b3b545d,0x5dfdf4df28f2284,0x532df325df515dfc,0xf3e1b1e3bd03df88,0x754df2935df2d25d,0xe3b5c4df3b3b282,0xb1e1b1e3b9991e1b,0xbacba1b3b2e1b1e3,0xa2cacb2c9c229cc,0xaa1b1ba0e1b3bcb0,0x1baa1b1ba9921b1b,0xacbacba2e1b3ba1b,0xbcbacbacbacbaa22,0xef4df38f2294f0e1,0xf425df615dfd05df,0xe3be03df9b9b632d,0x4df2a35df2e25df1,0x3b0e8c1e3b29b285,0x4dfb0fd0f2291f5e,0xe1b1e0a1f0e4df9d,0x2de4df243f1e3b1,0xe1b3331e3b1e1b1e,0x1b3b1e1b5e01e3b1,0x8118819809938399,0x81810008811881,0x945df13113180108,0x881014b171a45df1,0x1152f1e10111001,0x98982e91b9e91100,0x88732df3cf77a9f9,0xf9988997117f03df,0x717c4df17788954d,0x888988187988952f,0xf1f0f1399398c99,0x1f0f001420df171f,0x119911e91b999889,0xc199899811991199,0x171f0f1f0f198c18,0xc8c1e9f0f19b1f0f,0x3b8c8c79798c8c98,0x32df48f77e6f1919,0xdf7117013df9b9b8,0x7117711779b7a54,0xb22b45dfdbdb1e,0x1141551db33db033,0xf00d45dfc45df004,0x38b0330e45df22b9,0xe8b00411415518b3,0xb9f055dff45df001,0x81dff6f0b155df0b,0xbeb33eb033000eb7,0xfebeb004114ab55a,0xdf8c4df5b4df350d,0x8355df255df001d4,0xdf228f45df8c45df,0x5848141b1b888255,0x88720dfbc4df8885,0x5511b01cb7b89b98,0x45df9b88cb1cb181,0x55df229b055df9bd,0x99b41143b3b9b993,0x2b0ba43df818899b,0x8050582b2822b888,0x585008833455df1e,0x52b228182b841840,0x40550555df338500,0x82d3dfb43df88481,0x5335122818182b2e,0x18147b7b403301b8,0x10b88655df8115e8,0xb45453e82824ba18,0x58502b188837b37,0x2b222b111e08158,0x15510b33755df055,0x222b002bfc004114,0x5df33d43df05502b,0x41142b12b555c185,0xc5c2b1e012b5c100,0x2b5]) (by decide +kernel)
def n113_d8_14 := Packed.states xRoots6 wBank 10 11 [0x782c7f14c7714c7f,0x7e730fe728fe398f,0xb8bf1a07f1a02e2,0x15c3f8aa3f8aa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l8_14 : LevelN true n113_T 8 n113_d8_14 := n113_g8 (decHints n113_P 349 [0x99e43df0b11d43df,0x3a994b2124b4d3df,0x7b7b41b331b00355,0xb11b91911e1b1e04,0x55df11955df2baa2,0x4bcb11cb1e1b1e0a,0xa11cb1e1b1e0a11,0xb5e01e11e1b30003,0x5df10c10c1b2b1e1,0x3e02124ba10b11b5,0xb1e137b37b115454,0x22a4f1e051151512,0xdf3300f0440c55df,0x55df555d55df1840,0x4cf521df41142b1e,0xb000d0d1e01e100,0xf330b0440f55df22,0xbc9f4114155100,0xb4ba4f1d1d001e10,0x4b0440004b07f0b4,0x4114ab55ab4b33,0xf101f114b4b001e1,0x40c11165df4b065d,0xb153df0b932df110,0x265df0b10b1ed110,0x40040b620b2365df,0xb0b330b300f00f0b,0xb04ed1550b52b10,0xeed945df645df400,0x5df22e9f11104110,0x840df3300f400446,0x3dfa02df40041551,0xf1e17d3df253df11,0xf01f01fa45df745d,0x4b4004110b4b4be9,0xdf4004ab55ab4b33,0xe4b845df1e14b544,0]) (by decide +kernel)
def n113_d8 : List (List Nat) := (((n113_d8_0 ++ (n113_d8_1 ++ n113_d8_2)) ++ ((n113_d8_3 ++ n113_d8_4) ++ (n113_d8_5 ++ n113_d8_6))) ++ (((n113_d8_7 ++ n113_d8_8) ++ (n113_d8_9 ++ n113_d8_10)) ++ ((n113_d8_11 ++ n113_d8_12) ++ (n113_d8_13 ++ n113_d8_14))))
theorem n113_l8 : LevelN true n113_T 8 n113_d8 := (LevelN_append (LevelN_append (LevelN_append n113_l8_0 (LevelN_append n113_l8_1 n113_l8_2)) (LevelN_append (LevelN_append n113_l8_3 n113_l8_4) (LevelN_append n113_l8_5 n113_l8_6))) (LevelN_append (LevelN_append (LevelN_append n113_l8_7 n113_l8_8) (LevelN_append n113_l8_9 n113_l8_10)) (LevelN_append (LevelN_append n113_l8_11 n113_l8_12) (LevelN_append n113_l8_13 n113_l8_14))))
def n113_x8 := toC16 n113_d8
set_option maxHeartbeats 0 in
theorem n113_len8 : 459 = n113_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n113_g9 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 459) (nx := n113_x8) hs n113_cfg n113_l8 n113_len8 rfl
def n113_d9_0 := Packed.states xRoots6 wBank 10 32 [0x706c7f0a47f0187f,0x7e0a8fe020fe0b0f,0x1fc091fc0a1fc0e1,0x3f8903f86e3f802,0x287f00c7f08c7f0d,0x28fe140fe0f0fe3,0x4081fc2b1fc2f1fc,0x38003b8003f8283f,0x7f0987f0647f0347,0xfe170fe348fe2c0,0x41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l9_0 : LevelN true n113_T 9 n113_d9_0 := n113_g9 (decHints n113_P 3011 [0xf10f40f2dfd7d666,0x62fc1fd0f060f050,0xbf1fe1f36b36bd1f,0xf46ab2b5cd5cdab2,0x70f6468d21f61f02,0x82f53fe0ffd7d666,0xd2b92f6b6b73f63f,0x80f631f83f62bcdc,0x6ba2f12f671f620f,0xf641f666cd62b61e,0xa3f6b6bd8f93f6b2,0xcc62bcdcd2b7b0df,0xf6b66bcd6b2b635f,0xdf2b45fcd66bd40d,0x62d1e62670f66bb0,0x2f0bdb0df0bcb0df,0x4b4b2a2b2ba0b77c,0x2a2a272726266622,0xf7620602fb0df62e,0xa522ba6237320c0d,0xdf55f42626242625,0xa4c0df3c0df772c0,0x74b7a24b4b2a2b2b,0xdf6626a64b22772,0x26c0df066626625c,0x36762b3f7c0df660,0x56a62c3fe8f67323,0x62624265f2b6a525,0xdfe3f6d3f6626642,0x5f7785f75f81fec0,0x5f624b4b2a2b2ba9,0xa2a251f76276262a,0x75d0dff3f2626222,0x4b2a2b2ba09ff8f7,0x64b2277274b7a24b,0xb5c0dffd7d66626a,0xdf00b09d0dfb5f0,0xb3bbd5f0bbd0dfad,0xab2bed0dfdd0df3b,0xdf46ab2b530f530f,0xd46e5f0b0e0dffd0,0xb2e0df6d3f666fd7,0xbbb4e0df0b3e0df0,0xb62b30f30f2b0bb,0x4f614f66e0df6f5f,0xf2e630f62b6bbbb2,0xbe0dfbbbb19f9e0d,0x9f62b30f30f2b29f,0xbb30fbb2b6ee0df3,0xdf30f6bbb40dfbb6,0xdf00060f0df2bfe0,0x649f62f0df10f1f0,0x6d16f34f5f0df06f,0xf0df38b38b69f59f,0xf5c2bdf0dfcf0dfb,0x1dfff0df55c5526,0xdf201df40d46f2b0,0xfe0f40d56f44f301,0x1df02e0dfe3fcb0d,0x8b66f16f34f00060,0xdf5c5c901df79f8b,0x54f0d86f76f0da01,0x11df8b8be2f64f00,0xf0d89f5c5cd80df0,0x99fa6f0d96f211d,0x5c0711df0611df8b,0xb5c8bc6f0b6f00d0,0x5c0d8be80df8b0d8,0xb53f5c94f84fd6f,0x3e0601df00bec0df,0xf0b7c7ca9f91f06d,0xf0bed0b88021dfe6,0xf0a4f2e0f6f0edb9,0x9f521df062e0421d,0xf88680df07f7c7cc,0x1fe0edf9fe9fedd9,0x30030c21dfb21df0,0x55005017f2b1e03,0x21dfe21df1e0441e,0xdf7ced7c880af40f,0x231df27f8ed7c780,0x60001af008331df,0x30334e0531df00,0xb0505000731dff2f,0xdf82f40002af0402,0x3f2e03e0df81fdb0,0xf4af3c3c13f3af00,0x1ff31df885afd31d,0xe001f141df041df0,0xdf341df3c3c6af1,0xf7af01f441df8828,0xf3c889afbe001f8a,0xf801f3c380df3c01,0x8a41df941df841d,0x60b6b41dfb5f0b00,0x16f34fd41dfc41df,0x3db3dbe41df0b1af,0xfc2b0b051dff41df,0xdf41d2b151df5fc5,0x41d451df0bb4f251,0x16f34f0b75f0b63f,0xdbdb551df003f000,0xb1d0bfcfc651df0b,0xaaf851df1d751df0,0xbc51dfb51dfbaf00,0xcfcf70dfd51dfdbd,0x61dff51df1dcaff,0xfdb0261df161df1d,0xf01d0fc0c4f0361d,0xdbfcdb661df0561d,0xffc1ddb080dfdb1d,0xf333fceafdaf761d,0xf6c61df60bfd1ffa,0x1df69f1bf47fd61d,0x3371df3bf02bf007,0xf59592b571df323f,0xf7b771df411f2b4b,0x5fc2f73f411f7b00,0xfa9f91f66f4e0df8,0x23f3e3551df13f3a,0xa71df11f67f9957f,0xfd4f5bf87f11f77f,0xfa7f99a70df1e397,0xbf311f281df6bf11,0x1f8bf99481df1e37,0xe311f781df681df1,0xfabf9bf911f300f5,0xb81dfd5f0b3339bb,0xfcbf60bd81df6e4f,0xdf0b191dfdbff81d,0x91df00b0291dfe41,0x92b0b323f3491df3,0xdf4b1f2b591df595,0x92f4b1f7b0b7b691,0xfe6f0b79f0b95f0b,0x2e323f30bd31df4a,0xfc7f0bb1f0b99b7f,0x1dfebfa91dfd7fb1,0x870df1e3d91df3c9,0xf4ffbfb1fe91df99,0xdf990cf1e3bd3b1f,0x3b1ff7fe7fb1f3a1,0xcf7a1df08f9b1f5e,0x1aba616aab155591,0xb19a1df2b0102b2b,0x152b5aa1df139392,0xaa2b412b1ba1df14,0xf5af021df901df2b,0xb3e5b7f9957f651d,0x2ba2b0c0c110c0c2,0xcfa114b1e5a994ba,0xb538f28f99da1df2,0x1e52b50c110c1e52,0xaab11e52b1e59191,0x2b0102b2b1aba616,0xb548f139392b13cf,0xb412b12b1df14152,0x31df0ba01df2baa2,0x2e52b50b9967f0bf,0xa2ba2b0c0c110c0c,0xa114b1e52b5a994b,0xf5b1df994cf3b1df,0x50c110c2b2e56b1d,0xb83f52b1e591911e,0xb041df0b76f0b4b4,0x10c0c10b11a71df0,0x4b8b1df2e458f1e4,0x4b4b14b114b4b5cf,0x5f161ab1df4b1e41,0xf68f117cf6cf64be,0x1df1e410c0c1eb1d,0xf451df1010c1dffb,0x317b11e41e101c1d,0x2b1512b13e4317b1,0x64b8d144458f4451,0x1df56f12c1df4b61,0x15c1df4c1df0103c,0x51512b17b131317b,0xf4b4b31f458f42b1,0x1df141dfb9f86ff5,0x10c0c1c7f1177f75,0xdf4b8cf44458f444,0x4b4b14b114b4b7c1,0xdf119cf8c1df1e41,0xe410c0c1bc1dfac1,0x1df7e41e14cc1df1,0xffc1dfec1df10fdc,0xf80fb5facf88f78,0xf054f6e0dfa5f662,0xeb87faaf851df0f6,0xdf62bdddd2bd7feb,0xbcf66600068cf8b1,0xb33fccf3eb3eb05f,0xf46ab2b5dd5ddab2,0x698f9d1df8d1dfdc,0x6ebeba8f66000604,0x66ecf6dd6270df2b,0x1dfc8f6ed1df6b8f,0xdd02b01e1dfeb00e,0x6ebddeb2b042f060,0xbb0fdd6eb370dfeb,0xe1df2e062266fcf2,0xdf775bf6e1df2e05,0x6024b4b2a88aa91,0xe02e282a2727063e,0x308e1df7e1df01f,0x509e1df2b1e0330,0x88a4060004000550,0xdf00026a68227727,0x1df00be1df000ae1,0xde1df0030334e0ce,0xab05050ab0ee1df,0x6671f4000fe1df04,0xececd4fbaf2e014f,0x1df5cf62b882bebf,0xcec0f1df062e067c,0x882bbe02e6882b6e,0xdf86ecf60dfec6ec,0xdf66282f1df2b1f1,0x660004f1df6623f1,0xf1df7323762ce1df,0x6262422ba525a625,0xf0064f662212f642,0xbac91df7797fb51d,0x60006624b4b2a2b2,0x262262a22ba27270,0xdf707f1df6f1df26,0x7a04b0202b0a08f1,0xdf26a64b2277274b,0x1df7af1df7d1f9f1,0xf77a2fd5fcf1dfbf,0xc51df6afc9fe2f24,0xb74b994bd91df2e3,0x705fdf1df33374b4,0x363ff1df70ef1df0,0x7b747ab75959ab4b,0x370f1df7a8f477b7,0x7002df777994b63e,0xb1e3202df37102df,0xe32b374b4b74b994,0x4b302df973b60df5,0x62502df6629402df,0x6020662333602df6,0xba525962363702df,0xf6226427b27b2422,0x51df341df07f011d,0x2624b4b2a99a1e3d,0x62622292a2e36326,0xb2a99a1e3802df32,0x66226a6925e324b4,0x555a02df662902df,0x3962b02df6020662,0x62425ab5c02df132,0xdfd9f89f62264262,0xe91df99a7fcaf441,0x76262ecf621121e5,0x2df1e22e5ab5292,0x2dff02df99e02dfd,0x21921e521121e501,0x1df662241f6561e5,0x6bff51df7afe9f21,0x1e41c0fc0f1fbf11,0x212df66262112df6,0x12002df76262b8f6,0x2df2e461e42a2162,0xdf512df11412df31,0xf61e41c0fc0f1612,0x1e41e1066202712d,0x4c0f44317b2327b1,0x162522b11e4812df,0x462e5f1628d16445,0x27b162010298f144,0xab25152ab17b2313,0x9f96f6622b2f6464,0x11281df061df8aff,0x1df61e410c0c1f4f,0x6212102df76262ed,0x12df444644424b21,0x2dfb12df11a12df9,0xe41e11e410c0c1c1,0xf9e0dff3f55f93f7,0x12dfe12df69fd12d,0x222df122df022dff,0x3161df00a6fe41df,0xf1b1b2cfbd2e37bf,0x3b8c1df6cf3b3b1d,0xdf6422df05f322df,0x8f6722df622df522,0xe3202df36f1df00c,0x2df1b1b9c802df2,0x33b912df312df3bd,0x1b51b2b822df301e,0xa22df43b2b922df5,0x2df05e343b7b2c7b,0x30c22df03b01b0b2,0x33b3331b333d22df,0x2dfa1f1b3b332c33,0xc0dfd8f1b032dff2,0xdf132df19f5d0df2,0x99f432df332df232,0x1b1bda1df261df00,0x2df3b9cf7cf3b4cf,0x32df732df632df53,0xb9c7f1df000e1df8,0xf412df3be02df1b1,0x1b932df3333ba12d,0x2cb32df3ba32df1b,0xdf03b01b0c32df3b,0x2dfe32df1b3b0d32,0x42df9e31b042dff3,0xff8f3c0dfa3f7e31,0x361df00611dfbe0d,0x68f52f5b1df9928f,0xf001e1df52fac1df,0xf02df99420df8f1d,0x52fb12df512df52f,0x42df052f090242df,0x542df442df952f03,0x742df0009642df,0x2df0006000842df0,0x5000142df301e394,0xf407b07b0402b050,0x29f09f4c0df7b0d,0xf6b1df8838f1e31e,0xdfbc1dfeb1df720d,0x88e40df1e31e0720,0xf612df720df012df,0xe02e303720dfc12d,0xfa42df8720df5e35,0x2baa2b8c42dfb42d,0x1e42df8d42df82b1,0x81dfc4f00711df2b,0x110c1e52b50cf994,0x2b61ab868ab10c,0x114b1e52b5a994ba,0x42df839382b1555a,0x82b1052df841505f,0x2df90c32dfb22df4,0x11e50100c03e5024,0x52df00052b1e5919,0x60ab0252df0001,0xf0030331e0555ab0,0xf040505452df352d,0xe02baa2b4000552d,0x2b2e53a1df998bf1,0xe5a994b1e00c110c,0xe02e5053e0a114b1,0x2b1e591911e52b51,0x1df1e039f4b4bcc5,0xf01e41881e7f1168,0xb1e0752df2e0652d,0x2df01e418814b114,0x2e401e47e062e085,0x307b07b01e41881,0x502b03e430307b,0xdf952df56f104450,0xdfb52df451df1a52,0xdf4b6164b98f1c52,0x7b131317b1444d52,0x35f4042b151512b1,0xdf00b6fee0df4b4b,0xc1f7f11781df561,0x42f4cc1df1e410c,0x414b4b14b114b4b0,0xdf10d32dfc22df1e,0x444044400c010342,0xfc6f2baa2b7e41e1,0x2e92b9661df9af0a,0x11f0f1e52b51e32b,0xb999ab9a2ba2bf0f,0xf1e52b51e32b369a,0xf30999092b9a11f0,0x1f0f2b2e51e3d22d,0xb97b9491e353f0f1,0x52b1e53e351e3497]) (by decide +kernel)
def n113_d9_1 := Packed.states xRoots6 wBank 10 3 [0x1c6f01c7f0086f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l9_1 : LevelN true n113_T 9 n113_d9_1 := n113_g9 (decHints n113_P 193 [0x27fd6ffe0df6645f,0xf999bf761df841df,0xf1df6b0f3e51e408,0x12df44699302df61,0x9e32dfa1f1e54448,0xe51e4a42df442df9,0xccb2b1542e51e41,0xba616aab10ccb2b1,0x7b10ccb010cb2b1a,0xaa2b1e5457b13939,0xf941df231df84f2b,0x52b57a1df99abfda,0x94ba2ba2b1e42b2e,0x22df1e462e52b5a9,0x2df542df99f32dff,0x2b51e42b2e52b5b4,0xc2b4e5451e48c2e5,0xb0c2b2b662b0c2b0,0xdf5550c8c8c2b0c2,0x1df94f0f0df66bb0,0xc8cbbfeafa41df33,0x2f1df6fcf1e41cf8,0xdf1e468c8c402df6,0x42df8c8c042df032,0x5e4c42df6]) (by decide +kernel)
def n113_d9 : List (List Nat) := (n113_d9_0 ++ n113_d9_1)
theorem n113_l9 : LevelN true n113_T 9 n113_d9 := (LevelN_append n113_l9_0 n113_l9_1)
def n113_x9 := toC16 n113_d9
set_option maxHeartbeats 0 in
theorem n113_len9 : 35 = n113_d9.length := by decide +kernel
def n113_d10_0 := Packed.states xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n113_l10_0 : LevelN true n113_T 10 n113_d10_0 := levelStep_fast (nl := 35) (nx := n113_x9) (decHints n113_P 64 [0xf50f10f40f2dfd7d,0xd1f62f33c1fd0f60,0x61f402ff1f4e1f55,0x53f33e0f70f8d21f,0xf473f63f482f55ab,0x20f80f31f3383f92,0x41f4a2f12f471f55,0x93fb2f5437b34353,0x5d8f]) n113_cfg n113_l9 n113_len9 rfl (by decide +kernel)
def n113_d10 : List (List Nat) := n113_d10_0
theorem n113_l10 : LevelN true n113_T 10 n113_d10 := n113_l10_0
set_option maxHeartbeats 0 in
theorem n113_L : LowN true n113_R n113_T 11 := lowSearch n113_B n113_l10 (by decide +kernel)

def raw : Nat := 8861530432454787264
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, by decide +kernel⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n113_T) (V := 13) (p0 := 6) (p1 := 14) (p2 := 30) (p3 := 31)
    (by decide +kernel) (by decide +kernel) n113_B n113_L h hlt

end PEqualNP.Outside.V_meta_130081__k13

theorem PEqualNP.Outside.V_meta_130081__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8861530432454787264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8861530432454787264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_130081__k13.upper, PEqualNP.Outside.V_meta_130081__k13.lower⟩
