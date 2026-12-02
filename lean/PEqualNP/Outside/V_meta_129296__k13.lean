import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129296__k13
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
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)


def wBank : List (List Nat) := [[0xffff000000000000,0xc0c0c0c0c0c0c0c0,0xaaaa0000aaaa0000,0xffffaaaaaaaaaaaa,0xfafafafafafafafa,0xffff0000aaaa0000,0xffffff00ff00ff00,0x5555000055550000,0x3f3f00003f3f0000,0xff00ff00ff00,0x5555555500000000,0x3f003f003f003f00,0xeaeaeaeaeaeaeaea,0xfff0fff0fff0fff0,0xffff0000,0x5050505050505050],[0xfffff0f0f0f0f0f0,0x3f3f2a2a2a2a2a2a,0xaaaaaaaa00000000,0x3f3f3f003f003f00,0xf0f0f0f0f0f0,0xf0f00000f0f00000,0x5555000000000000,0xaaaaaaaaaaaa,0xfafafafafafa,0xeaea0000eaea0000,0xf0f00000f0f0000,0xcccc888888888888,0x5555505050505050,0xf000f000f000f0,0x3f3f000000000000,0xff50ff50ff50ff50],[0xaaaafafafafafafa,0xffffffffaaaaaaaa,0x3f3f3f3f00000000,0x2a2a2a2a2a2a2a2a,0xffc0ffc0ffc0ffc0,0xeaeaeaeac0c0c0c0,0xcccc0000cccc0000,0xfffffafafafafafa,0xffff505050505050,0xffccffccffccffcc,0xaa00aa00aa00aa,0xffffffffc0c0c0c0,0xaafaaafaaafaaafa,0xfafafafaf0f0f0f0,0xffaaffaaffaaffaa,0xff000000ff0000],[0xfafafafa00000000,0xff000000ff000000,0xeeeeeeeeeeeeeeee,0xcccccc00cc00cc00,0x1515000015150000,0xafafaaaaafafaaaa,0xf0f0a0a0a0a0a0a,0xfafaf0f0fafaf0f0,0xf0faf0faf0faf0fa,0xffaaffaaff00ff00,0xfafa0000fafa0000,0xfff0ff00fff0ff00,0xaaaaaaaa0000aaaa,0xfffff0f0fafaf0f0,0xaaaaaaaa,0xafaf0000afaf0000],[0xc8c8c8c8c8c8c8c8,0xffff3f003f003f00,0xffffc0c0c0c0c0c0,0xc0c0ccccc0c0cccc,0xffcc0000ffcc0000,0x505050505050,0xcccc000088880000,0xfcfcccccfcfccccc,0x50505050f0f0f0f0,0xfafafafaaaaaaaaa,0x3f3f00002a2a0000,0xc0c0ffff00000000,0xccccc0c0c0c0c0c0,0xccc0ccc0ccc0ccc0,0xff55ff5500000000,0xa0a0a0a0a0a0a0a0],[0xfafaaaaafafaaaaa,0xff55ff00ff00ff00,0xfafa0000aaaa0000,0xa0a0a0a0a0a0a0a,0xc0eac0eac0eac0ea,0xfff0fff0fff0,0xeaeaffffaaaaaaaa,0x5050f0f05050f0f0,0x5550555055505550,0xffff00f000f000f0,0xf0f0f0f000000000,0x3333000033330000,0x3f3f0000,0x5555aaaa0000aaaa,0xf0f0a0a0a0a0a0a0,0xaafa0000aafa0000],[0xffffffff00aa00aa,0xff50ff50ff50,0xc0c0808080808080,0x3f3f3f3f2a2a2a2a,0xbfbfaaaabfbfaaaa,0x55005500ff00ff00,0xf0f0f0f00000000,0xfffffffff0f0f0f0,0xffffffffff00ff00,0x3330330033303300,0x3232222232322222,0xc0c0d0d0d0d0d0d0,0xff00ff50ff50ff50,0xeaeac0c0eaeac0c0,0xf0f0f0f0,0x44444444cccccccc],[0xcc44cc44cc44cc44,0xc0c00000c0c00000,0xf0cffcc0f0cffcc,0xff50fff0ff50fff0,0xeaeaeaeaeaea,0x3030707070707070,0xbfbfaaaaaaaaaaaa,0xc0c0ffc0ffc0ffc0,0xffeaffeaffc0ffc0,0xff00aa00aa00aa,0xffffffaaffaaffaa,0x505000005050000,0xc8c8c8c8c0c0c0c0,0xeaeaeaea00000000,0xc0c0c0c0cccccccc,0xfff0fff0ff00ff00],[0xf050f050f050f050,0xcc00cc00cc00cc,0xe0eeeee0e0eeeee,0x5555ff50ff50ff50,0xaafaaafaaafa,0xffffaafaaafaaafa,0x3333222222222222,0x151500003f3f0000,0xffff0000c0c00000,0xfafafafa50505050,0x55550000,0x505000055550000,0xf0f0000ffff0000,0xf0f00000a0a0000,0x2a2a00002a2a0000,0xaaaa0000ffff0000],[0xa0a0aaaaa0a0aaaa,0xafafaaaaaaaaaaaa,0xfafaffffaaaaaaaa,0xc4c4c4c4c4c4c4c4,0xf000f000f000f000,0x33000000330000,0xfff00000fff00000,0xfcccfcccfcccfccc,0x2222222222222222,0xfff0ff50fff0,0x5555fafa5050fafa,0x1515151500000000,0x40404040c0c0c0c0,0xafaf0000aaaa0000,0x55550000ffff0000,0x5555550055005500],[0x5555555550505050,0xffff00aa00aa00aa,0xaaaaaaaafafafafa,0xccccccccc0c0c0c0,0xffffa0a0a0a0a0a0,0xff00ff00000000,0xcc00cc00cc00cc00,0xcccc0000cccc,0xff000000ff00,0xffffff00ffffff00,0x7f557f507f507f50,0xf0f0fafaf0f0,0xffc0ffc0ffc0,0xbfbfbfaabfaabfaa,0xaaaafffafffafffa,0xeaeaeaeac0c0eaea],[0xc0c0c4c4c4c4c4c4,0xcccc8c8c8c8c8c8c,0xccccc8c8c8c8c8c8,0x55550000aaaa0000,0x5555005000500050,0xaa00af00af00af00,0xaafaaafa00f000f0,0xffffff50ff50ff50,0x5505000055050000,0xaa00aaaaaa00aaaa,0xfafaaaaaaaaaaaaa,0xaaffaaaaaaaaaaaa,0xffff0a0a0a0a0a0a,0xaaaaaaaaaa00aa00,0xcccccccc88888888,0xcccccccccc00cc00],[0xaaaaaaaaffffaaaa,0x5555555555005500,0xaaaa000000000000,0xf0f0ffff00000000,0xfcfcfcfcfcfcfcfc,0xf0f0f000f0f0f000,0xfffcffccfffcffcc,0x3030303030303030,0x3f3f7a7a7a7a7a7a,0xffc0ffd0ffd0ffd0,0xeaeaeafaeafaeafa,0x808080aa80aa80aa,0xc0c0c0f0c0f0c0f0,0xaaaa0000aaaa,0x5050000ffff0000,0x15150000ffff0000],[0xeaea0000ffff0000,0x5050ff50ff50ff50,0xafafaf00af00af00,0xc0c0eaeaeaeaeaea,0xffff2a2a2a2a2a2a,0xffffeaeaeaeaeaea,0xc8c8c0c0c8c8c0c0,0xcccccc88cc88cc88,0xff0faa0aaa0aaa0a,0xeaeaeeeec0c0cccc,0xffffffff3f3f0000,0x3737000037370000,0x8080aaaa8080aaaa,0x7f7f555500000000,0xd5d50000d5d50000,0xafafaaaa00000000],[0xff0fff00ff00ff00,0xfafafafa0000fafa,0xff000000000000,0xf0f000000000000,0x5555000005050000,0xffff00000f0f0000,0xafafafafaaaaaaaa,0xaaffaaaaaaffaaaa,0xf5f5f5f500000000,0xf000f000f000f00,0xff00ffccff00ffcc,0xffff00ccffff00cc,0x5f5f00005f5f0000,0xffa0ffa0ffa0ffa0,0xff33ff00ff33ff00,0xfc00cc00fc00cc],[0x3030000030300000,0xf2f22222f2f22222,0xfefeeeeefefeeeee,0xfeeefeeefeeefeee,0xfcfc0000fcfc0000,0xa0aaaaa0a0aaaaa,0xddccddccddccddcc,0xeafaeafaeafa,0xffd0ffd0ffd0,0x7f7f7f507f507f50,0x3f3f3f103f103f10,0x55555050fafaf0f0,0xff55ffaaff00ffaa,0xaaaa5050fafa5050,0xc0c00000c0ff0000,0xff00fffaff50fffa],[0xff55ff50ff50ff50,0xeaeaffff00000000,0xfafa0000,0xffeaffeaffc0ffea,0xaf00af00af00,0xfafa5050fafa,0xf0f5a5a5a5a5a5a,0x3f153f1500000000,0xc000ff00ff00ff00,0xc0c0c0c0d5d5c0c0,0xaaaa0000afaf0000,0x5555f0f05050f0f0,0xaaaaf0f0fafaf0f0,0xfffff0f05050f0f0,0xaaaa0000fafa0000,0xfffafffafff0fff0],[0xeac0eaeaeac0eaea,0xf5f5f0f0f0f0f0f0,0xfffafffaff50ff50,0xffff555055505550,0xfffff0f000000000,0xc0c0ffff8080aaaa,0xc0eac0ea00000000,0xfafaffff00000000,0xafafaaaa,0xea00ea00ea00ea,0x5000500ff00ff00,0xa0a0000aaaa0000,0x333f0000333f0000,0x5555555540404040,0xd5d5d5d500000000,0xd5d5d5d5c0c0c0c0],[0xd5d5c0c0d5d5c0c0,0x3f3f3f3f3f003f00,0x5505550500000000,0xff50ff00ff50ff00,0xfffafffaaaaaaaaa,0xaaafaaaaaaafaaaa,0x55555555aaaaaaaa,0x55f500f000f000f0,0xc0c0cccccccccccc,0xfff0ff00ff00ff00,0xaaaf0000aaaf0000,0xaafa00f0aafa00f0,0xaafaaafa00000000,0xc0ffc0c0c0ffc0c0,0xc0c8c0c8c0c8c0c8,0xffff000000aa0000],[0xf0f0ffffa0a0aaaa,0xeaeac0c0c0c0c0c0,0xfafafafa,0xffaaffaaff00ffaa,0xfafafafaf0f0fafa,0xf0000000f0000,0xfa00fa00fa00fa,0x3030f0f03030f0f0,0x3a3a3a3a3a3a3a3a,0x5050000050500000,0xffff0000f0f00000,0x5555000050500000,0xafafafaf00000000,0xff0fff0f00000000,0xfff0fff000000000,0xff0f0000ff0f0000],[0xff0fff00ff0fff00,0x5555ffff00000000,0x5a5a5a5a5a5a5a5a,0xf0f0000000000000,0xaaaaaa00aa00aa00,0xaaaaaaaaa0a0a0a0,0xaaaaffff00000000,0xff00ffff00000000,0xffaaffaa00000000,0xffff000055550000,0xf0f0f0f0fafafafa,0xfffafffafffafffa,0xf0f00000ffff0000,0xffaa0000ffaa0000,0xffaaff00ff00ff00,0xfafaf0f0f0f0f0f0],[0xf0f0f0f0fffff0f0,0xfc00fc00fc00fc,0xeeaaeeaaeeaaeeaa,0x3f3f3f003f3f3f00,0xff2aff2aff2aff2a,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00,0xeeeeaaaaeeeeaaaa,0xf0a0f0a0f0a0f0a0,0x202222202022222,0xceceeeeececeeeee,0xfaeafaeafaeafaea,0xfefeaaaafefeaaaa,0x30003000300030,0x5544554455445544,0xa0f0a0f0a0f0a0f0],[0xf0c0f0c0f0c0f0c0,0xffccccccffcccccc,0xffeeffeeffeeffee,0xf5f0f5f0f5f0f5f0,0xfaaafaaafaaafaaa,0x3300330033003300,0x5500550055005500,0xbfbfbfaa3f00bfaa,0x151500002a2a0000,0x2a2aaaaa2a00aaaa,0x3f3faaaa0000aaaa,0x3f00bfaa3f00bfaa,0x3f153f003f003f00,0xbfbf0000bfaa0000,0xbfbf3f00bfaa3f00,0xffff80aa80aa80aa],[0xffffbfaa3f00bfaa,0xeaea000080800000,0x5050000aaaa0000,0x3fff00f000f000f0,0x7f7f505050505050,0x3f3f30303a3a3030,0x4444000088880000,0x5555ffaa5500ffaa,0xafaf0f00af000f00,0xbfbfaaaa8080aaaa,0xfffafffa3f003f00,0xc0c0f0f0d0d0f0f0,0xcc44cc00cc00cc00,0xcfcf8a8a8a8a8a8a,0xffeaffea3f003f00,0xeaeaffff2a2a0000],[0xeaeaffff2a2a2a2a,0x5000055550000,0x5050000afafaaaa,0xa0f0a0aaaffaaaa,0x150015003f003f00,0x1515000000000000,0x2a2a00003f3f0000,0x2a3f2a2a2a3f2a2a,0x3333000022220000,0x370037003f003f00,0x3737000000000000,0xffffaaaaffffaaaa,0x3f103f103f103f10,0x3f2a3f2a3f003f00,0xff3fff00ff00ff00,0x3f3f000015150000],[0x5555555515150000,0xaaaaaaaabfbfaaaa,0xbfbfaaaa00000000,0xd5d5ffff00000000,0xffffffff8080aaaa,0x5555ff005500ff00,0xaaaa0000aaff0000,0xaaff0000aaaa0000,0xbfaabfaa3f003f00,0xbfbfaaaa3f3f0000,0xeaeac0c0ffffc0c0,0xffeaffeaff00ff00,0xffffaaaaeaeaaaaa,0xfafafafac0c0c0c0,0xc8c8cccc88888888,0xfffa0000aaaa0000],[0xffff0000afaf0000,0xffff0000fafa0000,0xffff0000ffaa0000,0xeaea0000c0c00000,0xeaeaaaaac0c00000,0xeaeaffffc0c0c0c0,0x44444444cccc4444,0x50505050f0f05050,0xc0c0c0c0ccccc0c0,0xfafafafaaaaafafa,0xfff0fff0ff00fff0,0xf0000ffff0000,0xaa0000ffff0000,0xaa00aaffff00aa,0xfa00fa00aa00aa,0x5555555505050000],[0x5f5f555500000000,0xf0f0000afafaaaa,0x2a2a2a2a00000000,0x3333000033ff0000,0x333300003f3f0000,0x3333000077770000,0x33bb000033bb0000,0x3b3b00003b3b0000,0x3f2a3f2a3f2a3f2a,0x3f3f000033330000,0x4444cccccccccccc,0x5050000055550000,0x5050f0f0f0f0f0f0,0x5505550055055500,0x5505550555005500,0x5555000055000000],[0xafafffff00000000,0xc8c8ccccc8c8cccc,0xcccccccc8888cccc,0xaaaaaaaa80808080,0xafaf000000000000,0xafafaaaa0f0f0000,0xafafaaaaffffaaaa,0xbbbb000033330000,0xffeaffeaffeaffea,0xf0faf0fa00aa00aa,0xfafaf0f0aaaa0000,0xfffafffaffaaffaa,0xff55000000000000,0xff55ff0000000000,0xff55ffff00000000,0xfff5fff500000000],[0xffffaaaaafafaaaa,0xff0aff0aff00ff00,0xfffafffaff00ff00,0xf0faf0f0f0faf0f0,0xf0faf0fa00000000,0xf0faf0faf0f0f0f0,0xfafafafa0a0a0a0a,0xf0f0f0f00000f0f0,0xa000a000a000a,0xf000f00000000,0x55000000550000,0x55005500000000,0xaa000000aa0000,0xaa00aa00000000,0x505050500000000,0xa0a00000a0a0000],[0xa0a0a0a00000000,0xa0a0a0aaaaaaaaa,0xf0a0f0a0f0a0f0a,0xffffffff0f0f0000,0xf0f0f0f0a0a0a0a,0xf0f0f0f0f000f00,0xf0fffff00000000,0x5f5f5f5f00000000,0xa0a0a0a0aaaaaaaa,0xaa0aaa0aaa0aaa0a,0xaaa0aaa0aaa0aaa0,0xaaaaaaaa0a0a0a0a,0xf0fff0f0f0fff0f0,0xf5f50000f5f50000,0xf5f5f0f0f5f5f0f0,0xf5f5f5f5f0f0f0f0],[0xff0aff0aff0aff0a,0xff0fff0fff00ff00,0xff550000ff550000,0xff55ff00ff55ff00,0xff55ff55ff00ff00,0xffaaff00ffaaff00,0xffff0000ff000000]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x6666666666666666
def n0_R : List Nat := [0,1]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 3 2 2 4 5 0xf n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n0_d2_0 := decStates n0_I wBank 9 1 [3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2_0 : LevelN true n0_T 2 n0_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 1) rfl rfl (by decide +kernel)
def n0_d2 : List (List Nat) := n0_d2_0
theorem n0_l2 : LevelN true n0_T 2 n0_d2 := n0_l2_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 3 := lowSearch n0_B n0_l2 (by decide +kernel)

def n1_T : Nat := 0x606060606060606
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4]
def n1_QM : List Nat := [1,8,0x10,0x20,0x40,0x80]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 1 1 63 2 6 64 0x41 0xfff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d3_0 := decStates n1_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3_0 : LevelN true n1_T 3 n1_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 2 [0x1e0]) n1_cfg (LevelN_nil true n1_T 2) rfl rfl (by decide +kernel)
def n1_d3 : List (List Nat) := n1_d3_0
theorem n1_l3 : LevelN true n1_T 3 n1_d3 := n1_l3_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 := lowSearch n1_B n1_l3 (by decide +kernel)

def n2_T : Nat := 0x1e1e1e1e1e1e1e1e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x10]
def n2_QM : List Nat := [1,0x20,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 1 1 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d3_0 := decStates n2_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3_0 : LevelN true n2_T 3 n2_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 2 [0x2e0]) n2_cfg (LevelN_nil true n2_T 2) rfl rfl (by decide +kernel)
def n2_d3 : List (List Nat) := n2_d3_0
theorem n2_l3 : LevelN true n2_T 3 n2_d3 := n2_l3_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 := lowSearch n2_B n2_l3 (by decide +kernel)

def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,0x20]
def n3_QM : List Nat := [1,2,0x10,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n3_d3_0 := decStates n3_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 2 [0x1e0]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 := lowSearch n3_B n3_l3 (by decide +kernel)

def n4_T : Nat := 0x2e2e2e2e2e2e2e2e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,0x20]
def n4_QM : List Nat := [1,0x10,0x40,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d2_0 := decStates n4_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 := lowSearch n4_B n4_l2 (by decide +kernel)

def n5_T : Nat := 0x3e3e3e3e3e3e3e3e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x10,0x20]
def n5_QM : List Nat := [1,0x40,0x80]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 1 1 7 5 3 8 0x1249 0x7fff n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n5_d3_0 := decStates n5_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l3_0 : LevelN true n5_T 3 n5_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 2 [0x1e0]) n5_cfg (LevelN_nil true n5_T 2) rfl rfl (by decide +kernel)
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
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40]
def n6_QM : List Nat := [1,4,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x6e6e6e6e6e6e6e6e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n7_B n0_B n0_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,0x20,0x40]
def n7_QM : List Nat := [1,0x10,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0xe8e8e8e8e8e8e8e8
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,0x20,0x40,0x80]
def n8_QM : List Nat := [1,2,4,0x10]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := decStates n8_I wBank 9 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x6e006e006e006e
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n7_B n7_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,0x20,0x40]
def n9_QM : List Nat := [1,0x10,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x7e0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0x23e023e023e023e
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],true),(0xf0f0f0f0f0f0f0f,3,[0,1,3],false),(0x3333333333333333,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n10_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n10_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n10_B n5_B n5_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,0x10,0x20,0x200]
def n10_QM : List Nat := [1,0x40,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0,2,4,1,3,5]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d3_0 := decStates n10_I wBank 9 1 [0x15117]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 0 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
def n10_d4_0 := decStates n10_I wBank 9 1 [0xc41f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 1) (nx := n10_x3) (decHints n10_P 5 [0x52103]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
def n10_d5_0 := decStates n10_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 := levelStep_fast (nl := 1) (nx := n10_x4) (decHints n10_P 20 [0x2414514e032e0300,0x212124]) n10_cfg n10_l4 n10_len4 rfl (by decide +kernel)
def n10_d5 : List (List Nat) := n10_d5_0
theorem n10_l5 : LevelN true n10_T 5 n10_d5 := n10_l5_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 6 := lowSearch n10_B n10_l5 (by decide +kernel)

def n12_T : Nat := 0x6fa06fa06fa06fa
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 2) n12_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400]
def n12_QM : List Nat := [1,4,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0,1,2]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d5_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 16 [0x20011e01e23e11e0,0x1e11e0]) n12_cfg (LevelN_nil true n12_T 4) rfl rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 6 := lowSearch n12_B n12_l5 (by decide +kernel)

def n13_T : Nat := 0x7fa07fa07fa07fa
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0x1111111111111111,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n13_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n13_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n0_B n0_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400]
def n13_QM : List Nat := [1,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0,2,3,1]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d5_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 16 [0xe03001e23e1031e0,0x1e135]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0xafe0afe0afe0afe
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n14_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d3_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 0 []) n14_cfg (LevelN_nil true n14_T 2) rfl rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 := lowSearch n14_B n14_l3 (by decide +kernel)

def n17_T : Nat := 0x2aee2aee2aee2aee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800,0x2000]
def n17_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x2efa2efa2efa2efa
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0xcccccccccccccccc,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0x4444444444444444,3,[2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n18_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n18_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n18_B n0_B n0_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13],[0,2,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n18_QM : List Nat := [1,4,0x100,0x1000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0,1,2,4,5,3,6]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d3_0 := decStates n18_I wBank 9 2 [0xa9298b128a625]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4_0 := decStates n18_I wBank 9 3 [0x2507d4c3ae91f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 2) (nx := n18_x3) (decHints n18_P 9 [0x323005254]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxHeartbeats 0 in
theorem n18_len4 : 3 = n18_d4.length := by decide +kernel
def n18_d5_0 := decStates n18_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 3) (nx := n18_x4) (decHints n18_P 13 [0x2261e042e05e11e0,3]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x2efe2efe2efe2efe
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 8) n19_B n4_B n4_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n19_QM : List Nat := [1,0x100,0x1000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[3,0,2,1]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 9 2 [0x643c9417]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 0 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxHeartbeats 0 in
theorem n19_len3 : 2 = n19_d3.length := by decide +kernel
def n19_d4_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 2) (nx := n19_x3) (decHints n19_P 4 [0x3210]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x3eee3eee3eee3eee
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n20_B n5_B n5_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n20_QM : List Nat := [1,0x10,0x100,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x4e0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 := lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x3efe3efe3efe3efe
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n21_B n5_B n5_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n21_QM : List Nat := [1,0x100,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d4_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0x5e0]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 := lowSearch n21_B n21_l4 (by decide +kernel)

def n22_T : Nat := 0x6aea6aea6aea6aea
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n22_B n6_B n6_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[1]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000]
def n22_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x8e0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0xa880a880a880a880
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n23_B n8_B n8_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[1],[1,2],[2],[2,1],[1,2,1]],[7,11,13,15],[0,1,2,3,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [0x80,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 1 1 4095 4 12 4096 0x1001001001 0xffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 2 [0x3e0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 := lowSearch n23_B n23_l4 (by decide +kernel)

def n24_T : Nat := 0xaefeaefeaefeaefe
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,0x100,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d3_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 := lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xe888e888e888e888
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n25_B n8_B n8_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[0],[0,2],[2]],[3,7,11,13,14,15],[0,1,2,4,5,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x80,0x800,0x2000,0x4000,0x8000]
def n25_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d4_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 2 [0x2e0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 := lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0xe8eae8eae8eae8ea
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n26_B n8_B n8_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[],[1]],[1,3,5,6,7,11,13,14,15],[0,2,4,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,0x20,0x40,0x80,0x800,0x2000,0x4000,0x8000]
def n26_QM : List Nat := [1,4,0x10,0x100,0x200,0x400,0x1000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d4_0 := decStates n26_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 2 [0x3e0]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 := lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0x2a3fee002a3fee
def n27_R : List Nat := [0,1,2,3,4]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,2,18)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := [(0x5555555555555555,5,[3,1,2,4],false),(0xcccccccccccccccc,5,[4,3,2,0],true),(0xaaaaaaaaaaaaaaaa,5,[3,4,1,2],true),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xffff0000ffff,5,[0,3,1,2],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0x303030303030303,3,[0,3,4],false),(0x505000005050,3,[1,3],false),(0x555500005555,4,[3,1,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],true),(0x5050505050505050,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x8888888888888888,4,[2,3,4],true)]
set_option maxHeartbeats 0 in
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n27_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 2) n27_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 1) n27_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n27_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 4) n27_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n27_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 3) n27_B n8_B n8_L (by decide +kernel)
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,17,19,21],[0,4,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x200000]
def n27_QM : List Nat := [1,0x10,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 13 13 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[1,9,0,12,2,3,7,5,4,6,8,11,10,13,14,17],[18,15,16,19,20,21,23,29,26,27,22,28,25,24]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n27_d4_0 := decStates n27_I wBank 9 9 [0x204547800aa14e69,0x166a63b0588cb401,0x4b4eb00965d401,0xb98a5aaa004b454]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 9 [0x101591160]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxHeartbeats 0 in
theorem n27_len4 : 9 = n27_d4.length := by decide +kernel
def n27_d5_0 := decStates n27_I wBank 9 17 [0x16c02a72caa14e4f,0xa8b4811517802a8,0x4465a00a04b201,0x16c48012d804165b,0x31476a90096eaa01,0x3ac7eea1faa58a5b,0xa91717aac3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 := levelStep_fast (nl := 9) (nx := n27_x4) (decHints n27_P 109 [0x94b55611132ba0,0xb6901b12b6696363,0x3b31e11b31b8b3b2,0x39395b0055116663,0xb111b9b1b111993b,0x6b501b16393666b0,0xb650965090b1b19,0x4b245690b6ab907b,0x7a1ab50b5b0]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxHeartbeats 0 in
theorem n27_len5 : 17 = n27_d5.length := by decide +kernel
def n27_d6_0 := decStates n27_I wBank 9 8 [0xfc543e540fd4e3f,0x2a47ea61f8047681,0x5c3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 := levelStep_fast (nl := 17) (nx := n27_x5) (decHints n27_P 251 [0xb765560822a44432,0x3b60a3030079d,0x227444722b800089,0x7a77878865579007,0x247e288782b866ba,0x37b3731b114b1b1e,0xaa71a1a11b173a3a,0xb550b072442aa7,0x7005b907b389eb80,0x312e018b331391e0,0xb0b050131314b331,0x5b1e060bfb69b0ba,0x434266bbb603b2e0,0x8000b55707734272,0x2aaacba071e0870c,0x52c1c609096bb424,0x1e13171e87885656,0x13e41e11e31e41e3,0x1e4a7cb72221e]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_d6 : List (List Nat) := n27_d6_0
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := n27_l6_0
def n27_x6 := toC16 n27_d6
set_option maxHeartbeats 0 in
theorem n27_len6 : 8 = n27_d6.length := by decide +kernel
def n27_d7_0 := decStates n27_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l7_0 : LevelN true n27_T 7 n27_d7_0 := levelStep_fast (nl := 8) (nx := n27_x6) (decHints n27_P 38 [0x46b29b4242424202,0x7b05b05504b54242,0x83b8b85e502b080]) n27_cfg n27_l6 n27_len6 rfl (by decide +kernel)
def n27_d7 : List (List Nat) := n27_d7_0
theorem n27_l7 : LevelN true n27_T 7 n27_d7 := n27_l7_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 8 := lowSearch n27_B n27_l7 (by decide +kernel)

def n28_T : Nat := 0x3fffee003fffee
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n28_B n13_B n13_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21],[0,4,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n28_QM : List Nat := [1,0x10,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d6_0 := decStates n28_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6_0 : LevelN true n28_T 6 n28_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 2 [0x24fe0]) n28_cfg (LevelN_nil true n28_T 5) rfl rfl (by decide +kernel)
def n28_d6 : List (List Nat) := n28_d6_0
theorem n28_l6 : LevelN true n28_T 6 n28_d6 := n28_l6_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 := lowSearch n28_B n28_l6 (by decide +kernel)

def n29_T : Nat := 0x6effaa006effaa
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,19,23),(3,0,8),(4,2,18)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff,5,[0,4,1,2],false),(0x505050505050505,4,[1,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff000000ff0000,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x303030303030303,3,[0,3,4],false),(0x404040404040404,3,[3,4],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xf0000000f00000,3,[0,1],false),(0xc000c000c000c0,3,[0,4],false),(0xf000f000f000f0,4,[0,1,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n29_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n29_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 16) n29_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n29_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n29_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n29_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 20) n29_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 20) n29_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 6) n29_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n6_B n6_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,21,22],[0,2,4,6,16,20,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000]
def n29_QM : List Nat := [1,4,0x10,0x40,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[3,2,5,6,12,1,4,10,0,11,9,7,8,13,16,15],[19,14,18,17,20,21]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d5_0 := decStates n29_I wBank 9 8 [0x13cb2ec1d93d0259,0x98e2591713cb426,0x560b4ed1dd5c4c5d,0x2e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 126 [0x5544733443773393,0xa33a730007007733,0x331e70b0ba3370b3,0x774470400490a7,0x337a3770b1b1b374,0xa31b0b0ba733779a,0x3334333054500040,0x477449077740037,0x74007040]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 8 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 9 9 [0xfc3a3b408f4543e,0x5476261e93c7607,0x170f85c3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 8) (nx := n29_x5) (decHints n29_P 276 [0xe23e1045e01017e0,0x931e91e122e03e13,0x4442b33e28883444,0x1e13e23e11e23e13,0xe11e022e055538e0,0xb061e13e23e11e03,0x221000555a00b880,0x6622a00060021e01,0x5b0032e05556002,0xb1e34e03b3e06b5e,0x7b0b74a41e34b332,0xe63e23aaa4b30b1b,0xe28883e23aaa8b31,0x38e029e01e624e63,0x5550002003e63e20,0x40003b0090901e6,0x1140202011101011,0x5450500011228989,0x444902662210120,0x49b03e13e21e93e1,0x22e1011220220440,0x2e]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
def n29_x6 := toC16 n29_d6
set_option maxHeartbeats 0 in
theorem n29_len6 : 9 = n29_d6.length := by decide +kernel
def n29_d7_0 := decStates n29_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l7_0 : LevelN true n29_T 7 n29_d7_0 := levelStep_fast (nl := 9) (nx := n29_x6) (decHints n29_P 36 [0xb0ab9b11e58b51e8,0x7b886b7e83b06012,0x11e55b554b1e51e8,0x216]) n29_cfg n29_l6 n29_len6 rfl (by decide +kernel)
def n29_d7 : List (List Nat) := n29_d7_0
theorem n29_l7 : LevelN true n29_T 7 n29_d7 := n29_l7_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 8 := lowSearch n29_B n29_l7 (by decide +kernel)

def n30_T : Nat := 0x23effee023effee
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,4,20)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x55000000550000,3,[1,2],false),(0xaaaa0000aaaa0000,4,[1,2,3],true),(0xaaaaaaaaaaaaaaaa,5,[4,2,1,3],true),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x3030303030303030,4,[0,3,4],false),(0x50005000500050,3,[1,4],false),(0x1111111111111111,4,[2,3,4],false),(0x3333000033330000,3,[0,2,3],false),(0xf0f00000f0f0000,3,[0,1,3],false),(0x1010101010101010,3,[3,4],false),(0x505050505050505,3,[1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n30_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 17) n30_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 1) n30_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 4) n30_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n4_B n4_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(3,2,3)]),(8,[]),(6,[(1,0,1)]),(9,[]),(10,[]),(0,[(0,2,3)]),(0,[(0,1,3),(0,2,3)]),(6,[(0,2,3)]),(11,[]),(2,[(1,1,2),(3,3,4)]),(12,[]),(0,[(0,1,3)]),(2,[(1,1,2)]),(0,[(0,1,3),(1,0,4)]),(13,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,25],[0,4,16,22,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x2000000]
def n30_QM : List Nat := [1,0x10,0x10000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 23 23 4095 20 12 4096 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[3,7,4,0,2,5,1,11,9,10,18,6,12,19,24,13],[23,26,29,25,27,28,34,14,33,41,42,39,21,36,40,31],[30,43,38,35,37,46,32,15,8,50,22,20,51,53,48,56],[49,45,44,57,69,65,54,52,60,61,47,58,70,17,16,55],[63,59,64,62,66,67,68,71,72,74,75,73]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d2_0 := decStates n30_I wBank 9 2 [0x1a8e460189a50460,0x31]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l2_0 : LevelN true n30_T 2 n30_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 1) rfl rfl (by decide +kernel)
def n30_d2 : List (List Nat) := n30_d2_0
theorem n30_l2 : LevelN true n30_T 2 n30_d2 := n30_l2_0
def n30_x2 := toC16 n30_d2
set_option maxHeartbeats 0 in
theorem n30_len2 : 2 = n30_d2.length := by decide +kernel
def n30_d3_0 := decStates n30_I wBank 9 7 [0xec6282311a50458,0xc4a072311a8e458,0x1a5002918854d480,0xec8847308c42a32]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3_0 : LevelN true n30_T 3 n30_d3_0 := levelStep_fast (nl := 2) (nx := n30_x2) (decHints n30_P 5 [0x5b0e3b5b5b]) n30_cfg n30_l2 n30_len2 rfl (by decide +kernel)
def n30_d3 : List (List Nat) := n30_d3_0
theorem n30_l3 : LevelN true n30_T 3 n30_d3 := n30_l3_0
def n30_x3 := toC16 n30_d3
set_option maxHeartbeats 0 in
theorem n30_len3 : 7 = n30_d3.length := by decide +kernel
def n30_d4_0 := decStates n30_I wBank 9 21 [0xed045a18855046a,0x140e45a18854e463,0x54d47818854d46a,0x54d263149a8b829,0x1a4b815191a4f031,0x54c6c618854c632,0x55023b2211c7644,0x1108e15348a46247,0xec5247389108e4d,0x55043b188546482,0x110a015350a46250,0x110a04e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 7) (nx := n30_x3) (decHints n30_P 28 [0x9b6b8b6ba3b5b3ba,0x7b020fab5bab9b8b,0xb9b3bab17b107b10,6]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxHeartbeats 0 in
theorem n30_len4 : 21 = n30_d4.length := by decide +kernel
def n30_d5_0 := decStates n30_I wBank 9 48 [0x1112a4f1916d2a7c,0x3b83a571916c3a7c,0xbcceef1f855de5b,0x1688e15ac9e85244,0x1c87e153916c2a82,0x54d45a1916de07c,0x1a47e153496cd43e,0x1102a4f14910b66d,0xc42a631891c2a6b,0x54963b18854c629,0x54962922054d644,0x54b63b4b054d696,0x3187e3b14854e6c6,0x1e476472d8ec5257,0x16852472e8a48e15,0x1e86215191a82b5a,0x16876322f0ec2a32,0x1e862500a9a9e215,0x3c88e153d0a4a015,0x140bc29ad979e23e,0x571e85e79a5cbc29,0x1712e322e3c88e5e,0x1e697]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 21) (nx := n30_x4) (decHints n30_P 275 [0x6520f8402131b4b,0x93b229a2200a21c9,0x217248b6b4125b29,0xb2a1cab1cfca2002,0xcbc5c4c22a7b5529,0xdb12ccb02118c7c6,0xcb2c220eb000cb00,0x3c1b1b8bdb111e0,0xb30f0005cdb220cc,0x44110bbcb9c0fb0c,0x1e1000cc011400,0xc0041db40004411,0x10c018c380141bb1,0xc09179c2c090c011,0x1e0900221e099007,0x2203c11225b20cb2,0x1c12bc3213c3b4c1,0x9b200a00a3e0221c,0xab1e20cc0cc200eb,0x5aa0afc92fbeb6b9,0x6a26026ca97b8e05,0x101011060662fc9,0x6e090]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxHeartbeats 0 in
theorem n30_len5 : 48 = n30_d5.length := by decide +kernel
def n30_d6_0 := decStates n30_I wBank 9 53 [0x17cb6952f8a6ba5f,0x16c3a5f4a8fc5295,0x15d8e2f2f8c83a5e,0x3d4b43217978522f,0x54344b4c068b415,0x178641a2d0a4345b,0x260b8154c1682a98,0xa4b65d2dbc0be29,0xec535e2f8c8b65c,0x17c53602fbd87f5f,0x54b6470a96c5215,0xa42a5b1885496c4,0xfc1a152d8ec2a5b,0xc4ae471fbd07e97,0xfc52442fbb87e29,0xbec4292fd847e44,0x58c763b1fa587e96,0x250645e4b8f5ec3d,0x1782a322d054645e,0x5907c500a9686232,0xa03e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6_0 : LevelN true n30_T 6 n30_d6_0 := levelStep_fast (nl := 48) (nx := n30_x5) (decHints n30_P 1413 [0x5b1b1b4b00198118,0x1900655603b041b0,0xb9000dc03b1b1b91,0x731138b06b1981b1,0x1110182291110755,0x190119191110198b,0xdc00033443113003,0x34047b3e08822000,0x2022011975573dc0,0xf0022203e20dc20,0xb90222e02220004,0x22000a5e0222e09a,0x10222e01210be100,0x14445e102204e101,0x202a00b203e102e,0x101106e109805e12,0x110101011120200,0x26e12112be104400,0x10060650ffc061be,0xe012102e13130001,0x2001112111010111,0x1002025e060f0022,0x1b1210010012b12b,0x7170022001111e0,0x707007507007007,0x101001818110110,0xb1b110d7217e0333,0x4044001b1b01177b,0x40c003300112233,0x1b01b11bb6722674,0x7272727173331b5b,0x21212218b1027727,0xa9891e57506302e,0x21e06e501e53e21e,0x373573707757775e,0x7270707a7a757757,0x82e2442633691192,0x7ad091e13830770f,0x1db9ec901d2b83bd,0xb2b2b43c8119191,0x2b1205c0280f200b,0x10d2b2b2d92b912b,0x42b09b3d0110bcd1,0x32110a0b110deb14,0x1810118811b18113,0x202004d20881442b,0xb2202202020200dd,0xc2e0fb3e0cccbebc,0xb04440006c00100a,0x12b2d20200ed0002,0xe1bc93d905d2e010,0x44047d06d00fb001,0xbcd2021e00b008d0,0x9009c13d105d0,0x4ac0fd006c009008,0x12111e00b0111440,0xac0100101110005e,0x5610109d10114414,0x10102e15606590f,0x3110101131310101,0xa65a0f5611044013,0xb41118131311aa56,0x8801e12b81134342,0x6a65b0f561188110,0x40d11bd91112b115,0xec012b0b1134342b,0x8220004b013310ab,0xfb08112e03034b,0x56561b1b44001b1b,0x11b196b043431b1b,0x3034430e1b01b1b,0x604b3b047b306d0c,0x19194b0030300565,0x3b003434007d03c,0x3e04b856560004b0,0x7003303434001919,0xa2e01e104e16705,0x801e1ac2e10ee1a,0x31e11e0565610118,0x11141404102e131,0xf112e04042e1ac,0xec301d0b85656000,0x1e014140409007c3,0x511e514041181e09,0x1e21e12ee12e506e,0x5075575757507557,0x1e277008aa85757,0xe010f0001109e21e,0x1001100011019198,0xd013015e01100010,0x570750570113139,0x3211010110220111,0x125797525723e131,0x1910110900f01221,0xb12b120228111211,0x24c3e21221012b12,0x1e24d2111098d06e,0x57572204b034b320,0xe201e24d28191022,0xed08c2e291c0b901,0xb2090b0202e201c,0x2e59aa91e2dd7e2,0xe53e21e01e51e22e,0xad02c2e59aa91e25,0x53e209a03e51e20a,0x1e25e]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_d6 : List (List Nat) := n30_d6_0
theorem n30_l6 : LevelN true n30_T 6 n30_d6 := n30_l6_0
def n30_x6 := toC16 n30_d6
set_option maxHeartbeats 0 in
theorem n30_len6 : 53 = n30_d6.length := by decide +kernel
def n30_d7_0 := decStates n30_I wBank 9 23 [0xfdd23f178fc3a3f,0x31c7e981f068761a,0xfc1e3f2d8feca3f,0x2507e321f81c7f66,0xfc083f0a8ec2a3f,0xa47e2e1f8c47ec4,0x190f81a3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7_0 : LevelN true n30_T 7 n30_d7_0 := levelStep_fast (nl := 53) (nx := n30_x6) (decHints n30_P 1293 [0x10b9883160595860,0x8840400b91110003,0x5e0901100180aba1,0x9b10101810b11811,0x2e081010b901e100,0x306b000306052526,0x20401e40010100b0,0x422022020202004c,0x40005c007b88dc1e,0x51612e404e41e01e,0x1102e132e1316151,0x2fe15e07e1014141,0x5151611e01e10100,0x1811144432e13161,0x2022e104e1414011,0x111011e49e11e420,0x101216e4bb414118,0xdb02c214bb40182e,0x5e4018c11e420201,0x104e30c3e39e6363,0x671e0db1017c9c18,0x111011e313675151,0x3e31141410b1110b,0x1333a7a7a7a71717,0x81e10b110b1e18e3,0x3675050677b830f,0x4000333801e1003,0x7070707173e3004,0x1101104e304e307,0x3675252674e01010,0xb000b1b1e10b3c34,0x322e301b6b3b00f1,0x1e4272727171e3fb,0x9b1033343e3eb3e3,0x63755a5376567e41,0x4545550555a55566,0x17178e653e656625,0x21221910272707a7,0xa0f6d55376562e21,0x1e590f11e5335755,0x66254545556667d8,0x707a7a74e657e65,0x5376469e21e02727,0x5550555155537550,0x3e656e652e605550,0x1e40707a7a76664,0x662e36361e37e41e,0x6656665666566656,0x7772ae3633566656,0x7775777577757775,0xe2121221a1057474,0xe0f050601009d012,0xd0316e0110506060,0x102e1003031b0f0b,0x400011180001010,0x101001100011004,0xb526019c010f212e,0x121005260b60f0f0,0x4d0b311e42020220,0xb12b15d12b10b931,0x9ad0b004e401fd10,0x10b92d100414000b,0xf201e484bb413e40,0x2bc001f2027c0c0,0xd00b2b3d2b1e4202,0xbb400bcd01e402b1,0x6656e65661e4ec44,0x7171766652e65665,0x6171717171537553,0x58555051e122e166,0x73e31e2554545255,0x7a7a751675167171,0x7e383313313e3a7a,0x811102e15d1181e1,0x1e811414140f111,0x52602020200d0f2,0xb84b1e4220220526,0x8d1e030ed03084,0x41e0108010001e40,0x656604e406e4ec48,0xa752e656656e652e,0x27053755370707a7,0x663e212e5051e027,0x2e3554545253e26,0xf670707a71730c3,0xe3833070756c6758,0x118110eb2e303306,0x1dfd110b5b110bac,0x5c0008d03338c101,0x4e16b8b4040dd60f,0x516151611e01e10,0xe105e131113ae11e,0x70f111e0182e12d5,0xe36331144114150f,0xd575757575757fba,0x2c121c0f10f1ab19,0x4c22d0f]) n30_cfg n30_l6 n30_len6 rfl (by decide +kernel)
def n30_d7 : List (List Nat) := n30_d7_0
theorem n30_l7 : LevelN true n30_T 7 n30_d7 := n30_l7_0
def n30_x7 := toC16 n30_d7
set_option maxHeartbeats 0 in
theorem n30_len7 : 23 = n30_d7.length := by decide +kernel
def n30_d8_0 := decStates n30_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l8_0 : LevelN true n30_T 8 n30_d8_0 := levelStep_fast (nl := 23) (nx := n30_x7) (decHints n30_P 44 [0x6bc60c63ab66d8c3,0x7b33c3bb646db6fb,0xb7d2c4c3435c36c3,0x4eb9b6b447c9c8b5,0x3b4]) n30_cfg n30_l7 n30_len7 rfl (by decide +kernel)
def n30_d8 : List (List Nat) := n30_d8_0
theorem n30_l8 : LevelN true n30_T 8 n30_d8 := n30_l8_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 9 := lowSearch n30_B n30_l8 (by decide +kernel)

def n31_T : Nat := 0xafeffee0afeffee
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,4,20)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0x3333333333333333,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n31_B n18_B n18_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,27],[0,4,16,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n31_QM : List Nat := [1,0x10,0x10000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 511 23 9 512 0x40201008040201008040201008040201008040201008040201 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d6_0 := decStates n31_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x1cfe0]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n36_T : Nat := 0x1515fffa7f50fffa
def n36_R : List Nat := [0,1,2,3,4,5]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,29,31),(2,0,4),(3,0,8),(4,1,17),(5,16,48)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xcccccccccccccccc,9,[3,2,5,0,4],false),(0xff00ff00ff00ff,8,[2,5,1,0,4],false),(0xffff0000ffff0000,8,[3,2,1,5,0],false),(0xffffffff00000000,7,[3,2,1,0,4],false),(0xff00ff00000000,6,[2,1,0,4],false),(0xf0000000f0000000,4,[0,1,5],true),(0x303030300000000,4,[3,0,4],false),(0x4444444400000000,4,[3,2,4],false),(0x44004400000000,3,[2,4],false),(0xf0f00000f0f00000,5,[0,5,1,3],true),(0x303000003030000,3,[3,5,0],false),(0x3000300000000,3,[0,4],false),(0x303030303030303,6,[3,5,0,4],false),(0x44000000440000,3,[2,5],false),(0x4444000044440000,4,[3,2,5],false),(0x33333333,4,[3,2,0,4],false),(0x330033,3,[2,0,4],false),(0xcccccccc,5,[3,2,0,4],false),(0xffff0000,4,[3,2,1,0],false),(0xc0c0c0c00000000,4,[3,0,4],false),(0x3333333333333333,7,[3,2,5,0,4],false),(0xf000f000f000f000,5,[4,0,1,5],true),(0x4444444444444444,5,[3,2,4,5],false),(0xcc000000cc000000,4,[0,2,5],true),(0xcccc0000cccc0000,6,[3,5,2,0],false),(0xcccc0000,3,[3,2,0],false),(0x3000300030003,4,[5,0,4],false),(0xc0c0c0c0c0c0c0c,6,[3,5,0,4],false),(0xcc00cc00cc00cc,6,[2,5,0,4],false),(0xc000c000c000c,4,[5,0,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n36_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 16) n36_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 32) n36_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 32) n36_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 28) n36_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 32) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 34) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 34) n36_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 20) n36_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 16) n36_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 32) n36_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 18) n36_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 18) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 16) n36_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 34) n36_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 12) n36_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 26) n36_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 18) n36_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 18) n36_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n36_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 2) n36_B n3_B n3_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(3,2,4),(1,1,3)]),(0,[(3,2,4)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(2,[(0,1,2)]),(12,[(0,1,3)]),(13,[]),(2,[(0,1,2),(2,0,5)]),(2,[(0,1,2),(2,1,4)]),(14,[]),(2,[(0,1,2),(1,4,5)]),(15,[]),(16,[]),(2,[(0,1,2),(2,3,4)]),(2,[(2,1,4)]),(17,[]),(0,[(3,2,4),(0,2,4)]),(18,[]),(2,[(1,3,4)]),(2,[(1,3,4),(0,2,5)]),(17,[(0,2,3)]),(2,[(0,1,3)]),(19,[]),(2,[(0,1,3),(1,4,5)]),(2,[(2,3,4)]),(20,[]),(12,[]),(21,[]),(1,[(0,0,2)]),(22,[]),(1,[(0,0,2),(1,0,3)]),(0,[(1,1,3)]),(0,[(0,2,4)]),(0,[(1,1,3),(0,2,4)]),(1,[(0,1,4)]),(0,[(0,2,4),(1,0,5)]),(12,[(0,1,3),(0,2,3)]),(0,[(0,3,4),(0,2,4),(1,0,6)]),(2,[(2,0,3)]),(0,[(0,2,4),(2,0,5)]),(2,[(2,1,3),(2,0,3)]),(2,[(2,1,3),(2,0,3),(0,1,2)]),(1,[(0,1,4),(1,0,5)]),(1,[(0,0,2),(0,1,4)]),(2,[(2,0,3),(0,1,2)]),(12,[(0,1,3),(1,0,4)]),(23,[]),(2,[(1,0,3)]),(1,[(0,1,4),(0,2,5)]),(2,[(1,3,4),(1,0,3)]),(2,[(1,3,4),(0,2,5),(1,0,3)]),(2,[(2,1,3)]),(2,[(2,1,3),(0,1,2)]),(2,[(2,1,3),(1,4,5),(0,1,2)]),(2,[(2,1,3),(1,4,5)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,3,4),(0,2,4),(1,1,6)]),(2,[(0,1,2),(2,3,5)]),(2,[(1,3,4),(0,1,2),(2,5,6)]),(2,[(0,1,2),(1,3,5)]),(2,[(0,1,2),(1,3,4)]),(2,[(2,3,4),(0,1,2),(2,1,4)]),(0,[(0,3,4),(1,1,3),(0,2,4)]),(2,[(2,1,4),(1,3,5),(0,1,2)]),(0,[(0,2,4),(1,1,3),(0,4,6)]),(0,[(0,3,4),(0,2,4)]),(2,[(2,3,4),(2,1,4)]),(0,[(0,3,4),(0,2,4),(1,3,6)]),(24,[(1,1,2),(3,3,4)]),(25,[]),(0,[(1,2,3),(0,4,5),(0,2,4)]),(0,[(0,2,4),(1,3,5)]),(2,[(2,1,4),(1,3,5)]),(26,[]),(0,[(3,1,4),(0,2,5)]),(1,[(2,1,3),(0,0,2)]),(1,[(2,1,3)]),(0,[(0,2,4),(1,2,3)]),(0,[(0,2,4),(1,1,3),(1,5,6)]),(0,[(3,1,3)]),(1,[(1,0,3)]),(0,[(0,2,4),(1,1,3),(3,5,6)]),(0,[(3,0,2)]),(0,[(0,2,3),(1,0,5)]),(0,[(3,0,3),(2,2,5)]),(0,[(1,0,2)]),(0,[(1,0,1)]),(12,[(0,2,3)]),(24,[]),(0,[(3,0,4)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(12,[(3,2,3)]),(0,[(0,2,3),(1,1,5)]),(27,[]),(27,[(3,2,3)]),(27,[(0,2,3)]),(0,[(3,1,4),(1,1,3)]),(0,[(3,1,4)]),(1,[(3,0,4)]),(0,[(2,2,3),(3,1,4)]),(0,[(3,1,4),(1,3,5),(2,2,3)]),(0,[(3,1,4),(1,3,5)]),(28,[]),(1,[(0,0,2),(2,4,5)]),(0,[(1,1,3),(1,0,5)]),(1,[(0,0,2),(1,3,5)]),(29,[]),(1,[(0,2,4)]),(0,[(2,2,3)]),(0,[(1,1,3),(2,2,5)]),(0,[(3,1,4),(1,1,3),(0,4,6)]),(0,[(3,1,4),(3,3,5)]),(0,[(1,1,3),(2,4,5)]),(0,[(2,0,1),(1,1,3)]),(0,[(0,2,3)]),(0,[(3,3,4),(1,1,3),(0,4,6)]),(0,[(3,3,4),(1,1,3)]),(0,[(0,3,4),(1,1,3)]),(0,[(0,3,4),(1,1,5)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,1,3),(0,2,5)]),(0,[(1,1,3),(0,4,5)]),(0,[(3,2,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,4,5)]),(0,[(3,3,4)]),(0,[(0,3,4)]),(0,[(3,0,3)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(1,1,5)]),(1,[(1,0,3),(0,2,5)]),(0,[(1,0,3)]),(1,[(2,0,3)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,20,22,24,25,26,27,28,29,30,33,35,36,37,38,39,40,41,42,43,44,45,46,47,48,50,52,56,58,60],[0,2,16,17,18,19,21,23,31,32,34,49,51,53,54,55,57,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def n36_QM : List Nat := [1,4,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x80000000,0x100000000,0x400000000,0x2000000000000,0x8000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 144 144 2097151 43 21 2097152 0x40000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[37,7,11,9,36,39,10,8,19,16,35,2,46,13,21,12],[1,14,0,38,25,15,97,83,40,102,30,3,22,55,6,28],[18,56,41,34,44,20,43,33,24,68,23,70,29,31,53,103],[4,32,116,98,149,159,61,146,150,152,174,76,45,42,144,148],[163,164,90,104,96,57,156,157,147,160,151,158,168,165,114,89],[145,153,161,162,155,186,188,214,221,260,177,257,258,166,171,172],[173,254,176,187,208,27,154,245,216,264,167,170,175,182,185,196],[191,255,194,217,211,209,228,229,190,280,282,301,303,17,59,230],[247,181,246,271,231,253,261,178,184,183,259,189,192,197,262,270],[198,201,210,213,241,239,238,235,236,266,248,244,279,550,500,292],[294,397,533,498,548,64,119,81,215,232,169,263,256,195,205,218],[207,206,219,222,237,269,251,281,352,418,462,309,328,311,338,415],[424,538,467,84,69,107,265,252,179,180,268,202,277,199,212,220],[223,242,240,227,226,267,249,204,243,283,511,591,448,461,463,465],[549,284,296,319,308,325,335,398,436,405,404,450,554,412,432,459],[536,570,200,278,234,233,275,508,501,592,551,347,287,288,295,291],[297,302,306,314,327,305,540,326,321,332,333]]
def n36_d2_0 := decStates xRoots6 wBank 9 3 [0x117c1800209bdcc0,0x10453260008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2_0 : LevelN true n36_T 2 n36_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 0 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_d2 : List (List Nat) := n36_d2_0
theorem n36_l2 : LevelN true n36_T 2 n36_d2 := n36_l2_0
def n36_x2 := toC16 n36_d2
set_option maxHeartbeats 0 in
theorem n36_len2 : 3 = n36_d2.length := by decide +kernel
def n36_d3_0 := decStates xRoots6 wBank 9 20 [0x7724404130a05d00,0x208824288004d,0x1061000107816184,0x248b201248904020,0x2650008be0910898,0x1044aa6400c0202,0x2280000e60208a00,0x41340000c9010,0x34004002099c0001,0x624d19000650082,0x2a8d001805066800,0x6721418aa2c0000c,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 := levelStep_fast (nl := 3) (nx := n36_x2) (decHints n36_P 10 [0x51fcdcd51f1130f1,0x30f1]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxHeartbeats 0 in
theorem n36_len3 : 20 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g4 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 20) (nx := n36_x3) hs n36_cfg n36_l3 n36_len3 rfl
def n36_d4_0 := decStates xRoots6 wBank 9 48 [0x9229a2042b170d8,0x2200009748a84044,0x10502ea004c28173,0x104c2e82018020,0x1040000404844200,0x8e88401802023a,0x2004412143442001,0x288400c020204851,0x826144040002088,0x342004130a1c2000,0x4090c28003008095,0x43c0b0c1a2000080,0x5861401102c3068,0x20f061080000404,0x1001010583084004,0x1061080280404184,0x200808308400c020,0x4306881402183248,0x410ea36049a24100,0x110498a000104412,0x3008701288014,0x49a2000088004095,0x702804128089cc40,0x5040180440094404,0x58c26880c320104,0x68800020230a0201,0x202562080300984,0x1800010126501018,0x89549901809326,0x43a8400c02022aa1,0x4100b68234000208,0x13b498a000104c46,0x40107816a0000,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 := n36_g4 (decHints n36_P 49 [0xf130f130f129ddd,0x11c0f30fb0f0ecd3,0x11d0f1d0f40f6d0f,0x9d2be0f6cd9d140f,0xeded2b12bdd2b92b,0xd0f612b1161f61f]) (by decide +kernel)
def n36_d4_1 := decStates xRoots6 wBank 9 48 [0xb31400020882d04,0xc0e02d10005a8,0x102d040607016780,0x600816a0000ec0,0x2100006416808400,0x641682040320b38,0x7800c320b3900600,0x1eb598a042b02c,0x20089484016d8528,0x8ae11420000,0x2282000d60208a1,0x411410002401,0x40006e0208a1006,0x411420000401045,0x40000208a1000068,0x13444e0001045080,0x4d136044b1001b02,0x3443e112c4001f08,0x164844b10032422,0x5c2680800040f09a,0x801f21334400022,0x26584d047c84cb,0x2080066008268080,0x104d04002b40413,0x300008268200018,0x26688007813314,0x50998a2009962001,0x4c5005b82662802d,0x3443213294001909,0x456504cb10032826,0xa00099]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_1 : LevelN true n36_T 4 n36_d4_1 := n36_g4 (decHints n36_P 32 [0xb2f34b61981f71f1,0xf0f91fdddd61f91f,0xf11101f12b2b111,0x51f01fc0f1b0f2b5]) (by decide +kernel)
def n36_d4_2 := decStates xRoots6 wBank 9 44 [0x280004cd1b784c95,0x2000fa34450132c4,0x10032099143e8b11,0x400011e07108640f,0xa690802805f664,0x4a0006d346600c00,0x283344005e4d1,0x101a0c9600a0cb10,0x2aa2c40001551a,0x4800c000088004a0,0x2e01210060088004,0x4e00310090800005,0x43b80404a00,0x242082000200404a,0x10121085000040,0x4006c0080940018a,0xc001f008094001,0x400c00730080940,0x36024104e0035809,0x4000c01208007e0,0x5314060000bf5082,0x37000004c5003f95,0x4000270815fe0138,0xc98a05b891a05,0x604a629043252904,0x13307a0512992053,0x2b01864cc2100c3,0xac085636]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_2 : LevelN true n36_T 4 n36_d4_2 := n36_g4 (decHints n36_P 22 [0x1fe0fe0f0ead9d2b,0xf16adc0fb0f181f7,0x9911e40dfedb2f40]) (by decide +kernel)
def n36_d4 : List (List Nat) := (n36_d4_0 ++ (n36_d4_1 ++ n36_d4_2))
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := (LevelN_append n36_l4_0 (LevelN_append n36_l4_1 n36_l4_2))
def n36_x4 := toC16 n36_d4
set_option maxHeartbeats 0 in
theorem n36_len4 : 140 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 140) (nx := n36_x4) hs n36_cfg n36_l4 n36_len4 rfl
def n36_d5_0 := decStates xRoots6 wBank 9 48 [0x12e13a0425970d9,0x263e354ac5c276,0x642400010c409090,0x110719a00008601,0x39090004c1c6280,0x3c0941c6a800021c,0x124544606af071aa,0x640011229b203008,0x1748a670448a5,0x50501800020222a9,0x59a828003c0b66,0x2080002cd4140077,0x60000404140ba90,0x502e8881804140ba,0x280026173540c010,0x10e05d180985cb,0x5d44008702e7c00,0x105d44000900202,0x10105d480300002,0x4c0105d0c08000,0x600c00198082ea20,0xb9f000008802e8,0x4000c8042e860044,0x5086c800048433,0x182222014217200,0x1011d10c14000,0x9d0d903004e86a8,0x8081214504200,0x1420180812144180,0x51110001004090a,0x1d024288180c0209,0x285c800221436400,0x88]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := n36_g5 (decHints n36_P 96 [0x1122b2b2c130f30f,0x12b11144f2b2b1c3,0x1f64f2b154f2b12b,0x51fd6fc2f2b51f6f,0xb8f384fcd2d2f74f,0x1c0dfbc0dfcd2e2f,0xf140f21111df4b61,0xd12b2c1d0f40f140,0x40f9d11212b0d0f9,0xfed212cdddd9722,0xf1b2f2bfded3f0ff,0x91f2b61fb2ff1fb2,0x61f]) (by decide +kernel)
def n36_d5_1 := decStates xRoots6 wBank 9 48 [0x130a1620009850d1,0x4206000040414504,0x1051480300404144,0x1010512801800020,0x40000809568480c0,0x60a7480c04ab33,0x880004090c20c05,0x12183c4000104861,0x4400010586111008,0x10f060d90082c307,0x306700444183640,0x36402160c1b2020b,0x101061090082830,0x1000008083085000,0x1061280000404184,0x6028083067000020,0x4021836406020c19,0xc1b24200860d901,0xf15804306c88402,0x1c3636049aa050c1,0x33a824d5028d8126,0x4126a80022093540,0x4a22110496a0308,0x10e024f10000438,0x812a080c3809358,0x6008128284000010,0x4000800409418004,0x54400030020204a8,0x254001800020204,0x102544000100202,0x110025110180036,0x10000fc1281800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_1 : LevelN true n36_T 5 n36_d5_1 := n36_g5 (decHints n36_P 149 [0x12b2c112c94f2c1c,0x1c12b1b0fd0f3b2b,0xc0f2b3b112be6f2b,0xb0f40f02f112b3b1,0x71bb2f91f2c0f12f,0x211df3701f0b101f,0xf81ff6f6ad1ad14b,0x71fe0f50f171f6e0,0xf11f1b4b60f160f1,0x211334b1b1160f22,0xff2f81f160f21f2,0x2f22f21f11ad1115,0xf611f11f1f2f11f2,0xf32f62b03f62b603,0x52fc8f642f51f661,0x12b12b52f62fa4f1,0xf1b2f32f12b6fd2b,0xad116661611616b4,0xfdf1f]) (by decide +kernel)
def n36_d5_2 := decStates xRoots6 wBank 9 48 [0x104a0a0331024d5,0x605008250500064,0x4a22280000412888,0x300825110800c020,0x50501ac0126a89c0,0x6c128280c0a4604,0x6a89c36093540605,0x64c049aa0358824,0x7024d301ac8126a8,0x26b09c0a0931c4e5,0x4180104a28031002,0x1184c70b1849701,0x424b800026134400,0x540001012b105019,0x1264c701805586,0x4ce0000404554240,0xc025536406022a,0x110e9720008874d9,0x420300004041d520,0x11e50c06864022f4,0x447816e447800360,0x172003a8d8d902b3,0x90c36430ea36,0x6c6c80036021b218,0x31366b1b17200358,0x20b1a1cb061ec010,0x21cb50f820687886,0xb6796a784396a24,0x56cf274]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_2 : LevelN true n36_T 5 n36_d5_2 := n36_g5 (decHints n36_P 84 [0x2f42f2bc4f92b13f,0x3f52f2b2b52f12b7,0xe2b613f6662b72f1,0x92bf1f62b72f13f0,0x169e8f2bd8f2bc4f,0x12b2b1e8fd8f64f1,0x123f12b2b64f12b1,0x4fe4fd4f2b2b123f,0xfa1fa1f21a1f12bf,0x2f982f07f82f2b33,0x3b4bbb3ec74f03fc,0x3b]) (by decide +kernel)
def n36_d5_3 := decStates xRoots6 wBank 9 48 [0x2337000020f08d0c,0x6a000988cd501878,0x400c442337026232,0x233e000010e08d1,0x10108d440087,0x4000010108d4803,0x11d50c2b08cbc,0xa27000090c8600c,0x702cd5000083c0b4,0x1000103c0b444061,0x220b354081e059e,0x1102d300882cb500,0x1101888166a8100e,0x81688810602205a,0x60640e0b49000041,0x678800021c05a220,0x20205a82010e02,0x20205a881000,0x10020205a8003,0x166a800180205a08,0x59e2760596a003b0,0x60641682810960,0x41672800320b3140,0x5a22d00596a000c,0x100602cf10800018,0x180b450ac0b2d4,0x73c4060c059e8030,0x20525078cd069520,0x203c78814101e33,0x1002020f2901f,0x244a33400022519a,0x28]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_3 : LevelN true n36_T 5 n36_d5_3 := n36_g5 (decHints n36_P 145 [0x132b005f2c1773ec,0xf71e40dff8f3205f,0x76171b1b53f71b43,0x64415f1b60e0f53f,0x17f173f63f971f67,0x5f61e115f125f27f,0x153f1b11b161b663,0xb6645f1b6116681f,0x3f1b25f1b6671b64,0x19991b1b09f471b4,0x997bf1b9919f1b91,0x29f65f8bf1b55f1b,0x27f55f3b73f25f3b,0x1b1b7bf909f3b29f,0x27919772b64a65f7,0xb1f37f350f53f613,0x2b3]) (by decide +kernel)
def n36_d5_4 := decStates xRoots6 wBank 9 48 [0x4251d20500128cd,0x149474810945c814,0x3041723d251723d0,0x105c87c14083c6e,0x41aa1084020f1ba,0x691b8641074800ee,0x55a0082b41a19041,0x120820b520800106,0x8083a40a04041d,0x41f03d02820e944,0x390003c226c810ac,0x3000020899a0f089,0x2089980000808228,0x30000822860000,0x1ac226c80004113b,0x899a6b0897200,0x10226a8142256814,0x89aa240896a001,0x226c818225a8180,0x89b204089720002,0x226c834225c8001a,0x644e00089b210000,0x27489c225c840225,0x4000f099a23d02dd,0x784cb10003c2678,0x16132d400cb099aa,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_4 : LevelN true n36_T 5 n36_d5_4 := n36_g5 (decHints n36_P 88 [0x3fbb30f17b3532b3,0xf15f92f293f347f8,0x2f39f67f75f57fc1,0x1f332fa3f91f85f8,0x42fec349f77f57fc,0x93f36a3f9492f1b3,0xf385f3633f39f67b,0x112b12c59f7b7bc1,0xf12b1d1f2c12c95f,0x1002b0e0df2b2b69,0xe0df12b2c79f2c11,0x3b2b2b01]) (by decide +kernel)
def n36_d5_5 := decStates xRoots6 wBank 9 48 [0x1331400010104d05,0x2a000104ce500008,0x2ab4265a8015a133,0xcc099a2007f04cc,0x30266ab30265880,0x99aa0c0996a00,0x4cb510800266a80c,0x10020211290030,0x633540807319f00,0x1b2041818cd90300,0x8000c66c8000863,0x40f5040ab3bb19a,0x4040f5200c00008,0x9e04a0f3c406000,0x6a401800010115d4,0x5a26880c00010115,0x2c42000689a60000,0x4008082ca4150b0,0x5911140042c6c800,0x78042c788003e010,0x69401408010b2501,0x2074a0022c2f81,0x3340909039f00502,0x5232cccd0280566,0x5685c80002b4364,0x43c400015a871110,0x1010710900ad43,0x19c0000c28388480,0x28043874800781c,0x387c00018010e230,0xc008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_5 : LevelN true n36_T 5 n36_d5_5 := n36_g5 (decHints n36_P 165 [0xf89f2b9bf105fb3f,0x5f87f11199f11e0d,0xf19dc3fd1f1e12ba,0xf011dfc0f12b2bb0,0x11df2b01abf2c189,0x2b1d3f1e2b3e11c0,0x7f2b169112b12b1c,0x12b2c1c199f2c9,0xf3b1b3f2c112bb5f,0xc3f3b3bd5f02b1c5,0x2b03b1a5f1a5f2c1,0xfe5fd1f11133612b,0xf87f1166740df2e2,0x1669967f740df2a9,0xb66002b669966991,0xf740df611b21e16c,0x1f7cb0d8f62b1660,0x54f212212201101b,0x27f273fbbf]) (by decide +kernel)
def n36_d5_6 := decStates xRoots6 wBank 9 48 [0x1c3e006000087118,0x28d902bec8f01804,0x7c020a44450010,0x26680036022ea180,0x400012ea18000d97,0x33806000d9750c01,0x10142d0900178ba,0xc97018013467000,0x3005dcce418ee004,0x1090000618024240,0x5e00463800022001,0x241400d20118e00,0x10120a003b804,0x24b2000080909208,0x1012122800004048,0x1f0080901868000,0x20a0039804048080,0xd80905030008c02,0x880048401800,0x9060000440024a0,0x3080047301800200,0x242000ae0119c0,0x2760121800008b,0x4300600310090c00,0x101290006980404,0x18010128800021b4,0x5c18010129006000,0x34180101290001,0x4080001801012900,0x4048635000010121,0x900202511aa0000,0x180002025100600,0x3000dc02025200c,0x5000100202520]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_6 : LevelN true n36_T 5 n36_d5_6 := n36_g5 (decHints n36_P 151 [0x6a7f2b611f5f252f,0xdfaf0dfb9f212cd,0x1ba4fc8f62fb7fe4,0x1635f45fb4f62b4b,0x112712e2f27107f7,0xb116e5f111b1b671,0x111b1b6711e8f111,0xb66e4f111b116a9f,0xf1e1b221133774b4,0x12f02f112f77fd02,0xb1dd07f223311f4f,0x26e1fec43f2ec611,0x6263f0f1b3f3634b,0x2ec62ec2ed25f216,0x5f1c3fa3f23f192f,0x4b221f37f1b201f7,6]) (by decide +kernel)
def n36_d5_7 := decStates xRoots6 wBank 9 48 [0x2400c00040080948,0x4a4108000400809,0x404a400c000d008,0x404a404006000,0x3002c0048609c060,0x10c01801ac024300,0x134048600c004001,0x1380036024300600,0x4a21e8001b01218,0x44048601806000d8,0x1800980243006005,0x48600c00b2012180,0x660251006001980,0x1ae024300c0300,0x6709c005e0121403,0xa000119c006c008,0x600906018a004672,0x30007c048300c006,0x10601800e6024180,0x30048600c00fc01,0x4410e4248400,0x21242406007e99c,0x1800011e20a3d028,0x44142000008f1090,0x11e21806000cc7,0x406000d8f10c0180,0x101e206000044088,0x9000055c6c81802,0x56c78800022c2fa,0x700188d9bc8fb0f0,0x4ee013544e622e44,0x3c400043b8051101,0xc8050506c4002,0x30640272818]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_7 : LevelN true n36_T 5 n36_d5_7 := n36_g5 (decHints n36_P 74 [0x32f2f1b222f93f1b,0x9f285f2a1f139f61,0xdf2ec22fc1fe1fb,0x6336e1faf0df6cf4,0x8fe2f07fe1fb7f66,0x66a7fd4f1a9fe5fb,0x5f2be3f84f1b61b7,0x4f102f754f44f2bf,0x2fe1f1f4fe6f12f9,0xf66b4f2b974f13fc,0xd5fc5]) (by decide +kernel)
def n36_d5_8 := decStates xRoots6 wBank 9 48 [0x142400370c80509,0x1900a120006864,0x9ca100c804e9080,0x6028000282814a20,0x4028481622013a40,0x1060014240a001b,0x14262489009e205,0x7404009e20500010,0x9e241000100288d,0x28000284904080,0x5091e81400014242,0x26c89c0a0000,0x14250a00009b313,0x4e05009d23d8a014,0x4004d901964026c8,0x14450a012e4062,0x4066c009e203001b,0x9e2030007c0288,0x614000028880c3e,0x4f15b8a00001444,0x4adc50013c40c280,0x6b3640605001ad0,0x40605005ed091380,0x2454b915810966c,0x237c3941a548b1e2,0x320a0528918e5029,0x528898e503014004,0x50503014001b4140,0x15fe538180a0019,0x5005f4cd02c00a7,0x1080019334]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_8 : LevelN true n36_T 5 n36_d5_8 := n36_g5 (decHints n36_P 90 [0x76a5fc9f29f55f99,0xf135f064b11f2666,0x11f72f272b2b06f6,0x1be2f71b2b07f14b,0xf41764fd6f1bb8f7,0x764f83f1be5f17d2,0x2bd9f195f1647f41,0xf3363106f069f2b1,0x6cbe9f33634b3f8,0xc7f63bbf211df2e6,0x91b]) (by decide +kernel)
def n36_d5_9 := decStates xRoots6 wBank 9 24 [0x80c95a2b00064cd,0x540a2523484192b5,0x402094f1109e04a6,0x44a589e008253c44,0x3f030b581abcb50f,0x20c2d48200061ab,0x32b13b801f6fe3e9,0xf80180002204605,0x2f04a352f0060110,0x30006402863646a,0x58027c00c32013b0,0x43708403061b8042,0x1580c1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_9 : LevelN true n36_T 5 n36_d5_9 := n36_g5 (decHints n36_P 55 [0xf616f33363337f3f,0x16f7e3f66b1f411d,0x5f92c2b2b69995e6,0x9f3b8bf92b19f3b4,0xfc4fc7f7bf77f1fe,0x1bc7fe9f09ff3f65,0x34af3f791b]) (by decide +kernel)
def n36_d5 : List (List Nat) := (((n36_d5_0 ++ n36_d5_1) ++ (n36_d5_2 ++ (n36_d5_3 ++ n36_d5_4))) ++ ((n36_d5_5 ++ n36_d5_6) ++ (n36_d5_7 ++ (n36_d5_8 ++ n36_d5_9))))
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := (LevelN_append (LevelN_append (LevelN_append n36_l5_0 n36_l5_1) (LevelN_append n36_l5_2 (LevelN_append n36_l5_3 n36_l5_4))) (LevelN_append (LevelN_append n36_l5_5 n36_l5_6) (LevelN_append n36_l5_7 (LevelN_append n36_l5_8 n36_l5_9))))
def n36_x5 := toC16 n36_d5
set_option maxHeartbeats 0 in
theorem n36_len5 : 456 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 456) (nx := n36_x5) hs n36_cfg n36_l5 n36_len5 rfl
def n36_d6_0 := decStates xRoots6 wBank 9 48 [0xa04170dd1a170bd,0x10b85e810105c3e4,0x103a2938259709d3,0x47c8ac5d144f8100,0x23e4640c0000,0x6f01800331f22a10,0x188119e3505460,0x583911000601c678,0x70602c1c6a810020,0x4580e364001c0719,0x4140600008390d00,0x10721206000041c,0x2000008390900010,0x58390d0f8041c688,0x6000cc1c8280c001,0x55e0e2744a0e2740,0x1b114db018248a6b,0x4454386c452ec00,0xc000122a3203000,0x40ba1c0300914f90,0x10a05d19000082,0x5cd7008502e7c80,0x5f00038173780c14,0x10105d0c0e05c,0x3a0c10000082e870,0x40085d1503000041,0x515120042e7a8004,0x42e7a81800010b,0x7c84000010ba3206,0x4c0b9ba100085c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := n36_g6 (decHints n36_P 362 [0xdf30fd7f4b3b51f8,0xf4bcd4b74b74b802,0xdf4b2b4b4b334b30,0xf2b2c1fbe7feb3a1,0x40f20b2bab272bd0,0x1e61e166619d0b21,0x6116692e61116111,0x91e69674b6664b66,0x4e16ed61ca1df389,0x6b3102df11612233,0xb111ef1df2b72dd7,0x112b1f0f12b11162,0x12612325c1e23316,0x71ed222f9f7619d2,0x4b672e627122b127,0xe16be14b676172e1,0x2df2b31d3202df8,0xf3e3833316161e10,0x7733382e36688661,0xe1f66886b2f1e383,0xb91f69af0df663f6,0x3cbf40c7f1b1e3f2,0xf2dbf66f1dfce1df,0x26f822df80afad01,0xbf4b791fb0f1bad2,0x24b7c0f40922df3e,0x13f271b260f50f22,0x60f172f24221f50f,0xf6b6bf6f11f3221f,0x30d3113222334d1d,0x2f50f42f66603f3e,0xe1fb352f42f22263,0xfd66632f6611fb61,0x3f171b16660ffb6,0xf22f32f12b2c1140,0x2fab227f2f12b021,0xf271b2f6f27011f4,0x52]) (by decide +kernel)
def n36_d6_1 := decStates xRoots6 wBank 9 48 [0x1985d152605cbd,0x5cde030cc2e7a818,0x747040172f800200,0x10b9f800060042,0x35d083f801084f83,0x9d0dd1400208,0x8121441c02742f4,0x380002090a222000,0x90a2260304850d,0x4000101051090001,0xa20e00008082894,0x601050e70300004,0x510b000dc041442c,0x8288700008020,0x8500c04143b8060,0x4144a800040105,0xc00010a2320002,0x10a2220300850f9,0x160600850f103000,0xe8287580074143,0x3052bc00025599e0,0x60b700024306b81,0xa0c13e160c13e09,0x83067000041833c,0x36c00020c1dc000,0x20000860d9000043,0x4305c80002183e,0x57108609f018609f,0x636049]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_1 : LevelN true n36_T 6 n36_d6_1 := n36_g6 (decHints n36_P 336 [0x2f13f371fd12b240,0xc4f0b364f1f971b7,0x6964f12ce8f0bd8f,0xe4fd4f23f6b31b2,0xfa1f82f2b6abf6b4,0x2b11692bb5f12b33,0x30df33f3bb1f112b,0x3f2b2b330df0e2b3,0xf2b82f2bb1fa1f16,0xdf1af1b1bfb1df05,0x771e211331b1bcc1,0x1e1b50f43f111b1b,0x7f25f772af33f73f,0x13af73f60f16f7f2,0xf221b4b331b2327f,0xe1b3325f82a1f243,0x282f12224b221120,0xfd3f1b43f1b20af2,0x53f425f40ebf27b1,0xb1e192c2c302df27,0xc1e12c2c173f21f3,0x402df12b12b15f12,0xb3b127f110062b2b,0x2b2b1c0df12b1e12,0x31b31005f11e21e1,0x32df3737155f29f7,0xf65f1164b7bf836c,0xfa3f92f1bc0df109,0x2fd2fd1f1b34b375,0xf2211224b1b193f9,0x11e285f239f92fd6,0xb139f31c1f165f11,0x83f240f2211381ba,0xc9f12285f293fa3f,0xd109f1112267f47f,0x449dbc0df1c1f029,0x7f175f77f1e20055,0xf0b221157f49f223,0xd1f77f0bd1f83fd2,0x59f87f74f6]) (by decide +kernel)
def n36_d6_2 := decStates xRoots6 wBank 9 48 [0x944c00010782511,0x216049aa100003c,0x6024b700070126b8,0x283800020204a0a1,0x40941820000102,0xc000204a0c0002,0x3f0498e0010024d7,0x2a0006004128a800,0x824d50180002094,0x28880c02093d4060,0x2094c400040082,0x40000104a220002,0x40049aa1000824f1,0x25150006c126a800,0x186c126a80c001b0,0x9354061b049ea0,0x18e032f024d70013,0xe812738007409,0x126b80c0a0004a0e,0x5c06050498e28000,0x701824d70800c126,0x2ac354006125c4,0x1154cf0b1549f00,0x2a4f800025536400,0x9605478e047f019,0x2988341801152620,0x681d3e41a0c00c6,0xe9f2080f074f904,0x8083a8482810,0x1800041d438]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_2 : LevelN true n36_T 6 n36_d6_2 := n36_g6 (decHints n36_P 579 [0xe192b1e9991df2b9,0x9992b2b92bd9f691,0xa5f2ba91df669966,0xb3b93b9993b3b92b,0x6cb1df991e699663,0xbdb1dfb3f144f616,0x16663c1df66c3f95,0x669bf662b2b6661e,0x94f1e6c5f661d5f1,0xb6e6f94f1112b33f,0xf16661616116116f,0x1fb665f182f4e1d5,0x697f666c5fa2f1e6,0x6abf63f6611a1ffb,0x69911161199b5f16,0xf17f2b92ba5f92b6,0xf2bc5f3b195f619b,0x12b2b1b1f06f1e0d,0x917f11999b02df99,0x79f99663b9969699,0x62b69f991fc2f99f,0xdf616cb189fcb3b6,0x5f16991911919c02,0x60161109f1e1611d,0x1c1113b3b6bc0df1,0xb2bb3f1194f3b06f,0x2b2b12b12b13b112,0xb113b2bc3f1112b1,0xb3e16993e12b2b12,0x2b2b66992c999162,0x697f3b662b2b6969,0x79f3b996961e962b,0x987fb9f66690e0df,0xb2b69663b662bf5f,0x6f3bb7f2b1112b12,0x2ba4f679f12b2e1e,0x106105f2e1991611,0x1d9f611662b6fb61,0x654f669ffb6fb7e6,0x2b62f2b2e62bf5f6,0xb7f2b06f44f6659f,0xfb9fc2f44f62b2b6,0xe1f119662fa4f6c8,0x5e1f4f12b112f02f,0x5f2b1112b192b12b,0xe12b2b12b1b4f3b3,0xd1df1c1612b12b2,0x2df1e2fb8f12b63,0xf12b221112b692b5,0x1220e2b12e2f1ce5,0xfb8f2622b2212b11,0x60dbcbdba7b2be5,0x2b601000b91dfcb,0xcb7d1e16cb66db00,0xcb48b7d6db6cb674,0x167914551dfbb606,0x5c1df2213114af61,0x16a7f111b1b67221,0x2a7f3f1df36f611b]) (by decide +kernel)
def n36_d6_3 := decStates xRoots6 wBank 9 48 [0x1d3e406000087519,0x3cf112874b901804,0x6804142f4c402581,0x22f4c43201179da0,0x21c521795e0d0600,0xd9e4dd018000479,0x7933c36792f400,0x3c083000c6931028,0x7002311667814f65,0x13e35c117c524595,0x3f801191b33c42ce,0x34cf028491a67e0c,0x5814088d3ac0a004,0x60a0d1e63d02a34e,0x68eb02810347587,0x1a2f44a1a2f47a05,0x58bd002186c6eb64,0x680c00021b21c861,0x61b1b17a000d8d8d,0x146c57814003633,0x7504614bd12e10b5,0x3016343d4100b1a1,0x7040d0f9058d0b50,0x687a86410343b41,0x3e408081a1f22404,0x1038d1380682068,0xc8046876810]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_3 : LevelN true n36_T 6 n36_d6_3 := n36_g6 (decHints n36_P 192 [0x9f1ba7f1222df5af,0x6626f8f44fbf279a,0x9699961c2e6755,0x29cb69db00620096,0xb90945f98b96061e,0x1684f5b245f6db6c,0xfb347306163384f8,0xb733111df7b1bfb3,0xdf3737737372b732,0xb7b8252df54b5152,0x7bec411df8bf3ec4,0x11df19f5e1df316f,0x87f211df19f1b824,0x6667359f273bbfa3,0x14269669900fe63b,0xf9eb4b4bbbc51df9,0xbbbf3f444b4b00f3,0xbbb99eb9eb9993b3,0x970df4bbba4be9f4,0xf7b89e70df90cf91,0xf3]) (by decide +kernel)
def n36_d6_4 := decStates xRoots6 wBank 9 48 [0x5a1a17a0d008d0f9,0x7410872f456342f5,0x63e8950e5e8050e5,0x2d367a8059e5ea1,0x84d97a0b4d96a0c,0x10108e3d43c8e2f4,0x504618bd25a38bd1,0x3c232f4001e119b,0x1108cdd03888467e,0x1500004042343000,0x4467a818000111a,0x4840000111a32060,0x4b1197a100088cf,0x8cfc01800022347,0x4743403872f40601,0x6003a9ba0302801,0x2803108680cea5e8,0x5018140086434060,0x4151c2f44e00431b,0x6de28bd169f31278,0x101e059ea0a6d97a,0x702cb500078166a8,0xb3c41408059ea1,0x1aa071102cf50202,0x88166a828440b,0x440b3c71622059ea,0x20]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_4 : LevelN true n36_T 6 n36_d6_4 := n36_g6 (decHints n36_P 352 [0xaf3b83bc42df98b0,0xb7b7b3b9d11df896,0xe11df6b888992e83,0x4467003b6773b1cf,0xb63b6e63b341df3b,0x2dfeb41577c51df6,0x21df73abec3b4bc4,0x46f7773747ec2cf1,0xf11322231b36b6b3,0xf0e1b33372e3ad1d,0xc163cf1b7af1b62c,0x2b2b0221df3cf2c2,0xb0521df7af9b24cf,0xdf5cf4bd42df56f9,0x93446fa791b1b121,0x21df832363e32df3,0x4b70e0df211df1ba,0xd232df4b7bbf437b,0xf33637032df33631,0x83b21df1b132d,0x1421166110644666,0x13b13b14b7419179,0xdf1c1c0e3b1cab1c,0x1b91bab3b1b3bd31,0xf3b04fab6cf7771b,0xbab1b3b1be0fc21d,0xb2b72b02b03b077a,0x473b43be31df2b72,0x1b3b7714f4b4b774,0x191003b4b3b7ab1b,0x1448af14f4411999,0xaa3e67cf63b73b3e,0x116663b446673b67,0x1b3b71e2b3b2b72b,0x8f1e7ab1baaab1b,0x4743b4663b331df7,0x14f5e60063b73b66,0x8f69af667cf61e47,0x60]) (by decide +kernel)
def n36_d6_5 := decStates xRoots6 wBank 9 48 [0xb3d008010382d30,0x10102d050601c,0x59e8040080816980,0x68a990165a830040,0x4020b3d406000082,0x5a62370082cf101,0x2d0082cf1020c002,0x2d3100010020b444,0x4168880008010,0x65a840020b3c4200,0x16a0c0c82cf52582,0xb3d4da0b2d4320b,0x2cb53e82cb5061f4,0x33d4000c059aa250,0x4bd0fe30b1000301,0xf1f201c696a5483,0x75050203c6e83c10,0x4101e37610080f1,0xf1eb8e04078f51,0xf9020203c7c8901,0x40101e3e41a080f,0x1010790d6e078bd,0x7919018043c6e800,0x20043c7c80008010,0x2082517a08c797a0,0x1f40a4a2b40a4a2f,0x107c828440837494,0x4110]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_5 : LevelN true n36_T 6 n36_d6_5 := n36_g6 (decHints n36_P 629 [0x1116bb6449eb9111,0xaeb911991e17cfeb,0x9631df6966bb644a,0x64c1df1b6111e699,0x1df1b6671b61b611,0x1b1b31df161b1bc3,0x1dfc21df0e1b68cf,0x16bb66161bb11b93,0x1df616bb1bb1bb16,0x4b666bb6116611b3,0x69bb666eb644bb64,0xbeb4b994b66c31df,0xe4b3baa440e4b94,0x31df1b04f8cf9cf9,0x1dfacfa18f171b10,0xb44bb66000164033,0xbb12df116bb1bb0b,0x6446660009af64d,0x99919bcf92e16611,0xab1611b31df1611b,0x2df1611c9f1116cf,0xf008fab14f46dbd1,0xf1c11c13b3b11637,0x28f11931dfab441d,0x11b171ab113bab,0x711831df07aaf2b0,0xb4b2b4b2b0011770,0xa444b8af4bccf2b4,0x1dfbbabb4b4b74ba,0x99041dff3f994663,0x9499bb9aa99bb911,0xbbbb3b3bebf3f4bb,0x6006699dcf241df9,0xbb4bb64bb6aa66bb,0x776a6942df6966eb,0x7a3e63b6663b6646,0x11df3b46643e6a6a,0x63b06663b7663be,0x669946643e6aa1e6,0x999a42df99119969,0x9699cfab1b990e1b,0xb3b1b691b96c31df,0x41df99dcf9041df3,0x618f76b42df66ab4,0x3b3b241df3b3b976,0x1e63e14442e64aaf,0x3e15e01e61e162e0,0x660666000941df6,0xf7914751df116611,0x92b9851df1794bec,0x412b96c1b41df4b7,0x2b79291791827cb1,0x2b5802df47851df1,0xcf7613232d1df377,0x21df91bc21dffcf2,0xcf7918271b1b04f1,0x714fdb05067f6cff,0xfec7451df7a37742,0x77337351df37051d,0x7baf7151df7a41df,0xdf72b77351df772b,0x7b7b7451df7b7051,0x7a7ec7772b738f77,0x72]) (by decide +kernel)
def n36_d6_6 := decStates xRoots6 wBank 9 48 [0x58041720a07820f9,0x28107a8ac1408374,0x3e4080a041f2240,0xbdc8020bd068281,0x417add0413b1d04,0x105e89024083d5ba,0x1020bd16020b9c88,0x64041f2760417b9,0x20f906990107c81,0x5683496083e4084b,0x20bd8f020bd6f020,0x1041db930417b1f0,0x4105e86410568303,0x6020f912820bd3e,0x2c082f602082f41a,0x6a20105681410569,0x2da02020f9ca0209,0x10107c88408083e,0x1089ba1f041622b,0x224e804225e800,0x897a0300044dd0,0x1aa111f406112f40,0x4a804265a8000213,0x4cb50004c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_6 : LevelN true n36_T 6 n36_d6_6 := n36_g6 (decHints n36_P 391 [0x4441222cb19651df,0x13b4b22912211199,0x1e4b94b81e4b5599,0x21e11e47cb1416af,0xf19942791424b112,0x4b912b2b8261df30,0xb6baeb944eb8aa4b,0xdfaa4b4b970dfbb3,0xcf4bba51df4bb970,0xb9126b8912a38bb0,0xb51f80cf219cb623,0x336bbb261dfcd4b4,0x7f51df7b41df7aa7,0xd9974161df472b88,0xb3b77d7f4b4baa80,0xb2b3b1b1b743b472,0x84b74b4b5584b1ba,0x8f4b4bab71e4b94b,0x32df2f51df432df3,0x3e14be9f4b9d7f23,0x795e14b74becf444,0x61df1b2be1651df9,0xdf7b0031dfe61df6,0x61df771df3acff61,0x61df271df7ec81ba,0xcec761dfec561df3,0x3f671dfa9f471dfe,0x8ecdd1e0df071dfd,0xfb0f771df861df1b,0xf961df3ecc61df99,0xd89f171df53f871d,0xd61dfc0f971dfa3d,0x7bb61df971df7bec,0xec461df371df777b,0x11ececf8f571dfec,0x881df2c2b192c2c1,0x1081df2c12c221df,0x2c2e13b2c3b2c12c,0xf981df2b2b00012b,0xe2b1e102b2b02b4c,0x71df1c381df1c111,0xc1c1c3b681df2e1e,0x71df2e1581df2e12,0xdf13b22fa81df3bb,0x1f0f3e115f5e1181,0x3b2b12b2b1c3b1c1,0xdf3bc71df13b1c1c,0x3b1281df3bf2fc81,0xb101013bd0fb81df,0xb3e12b1e101c0df3,0x1f0f2]) (by decide +kernel)
def n36_d6_7 := decStates xRoots6 wBank 9 48 [0x40081c449c04c75,0x90d020041422464,0x808449c00002021,0x46e8051e22374080,0x46e01111f2030088,0x112320418004448c,0x3d6f088bd0001002,0x193a073197b20111,0x3212c408632e4006,0x270b51c921387883,0x1607a322d4e17239,0x32010b03cf900004,0x103d0900004140f4,0x6000081e83800020,0x50e08000040f42c0,0x41e6c80c000207,0x7c80c000107a324e,0x7201079e2030083c,0x7a6206000041e888,0x60083cf103000020,0x44a0f2e4a80f2e40,0x12920b91c8049078,0x2e8380002022ba12,0x45742c0c00011,0x380c00022ba1c100,0x22d00994f1003449,0x94ca5a8b4f8653c,0x1162e0f92fae0af,0x459223e4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_7 : LevelN true n36_T 6 n36_d6_7 := n36_g6 (decHints n36_P 480 [0xe0f71df1c481df1c,0xb2b2b3b1e1781df2,0x2b3b1e1d71df2e03,0x3647cf3e15e03b2b,0xf46f6366f6666f37,0x6f749af4674a331d,0xc1b3caf3757f08f6,0x1df72b337191df7e,0x8f44332bf81df729,0x3091df66caf37373,0x40004067763191df,0x61e12b2e076673e1,0x58862b553e17e01e,0x66558862b5538665,0xb238664488675538,0xdf391d91dfe91df1,0xdfdaf6048f409740,0x11b333e2633223b1,0x21b6c1df1b18c1df,0x1b1b3eaf1131b372,0xb22faf0bf1116faf,0xf00f22dbf67f1df1,0x6052b61e055006ea,0xbeaf1b226f1bf1e1,0x40b22df279361df1,0x1e0550023461df43,0x22df92c3e16052b6,0xfaf0e2c1e12c12cc,0x1912bb71df12c2e1,0x2b6c71df12be22df,0x110e2b1e062b00,0x551e011d71df02b,0x60351505005cb61e,0x66742df6755571e1,0x6691df5535585657,0x8862b001e5003888,0x3b55356654545538,0x1b335c5c2e238886,0x1b7c1df1b19c1df1,0xdf1131b371131b22,0x116791df1b1b3891,0x1b22791df11c1df1,0x891df00f2268f1df,0xb9669966116992b2,0x2ba91df1e9991df2,0x882e5db6662b6699,0x3b38883e56662b38,0x7b38883e53555666,0x71]) (by decide +kernel)
def n36_d6_8 := decStates xRoots6 wBank 9 48 [0x70b2700000960d9,0x1010590d02004,0x319e00020082c870,0x4768fc2c578007e1,0x8010b232050085,0xb1da0400858f900,0x4f028982c768148c,0x7c74162bc003a0b1,0x45b8a02c4f9642c4,0x16e000f858d79185,0x1c01408163b83e16,0x40749408010501d,0x30020203a5824008,0x72bc08010101d280,0x4ed0c8040e76a740,0x7c02073c40a0103,0x52301ced8481cbd,0x30be073b8a4072bc,0x103a58011601cf81,0x20c0081d38060640,0x27021020040e9c03,0x2901cee158100207,0xe5f01408073b892,0x39f8032881cf6920,0x46681566478ac180,0x448014f1ea0000a7,0x1c35d683f801684f,0x5a870b7002d4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_8 : LevelN true n36_T 6 n36_d6_8 := n36_g6 (decHints n36_P 263 [0x22b122df91e16922,0x1229126111992b2b,0x20d73391eb226229,0x11b21b2632bf611b,0x1b223692f2bf00f6,0x6412df7612df4991,0xf2bf391ab20a1df8,0x86732df3db0409a3,0x991321b286932df,0xb1606d91df61c100,0x48fcb002fe91df62,0x3322261a320a1df7,0xdf87b87b12612525,0xeb411e7f837b9e70,0x96648fbb610014eb,0xdf2e162e1611ebeb,0x441a1df7b83a3a1,0x111a1df225ebbb60,0xe70df631df81e1eb,0xebe7fcafeb221694,0x391df333900be7f8,0xf34a1df333633663,0xb886b6b883335a1d,0xfa90e3b9993b3383,0x6a1df30b613b16a,0xf058f16117a1df5b,0x9a1d]) (by decide +kernel)
def n36_d6_9 := decStates xRoots6 wBank 9 48 [0xa0e19e0001070cf,0x70bb00004386d802,0x43e400010e1b2010,0xaf00870b9000043,0x2f806000e1bc050e,0x6000093e8380c38,0x7c146790d200a3f0,0x24640871051f2001,0x10523204180041,0x4480400829310001,0x21828f90f8041478,0x144f800740a33c08,0x7828d7140289f2c8,0x20a2f84a0a274001,0x28fc1ab7c146f49,0x6f10c6a0a3f00235,0x1c019313a0300280,0x174cf01800045d4,0x66780c005d338060,0x2caa0e000142,0x4ec9c7f0049c9f03,0x1e0d00ae4f100b74,0x80046780218023,0x20233c009d0119e0,0x4006d008090d0024,0x121a00060040486,0x8090d0280002,0x4200004048680c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_9 : LevelN true n36_T 6 n36_d6_9 := n36_g6 (decHints n36_P 289 [0x26120baa1df26122,0xb9b2207b213ba1df,0xa1df21bab58f1e1f,0x3bf11521dfea1dfb,0x228f11e2aa1df11f,0x1b1df4712edb3f12,0xfb9b00edc3f02f6f,0x56ffa1df9a1df1e0,0x2df1e2831df02200,0x3bf0b3da1df836d3,0x236111b1df7b244f,0x476466675f332264,0xdf78e61148f600cb,0x1c326daf62b76651,0x32bdaf61163b1df6,0x90668863b1e5385,0x8671e53833260b30,0x335b1df69f1df668,0xfa2f3636b1df30b3,0xdff40df7b1df33a2,0x1f9b1dff40df8b1,0xdf2610b233a2fa2f,0x1b1c5b1c66111ab1,0xf00664b4b64b1e53,0x668b8b06006d02d,0xb1df0b1b1e106116,0xb1b31b20b21af4bf,0xdf334b3265d1df6,0xf337712df3261b84,0xe41df1b6b0d3fd1d,0xb3eaf0e1dffc61b2,0xaf1df761b2561df1,0x21b1b3bd1df1e1df,0x613]) (by decide +kernel)
def n36_d6_10 := decStates xRoots6 wBank 9 48 [0x249400240080905,0x10120a0012004,0x240c000080925030,0x101212001b804048,0xd0080909000100,0x2521000004048480,0x808f1080000202,0x4669cc02023c43e,0x3401280119a003f0,0x20008cd00358046,0x4668009a023340,0x1400460121a0023,0x1b0121a000d808cd,0x5a0026008cd01800,0xcc046680098023,0x49281800330120a0,0xa40233c0c001980,0x119e005d008cf00,0x4f14000046796400,0x1c00231e1a00011,0x30118e000f808c70,0xc7001440463800e,0xfe0231c012901,0x241c0c050000907,0x200119c0601800,0x6008f80008004770,0x4670005802338022,0x910119c005d80,0x12180436804049c,0xc008092c0003002,0x3706004049c000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_10 : LevelN true n36_T 6 n36_d6_10 := n36_g6 (decHints n36_P 651 [0x1b1e11b1b771b111,0x11b11b03fcd1df11,0x1df1e177b4f11b1e,0x13cf6d1df2b76f79,0x61132fdd1dffaf1e,0xf1181df1081df111,0x281df12b2b161173,0xdf3712df25c2227f,0xed1df115c1e237d1,0xc226155f21261233,0xb3840df3368f5c25,0xbf30e1df31e125c1,0x6226193f21261232,0x1e1668d1df62b621,0x21266162e1df61e2,0xf27e12df22e2f261,0xdf117af9d1dfab1d,0xf1aa1df1e242f3e1,0x21b1294f12fb931d,0x610014bbbb411277,0xebb62e1bbbb1e61,0xb41e18c1df611bb1,0xbbb1e61610014bbb,0xf611bb10ebb62e1b,0xfb11223722119c1d,0x1227722611b226b3,0x22fb11b226bfbfb1,0xb36e1df112231b37,0x2231b3722611b226,0x611b226b37e1df11,0xe1df11221b1b6722,0x631b33611b126b68,0x1b31d3631b31b373,0x6331d3336ac1df1b,0x40df3631b31b3733,0x36b1df64bf1b1b3d,0x1e21b1b771b22263,0x126b52fde1df111b,0xb1b6711277e6f11b,0x11b1116fe1df1e11,0x116c6c2bb32df116,0x2b16161e1fd0f1df,0xf731b4b31b0b1b2b,0xdbf327615c1df336,0x1df3237616c1df32,0xfb11222bfb22617c,0x1df1e167116122fb,0x2f4e18c1df11b67f,0x1b68f1df1e167111,0xfb1107f4e19c1df1,0x1771164e16fb1e16,0xe1671162e1fbfb1e,0xdf1fb66692e16fb1,0x4b664bf6a2f66ac1,0xdf1b1b221122774b,0xf77abff7f1b1bcc1,0xb22551600113af2a,0xf1e21e14af6110eb,0x162e14af11bc4f36,0x111e261113311221,0xf5654bfb1fb22233,0xb7d1df4b4b335d1d,0xc31df60e1b1e3771,0x3222840df1baf1df,0xb8d1df23fbd1df11,0x9bf6d1df1b9d1df1,0x7d1df2654233677]) (by decide +kernel)
def n36_d6_11 := decStates xRoots6 wBank 9 48 [0x24301a0c0080938,0x1012580300004,0x2000040080908018,0x3012180002004049,0x6000d8092c018003,0x19c0300178048700,0xdc04870017402,0x487000920233806,0x8024380a00020,0x700c000d0121c030,0x119ca100008c,0x21c100180004872f,0x90e1380c0002,0x7a01800048701806,0x8ca0300c0002418,0x7818019631c00380,0x14799a0010438c,0x48cd120051e7a80,0x1201002124c40a01,0xc123343e01091e2,0x11f83d02848cf029,0x5218d4247e0046a1,0x3c33c00011e19,0x1e19c06000f0c708,0x57068057a7880c00,0x2203640c00511,0x101ae0000880f90,0x15c4f818405b8180,0x1617cf9004a88f00,0x3e47800585f33c02,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_11 : LevelN true n36_T 6 n36_d6_11 := n36_g6 (decHints n36_P 546 [0xed1df8d1df2166cb,0xdf337b1dffc891df,0xdfbd1df78f8cfcd1,0x1df761df861df661,0xdf243f3e1dfa7f2e,0x1c5fdd1df2ad24e1,0x1df3225f961df331,0x1df31e125c21b35d,0x31df2e12322bf3fd,0x1e2fcf1b1e1df1bb,0xc1d5f1e1285f2e21,0x266f331b6124e325,0xf221e1611e2c1f21,0x21df78f8b1df5b1d,0xbe1df19f9e1df33a,0x1df3384fae1df97f,0x1b4b4b86f2378f9b,0xfb33111bfb22fb0e,0xfb236e1dfed1dffb,0x2231b31b4b32229f,0xfd1df6fb88111bfb,0x1df64b2d6f21b31b,0xfb21b31b37e1df0e,0x8e1df2e1df21bd2f,0x112e3122b8ffb123,0x161116111221e133,0x11661113e22e3211,0x2223de1df3e1df22,0xf9e1df4e1dfbb1df,0x2f286f3ee1dfb21d,0xeb1df1e163fe1dfd,0xf61631f1df6ae1df,0xe1dffbdd1dfa2fa2,0x11e611fb0f1dffbb,0x3e21e31e11e21e31,0x11161e15e21e31e1,0xdf0b1b163e161c69,0x3b3333b331e6bbf1,0xf73333b160e3b666,0x4a1df32b64e3342d,0x66baf76733363337,0xcb074542df7df1df,0x664466742df76466,0x97e69116cbcb6000,0x65a1df32b66e3699,0x1df2b1df32b33773,0x252df0152df37df,0x2df773336b6b5e3,0xf1df7f9f66673331,0xe637f9fca1df376e,0xf1df6a2f2b666113,0xffb4e3666002df6e,0xa2f773202df3102d,0xb8b1106006700336,0xb1b16161e101e608,0xff30df1af13f0af1,0x38f30dff30dfcc1d,0xabf30dfbf1df2211,0x7b5f302dff30df2e,0xdf20772af72febf7,0x2df161f7f7cb402,0xd1df402df003af3,0x1220b0b502df0b36,0xf1a1df4bb9122331,0xb0b602df0b1602d,0x91113311]) (by decide +kernel)
def n36_d6_12 := decStates xRoots6 wBank 9 48 [0x7900cacb90017caf,0x5c02b62e4022c961,0x100004586cc3d6c5,0x1779733c0001161f,0x4e91e0048a74cf00,0x7e5780c003f33c00,0x79ce06000fcc7018,0x3080007e65818003,0x40a912bc20001f9d,0x3b801a44b8146a57,0x77323e807305ab48,0x1009d8bd00004ec6,0x402643e40801321f,0x188dd15990bd06,0x260137406622f406,0x3804d569804bd003,0x27881096013e4007,0x41b2d009e20d2a00,0x60640286c40025e,0x276800320133400,0x646e19009f2000c8,0x168004bd06864027,0x4da013e4086d009f,0x12804f9cd004bd06,0x27a938180137408,0x39060]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_12 : LevelN true n36_T 6 n36_d6_12 := n36_g6 (decHints n36_P 358 [0x110ebb0055114433,0x702df556644db01,0x1702df5b69996760,0x2df2238114af161e,0x111911602dfd8f22,0xb16db0e8ffbf6169,0xb1722233220e0b20,0x2c1e124981b4b232,0xa5f12266192c2e16,0x16910bf3fb3fb21b,0x2e61e10012b2c2e,0xa444b86966992e60,0x1b2ec2d1df0e4b9a,0x31df40ecd31df6b7,0xc78f3b4b908b292e,0xec4b779f1b902dfe,0x294d1df4b74a02df,0xbc02df997b066b73,0x71f3c1df3bb02df2,0x2b951df2b2b3b1e9,0x25552df0e2b3b119,0x8bcb67d6332df8af,0xe160600110cb008b,0x6611446042b66cb1,0xcb11090090669911,0x61100668b8b442b,0x1df81b1bd02df07b,0x6b81b1ba40df6b04,0x1f352df1ba40df6b,0x32dfdcf92e1b81bf,0x12df371b012df1bf,0xfe02df1b212df1b1,0x42df241df452df95,0xf312df331b042df2,0x12df4a51df92f02d,0xdf45f9008b0cf940,0x6bc51df341dfa112,0x6b66008b6656523b,0x5062bdb056542df5,0x5062b]) (by decide +kernel)
def n36_d6_13 := decStates xRoots6 wBank 9 48 [0xc00a2b9b06004f5,0x720606004f503000,0x3830027c8e018013,0x14645a0c009f23,0xc00a32000683,0x97a1006004f908,0x133524012f4ac,0x740605000050d028,0x500004dd6a000026,0x25e80c0a013b5a,0x9ba4201804dd6a,0x25ee70025e8ac06,0x54060012005156a8,0x100004d501890027,0x5150300c00014548,0x104025a8840c0000,0x3000a320601804f5,0x5604180051910810,0x4804b902224027c8,0x1464099d009f28,0x400a32030001,0x4644200020051921,0x4009f22b0001002,0x4f9028100274814,0x480c08013e510040,0xd00a324202004f,0x1b20306804f90180,0x14000026c9640001,0x14645000009f2,0x10018]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_13 : LevelN true n36_T 6 n36_d6_13 := n36_g6 (decHints n36_P 443 [0x81df6d1df2c6062b,0x2b1e02dfe4f3b918,0xb3b1f02df60981df,0xb4647b46547b4642,0xdf6219698d1df2b7,0xdfea1df9d1df2112,0xb22212dfd4f3b441,0x2312dfaaffa1dff,0xcfa552df5cf73bfb,0x8f776b8a6be42dfc,0x1df2e7336b6b3376,0xf12df7e12df72b05,0xf70d332b2b676f67,0x6b369f7022dfc61d,0xbd1df91b2ecad1df,0x96fd61df76b732ec,0x652df6b40ec330d7,0x34a752df1b791b1b,0x37b0ec6b340eca4b,0xb1e61df1bcd1df6b,0x1740f61dfa1735f1,0xdf992cbcf2ca42df,0x2c3b0e2c9981f4c1,0x2c3b11c112cd51df,0x3b2b3d992b2b2c1c,0x81df071df2cdd1df,0x2cb81df176f92c1a,0xbb42df176f6f81df,0x2b6699662bd12df2,0x1e2b01c002be51df,0xf2b3b93b2b2c2b1c,0xf12b2b0c81df171d,0x57db05445bf6091d,0x912df88671e544,0xfab0e1dfdb053860,0xf268f91b283f271d,0xab3913247fab1e1d,0xf43268f677f191df,0x51df738f4e7f3249,0xdf37337368f24b0f,0x73151df7673e30a1,0x8f3635bf7bf96f66,0x32db080abd7f4336,0xb050ab2340371df4,0x99471dfab2e1df2d,0x571df422b2b2e5f1,0xdf1c5af26cb0908b,0xb16a1df222df15c1,0x1c111abab111b1ba,0x6fabab111721c121,0x940df6c1dfd91df2,0x40dfab1b1babab22,0xdf1d9fc22dfabab9,0xab1b1b77164f1d22,0x3e1df7412be22df7,0x2df06f671dfab3bf,0x1b22e1]) (by decide +kernel)
def n36_d6_14 := decStates xRoots6 wBank 9 48 [0x14644e030000519,0x7a05009f22108000,0x4804b91e81402748,0x3009f228009725,0x4d11380c027c84,0x688003e013c4001f,0x600581ba6006804,0x6a48865e80d605e8,0x25c7cc547d1592c9,0x2a162548b17a3806,0x6e8b4187c3e41a,0x717a032017a03001,0x25e80c004d375259,0x21a0500118cd0193,0x2918ed018140046,0x1b3365e2623406,0x7406050006d0d028,0x20006cdd13800366,0x4365e80c0a1b3b4f,0x6d153d06cbd13,0x7503000366a81806,0x740c1b2d40c030d9,0x501ac4bd01801626,0x4064c2f40600261b,0x1ac8bd01801646e,0x6332f40600199ba,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_14 : LevelN true n36_T 6 n36_d6_14 := n36_g6 (decHints n36_P 458 [0x1df902df3bf4e1df,0x1b2022df83fc2f77,0x72e12df2b291dfab,0x2df24161df7451df,0x1dfda1df96f777f1,0xa71df7351df1e7df,0xf7f12df7770e2b77,0x1c77a1dffbf7322d,0x102b101b1b771171,0xf7773b1df700773e,0xf22df01b1b77940d,0x1b1df1bab7ab02b0,0xf1b1df2407871df7,0x1b2496f971dfa02d,0x1df91bf91e11b9ab,0xb1b197e18c1df1e9,0x173e1f4f7e1ab1ba,0xf9791648f6b22df6,0xb71b1174741611da,0x61e10cb2b1010171,0x12b2e076761763e1,0x76673e10601e61e,0xb2ec1b5e1df3e15e,0xb5a2740eca2774f1,0x44b332df4be42df6,0x32df0e4b2b74baa4,0xb4b4ba4ba4b444b4,0x60305cb44642e4b2,0x3e0cb67d6532df36,0xe0401e63e10b91df,0x1df66532df3e1461,0xe1df44643e15e094,0xb7b23fba279fb1b7,0x6ca2796c1b8e1df4,0x6832df633771e326,0xd1e354f31d331e2b,0xe1838386e1838331,0x7771e319be133887,0x40df332b2b66bf63,0x2df9e1df33f5f3d,0x96ae1df4b7b9f6d9,0x4b36da02df31d367,0xf999be1df3b4b396,0x30df4bf99c30df6b,0xb2b92cc30df0e2cc,0x996693b62b63b992,0xf93b2b2c62b60e2b,0xa4b7af0df31bce1d,0xb7f31bde1df4b77b,0x8f31bee1df275a27,0x31bfe1df277ba27c,0x165a179]) (by decide +kernel)
def n36_d6_15 := decStates xRoots6 wBank 9 48 [0x334540c03000cd15,0xc03199ea2103000,0x1b5cbd01801ae6e8,0xa33740c005f1aa0,0x1b603002fcdd0180,0x5789cbc5d89c005e,0x1e005d148cf02c44,0x7a48a45780092523,0xcf02948af001488,0x84003a33c06001d,0x4f018e8af028e8af,0x14083033c0a001b9,0x7028c09f028c08f0,0x19f124496e007091,0x3f801b04f8140004,0x400a0033f3e3fb60,0x50019e3d02800cf0,0xcf3d014006789c0,0xf420033c07a000,0x130013e03d1000cf,0x76280533d0a0027e,0x7019649f13814af1,0x1b0d7428fe031413,0x1f35c066c2dc0600,0x187cb701800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_15 : LevelN true n36_T 6 n36_d6_15 := n36_g6 (decHints n36_P 273 [0xb32df992c0f1df3b,0x62b3b1b32df692c1,0xba17931b1f1df12b,0xcc30df0e2c1e6167,0x31b323631b31e692,0x4fe3f902df86f136,0x37612dfc7fa02dfa,0xe0bfb1b30bfb1b1b,0xbfb331bfbfb0e1b1,0x921b81b31b3fb37f,0xdf223fb03721b81b,0x375bf61b7fb37712,0x666fb63337373363,0x11dffb637011dffb,0xb0b6172322233221,0x768f25b0912df610,0x3f1df64b1bd1ffb3,0xdf2b37e12dffb7ba,0x37022df272b37f12,0xb36663714bd1f62f,0x3730b363730b3631,0x36f30b1122df0b36,0x2df0b31b31b222df,0xaf383796f32b8732,0x1b26fdbf1761b1b5,0xb35b7bafbf0b761b,0xb6c1b822df6f1df0,0x46c4922df17e1f11,0x1b91b1bf7f1df170,0x60464b22df17e1f1,1]) (by decide +kernel)
def n36_d6_16 := decStates xRoots6 wBank 9 40 [0x702944a702944b7,0x1400638180605002,0x35c0c28001ae060,0x60652000d75b8a00,0x18505b818060539,0x3b03290b75b8a0b7,0x5864bdd18fa04981,0x47d004c49dd20fa2,0x3e93a2b061f4dd98,0x8252f418252f456,0x28844a4e8004a4e8,0x4b512094b51c894b,0x1297204129727812,0x400061baaf1f41a,0x4030bd15800186e9,0x47d6c8fa420617a8,0x101bc0300288ded2,0x28e00c405f00c00,0xc18013f00600060,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_16 : LevelN true n36_T 6 n36_d6_16 := n36_g6 (decHints n36_P 392 [0xf666fb16932df63b,0x732df6632df6412d,0xfb6bffbfb6fb6fb6,0x32dffb76f1166166,0x2df2e6fbb32dffb8,0x2b12bd22df6161c2,0x2df6fb62bfb692c6,0x2b15bf22df15b0e2,0x83b93b48841e8416,0xdf042df83b889899,0x93b4884887888142,0x81b33883b2e89988,0x3390e3b998893b33,0x668863b7b557b1e5,0x33433a3a7a347a38,0x3b6633b1cf3b63b4,0x883b888547556773,0x3b998893b3381b33,0xf55355655573390e,0x2df386633886442d,0x8863b3e535553334,0xb43b1e7542df3866,0xb6af3b8b63b8b463,0xf691df642df73b62,0xe63b2b3b2b2b442d,0x61f3b61cd11df3b1,0x86642df1e5358575,0x6992e61c5e638668,0x3585775556966967,0x886842df7b557b55,0xaf1df652dfab3866,0x52df79ab8f32df3b,0xf873748042df3b37,0x5242df77363b142d,0xe899887b7b1e863b,0x360b38899887b7b3,0x7ebf7b763f0af0b3,0xb1b352df652df9cf,0x2df752df18f717f1,0x74a45]) (by decide +kernel)
def n36_d6 : List (List Nat) := ((((n36_d6_0 ++ n36_d6_1) ++ (n36_d6_2 ++ n36_d6_3)) ++ ((n36_d6_4 ++ n36_d6_5) ++ (n36_d6_6 ++ n36_d6_7))) ++ (((n36_d6_8 ++ n36_d6_9) ++ (n36_d6_10 ++ n36_d6_11)) ++ ((n36_d6_12 ++ n36_d6_13) ++ (n36_d6_14 ++ (n36_d6_15 ++ n36_d6_16)))))
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l6_0 n36_l6_1) (LevelN_append n36_l6_2 n36_l6_3)) (LevelN_append (LevelN_append n36_l6_4 n36_l6_5) (LevelN_append n36_l6_6 n36_l6_7))) (LevelN_append (LevelN_append (LevelN_append n36_l6_8 n36_l6_9) (LevelN_append n36_l6_10 n36_l6_11)) (LevelN_append (LevelN_append n36_l6_12 n36_l6_13) (LevelN_append n36_l6_14 (LevelN_append n36_l6_15 n36_l6_16)))))
def n36_x6 := toC16 n36_d6
set_option maxHeartbeats 0 in
theorem n36_len6 : 808 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 808) (nx := n36_x6) hs n36_cfg n36_l6 n36_len6 rfl
def n36_d7_0 := decStates xRoots6 wBank 9 48 [0x7d3da28bf04170bd,0x100e8a3f80207451,0x1050f8dd040f8bd0,0x47c7c800023e3740,0x35c20001f1be0400,0x7a1ac60bf030007c,0xc006e37c0807371,0x4371b606001b8d70,0xd902006647c8000,0x4460e374021d07,0x260713a0105838d5,0x41e0e364de0e277,0x5240389bd38389b0,0x4240e374020a071b,0x71ba011e038dd00,0x1c6e8b01c4f80580,0x5400010719a0c008,0x400838d9120041c6,0x41c6c810020e3e40,0x713ba80713a0d00,0xe275260e274fc,0x59341c4e9c01c4e9,0x9f180389f400389,0x713e490713ee107,0x1c67800080e33f52,0x3000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_0 : LevelN true n36_T 7 n36_d7_0 := n36_g7 (decHints n36_P 1485 [0x422487bb1df888f7,0xf4b4b3af98f79119,0xf74b4b7773330fd0,0x4b7772b51f77cd40,0xb0eb804eb0798f4b,0x2dffc3bdd37304fe,0xeb89d83922dfebb2,0xb89d8532dfeb2eb2,0x822284889a1df4b4,0x557886b6b8911844,0x2df3588879973e87,0x538538561e5755d5,0x1b871b886688671e,0x89118ab1b822281b,0x32e8786b36b7830d,0x39f0f7ed9988971e,0x3dfe13df54574553,0x57358225db00dbf1,0x6688675535558575,0x737edab2237ab238,0x613c969b92c114e9,0xe9f0f66991c11991,0x3b801e62b2b961f2,0x1e21121e384b3b2f,0x232383b3df6e2344,0x92c6c2df923631b3,0x6662c9e12c2c992c,0x21122e31616004e1,0x4523615e2323231e,0xe2db00db03457454,0x3226003332203001,0xe61e1222e0320007,0x1e0f11172e14b672,0x676122122211172e,0x1221173e1222e14b,0x233733386e312211,0x86b6b3611374b322,0x7338374b3334b333,0xb11674b6778e6886,0x12b161111e6ab774,0x74b601f76911674b,0x666911674b1c0f16,0xfe31e124f4b1174b,0xe6de386e372e3800,0xe3800fe31e61e4b1,0x1e4b1e6de386e372,0x737337334b3731e6,0xb2225c75c61134b3,0x1121f171633374b4,0x34b737735c225c76,0xc7617165c225c611,0xfe35c220e5c225c5,0xe4b1e61e372e3800,0xfe31e61e38ee31,0x31e4b1e61e372e38,0x33755331e61e38ee,0x3224b3734b333b36,0x7672e36b6bfc3116,0x311f71e382e366fc,0x13374b32223374b3,0x71e386b6b32b6311,0xe31c2df84e366886,0x32223374b33f6f71,0xb6b32b631113374b,0x6886733837733386,0x772e3fc363373e36,0x1134b2234b373fc3,0x6fc76733fc6b6b36,0x22163366e1663636,0xe0f1610b0b112211,0xb3ab7737333775e1,0xacac74b75d1e4b34,0xd4bac701f67761e3,0xb6bac61163332225,0x1c2df3337372bac6,0xe6b611372237373,0x611377250f237373,0x7617163333b371f3,0x7760f272712b212e,0x74b1e712b681f162,0xe14b774b176e14b7,0xe303fe171176e172,0x3250f21e11e27372,0x234e21e125c2735d,0x3356e217e2c0f2e1,0x3db00db200243745,0x226122e32225c222,0xf321e11e2127337,0x21e1717672e62225,0x1e12b1762b622b2e,0x2622b2e11e22b2e2,0x1e24b372e38e215e,0xe11e24b3732721e1,0xfe21e11e26b2e21,0x721e11e24b372e30,0xb2e21e11e24b3732,0x25e300fe21e11e26,0x132e21e32321e11e,0xfe21e11e26b2e21e,0x21e11e24b372e300,0x2e21e11e24b37327,0x5e300fe21e11e26b,0x2e616fe11e3136e1,0x6762721e11e24b67,0x1e26b2e21e11e24b,0x36e15e300fe272e1,0x22003318fe11e31,0x234e21e3221e3230,0x233320b0b26162e1,0x1e322873df23113e,0x2e122234e21e31e2,0x323233320b0b2616,0x337cc34b34b333ab,0xc61162323372e377,0xab32322e3cc0b0bc,0x77337cc34b34b333,0x6116cc72323372e3,0x23232333cc0b0bcc,0x23222322873df232,0x2323227232250f23,0x2b0f23b212172212,0xb333834c2df1e361,0x3b33b3330b4c0b30,0x27272e3722f3371f,0x33161669b]) (by decide +kernel)
def n36_d7_1 := decStates xRoots6 wBank 9 48 [0x1f0712e1000038cf,0x5e660e25c720e25c,0x463ea81c4b9fc1c4,0x1363807136060003,0x4537e680e26c5a0e,0x5cdf01914bf01800,0x733828172fc00140,0x2000085cdd000082,0x42e5e80002173f,0x100b97e100005cdf,0x182e5b818001735c,0x20a19e0004850d70,0xd90000828778000,0x2143e400010a,0x30a17e0300050df,0x18285b818001435c,0x40a1f60002050db0,0x305f800304f8000,0x3c126b8607f00,0x20498e160492e,0x824f500004126a8,0x27b800080935c000,0x40600049ae000202,0x18249708000126b,0x100496e030496e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_1 : LevelN true n36_T 7 n36_d7_1 := n36_g7 (decHints n36_P 1550 [0xb20b322722c2df7,0x272260f27ad22372,0x212b11e272323227,0x11e6176e15e62712,0x15e30ffe121f17ae,0x15e316fe11e3136e,0x15e618fe11e3136e,0x15e618fe11e6176e,0x63c61afe11e6176e,0x112b112e63c2df66,0x9b62b112e61c1161,0x61181f2b1c1163b6,0x611f2f2b62b62b9b,0x5e36662e12b12b9b,0x11e21e32321e11e2,0x5e300fe21e19e21e,0x11e21e32321e11e2,0x5e300fe21e17e21e,0x13e21e32321e11e2,0x3df00fe21e19e21e,0xdf9c83df853df84b,0xbfd52f2283df8a83,0xdf4b703f32f1b6d1,0x86d83df953df35b3,0xb742f46d413f8303,0xf327f271b21b2234,0xf2424024d8ff1f72,0xe30b30b33c4f8543,0x34c3331313332324,0xffb1e69e323f01fe,0x8666d4f66fb72fe4,0x2281b1b8de2df1b8,0x7830d89118ab1b82,0x3b3e825f86b6b36b,0x988933f338323f83,0xd7233982ff1f05f9,0xb833b56b876b6b30,0xfa5536b1fc4fd3f3,0x8b44500054a5ee2d,0x55356b86b6b58b00,0x5355581e555f6b6b,0x27ab23866886a1f5,0xf05fe8f3e4fab223,0x64f527004709b353,0xc114e989b515fd3f,0x119911613c969b92,0xc996d4f963b9991c,0xf9b91c0df2e982f1,0x691162b008e6d8,0x1e61c696111e611c,0x969b66673f696b1f,0xb62bb9f6112b6696,0x2b3c116110e2b662,0x9f9b67f2b57f112b,0xe2b37f2b2b230dfc,0x230df2b3b112b9b0,0x1b331b762df32b2b,0x331b1b692df862df,0x9f1e26111e1b331b,0x11b2d2f285f771b3,0x1b92f1b1b72fc1f1,0x92dfc9f75ffb220e,0xd6f83f770b320b37,0xdfab1b93ffb1ba3f,0xbab1b1babab1b7c2,0x1b222ab1e11b1b81,0x112b1babab1b4b22,0x30df3bf1f47f3b2b,0xe30dfe30df2292fe,0xabab1babab1ab11b,0xdf4b22ab1babab1b,0x1137f2b49f12be30,0x113778c2df777122,0xc4f77f3b71b22022,0x3b773be30dfa3f3b,0xb71be30df7747477,0xcb2bcbd1f3b1cb71,0xf21e7222771712b1,0x47fc1f21b2384b3d,0xb3df2767f21b9b1b,0x9b477fd6f8240435,0x92c92c9c2df92724,0xfd8f9b2c9e12c2c9,0xe12c3e149f12c175,0x62bac2df612b12b4,0x1100112b2b662b,0x9b193f2b1e100111,0x4e12b7e1d1f12b2b,0xf21b1e21120eab33,0x1e2ab21b22d2f285,0x2757f12287f2223b,0x23b59f23b783f220,0x1b331b31bab37cb1,0x20b3291f221e11e2,0xf244fb3f97f20b0b,0x115e29bf2abf2294,0x20b0b302b0f199f1,0xb0f89f1c5fe6f0b2,0x5b4004a7b7ba5445,0x20020b20b0b25b00,0x50dfc3fb5f220b0b,0x2b9622115e2d5f2b,0x691e1662e96902df,0x1993b2ba7f2b6696,0x991616af0df92b19,0x2b95f1e979f2b966,0x969696e69b996699,0x3b9b3b966999b996,0xf99669669695e69b,0xe62e969699969669,0x63c3cbe6f20df02f,0x2f2e6f5f3e654f7e,0xe9fbc9f74ffb5e6c,0xd192b3d9fe2df2b2,0x7f991191113d2b13,0x979f2b163f192b9b,0xc2f969f3b9a4fc8f,0x2b3b2b1e9630df11,0x630df11630df2b3b,0x37f2b02f12b630df,0xf2b9110114e2b2e1,0x2b9663b662f62b17,0xf2b2bcb2bcb663b9,0x12f3b1cb1e2b630d,0x16612b12b1cb2bcb,0x191161612b62b611,0x1154f16991911161,0x1611f4f191163f19,0x199f13b1157f2e19,0x7f601619111e5f11,0x189f13b61cb162b1,0x69b99961613b9a9f,0xf5f969b3b9696961,0x99969699c8f3b996,0x84f9b99696e1fb4f,0xf91e612b12b9b67f,0x1430df1661613cf8,0x84f95f1430df1161,0xf13bd9f116174f9b,0xe2f12b112b2b1102,0x12b3e19b3b191611,0x692e69669662e12b,0x692e699619696969,0xa4f99b1e96699669,0x9635f99696999696,0xf03f011dfb8f2e96,0x15b3e693c45f99a5,0x2f9b3e63b695e65b,0x1cb6e6cb07f66966,0x61616669b669b1cb,0xb2b1192e69699669,0x6f1162b1112b5b15,0xcb1e112f12b9b2b0,0xb2e12b2b61611cb1,0x1611996e19b2]) (by decide +kernel)
def n36_d7_2 := decStates xRoots6 wBank 9 48 [0x7f054d4bf001549f,0x83c547ceb05fd58,0x21519c581516e0,0xa8f106004547e80,0x18c9fbad17c1a01,0x74b9050683a7d830,0x52fc00160e9be080,0x4f90081c3a7c8583,0x141d37c020a0e,0x20e99e0101074f9,0x74d9008483a7c800,0x7800021d3e400010,0x6030e97e0300074d,0x33c03362e493ae2f,0x1078bcf900009c4,0x4142f3f4b02f2dc,0x1179fa0d050bcf70,0x4bf068045e788300,0x2fc06003c9be4917,0x3f020c2347b80cf2,0x597e0a3d97e163d9,0x68b2fd188b2fc427,0x1fd163f925165f81,0x453339191b2fd9c,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_2 : LevelN true n36_T 7 n36_d7_2 := n36_g7 (decHints n36_P 1161 [0x21b331b32bbc2df3,0xb0b2221e1912b1e,0x2411dfbbf8bf12b2,0x115e22b12219f22b,0xdf3b03022b2212b1,0x16fa2f53b3755852,0xb005b4004a7b7ba5,0x2b00b0b20b022cb5,0xe3229b2b2113e29b,0xdb16fe11e3136e15,0x102dfcb0450dbcb,0x3007300102000440,0xcb61e055db0af1df,0xb01e160351505005,0xe02b6012e06070fc,0x1100e3f06005b5b1,0xdf27e10b10b1e101,0x1e1ea2df5e1215b2,0x11e37e12e36e11e3,0x74303dfcba7d16be,0xf8b05db6cb5ef2df,0xdf1f2df0000e8bc7,0x12e0442e042e0243,0xc7f61e0a33df7000,0x1e63e10e3f3e0cb6,0x15e02b66cb3e1060,0x18fe11e3be15e33e,0x7dcb4303df8ba7d,0xcb1df3e47f3fcb06,0x14be9f4b95e422e4,0x2e14b74b6af4441e,0xe1221d11df979122,0xdf3b1362df121124,0x62df491c6913bd12,0x14141c5b03b33b44,0x41e25eb11f22df91,0x1cbb68b008b4ebeb,0xeb1212611ebeb966,0x67667536674641e1,0x6221c8b008b47646,0x1c6676d11df7674e,0x6223b452df3b1316,0x4bb41d2df6bb461c,0x55bbbb892df6bbbb,0x68b008b4bbbb41e2,0xbb622111bbbb1e61,0x316111e11df6110e,0xb1313311992df611,0x22fb1b82df122111,0x1df11b61cf112267,0x2df67461122111e1,0x646667556664643d,0x68b4466221df7,0x99673e692268b8b6,0x11ab2e15d2df1169,0x221e1c23df112221,0x92cf91e11b9ab1b1,0xbab4e122e11df11c,0x3d3e12211ab1bab1,0x1716d2df17112211,0xe1414433df1c1422,0xc979161c6121df62,0xb71b71b117474711,0x161e108b2b8b0108,0x19b983df27611222,0xcf1cfb73df1683df,0xb83df427921b91b2,0x64121df9b3c73df4,0x606cb9b35b432604,0xbdb001edb404dbdb,0xcb6280df65e0db0d,0x61122110edb0dbdb,0x122110edb0dbdb1e,0x112115edb2b66cb1,0x2df61133113c6112,0x112211b1313311a9,0x1e16fb1161f20df1,0x45090409462e16fb,0x9db090305c000409,0x5c5c90909cb91e06,0x6000905c5c2000,0xb0b5b5b000620,0x30220222004cf09,0xa946f680646f939,0x21df8b06db9cb909,0x662df2e056f6b5,0xe8b400041e02f2df,0xe0cb956f90007000,0x9046f92b91e24cf2,0x27e02bcb2bcb3e20,0xb3cf5b06cb90903e,0xdf91995cf7af6680,0x606a21df935b1b21,0x606062bc21df016,0xb3bcf3b300f40300,0x7500f4b03090eb03,0x8eb9b0309b3753b3,0xcc4b4bbb49b5204f,0x4bd22dfeb54b46cf,0xcc14f960dfeb0b43,0xeb0e7b960dfa4b4b,0xb14f5b005b4004aa,0x4b50ecc0eeb0330b,0x5b4004a7b7ba5eb,0xb0b20b0223b5b0,0x29b3b2113e29bacf,0xb227cf354bebeb2,0x2fa2df2e219e20b2,0x21e31e132e21e322,0x161e15e21e31e13e]) (by decide +kernel)
def n36_d7_3 := decStates xRoots6 wBank 9 48 [0x54697e000138ccf,0x281e1a3ec0a8d2bc,0x5068fe2c068bb0,0x347e804141a3f52,0x3ec080a0d1f64305,0x3505068fe0682834,0x77601a2ff5e1a2fc,0x309068fd00848347,0x345d8d4241a3f88,0x49068bf6f868bf16,0x42040d1f6050d15e,0x423f623f87c34598,0xbf018006c6f8011,0x3f400023319e031b,0x7d040d0bd0082068,0x3002343f402071a1,0x400a6cfd008d0bd0,0x4108e3f4029b2f41,0xa38bd04238bd00,0x7a081197a01d917a,0x60040e233f044232,0x1119ba010108cf,0x8cf900004467e80,0x5e83402233e40801,0x54dcbd0608c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_3 : LevelN true n36_T 7 n36_d7_3 := n36_g7 (decHints n36_P 1211 [0x33229d2df962df22,0x3322b92dfa62df22,0x1e2c72df1b223322,0xb221b26122e82df1,0x1fb2e2fbfb11227f,0xf2706d76d77473fb,0x36d73fb0e2df3708,0x762b2b6728f77733,0xe79af7631df73377,0xf72b7728f772b6d1,0x92e0831df7503708,0xb0b94440002000cb,0xf002290022200090,0x2df4b030b42df500,0xfb52df4b04b083a5,0x62b5252df035b42d,0xb52dff60df500990,0x4b0307334b4b0300,0xfb2df504b04b33b5,0x4b0cb0404b31df85,0x4c31df580c2df4b0,0xe00c2df8500cb040,0x1001e4dbdb444042,0x504b011140b0b001,0x4b9040484b4b3bfb,0x844b030d33df9b4b,0xd7304f1e2df30bbb,0x762b2b6887773336,0x7931df7337743434,0x748cf472b6d77788,0xf84b93df05784c99,0x2e404441e02931d,0xe11e01e41e04443e,0x2e402e4831df9791,0xba50053e15e01e41,0x5b005b40b0b4a7b7,0x3e4b78033040b0b4,0x4b1b34b6cf4b37cf,0x4b112b1b221b1b4b,0xbabab1b1b0b70b22,0xb3b2b112b1b221b1,0xbab1b22ab1b3b9b9,0x121ab1bab1bab111,0x9b12b2ab1b9b21b2,0x8af1bb33df819b2b,0x5f32f2d31df041df,0xcf4c33df32241dfa,0x2341df42f0e31dfd,0x2332232323322322,0xb2121222b72df32,0x23fb112237221b0b,0xdf4b4bbb8561fb22,0x244b4b88ebccfb41,0x1dfaca41df911942,0xb4b8cc1df77aaf8c,0x51dfebeb99ebeb84,0xffcf941dfecf30f1,0x2df4baacacebebe9,0xb84b9e41df8eb882,0xafebb70df9cf8eb6,0x7b007beb84b4bacb,0xb333bbbbaf8b008b,0x8f93eebb70df8eb3,0x1dfeb38fa70dfeb1,0x1df37337acaceb05,0xb337773b3870df85,0xb6b3b8b008b7b007,0x870df3373b9f2df6,0xf7951df677633777,0xaceb73b72b33a51d,0x8bb9c51df54beb42,0x48222844b4ba70df,0xf8783c1df8891184,0xbbbb554b884b6c1d,0xbbbb9988d51df0cf,0x7b500057bbb55588,0x53535eb58b008b7b,0x538bb63bb80ebb3e,0x7b7b500057b4d755,0x6b6b58b8b500058b,0x6688671e53555358,0xaaa70df80e6b8838,0xb6b8891181e42484,0x4c1df8783c1df886,0x1dfd7faa444b884b,0x8844498788448486,0xf36344434aa33773,0xd7f4433371e3ae1d,0x733161df34434aa7,0x4b4b3261df444633,0xb6b6b11eb2228eb8,0xeeb55335544a8ae,0x6ba88eb9161dfeb8,0xb55152225bb5a6ba,0xeb544554a55a56b6,0x8bb63bb80ebb5553,0xbab81b1b33361df3,0xf89118ab1b822281,0x81b86b6b83b8d03d,0x961dfab1b881b1b8,0xb9ab3383361df838,0xb661df9988f51dfa,0x13df572339461dfa,0x5a61df73b8783b50,0xdf261dfabd7fa873,0x4454436561df4761,0x5358225db00db7b4,0x84445453852e4543,0x8b8b64644386634,0xbcb60dbdb668b006,0xb2e644641e69226c,0x4649464446696cbc,0x44547b1ea6966964,0x8544454aa5385654,0x8438463388445453,0x9119422487357884,0x88991e871e8228]) (by decide +kernel)
def n36_d7_4 := decStates xRoots6 wBank 9 48 [0x7bb51f7683eecc7d,0x7cb6c7ddb0fb1c1,0xfa049c1720400ce,0x220596a080596bb7,0x28167a8040e0b3d4,0x33d40202059ea010,0x2000082cd5008481,0x41678800020b3d,0x1dc17a0c0596a04,0x203c5e804101e3f4,0x10f17a0000878dd0,0x172220417bb91f40,0x5e80414083f41e08,0x20fd6e020bd05020,0x2f424082f402120,0xf902004107c9901,0x2f496082f41a0104,0x105eb68105e83010,0x2020b515820bd108,0x20d0417204041722,0x28446e8040e223f,0x223740202111fa01,0x400888f900004]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_4 : LevelN true n36_T 7 n36_d7_4 := n36_g7 (decHints n36_P 2004 [0x41e3aaa1e13e41e3,0xe3be19e41e35e11e,0x3aaa1e17b4447b41,0xe31e21e14442441e,0x1e33e21e11e29e41,0x31e41e3aaa1e33e4,0x1e31d2e31e69e49e,0x17b4447b44b6c4b9,0x11e44b74b6caaa1e,0x9e4271df9791e21e,0x53e41e53e21e11e2,0xe49e51e41e5aaa1e,0xb44bb70df4b8be19,0x71dfaaa1e17b4447,0x81e21e11e44b74b4,0x1e11e29e4571df87,0x51e2db00db1e43e2,0x40044221e4554353,0x21e034342424604,0x1e02e45522030302,0x53e21e04441e53e2,0x7b41e53e202fe01e,0x441e5aaa1e57b444,0x9e41e51e21e54442,0x124f4b93e21e11e2,0xf1944431f441e901,0xf4b92b97931f9124,0xa3e44b18fccf581d,0xb74b871df671dfaa,0x444a71df44f81df4,0xf7e4971df9799119,0x76776124f7124f24,0xb62b64442b441e60,0x51df77762b667662,0xaa1e7871df73e469,0x71df6444f71df44a,0x71df66766b71df6e,0x8b7766d71df77e4c,0xaeb11eb9119998b9,0xb64004a18feb9eba,0xeb181dfeb99663bb,0x1616eb1081df19eb,0x8b99b71dfeb9eb66,0xf766aa4e671e68b6,0xae6113b4004a951d,0xbc71df6766971df7,0xbb6bb16668b68b63,0xbbb291dfbb6a1166,0x44bb0881df064aab,0xbbb481dfbb2e6eb6,0x116bbbb381dfbb6b,0x281df696bb90ebb6,0x8b68b4e2df668b66,0xa66eaf76a3e671e6,0x1164460a81df064a,0x1111e96966999e69,0x3df3d9ab1b13d11b,0x3d9124f193b3d971,0x1bab1b9691dfab1b,0x81df9ab1b1b81df1,0x924f11281df93b96,0xdfab1babab1b991b,0x1b24f4b11ab1b771,0x117772e1ab1b66f1,0x8ba13df3b2b8b72b,0x1df2b9790e2b8b2b,0x6781df67c81df779,0xa7a7a663b979663b,0xb71b24f7871df3b7,0xf3b04d71df771b7a,0x116611b11b0474ca,0xdb4db41edb176761,0x1df63e4c70df44be,0x6441e6081df91138,0xf71df2e4a71df2e4,0x81df060981df0101,0x7d661c0f61b81dfc,0xd447d7d607d67d66,0x44aaa1e696964447,0x9481df62e4c70df4,0x444676766181df96,0x1df091df1e4c70df,0xf391df18f9cf9919,0xe4951df851df66fa,0x1f66691df791df5,0xdbdb07b00a8b8ba9,0x6b1a000aa67b7b60,0x611066066633616b,0x11600100661162e0,0xdf4b4b7cb14298f3,0x8774b4b7671df0a1,0x23a1df48aafeb1df,0xdf11148f94488f22,0xcf4b4b77731f9d91,0x4b772b2b774a1df0,0xdfb91df1a1df4b77,0x4b776afe7f2bfe91,0x2df8340df340df4b,0x2223b1bab3b83b6e,0xd93b1113b9ab1bab,0xff51dfab7771b1b3,0x1df3b6a1dfab7a1d,0x1df1c2eab340df5a,0x40dfabab1b3b1b77,0xbabab1b3b1bab1c3,0x3b53b7e2df5773b3,0xb8b7b7b70003b7b7,0x4b4b778b8b2b0003,0x2b2e73b7758fd7f7,0xb71b71b88f7871df,0xbfb4bfb7ab1b1b72,0xfaaa1e17b4447b44,0x1e21e11e44b74b88,0x21e11e29e4fb77fb,0x336b376b76b88f3e,0xdf784b334baa6644,0xb788f91191e48a51,0xf74fa1dfaa7776b6,0x47340df2e42bea1d,0xb1194b941df4b81e,0x444b74bb91df4444,0x1189e44d1df14442,0x25c3bf8785c225c9,0x5c5c25c5c19195c2,0x5c1dfa33b4b333b2,0x971df3b1dfaa51df,0x4baafea1df2b1df7,0x1f2bf77354be51df,0xb6bfc91194224775,0xf78783bfdaf88fc6,0xcfc9977d11df5b1d,0xa1df4b4b5582e4bf,0x44b0e6b4b484b4b4,0xba31f94b1114b4b4,0x4b0d1df74b4ba6b6,0xe4b88b1df9b1df4b,0xa5451df4b52e4b90,0xb1dfcb142a8ac1df,0x51df5e2df84b879a,0x48887554b651df83,0x1f98111884482228,0x887888fc886b6b83,0x4b93e4b84b888799,0xb1df4ba70dfd0f1e,0x4b11946b6b40e4bf,0x4b74bdb1dfa6b6ba,0xdf8e2df52e4b1af,0x4db00db2002425b7,0x8a8f40f2df3358f4,0xdf14411442422444,0xdf478f4442444a71,0xdf9e2df61e212fa1,0x108b8bcb426051,0xf42b662b4420028b,0x441144cb21cb494b,0x42b44424442431f1,0xd51df1e27122442b,0x4b40f73e4b2b2e4b,0x6b44b1c1df4b82af,0x4ba6b6ba9114b46b,0x54b4b52e4b0bf88f,0x46bac6ba70df6b58,0x444a8f4aa33aa664,0x944424a8f477acac,0xb8c1dfac7c1df911,0x79c1dfa70df6bac6,0xacac4444bfa51df7,0x4b70e4b33151df4b,0xb1df4b4b84b4af1e,0xb196b46b40e4b2b6,0x54b76ba6ba4b4b14,0xf7aa1df7e91df773,0xff33df74b74bda1d,0x772b7fc787872d1d,0xd70d19199924247,0xdf886b76b76bf7f7,0x74b4b7aa4438fae2,0xb76b76b788fe33df,0xdf8782b1df7478f6,0x798f19196e42b7b1,0xfaa76b76b3af798f,0x3e44bb41df4bc51d,0xa1dfaaa8b1118b1,0xdf5e14441444b74b,0xae41443b1df77ab1,0x3e28ecffb1df8de1,0xcd4af1a1df4441e1,0xf83e21e14441c1df,0x1ce211e2daf82d1d,0x1f19fcf1af93e21e,0xb2be7f4443e21e13,0xdf2e21e131f10bf2,0x45b1df92b91e21b1,0xbde2131f1e13e244,0x1df73babe1df7883,0x5a3ab71df1e1df16,0x3a7773b66335775a,0x1df335e1df3b44a3,0xf7c71df67763372e,0xdf3a53b7572bea1d,0xdf64e1df33b747e1,0x1b221b7783b783e1,0xb1ba6ba6baab9119,0xdf261df1e76b6b7a,0x3e1df3b6e1df79e1,0xad71df2b2e7340df,0x3b472b340df77a3b,0x870df75772b3b474,0x58fdb00db7005435,0xdf4e1df443444722,0xf6444342e1df71e1,0x2b4434fa1df4f71d,0x79e1df78e1df2b]) (by decide +kernel)
def n36_d7_5 := decStates xRoots6 wBank 9 48 [0x109c3e6423e98c7d,0x29bcb509270bd091,0x2003793a2d3797a6,0x2745a6f2e4726f2d,0x765f85a725f80374,0x797e000b03cdf03e,0x67c8040e0f3e42c0,0x4000a079be010503,0x103ccf008081e7c,0x1e7c804240f3e400,0x640001079b22e008,0x72703c9f000041e7,0x4060f2fc0600079b,0x30001e6b8e41e5b,0xc0f2dc0c00079ee,0x58b41e5d8e01e5d8,0x79f6100003cd,0x3cbb338001e6d84,0x652416610079773a,0x64905b80424483e4,0x3001209b16920bb1,0x402022b9f2392416,0x6f09b00008ae67,0x5a652dc0212329ea,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_5 : LevelN true n36_T 7 n36_d7_5 := n36_g7 (decHints n36_P 1794 [0x67767b7737b33773,0xdf737332e7da1df7,0xdf3ec36363773ee1,0x2e76772b761e3ce1,0xdf763362b62b6733,0x7b037737733de1,0x73373e11e0707b0,0xe01e31e12b2e072e,0x1e07001de0fe1df1,0x8867402df57553e1,0x1df61e5665586f57,0x3535854b5cb6550f,0x558867554d573855,0x1df655445586f754,0x5535854b5cb6551f,0x2e5cb6e538665535,0x1e8be51e35e69e58,0xa2e586f751e382e3,0x554543e58555a5a7,0xb4b81e61e31e81e6,0xb3ab1b2e38344384,0xb31b31b31b31b831,0x63631b383831b381,0x1b91b8334b338383,0xb1b4b1bab1bab1b6,0x333864b69969b964,0x6fe586e51f1df2e5,0x2e31e61e31e81e60,0xe586e586f2e51e38,0x31e61e31e81e606f,0xb831b3ab1b5e382e,0xb381b31b31b31b31,0x838363631b383831,0xb1b61b91b8334b33,0xb964b1b4b1bab1ba,0x424333864b69969,0x91423b376f6f12df,0x22df21b21bfbf20,0xb2412df83be12df9,0x40493f1df00f3911,0x403b376f86122df0,0x5eb222045c436f60,0x422eb5ceb11bf1eb,0x3336f5560064ebeb,0xcebeb252511ebeb8,0x2df67533704341e5,0x3006473433736615,0x40df36375532236f,0x36733bf767353537,0xf6652df2321b3dbf,0x2232c42df83b552d,0xdf1bb553e26dbf33,0x545bb422bbbb972,0x25515bb35355c560,0x6f1df35c5c0ebb52,0xf11b1b3e33e25c5c,0xc82df1b661b1f82d,0x112323373322fb1b,0x336f1df1b339f1df,0x67f1df1b8f1df61b,0x2df675557f13df57,0x55202df7545566cb,0x5cb650df1df05544,0x7553558565735822,0x461e056db038886,0x600056cb6404dbdb,0x1001164046066110,0x2221103060201300,0xab11b1b81bab1b1b,0xfab1bab911833df1,0x25c25cabab1bd23d,0x81bab8abab1bab5c,0xc3f1df8bf1df8911,0xb11b5c5c226f1df5,0xc5cab1bab1bab91a,0xf9ef1df195c5c225,0x225c75c5c225c179,0x3df7471933df1737,0x1b75c7474533dfe2,0xc336f5cbf57771b7,0xc5c747477dbf8785,0x2dff9f0671b71b5,0x225c319190cb2b60,0x3e02e5002735c5c2,0xf0500051e11e3606,0x110130005100af1d,0xdf89ba83df9e83df,0xdf9f1df21b21bad2,0x83df27921b81bbf1,0x39b30404bd2df86f,0xe02e500230454cbf,0x500051e31e16063,0x13001005100df1df,0x93df2c192c992c1e,0xcd2df12c2e13b2c4,0xf11192e2df12c2e1,0x4e1ef1df12c17f1d,0x93df2b1912b1e12c,0x2c1c1dd2df13b2b8,0x62c12b0f9f3b2c3c,0x1e1062b662b002b,0x2b662b3e2df02b2e,0x1100002df02b0006,0xe5db0001161e0100,0x1e2dbdb61e0dbdb2,0x440435222e051e3,0x2e5002230024422,0x22e051e31e26063e,0x4402002204404532,0x223babab1abab1e2,0x8f1df2abed2df2ab,0x95f122ab21b22232,0xd2df3b72221b2721,0x12232742b073babf,0x2ab2322232327726,0x61002224b2321612,0x1222442423257272,0x7003322242421e02,0x4042205770722707,0x51e6404022020004,0x5e51e31e81e5cb2e,0x3835e58ce51e31e6,0xf75455663e50571e,0x302df6554455402d,0x553535854b5cb655,0x1df52b5005388867,0x3811860064e51f,0x582e5302df2b2e53,0x75005381e31e81e6,0x3822860064e586f5,0x4547455354545300,0x4384b4b81e658555,0x833ab1b31b833834,0xab1bab1b61b91b1b,0x836362e34b1b4b1b,0xb31b31b8334b3383,0xb96831b381b31b31,0xf2e5333864b69969,0x1e31e81e61e50f1d,0x82e31e65e5803fe5,0xf1bb1e52220221e3,0x545bb422bbbba72d,0x5515bb35355c5651,0x2df35c5c0ebb522,0xb332220b225c5c5,0x1092df11b1b3e30b,0x2fb1bd82df1b661b,0x1132323371123232,0x33502df1b33802df,0x6602df1b702df61b,0x1b1b833ab1b31b83,0x4b1bab1bab1b61b9,0x3383836362e34b1b,0x1b31b31b31b8334b,0x9969b96831b381b3,0x6662b056333864b6,0xcbcb55c02df2b1e5,0x5cbcb55a02df2b55,0xe53555550df35858,0xe565b65b1e638881,0x3e5a02df2b2e5db2,0xe31e855582e5cb2b,0x381e31e81]) (by decide +kernel)
def n36_d7_6 := decStates xRoots6 wBank 9 48 [0x7f162e0bf16994b3,0x78b2445fef47f5c0,0xb04f804b05cef87,0xb1ee0103858fd00,0x7e0201c2c7f1440e,0x41633c06070b1,0x10b17a0000858dd0,0x2c5f800081637c0,0xb17e0006858df02,0xa162bc0a162fc1a,0x7b95c85f81dc85f8,0x6763f81e765fb907,0x7f00414073f77e3f,0x202039da040501c,0x781caf020080e770,0x6e60397f3c0397e3,0x3002073f780072f,0x1039fa210081cfd,0x1cf9120040e7a8ac,0x683402073e408010,0x4bd2001cbd3f01cb,0x397a4d0397bc103,0x46072f784072f57c,2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_6 : LevelN true n36_T 7 n36_d7_6 := n36_g7 (decHints n36_P 1115 [0xdf01fe51e35e65e5,0x2e31e85e582e5b02,0x2df1d02df0b11e38,0x5b005ba7b7ba11e0,0x33bbbd02df5b005b,0x5ba7b7ba005e13b3,0xb5b5b15b005b5b00,0x9001111e03b333bb,0xba00f02df63b3711,0x5b005b5b005ba7b7,0x11e065b5b610b0b1,0xcb01e60ecbdb001e,0x6cbcb22cbcb64044,0xcb6cbcb6cbcb6cb6,0x2e6922660e3f000,0xb1dfcb220ecb60cb,0x4cf020cb1cb66cb1,0x2012df2b0cb62b06,0x11e21b331b2222b6,0x23b2b583df2b192e,0x922cc2df22b0e0b2,0x11e2012df2926111,0x1eb20d3262291222,0x732df6112df88339,0x38391eb2eb299666,0x380b39732df112df,0x1e34c3fb4c3fb883,0x1192df1fb61b221b,0x3312df33fb2e3666,0xb63212df333fb336,0x1b3b3b1b0d3b666f,0x3b9ab1b3b2223b1b,0xdffc3b883d93b111,0x3b83f1df712df8b2,0x2e3b88fc212df3b8,0x3b93b93b3b1c1cfc,0x3b3ba0d3bfc3b69f,0x3b8b443b0003b4a,0xf5bf88338b8b3b00,0x3bfc0e3b33883336,0xbab2fc3b991c1c3b,0x2df312df391ab221,0x8b12dfb3f3b83b71,0x3b5bf3db04004409,0x2b222b9133b8bcf3,0xb5b0bbf3b983b1c6,0xdf33b933b1ccb00c,0x8f33b33b830b6093,0x3df72e3fb3fb3836,0xe6193df6fb67fba6,0xb3363222df838331,0x3912df3612df1e3f,0x34bbb5334b43fb36,0x4a7b7ba34b3a6f,0x333003bb35b005b4,0x2361203a6f3eb3eb,0x15b4004a7b7ba223,0x223443235b5b6000,0x4a7b7ba116e2311,0x5b3135b600015b40,0x6b36b3b6e131135b,0x333282322df36b83,0x6b6b7b6b6b8322df,0x6f2555af556b6b33,0x22266696f5551522,0x26f252525330b0b8,0x7b40b221232213e2,0xb876f4eb84440b4,0x280ebeb112220b4b,0xbf0b20b05eb533b8,0xaa8eb573b32300bf,0xfebf70df8ebaeb6b,0x3b836b822df5295a,0xe1dfeb232df6b36b,0xb33b38fa6b922dfc,0xeb332df832df8333,0x10014004aebeba11,0x1ebeb3b773bbb96f,0xb1eb11196f11eb1e,0x44b70df84224e1e,0x8335bf25db00db40,0x1e125ceb8f70dfeb,0xf8232df822226f25,0x43e212229125322d,0x8b900018b4051df9,0x2df9661c2620028b,0x1222691e21e19913,0xba1e291222122269,0x3b2310014004aebe,0xe26b222311223b33,0x510014004aebeba4,0x251122ebeb8333b2,0x4aebeba4e26b22,0x11228783b2810014,0x4aebeba4e26b2228,0x9663b268b008b400,0x126b22261122ebeb,0xbeb4a33a34b1e2eb,0x5363eb1e3551e64e,0xa34b383eb3eb354b,0x3bb31e64ebeb4a33,0xb3eb334b3363eb1e,0x14004a33a22383e,0x2231131e21e32310,0x2e26b2]) (by decide +kernel)
def n36_d7_7 := decStates xRoots6 wBank 9 48 [0x3f1d01caf5f81cbd,0x397e490397e30039,0x4072fe7a072fe2e0,0x48c0e5b8140e57cf,0x372881cb70f81cb7,0x397ca20397c7f039,0x67c03002073f0580,0x1fc490397c040081,0x5e8e00e5d0840807,0x709f002788f00a78,0x70e0fe000e17e000,0x27cd74f8fe004f93,0xa3740c9f2dc0c00,0x28bf1f828bf00848,0x1051fa710517a350,0xdd02004147e8300,0xac020a374000105,0x1051f22400828f5,0x28bd06804147c810,0x22f40840051fa430,0x147e934145e9001,0x2fc0815051f60413,0x146f940145f8e814,0x4180]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_7 : LevelN true n36_T 7 n36_d7_7 := n36_g7 (decHints n36_P 1234 [0xb310014004a33a11,0x2226e131e11e3b,0x28bcf000b07b00b8,0xeb841e21120b20b2,0xbeb0b4612eb33b8,0x3eb340bd22df5eb3,0xf8cb63b8783bdd3b,0xe3815632df63b816,0x7b30b31e6804f872,0x63532df8383e30b3,0x3922df3330b4c0b3,0xbeb41138363c22df,0x2dfbb9100140044e,0x4664ae191e1979f1,0x122dfbb610014004,0x1bf1eb11161e1966,0x6100110019669be1,0x664ce161e19663b1,0x663bbb6100140044,0xb40b0b48e161e13b,0x30b3112233bb3440,0xb0b43a6f3eb3eb0b,0xdf1e2bb600440b40,0xf22df1eb0b10be22,0x4aa6b6baaeb8a7e1,0x92eeb8eb77bb5af4,0xeb832dfaceb181df,0x32df11eb222f70df,0xaceb132df6bac6b0,0x2242ebe41df8ebac,0x8112df226f21e142,0xe2081df2e128289d,0x21e1dfeb332dfeb3,0x44333e21e1ce211e,0xb3b3bbb30b40b0b4,0x3322cceb960df0ee,0xccc0bcc0b432df11,0xeb2eb8eb232df28c,0x21e11e28558532df,0x3e251513e2833825,0x6b53e21e1de25353,0x1df451df88aa856b,0x8558b008b4004a65,0x88558886b6b86b3b,0xf3b899889b32df55,0xe83388338833886b,0x83e30b30b8868863,0xbf88839b83636383,0x9963838363683836,0x9969b963b9b9b3b6,0xdf2e11e21b331b22,0xe0b2231bab891e32,0x42df112232142df0,0x42df1e2042dfe8f8,0xadd9f13e2442df22,0xdf833830b5473612,0x6f0542df264f942,0x5b4004a7b7ba00ad,0xb0b25b5bf32df1e0,0x342df221e0844820,0x1122022200642df0,0x98193e12211b331b,0xc11193160e0b1136,0xba001611995e1691,0x5b61e05b4004a7b7,0x2e0665b5b615b5b1,0xc992c1e1961e0111,0x11c2e1991c3b1e12,0xa42df1c1c196b2df,0xb001191911c6e191,0x63b061e11e02b662,0x110100112e0696,0x3b55538537b53960,0x85550df64e5752df,0xf24b30668863b1e5,0x2df733b00f00f276,0x77a7733b804b30c4,0xc6b6b3b91194224a,0x78878787d42df88f,0x3773b9972b77fc77,0x433b53367a73aa,0x3b1b7733b5740044,0x3b91191b221b1b3b,0xc30e6b33b850e6b3,0x53b5dbf0af8b2dff,0xb1c1cfc2e3b1e33b,0xe3550df3b63b63b3,0x33554e33b44a3aa2,0x3b3666372b1df767,0xb00cb4004a77a773,0xebf73b9b2df113bc,0x73b1df71e67773b7,0xdf343373b72b62b7,0xbfdb00db40044870,0x35322df373553225,0xdafd42df6ebf5535,0x363e42df662e1df3,0x68b42b646630af,0x6221c600cb8b8b60,0xb65b1df2b6662b8e,0xb550df1e646f6762,0x94004a77a7761c62,0x2df88fc6b6b3b900,0x2b77fc7537878725,0x3b5340044073b997,0xb30064004a73a333,0x1df7533535553223,0x4a76a6633b3657,0x534e6223b8b008b4,0x44263b66271df767,0xf4233b87d42df422,0xb572bcfbb224d42d,0x33b574224352df33,0x6333be42df0040]) (by decide +kernel)
def n36_d7_8 := decStates xRoots6 wBank 9 48 [0x3f0517e0002028df,0x1a0a37e800a2fe,0x51a828be0f828b70,0x17a015017a018e97,0x412f400a027c4ca0,0x1824f899825e805,0x45d806825ec985f0,0x5b85ed087b0250,0x279ee060013cd7,0x5205e8189e5b818,0x700ae4bd21a40bd0,0x40001611ba0d5c96,0x36804047e805845e,0x2023341801011fa,0x11ea0000808ed000,0x11b804047c890020,0x402023e40801011f,0x6b008bd3f008bd06,0x1e4d0117a400117a,0x168046780286023,0x233c00370119e0,0x19e0006808cf0001,0x180004678140002,0x23bc20000119e,0x80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_8 : LevelN true n36_T 7 n36_d7_8 := n36_g7 (decHints n36_P 1711 [0x3b0af33223221b32,0x13b68352dfc3f3b3,0x33b93003b9033b31,0x633b1c6223222b91,0xcb40044664662b2b,0xdf75e611122df600,0x31df766676766152,0x1e03306652df62b8,0x2f3952df8800f00f,0xf00ff60dfa52df3b,0xa73a3300f00f9900,0x6b6b3b8b008b4004,0x7672e3633375aa33,0xa73a0033b667b1df,0x6b28b008b4000443,0x20031e037544326b,0x2032000226003332,0xb21e14224a83a1e,0x322112237544320b,0x1e11e21e32e23223,0x223230e0b2234b38,0x23615e233c52df11,0x8b008b4004a73a00,0x3058b8b316b6b1,0x3a1e11e011600333,0x10b0b151114224a8,0xe34e131133115333,0xe0b1139382e12211,0x3665e1331c113130,0x51e386e31e532e51,0xe61e586e5d52dfee,0xb3a6b336b1e61e81,0x6b3b8b008b4004a3,0xc3b63b1e5335536b,0xdb5e433b36663b3f,0x4503e422443322db,0xe422030302021e02,0x51e41e3822860065,0x1e456e42e5225500,0x5523328303030201,0x450e6b54a50e6b5a,0xb6ba8b8b500058b4,0xb5562df3557355a6,0x34b4b64b554b2e54,0x3df912e91134b663,0x6164e1698e13b969,0x3b93c93b6a93df61,0xe61e01e102e60066,0x1e01100110060001,0x8b4450e6b04a54ba,0x4b353546b6b48b00,0x226005352250005,0xe6b04a4b4ba00220,0x4b46b6b41e0444b0,0x224b0004b4b3b4b7,0x22002200b42df8,0xb4451e04a53f2dfa,0xb6b6b8b8b50e6b08,0x51550005035358,0x1100662df00116,0x60665b5b06004466,0x111e0662df0611,0xf93df3b81b881101,0xb1b822281bab1b88,0xf883b83d9811188a,0x893b1e3883b8886b,0x3b5a553390e3b998,0x4500054aa550a3df,0x35858b8b500058b4,0xfa5538668863b3e5,0xc92df6bbb5bb180d,0x3df4b5ab62df526,0x265afbb080df5544,0xb62df30e6bc62df5,0x2df1b2472df231b3,0x3dfd62df3611350,0xdfc62df3212df73b,0x2df231b361df3d92,0xf1df1b223a2df257,0xa2dfe62df361e136,0x11b333212df23f31,0xdf1b281df61072df,0x72df215a1df1bf62,0x772df21b2e11df16,0x2f6272df16292f1b,0x374e3773336b6b1c,0x1324a2df233e92df,0x6172df5e32a2df31,0x872df663e1df331b,0x166372df2321ba3f,0x14abbbba116b6b13,0xb196f100144bb000,0xbbb1bb1bbbb3b773,0x11bb10ebb96f2e1b,0x211072df172df1bb,0x5425bb5180df52,0x1e25f92df3535251,0x2122261255222515,0x5af2df41e2472df3,0x53525db00db5c254,0x151525bb5080df53,0x6125353526f25222,0xf41e2572df321222,0xb00108b8b646bf2d,0xf1e626cb26000228,0x22261e21e1660a2d,0x6261222bb2226616,0x4abbbba1e2672df,0x211221e323100140,0xe2b72df31e26b322,0x2510054004a5bba1,0xb522251225bb3535,0x7ca1e2d72df31e26,0x5352510054004a7c,0xe26b522251225bb3,0xabbbba1e2e72df31,0xb1e6268b008b4004,0xbb26b62221122bbb,0xf31e2f72df6222bb,0xb31b3e63df1b982d,0x8a2df1ba82df3771,0x1bfbfb11221b31b3,0xb1292df13e1b31b3,0x2fbfb21bfb222661,0xdf1b33371e31b332,0xb2e3fb11221e3aa2,0xb1392df11b1b3331,0xfb1bfb20b0b1b661,0x33473df232223226,0x1130b20b2220b1e2,0x322472df2339a2df,0x2212232322d72df2,0x20e0df2fb212139f,0x3a73dfdc23232261,0x2df31e1231e2323e,0x2572df23312df3ca,0x12232322e72df232,0x244f2fb212185f22,0x62262b6223162261,0x266da2df63e231e1,0x72df21b6122672df,0xb61211e21232322f,0x473df4e32411df2f,0xdffb3fb3e3636373,0x4c4c1e34c3363ba2,0x2df33d62df30b30b,0x21b21b2e3082df18,0xc2e31611e6492df6,0xdf2e38cf52df3334,0x2e363639f1df3ca2,0x82df33e62dffb3fb,0x621b21b2e3282df3,0x222331611e6592df,0xdf2237e73df702df,0x2df118f1df1e2162,0xdf042df3e23e4f0b,0xdf21b22772df2240,0xf11e2fb232322482,0xdf2227721b122174,0xb2fbfb3582df872,0xb32]) (by decide +kernel)
def n36_d7_9 := decStates xRoots6 wBank 9 48 [0x1f0116e0600008cf,0x1cfe022dce6022dc,0x600008e703000046,0x2023f058022f80,0x117c0400808f806,0x477000080233892,0x38002e0119c00020,0x300008ee01800046,0x4028f2f470022e80,0x3002886b8011e47,0x7a710917a06a216e,0x6804247e83002123,0x2123740801091fa2,0x1ea2100848dd0000,0x12004247a8e40212,0x2123e45a01091f2,0x117a0d00848f9020,0x45e8b4f8123f4861,0x1fa2d3e048f93e04,0x5e900245e8108012,0x48b7028488f26848,0x50917c250917a1f0,0x4003c23c023c2f46,0x5e8068a5e807865e,0x6af4b700af4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_9 : LevelN true n36_T 7 n36_d7_9 := n36_g7 (decHints n36_P 1758 [0x611611363c611611,0x163e1362b2df63e1,0x311682df11b61161,0x111661612122e131,0x140044bbbb41116,0xb62e1bbbb1e61610,0x1bb10ebb972dfbbb,0x1e1f82df611bb1bb,0x16100140044bbbb4,0xfbbbb62e1bbbb1e6,0xb1bb1bb10ebba72d,0xbbb41e1092df611b,0xb1e616100140044b,0x11bb10ebb62e1bbb,0xdf112e62e1392df6,0xc6393df492df6602,0xe12e6262df116fb3,0xb2df592df67f1df1,0xa42df1e16fbd4f64,0xdf611272dff20df,0x1782df6c6fb6fbf2,0x2e175f1fbf20df61,0x63c4e63cfb611666,0x72df1e61166fb611,0x3ffb2e6882df6663,0x1161fb1166161fb9,0xbb0b0b1e21600441,0xb1bb10ebb892dfbb,0xba5a511992df611b,0x5af44bbf92df44b4,0x81df60ebb1e577eb,0x222080dfbb3acbb4,0xacbb0a2df6b6b115,0xf5acacd92dfe92df,0x2151525c2bb5c92d,0xb11bb2523535226f,0xfbb3bb3e2381df1b,0x221e1ae211e24e1d,0xbbb2e23a2df4a2df,0x30ebb33eb34b344b,0xcc0b0b11bb3223bb,0xdc2e2323e3aa2df3,0x312df3ba2df31e12,0x18e23a2df2840df2,0xf5e211e231b31b1e,0x1e1294f2e212e2d2,0xa2df24e32323154f,0x283f221221e31e24,0x611e2e6f2122332e,0x62e132e11e3221e1,0x23e13636be163631,0xf2e3162e168e1211,0xc36363802df39a2d,0x62df8ce52dffb34,0xd40df31a2dfd40df,0x3fb3fb3636d40df3,0xd40df35a2dfd40df,0x61cfda2df6d40df3,0xa2dffbc1f0b2dffb,0xf628af52f21b2df7,0x6fbf5f64b2df2b2d,0x2f3e317af613b2df,0xa2df3332a2df1e3a,0xb33fb22d6ffb2e36,0xfb38336336116fbf,0x52521e51e21e5833,0xe21e53e21e53e21e,0xb2e25b2df3221e1d,0x4a3cf2dfa6b336,0xb36b533b38b008b4,0xfcfc69b2df6e36b6,0x2df3fc36665e1df3,0xbbe30b3330b3338b,0xb2df1e39bce30b30,0x63b9b9b3b1e69e38,0xc91e11e9116669b6,0x1e1691c191e13b91,0x1e01e60016165e19,0x110060001e6061e1,0x93df78a8800111e0,0x18844822284aa88e,0x887886b6b8cb9811,0xdf7889987971e878,0xff2df4503df7a3a3,0xb0470574d55677cb,0xb07400444a3df552,0x85a3df3b81b8857d,0xab1b822281bab1b8,0x80e6b883d9811188,0x8886bf886b6b883b,0x3b998893b1e3883b,0xe56a3df75553390e,0x557d52df35852b64,0x8663388675535565,0x3df3b1e533ab2df3,0x551f1df2b557a,0x85158b65302df2b5,0x668863b1e5355535,0xa778a3df73ba7738,0x3bcb4470003b4a,0xb32df113bcbcb2b0,0x1e63b1e7bb2df73b,0xb1e573b62bab1df7,0x5547586f7554d3,0x55358225a02df650,0x5538668863b1e535,0x4455aa3dfdf2df54,0x25dbdb50005db775,0x2df1e53585753582,0xf2b64663866886bb,0xb600068b4466ba3d,0x226cbcb6000668b8,0x69676996662b7e69,0xa881b3df78a88696,0x980008844800084a,0x8878887886b6b8cb,0x470574d88998855,0x54aa554d75a2e52b,0x5cb6500055445000,0x88673e5355535822,0x6f7554d3b1e53866,0xb02df65000554758,0x63b1e53555358225,0x5cb074047c386688,0x54aa50e7c5a1e,0x8225cb6500055445,0x76a6638881e53535,0x8b44600064aa666c,0x3e692268b8b60006,0x3c604fe369996755,0xf5e367e3932df2e3,0x61e3db2df6e3ab2d,0x43e69af7eb2df71e,0x4460006444666c66,0xe69116cbcb600066,0x966696766cb2df74,0x54d4d55a75755699,0x57a3df655402df75,0x2df358585c02df65,0x668863b3e5355575,0xe8000888031df838,0x552e8fb2df3300f3,0x54aa55ca3df75a,0x58b8b500058b4450,0x555350e6b5586b6b,0x86688671e5358577,0xb30b07fe31c2df3,0xf1e34c2df3e377e3,0x2c2df71e69e31c2d,0x556663c2df66a2f7,0x44500054a554d75a,0x6b6b58b8b500058b,0x5561e57535aaa558,0x38663388671e53,0xb008b4451e04a57a,0x57344526b6b28,0x2002260055322005,0x8b4451e04a57a002,0xb8b516b6b58b51e0,0x1160055350005038,0x4660011005c2df00,0x1e605b5b1106004,0x110100111e05c2df]) (by decide +kernel)
def n36_d7_10 := decStates xRoots6 wBank 9 48 [0x1f00b00bd002889f,0x317a001017e00101,0x4bf928ff2a1fc034,0x5fcac7f2f8fe2c2f,0x4585cad87f164b0,0x7000b0bf000b09f0,0x39cbd5d8fe005d93,0x3fe217e5a7397e01,0x795e001f91e9d1fc,0x7c51fc6adf2fc003,0x1a97a911fc009127,0x42352fc86352f402,0x71f400e627f8c3f8,0x408712e402642f78,0x5e92c025e834e25c,0x4bd96804bd2a004,0x60097b200097ade0,0x32013f63e012f63,0x36804bd0c804bd06,0x7a012f4187d009fa,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_10 : LevelN true n36_T 7 n36_d7_10 := n36_g7 (decHints n36_P 1654 [0xa6f2e33b3df1b333,0x3822361131b222e3,0xb3aba6f0b0b30b33,0xfc3774e366c2df3a,0xb008b4004a37a1e3,0xb6b36b533b6b6b38,0xc366673fc7673336,0xdf27f4b3df1e1b3f,0x6fa6f692dfa6f862,0x1161b221b1b331ba,0x6f0b337b2df82236,0xc2dfababa6f0b0ba,0x2dfa6faba6f0eab7,0xf43f5b3df77b9f9c,0x2280b3320577792d,0xb57cbac2df8c2df8,0xdf3b8a8833886b56,0xb008b4004aa882b3,0x893b333b886b6b58,0x2112200b00b88998,0xb005b4004a7b7ba9,0xcb29222b332b2cb5,0x23e022cc2df2b2e2,0x4a7b7ba852df92,0x33b20b0b25b005b4,0xe22df4bb1e2003b3,0x2dfdc2dfd02df10b,0xb7ba911140b40bec,0x2df5b005b4004a7,0xdf110ebb3b333b1d,0x40b40b11fc2df0d2,0x5b5b005ba7b7ba11,0xb633610b0bbb5b00,0x1bb10ebb1d2dfbbb,0xdf3b6db0403111bb,0xba7b7ba6645452d2,0x4d2df5b5b600065,0x644690b0b95b5b60,0x9667669663d2df76,0x892df63edb4e4699,0xdb3e41e6f22df911,0xdfe02df11dc2df3e,0x1df8e4f02df662d2,0xdf6d2df5edb1e4cb,0x2df164e1e0f615d2,0x2112211b331b1199,0xdf3b29f683df3b12,0xb0b10bfc2df1ec2,0xb61696e15d2df191,0xd2df3b7bfb83df3,0xdb06d2df3b333b0b,0x11a92df163b91e16,0x63892e12211b331b,0x10b0b10b3c17d2df,0xb7ba66111e01695e,0xb0b15b005b4004a7,0x11001100655610,0x4ab61df9a110090,0x6b6b8b8b6b6b8b40,0x1001190069333b8b,0x836033b4331df941,0xbab74b4b791424,0x4a7b7bafbf22200b,0x4b557275b005b400,0x229d2df72e272722,0xb1b881b20b24b0b8,0xad2df891181b1e21,0x1b1b4b4b1b412df8,0x7ab4bab4b1191b22,0x11bab1b22ab1b1b3,0xf21b212181b81b81,0xcd2df192ab1bed2d,0x2df220b0b1af0df9,0x434c42df87876fbd,0x44774b33734bab43,0x1b74fd2df481b81b,0x219192bdd2df21b2,0x4b04b83952df082,0xb4ba4b805054b4b9,0x4b0b0b4b4aa4b0e7,0x3b40b0b45b005b44,0x3b1e22e4b92e4b00,0xb22b92df2a62df3b,0xb38ab1e11e21b331,0xb20b9d2df28d2df1,0xe029b9b19b3e20b0,0x4a7b7ba3b3b221,0x53b20b0b25b005b4,0xe04b4b001e2004b5,0xaa52dffb2df225c1,0xb445c6b6b04a4b4b,0xb333b46b6b48b008,0x222000224b004b4,0xc2df225c1e04b4b0,0x6b04a4b4bab52df0,0xb46b6b41e0445c6b,0x22200022004b74b3,0xdf84b4b03039b00f,0xa7b7ba0e4beb21e2,0xb0b45b005b40b0b4,0x4b0b0b4b0b3b4b40,0x1e21b331b231e24e,0x9d2df271b88ab1e1,0x232b173e20b0b20b,0xa1e53e49e51e41e5,0x382e31e69e41e5aa,0x8e2df4b80e4beb1e,0xb4a6b6b4b6ba1e4b,0xa6b6ba8b008b46b6,0x4b581df93e4b333b,0x4b9e2df4bae2df4b,0xdf8783e21e14e40e,0x1e21e425e4244d42,0xcb11e43e21e1ae21,0x2b9791e2cb2e21e1,0x1e13e24e424425e4,0x3df5861df4bbe217,0xb6ba4b0f2df4b590,0xdf2b2e4b6b4ba6b4,0xb4be33df70e4bf81,0x6ba8b008b46b6b44,0x57d50e4b2b74ba6b,0x11cb0cb0a8ba8bcb,0x1e17d0cb2e050500,0xb50dbdb07b2b33cb,0x6b6b1aacb000a7b7,0x1f2df002b332b1,0x900909095959911,0xa7b007b2bcb1192e,0x2b8baa8baa96b6b0,0x1110002f2df00933,0xba55eb86ba6baeb8,0xf82eeb558ebaebae,0xb4004ae1dfeb3c1d,0x8eb98333b558b008,0x8ebeb86ba6baeb88,0x7bbe1dfeb82eeb,0x33b5aaeb8b008b7b,0x333a3a33a88eb983,0x1df767557a3a3535,0x3b8b008b4004734c,0x3333b36665536b6b,0x1df76733372e3a3a,0x8b008b7b007b335c,0x33b665aa336b6b3b,0x1df85a032dfbbabb,0xf4403df6b7c1df09,0x4f2dfbafacbb480d,0xbb480dfa6ba6b8bb,0x85abbabba822dfac,0xac0ebb191df92ebb,0x2df4bbd93df8c1df,0xf8b008b44bb0007f,0xb8f2df3b333bebba,0xf2dfac521dfac0eb,0xba6b55acac5f2df6,0xebb1e5bbaf2dfa6,0xf7bbb3acbb291df6,0x8b7b7b5000180d,0xdf3b333bebaabb8b,0x3df777aacacbbbf2,0xf31a3df391df3a3a,0x80dfcb003df4503d,0xdfa75a7a5333b733,0x3a4d3b7a3b1e7380,0x9c1df7faf6776335,0x30003b4732a3df37,0xb8b8b2b0003b8b44,0x72b73b751df6b6b3,0x73b2b1e]) (by decide +kernel)
def n36_d7_11 := decStates xRoots6 wBank 9 48 [0x2e06004fd12804bd,0x30026ef2018013f4,0x13e4000c009fa000,0x4bd61804bd068300,0x97a300097ae800,0x1c012f49c012768e,0x1800026ed20025e9,0x13740600009fa0,0x1ba2100004dd2100,0x5ed24025e8ac0001,0x4bd02804ad02804,0x20097a030097a880,0x472012d4c0012748,0x12004f500090026a,0x27a818000135400,0x972060096a06000,0x6012e470012e6940,0x4b9020c0027c8d,0x13e40004009b22d,0x722102004f900010,0x201002788ac08013,0xd009b21f009722,0x4b900034027c80,0x13e42000009b34b,0x8004b908000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_11 : LevelN true n36_T 7 n36_d7_11 := n36_g7 (decHints n36_P 2113 [0xf2dfa5a5753a3df5,0x3df2b762e53b1e7d,0xac1df887eaf6778a,0x7b7b50003b7b7337,0xb3b8b8b2b0003b8b,0xb72b7aa7451df6b6,0xa08b5db6a6cb673,0x67dcbcb4370df8ba,0x1b84370df8b0cb60,0x3dfab1babbc1e1b8,0x92dfacc62df25f6b,0xdf9abab91e8acacd,0x1bacababda3df691,0xf3b911981b8222bc,0xac4f2df3b09fe03d,0xfac6b6bac6b5f2df,0x3dfab703dfab603d,0x55f7b3df777b7f10,0xb3df791df77e92df,0x3df3b32abea3dfa0,0x6b6f2df3bbc0df41,0x3df4803df3b773b,0xbc7fcb4446447cb2,0xf0a2df0ecb370dfc,0x647d64446477132d,0x3f08b8bcb464bf46,0xdbdb370dfcb8b00f,0x51df228f2df6660,0xf7756fcb442b662b,0x5a03df54b02b603d,0x224b04ba4ba04b4b,0x8b1e06b46b44b4b,0x430220046b6b48b0,0x322607a3a0555343,0x6b28b008b2e04047,0xb7454570221e026b,0x47722705a7a033,0xb2b1e08b032e0340,0x90221e026b6b28b8,0x19a2ba9006999595,0x6b8b6b8b0404001,0xdf511008b6b6b8b0,0xe0af1df2e02b5ef2,0xdf3e050151535351,0x4fe03e13b332b550,0x353538b38b303e10,0xb332b112ba3a6005,0xe08b08b2e0404002,0xb5601e10016b6b12,0x16a2ba6003668b58,0x8b04640004001,0x16b6b10300038b,0x23df961df6b3df11,0x62df3b83b8bf1df1,0x3b3b0d0d1a2df0de,0x13df681df513df88,0xe2df1b0d0d6a1df1,0xf5d1df1be03dfabb,0xcfa23df7d1df8d1d,0x33df21b47ff23df2,0x9813df92abfd1b20,0x80d71f1919a4fc8f,0x76bb03dfc03df0d8,0xb2a2df3b3b6b0d6b,0x7f633df9d1df73b3,0xf6b7562fb13df727,0xfabda3df6b876b71,0x2df3b113dfab223d,0xab3b8e03df898ff6,0x8fab3b1babab1b1e,0xb1b3b1bab1c3bab9,0xb28ab1b23b21baba,0x7713d3b913b193b3,0x3df776b76bab1b1b,0xd2e73373b3355732,0xde1df771b7ab71b0,0x621b21b7133df72b,0x3319192b2b6913df,0x76b76bb03df70d88,0xdf7423df7ea3df6b,0x77333b878333b213,0x472b7798f73baa7a,0x92b3b21b21b4743b,0x6b76bab4b4b33191,0x5588556b56b58887,0x8b040499887a8a97,0x6b3836b6b85508b0,0xd6b7523df7773838,0x88922df30d33b6b0,0xfba1df7a7a7a7733,0x2b77f7f0d3e7da1d,0x1e704740233df047,0x33992b62b608b08b,0xdf70d6b5836b6b0d,0x7377377377373b03,0x3df36363773623df,0x33ab2df3612df3f0,0xa1df3e7677761e37,0x776772b76773737c,0xb62b67331e7333df,0x33b03df767332b62,0xf57723df7fa3df77,0x77333b7333b5313d,0xaf98f7773b7a7a7a,0x3b0472b71bab71b3,0xb03b08b1b1b04740,0x6bab332b2b08b2b8,0xdf7373ab6ba1ba6b,0xcbf823dfa61df7b3,0x3b83b83b3b0d30d3,0xd0d781df613df33,0x1dfa413dface2dfa,0x13dfbd1dfad1df6d,0x121dfb23df6e1df2,0x8b0413f40733df04,0x36b7f03df79908b0,0x6b5836b6b0e0d36b,0x3df57923df70b3df,0xb798f2e73b73b541,0xb07b72b71bab71b3,0xb08b1b1b07b77b03,0x7aba3a708b2b8b03,0x75756ba1ba6b6bab,0x53515152b2e072e0,0xe073373e173e0503,0xf53e102fe0a33df1,0xdf1df2e02b5ff2d,0xf3e050353515151e,0xfe02b332b3e1a91d,0x2e11babab1b3e104,0xb33f513df3b1e1ab,0xab11ab2e1072df13,0xe1abde1ab1bab1b1,0xf3b71173e1211df6,0xb1172df3ba1f613d,0xb117a7a17173b773,0x1047401041171b71,0x171e10cb2b10102e,0x61df103df2c1773e,0x3df3bef1df2e12c4,0x6e1272df13b82f81,0xdf9e13b2c3b2c16c,0x149f1e1ed1df1cd1,0xbf9f3e13d1181f9e,0x372df3bb1fb13df3,0x13b3bf0f913df3b1,0xdf13b1e13b2b3b2b,0x101013b2c3b2cfd1,0xb12b12b3e10d1f3b,0xdf2b2e181f2b2e18,0x2df2e02b561df203,0x3b2b2b3b1e01e100,0xdd1df3e03e106c0,0xe100fe01e2b0e1df,0xe040040075753e03,0xe273e05035351e21,0xdf53e204fe073373,0xb40db4dbdbcb5303,0xbdb05035353e21ed,0xb2b33cb3e20edb0d,0xdf53e25edb5e03ed,0x21e0400400bb5403,0x881df3e05035351e,0xfe07e1dfbb3bb3e2,0x3df220745453e204,0x354023df4e42dfc1,0xdfd13df22981df00,0xbc21df1e0db038e1,0x52200033e01e2dbd,0x1e040040075503df,0x81df3e05035351e2,0x3e204fe073373e2a,0xdf81e125c2ab8bc8,0x2572df2712df8123,0x1df2e1283e23a2df,0x7a1dfab223dfabb8,0x1e14e29bf2e217e2,0xf525c250f2e2163f,0x24a2df235bf5823d,0xdf1230af8323df82,0xb2258f4923df4c81,0x2129e1dfab423dfa,0xdb3e20d5fc5f2020,0x231e10db17fdb010,0x32df37337250f33e,0xd1df767553335352,0x6ee1df3743434732,0xdb3604043c13df6,0xf3523df3323df0db,0x344435523232623d,0x44434353533332df,0xd13df663431e478f,0xf0db0db050023df3,0x6e4232723df3423d,0xebf77bb2df3e11e0,0xe01e412e4db44044,0xcb01e43e1de0db2,0x61e1cb00db00cb2e,0x104e412e40ce41e,0x17e07000cb000100,0xe13d1ab9603df93e,0x9a23df9012df2e21,0x3d2e11e2672df21c,0x214e21cab1cab292,0xb3e219f7e213d1e1,0xc6b23df62b212b22,0xb4262b11c92b9261,0x212bab2bab222b42,0xe12208b2b8b0108b,0x20cb2b2020213d72,0x370df622b63e261e,0xe20cb0db01edbcb6,0x600edb0dbdb1e63,0xdb0dbdb2b66cb3e2,0x25e00edb0dbdb02e,0xab661df703dfab3e,0x23b05ff23df3b1e1,0x2e1442df6e2772df,0x9b4e23bab3bab66f,0x60f216e2102f1e12,0x3f633df3b2e2ab22,0xb542df22872df3bd,0x3b73b13bed133df3,0x3bab3bab23b223b7,0x72e12012f3b10101,0xf72e260f72e24272,0x1e21e07761df803d,0xe03b773b642df2e0,0x1e7088f03e2caf2,0x3e03e200fe]) (by decide +kernel)
def n36_d7_12 := decStates xRoots6 wBank 9 48 [0x6806804f10f804b1,0x6586432f4007e274,0x4e834865c810865,0x1507d1c4b8b9004a,0x390024cbd0024c9d,0x17a2d3e17204499,0x402f40040274604,0xe04e938e04e80,0x39301c09d001c0bd,0x697a002693a38381,0x2462b40a462f4004,0xc04c5eba04c5e81,0x2d27098bd270989d,0x316a601313a05131,0x2262e470262e4722,0x366e800364e8b,0x1b2f406000d9fa03,0x984e80c365e800,0x5000cc9d00130bd0,0x40c00199aa001997,0x30ccb503000667a,0x5193a005f13a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_12 : LevelN true n36_T 7 n36_d7_12 := n36_g7 (decHints n36_P 1776 [0x11972dfcb00cb1e4,0x4152df77cb2df1bf,0x44d1df2e4891df4e,0x933df070cb01011e,0x7676121f71833df,0x5c2df01e61e12b2e,0x73e076673e1062e0,0xe1040048e0fe1df0,0xabab1b0e8b1e0103,0x3b9b9b3b1e11e21b,0xe11e26b2e2b72df2,0xe2abbe2ab1bab1b1,0xb4b0272e219b1e12,0xba4ba004b8d33df4,0x5e06b46b44b4b224,0x1e04e4220046b6b4,0x402e4252df8783e2,0xe43e204fe01e426e,0xb9791e2cb6e0cb01,0xe0204e422e408e42,0x1babab1b3e26e075,0xf23b9b9b3b1e11e2,0xb1e11e26b2e2c72d,0x12e2abbe2ab1bab1,0x43df5272e219b1e,0x53e21e0400400cb5,0x3e2d80df3e050353,0xd53e204fe02b33cb,0xd2e0102df2e0cb57,0xe07b035351151157,0x43df3e17d2e07b51,0x243df1e0991df331,0x182e21e33e102fe0,0x1e26b2e23283831e,0xe100fe231b31b1e1,0x23353532232e2191,0x41e3225a5a26b1e3,0xe1066101011e2040,0xe21e04e42333e231,0x1e426e402e41e53,0x75343df53e202fe,0x35351e21e040040,0x73373e2371df3e05,0x3b745453e204fe0,0x4000477227ca7ca0,0x1e2cb02b3e030003,0x11e21b8ab1b221e0,0x72df23b8443df81e,0xab1b1e11e26b2e2e,0xf1e12e2abbe2ab1b,0xb5543df5272e21f4,0x27a7a26b3b878233,0x20474020471b71b2,0x31e10cb2b101011e,0x5e55e01e52733e2,0xe102fe01e512e57e,0xbe13183835e11e33,0x33e1904fe131b31b,0x5a5a111e31335351,0x10102e104041e311,0x1e51333e131e1066,0xe05e5157e06e56e0,0x12e55e01e53e104f,0x2fe05e5157e01e5,0x1e11e21b9ab1b3e1,0x2f72df23b9743df9,0xab1bab2e11e26b2e,0x213d1e100fe2ab1b,0x9263b6843df6272e,0xb227a7a7126b3b97,0x108b1e2040471b71,0x63e261e108b2b8b0,0x2df31d33b31dbb27,0x4743337b337788c2,0x92b62b62b62b62e7,0x71d4b383ab71d339,0x73737377373943df,0x2df3b43df3636373,0x63e73733db2df391,0xe767767337333677,0x7332b62b62b67332,0x534347733943df76,0x1222424258a3a225,0x4522112220b0b21e,0x224238a8a223b745,0x2912b2e123222342,0x5858522112220b0b,0xe151535351515151,0x53508fe155583388,0x338558a3a1135353,0x15510b0bae124248,0xc36363737383831e,0x8787738338368f34,0x737b337b87769867,0x2b67332e76776833,0x88334c76933962b6,0x1581511515158585,0x83385557e1353515,0x852e1c43df706fe1,0x3515151515151585,0x8fe183385557e135,0x53e215151e285850,0x83382521e13e2353,0x1e285853e21e1de2,0xe13e235351e21515,0xe21e1de283382521,0x81b8ab1b1b8ab1b3,0xb282df83b81d8989,0xab0e1bab1b81d4b4,0x1b81bab1b91bab1b,0x1bab1b1d4b1b4bab,0xb1b4b1bab1bab1b9,0x93be1f9553df1c94,0xdf3b83b877794b4b,0x3b1d1d5a2df1d382,0x1d1dd61dfbe2df3b,0x41df1bf43df1b888,0xf935fb4f9453df90,0xd881d22f5cf9053d,0x4b74bd43dfe43df1,0xb3b6a2df3b3b1d1d,0x22f37307f653df33,0x78333b31d34b873b,0x1b71b373a7a773b8,0x3b2b671b71b74748,0xb9792bcb2b6753df,0x1d34b73730e4b332,0x2df3b83b83b3b1d3,0xf47b3331de61dfce,0xf6353df6dcf4253d,0x34b7153df799a21d,0xb4b3831d3b0e1d33,0xb1e1ab2e21babab1,0x82df23b53fa53df3,0x1bab2e11e26b2e24,0x2f1e100fe2ab1bab,0xb53df3b72272e21e,0xb773b2582df3b15f,0xb71b227a7a7126b3,0x2b101011e2040471,0xb1b2773e271e10cb,0x3b9e53df95e11b9a,0xbab1babce1682df1,0x73e1a30df04fe191,0xb979163b6f53df61,0x1b71b116a7a71113,0xcb2b10102e104049,0xc6c2c1763e161e10,0xdf063df3b1e12c6,0xb2cbe1782df13b1c,0xf2fbe16c4e13b2c3,0x63df3b2e1a30df11,0xdf3b1882df3b73f2,0x2b3b2b113b61f163,0x13b2c3b2c13b113b,0xe1cb12b12b1e1010,0xb6c6c2b2e1f2f2b2,0x2b2b3b1e01e11e02,0x1e2b06c03e13e03b,0xb3ab2e33e03e1de0,0x34b333b31d363631,0xb31bab31b3ab1b83,0x31b3ab1b31b31b31,0xb1bab1b61bab1b1d,0x63df1c64b1b4b1ba,0xe24e3964b63b3c65,0x23b3663df31e1ab2,0xb31b1e11e26b2e23,0x2e213c1e100fe231,0x23]) (by decide +kernel)
def n36_d7_13 := decStates xRoots6 wBank 9 48 [0x1b002fc9d0228cb9,0x17600401364e401,0x14c23cc08026c008,0x178bf01800bc6f80,0x7f980fe382d17603,0x79487f24948bfe48,0xbf000e8af000e88,0x650fe005d13e211d,0x423027c4204181bf,0x11fc08892fdc23f8,0x4004927f96492fd1,0x10df01800086f,0xa042bc0a042fc42,0x417d243f80c085f8,0x5348fe70bfcd17f9,0xd2fc0600069be00,0x11f241ff9e2f80c,0x7780c0a0033c0a0,0x17ea10013e030280,0x2fcb20027d4200,0x2f0004f964]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_13 : LevelN true n36_T 7 n36_d7_13 := n36_g7 (decHints n36_P 1349 [0x2e41e33e21e04e4,0x33e202fe01e426e4,0x313b3763df35e11e,0x3c04fe131b31bbe1,0xe05e55e01e5133e1,0x3e104fe01e512e57,0xbbe13183835e11e3,0x133e1906fe131b31,0x15454111e3133535,0x102e10404111e31,0xe51333e131e10661,0x5e5157e06e56e01,0x15e2321e73e104fe,0x1e19e23b9b9b3b1e,0x276e20b20b7e21e7,0xbe2df7a2df12b1e1,0xb8f1b863df26d1b8,0x3df06d43ce2df4b7,0x53532235354b7496,0xdbdb61e0db032200,0xbb93df22031e01e2,0x4ba4b4b774b09b04,0xb44b4b7b4b7ba7ba,0x5b005b0e4b2b0b40,0x55040b0b4b0b44b,0x113045b45b4b4b,0x34db0db4117ba7ba,0x15b5b60005b032e0,0x2df4bb114e010b0b,0xfcc0ba60dfbb3443,0xfcc40b40bc63df14,0xba7babbabbbbd22d,0x404ccbb7ba60df7,0x2eb14f5b005bbbbb,0x63dffbcc3cfcc255,0xb2e21b881bfbcce,0xf8073df81e120b22,0x81b81b1e19e2b12d,0x5f1e1236e287f9e2,0xf8bcf373df0b0b1e,0x81b1e2352df8173d,0x201e2059f02081b,0x10a9f0102331e203,0x42bb39b8bb57221e,0xabab2273df173df2,0xfcca82df3b3b1e1b,0xab1bababcccc8a2d,0x21b9bab89b31b3ab,0xf23826116ab9b21b,0xbcc0be63dfccb63d,0xb40b779b9bcc0b0,0xb37ba7babbabbbb4,0xb005bbb304043bb7,0x3cc0550eb0b0bbb5,0xdf0063037c13df33,0x6002e37373355573,0xf0039bacf9b6669b,0x452233673df3773d,0x227ba7ba22332245,0x15b232e20340204,0xb2020b0b25b5b600,0x22873df3211020e0,0x5db0554057e13df4,0x55f13df755545455,0x60540504587ba7ba,0x6000973df5b33886,0x38044080b0b85b5b,0xbabab5b06346cbcb,0x3aa2dfcc33b3b1e1,0x31b3abab1bababcc,0xab9b2321b9bab89b,0xfccc63df28826116,0x9bcc0b0bcc0be63d,0xdf123dfca2df339b,0xf97f9b2ab8ab8443,0x73df921b2ab8073d,0x2ab8ab37323df32a,0x232ab8173dfb5f9b,0xdf532df322a73df6,0x1df704377c437523,0xf88273df04b0bb93,0xe3a73df23773df04,0xdf72e3222df37373,0x633372e377333623,0x63df1e633631df76,0x3dffb1e0df883dff,0x3df362e3673df357,0xc43543df823df3a7,0x39b04048373df047,0xba03df3b3b4b4b23,0xb9b7ba7ba643dfa9,0xf5b005b04049bcc7,0xeb0b0bcc0bbbd63d,0x835e11e3cc9b0550,0x4fe13838be13183,0x86865e01e6133e19,0xde03e168687e01e1,0x5e55e01e53e12e09,0x102fe01e512e57e0,0x610b110b6e11e63e,0xe1602fe11e6be11e,0x3dfa23dfda2df132,0xbf9b1992ab9ab874,0xfb23df22b22b22b8,0xcb905b04643843d,0xe55e01e52639b0cb,0xfe03e21e57e01e21,0x66632df6cb63e202,0xb7b67ba7bacba6cb,0xf6605b05b04db46c,0xb055016f0b0bd73d,0x636373a73df2e369,0xb34c0b3fb334c33,0x50df373b03df7fb,0x73943df737373636,0x73df7672b6050df3,0x6608f7f73df7fb7e,0x6fb3c3c66393df3c,0x4c3fb3fb1e33c63c,0x61dfc03df0efb34c,0x43df7f61dfa43dfc,0xdf071df373d43dfe,0x6241df7083df7050,0x3df645ff8f6293df,0xfb30b4e3b21df618,0xb36793df37fbfb3,0xdf13838381833fb3,0x1383811838311ea2,0x2e12124e131b31b1,0xb10b1e131992e199,0xdf0b110b31066130,0xf31b82dfd12df983,0x3df1abc32df3683d,0x31b31b111b1b11c2,0x11430df1112124e1,0xb1e1729430df112,0xb110b7462b11c0b1,0x8322fa2df2333820,0x113e231b31b1e283,0xb20b1e231e1991]) (by decide +kernel)
def n36_d7_14 := decStates xRoots6 wBank 9 48 [0x3f140009f5e000bf,0x17ea40013e28001,0x6f840060037d480,0x40c03001be270180,0x1800df3d00c006f,0x6f9a0060037cce,0x6814bf978be21080,0x63d0295e030295e3,0x3f9647f508fea117,0x197ea41fc503faf0,0x4032fc4e032fc200,0x1dfa03f9e8065f81,0x2ee01dc00e025fa2,0x125c001f2dc001f2,0x4014e25ca23b800a,0x331dc003925e9c3b,0x5c012925cc02e25e,0x43b9801a4b800fe4,0xd70300c006bf4,0x531ec0c032dc4206,0x71d42ef]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_14 : LevelN true n36_T 7 n36_d7_14 := n36_g7 (decHints n36_P 1304 [0xa83df0b220b30613,0x3250dfc82dfe12df,0xababd23dfabab232,0x1b31b250dfab1b1b,0x321b250dfab1b1b3,0x593df16a7f493df2,0xbab1b1b771965f61,0xfe23df0b3730bab0,0x30b730b4612b893d,0x38ab82821e3880b3,0xb8831b3abab1b883,0x996693df621b20e1,0xf370b30b81e31616,0x2df0b330b346a93d,0xbabf23df842df80b,0x3df84f2ab8a53df9,0x2df1b2df1b2282e7,0x71dff43df033df84,0x1df2863df8c53df1,0x383df2083df97f01,0xf91c1c82b2df91b8,0x1813c6191998e53d,0xf9053df1c3b2df61,0xf1183df61998363d,0xf37c52df8366483d,0x8334b2282368663d,0x1396168763df371c,0xb9bab37133df9118,0xe323282e73df2b2a,0x38be131838386e11,0x907fe1c43df18138,0x6d76d7233df135e1,0xdf8383248cf70737,0x1e3fb3fb1e387f73,0x3df33b43df3f03df,0x1df7883df72e3715,0x4c34c34c3332e634,0xdf742df3883df3e3,0x6d777333df777eb2,0x728f77736d373777,0xdf7772b2b62b628f,0x33734c7783df7f73,0x3833e13186e11e38,0xe1904fe13838de18,0xe12e35b35b111335,0x404111e37ba7ba1,0x2e105b65b105b1e1,0x10010b0b2e10b10b,0xd32df5b83df50b10,0x1e1433df17452df7,0x5b1e11b1b7ba7ba,0x5b2b5b105b1105b,0x40b0b1110b10b111,0x3343422323320b41,0x2204047ba7ba1e23,0x220b20b21105b05b,0xf705050b0200b0b2,0xdf777533df77552d,0xdf71b1b7ba7ba250,0xdf05b1b1b0404250,0xb30b305b2b5b0993,0xb41b40b0bab7ab0,0xa7a38373330301e3,0x1b0404337b37ba7b,0x80b30b33605b05b3,0x42df30b4340b0b83,0x73b53df9b7633df9,0x3df942df82400370,0x53df850df253df73,0x483883df0963df3d,0x3f53df62b91c3382,0x1c3815b003690606,0x69063463df6353df,0x334b34b1e3815b63,0x37ba7ba4ba34b34b,0x3405b05b0b40b47b,0xb0b4b34b30b40b4,0xe51e25e01e50b333,0x202fe01e53e27e01,0x1e11e22c6c6c2c3e,0xe2e82df23b9b9b3b,0xfe23b2c3b2c1e17,0x6c2b29b2e2191e10,0x2b2b3b1e25e02b6c,0x2fe01e2b3e27e03b,0xdf95e11b991b3e20,0x1f82df1022df9e83,0x91b8e1833df1ab2e,0x3e1111df08fe191b,0x16122df6f83df617,0x1933df17652df979,0x1191b91b1164641e,0xcb2b10104e10404,0x5e11e91763e161e1,0xbde1192df13b99b9,0x9b3e1906fe193b93,0x9e01e61e15e01e61,0xe33e104fe01e63e1,0x838be13183835e11,0x1e5133e1904fe13,0xfe05e5157e05e55e,0x183835e11e33e102,0xe1904fe13838be13,0x1e512e55e01e5133,0x3e102fe05e5157e0,0x1e512e5052e01e5,0xb3e104fe05e5157e,0x9b9b3b5e11babab1,0xbab1bde1292df13b,0x1b173e1904fe1ab1,0xb9b9b3b5e11babab,0x1bab1bde1392df13,0x1e6173e1904fe1ab,0xdf0701e61e12b6e0,0x11e01e63e18e0a33,0x61e15e01e63e1de0,0x2fe01e63e19e01e,0x592df3b99b3b93e1,0x3b34f34f4b2df34f,0x34f9b813df1c1c3b,0xc9553df453df2c9b,0x12c9b063df6c9b92,0xdf34f2e934f9b12c,0x134f13c1393df293,0x13df3b3b1e69111c,0xc9b163df9b34f9b9,0x6c9b92c9563df3c2,0x3c34f992e612c12c,0x911c13c13c1393df,0xc1c3b3b34f634f61,0x9bb13df3b99b3b91,0x53df653df2b9b34f,0x9b263df6c9b62b67,0x13c793df3c02b02b,0x19b6001c34f9b616,0xe25e01e599b16961,0xfe01e53e27e01e51,0x53532235353e202,0x2dbdb61e0db03220,0x22031e01e]) (by decide +kernel)
def n36_d7_15 := decStates xRoots6 wBank 9 14 [0x704d938704df547b,0xe09b000e0bb000,0xbba78f600a79366,0x16966001693604eb,0x7ae502177341ec72,0x2b0617a251]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l7_15 : LevelN true n36_T 7 n36_d7_15 := n36_g7 (decHints n36_P 415 [0x27e01e51e25e01e5,0x1e53e202fe01e53e,0xe512e57e016e55e0,0x11e21e33e102fe01,0xe25b2df23283831e,0x1e102fe238381e18,0x223233535232e219,0x21e3225353221e3,0xdb6db010db3e202,0x6e01e52333e231e1,0x5e5157e01e513e5,0x1e11e21e33e104fe,0x38381e17e2328383,0x5232e2191e100fe2,0xe27e01e51e25e01e,0x21e43e202fe01e53,0x22dbdb442404442,0x831e11e21e32232e,0xe238381e17e23283,0x1e5232e2191e100f,0xe05e5157e05e55e0,0x53e27e01e53e102f,0x2fe01e53e27e01e,0x44242232355443e2,0x22020244dbdb2e24,0xa3df5753a3df5332,0x565202df75aa3df4,0x37576a3df3585856,0xb5554d4d7b7752df,0x41df63b9a3df1c67,0xf551df88c93df3b4,0x3df2b63b333b651d,0x31df8876221df7ba,0xf3b633696867337b,0x4434aa811f335a3d,0x353533733832df34,0xa3df38fd93df4434,0xd33a3df332a3df31,0xf3ea3df362e46354,0xaa3fa3d]) (by decide +kernel)
def n36_d7 : List (List Nat) := ((((n36_d7_0 ++ n36_d7_1) ++ (n36_d7_2 ++ n36_d7_3)) ++ ((n36_d7_4 ++ n36_d7_5) ++ (n36_d7_6 ++ n36_d7_7))) ++ (((n36_d7_8 ++ n36_d7_9) ++ (n36_d7_10 ++ n36_d7_11)) ++ ((n36_d7_12 ++ n36_d7_13) ++ (n36_d7_14 ++ n36_d7_15))))
theorem n36_l7 : LevelN true n36_T 7 n36_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n36_l7_0 n36_l7_1) (LevelN_append n36_l7_2 n36_l7_3)) (LevelN_append (LevelN_append n36_l7_4 n36_l7_5) (LevelN_append n36_l7_6 n36_l7_7))) (LevelN_append (LevelN_append (LevelN_append n36_l7_8 n36_l7_9) (LevelN_append n36_l7_10 n36_l7_11)) (LevelN_append (LevelN_append n36_l7_12 n36_l7_13) (LevelN_append n36_l7_14 n36_l7_15))))
def n36_x7 := toC16 n36_d7
set_option maxHeartbeats 0 in
theorem n36_len7 : 734 = n36_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n36_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 734) (nx := n36_x7) hs n36_cfg n36_l7 n36_len7 rfl
def n36_d8_0 := decStates xRoots6 wBank 9 48 [0x1f0d0f8bf03a28bf,0x717a011f17a0a1f1,0x3e27c083e2fc4c3,0xdc4f81cdc5f80,0x1f024c8bf021b8bb,0x713e1d0713e2a071,0x60e27ccc0e27ca60,0x13c1c4f8281c4f83,0x1f1e0389f090389f,0x717a010713ac0071,0x60e27cb40e27c020,0x101c4fd401c4ff5,0x1f170389f02038bf,0x393e000711e0d071,0x6171fc00172fc001,0x25c00142fc001427,0x303f800125b80012,0x7ed0ffd91fe6a3ff,0x2ffba3ff707fed8f,0x545f01c545f03c54,0x10]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_0 : LevelN true n36_T 8 n36_d8_0 := n36_g8 (decHints n36_P 3376 [0xf33585338c339b83,0xf836113eb223ed1d,0x851f872e38337e1d,0x3363d0f8383e31e6,0x53836383cd1e38,0x800854b5631df4b8,0x84480008448848,0x58858857880b0b89,0x3378769968878755,0x52e8799888772e87,0x582e56de5d12df35,0x9dee51e386e32e53,0x1e61e81e61e586e5,0x5a77577a5d70df75,0x5447705fb2df0774,0xb56b8758b605068b,0x7757757732b2df86,0x85856565775f0f75,0x6777655579d37375,0xb76733740f788777,0x9686733778876772,0xa58858733dd76336,0x8548252845a88588,0x880b50b885961516,0x5656585858585783,0x61e8787838385858,0xe869968338555688,0x3886336868673371,0x5044547c7c455883,0xdb713df613df5400,0x7572e5358225db00,0x77555f0f75355585,0x1e633886655582e5,0x38383883381e31e8,0x1683ab8232883838,0xb80c8334c889613,0x63638382e3880b33,0x3dd8833833883883,0x3838838383636838,0x961e89b7ed769968,0x434333868699661f,0xc1df5c1df3434883,0x5538533ce1df3357,0x2bd0b0b36113eb33,0xb36006400443341e,0x2323113291f22e3b,0x3833bd32233eb3eb,0x383ab383ab3072df,0x61e193abab1bab38,0xd4b0b20b2ab32229,0x113ab1b201f22e3b,0xbbd322339b3b0f36,0x31b3111bab322ab1,0x2121bd322ab1b31b,0xc0f161e2021b021b,0x452e4333122113c6,0xf2e4db2e4763df5e,0x3330034e4044b63d,0x6e432e41e391f322,0x303302021e01e43,0x33201f3030302013,0xe044347c7c454452,0x1e2db00db9b0341,0xad0333220300030,0x21e022303007030,0x225e0302022e031e,0x3110c131b9f13111,0x5d31e1311136e15e,0x2129f21e1e4f31e1,0x110b10b3e133f111,0x131716fe136e11e3,0x2f1e173e12215e61,0x1117111311131114,0x1e6110b20b211222,0x2e0f1711223e1221,0x21211e21e1226e12,0x3223232221221122,0xe23222321e11e25e,0x213e264f31e25d31,0x1e3220b20b222122,0xe21e19e21e1232e2,0xe14222425e32701f,0xd31e2322271e2721,0x122213e2e8f71e25,0x1e21e3220b20b222,0x3300fe21e17e21e1,0x3e373373374b3377,0x222ab7761134b322,0x716633374b1e374b,0x74b3c676111c0df1,0x2223e3dc4b0b20b2,0x1f774b8223611323,0x32274b3116737222,0x1dc22272621261dc,0x36ae3533351e3122,0x36333232379e39b3,0xe30b30b38c333131,0xe61e38c6e311f01f,0x2201fe31e68c8871,0x377e322283331133,0x830b20b233631e13,0x23311333222321e3,0x2283311333227332,0x5fe312212e212133,0x1e360f2e35d5e380,0x11e3f2f733237bf2,0x30b3333c6331373f,0xe386e3f6fee3830b,0x806fe31e61e81e61,0x50f2e35d5e3b62df,0x322f7332365f21e3,0x3333c6331327f11e,0x386e376e3830b30b,0x1e81e61e386e303f,0x9e38c33605fe31e6,0x33732328e38c6e37,0xc30b30b333631313,0x1e61e38c6e332f38,0x3f732f71e68c887,0xbfd6b2b1177222e7,0x7272f27771f52f76,0x5d71e6b2b112b21f,0xe6b81f2b113f175d,0x35e6b2e0f1c4f213,0x3a62df373172df37,0x347020243a77377a,0x1e6b76b8b601018b,0x6113772f1f237373,0x11f37373f6f31e6b,0x3773e6b761716333,0x1e6b2712b2177737,0x12b61e6b22732277,0x2e6bfd76b6b11731,0x1134b020232225e3,0x4b33b1f73e3ab776,0xb2d22361134b2237,0x732274b3374b3374,0x63336d32274b3116,0x4b3c6761143f1716,0xe21212d4b0b20b27,0x222332225e312212,0x5f73e3ab77611323,0x361134b22374b330,0x4b3374b3374b2d22,0xd32274b311673227,0x761125f171663336,0x2d4b0b20b274b3c6,0x312212d222722121,0x32721e1273e2325e,0x8e21e172e232e21e,0x21e15d232e2d8f27,0xb20b2e21222102fe,0x2e232e2325e33e20,0x321e32d3f21e182f,0x2f25d4e21e1273e2,0x5d232e223f273e27,0x2122218e217e21e1,0xc453353e20b20b2e,0x23234002044347c7,0xdb513df2300200,0xe3222322232223db,0x23232272322f1f22,0x1212335e21221e32,0x31e2a1f3220b0b22,0x3222d3f321e12223,0x6162e132e132e15e,0xfe163e132e11e31,0xe121112ae132e160,0x711e25e6110b10bd,0xe622b22b2e2321e1,0xb2e2321e12b11e21,0x2e12e2c4f22b2e22,0x25d232e2d4f2722b,0x20b20b7e21be215e,0x72e3b62df3330c32,0xd3f2e30e0b636373,0xfd79b353f3636373,0x37373636a10df373,0xf3c69b715f7672b6,0x8383838839b3c655,0x31683ab823288383,0x30b80c8334c88961,0x3638382e3880b0b3,0x33867f8339b2e836,0x383636838357f888,0x5f9b699683838838,0x9639f961e89bc9f7,0x361137227e386869,0x380b0b30b3334c9b,0xb0b38334c330b0b,0x83381e39b3b33535,0xe385353392f9b1e3,0xb339b9b37f93f9b2,0x336332e685f9b669,0x57b57b5a1e583e38,0x5055b545050545a,0xb5850b50b5555b5,0xe58ee50b0b1e5355,0x1e65e586e5a3f534,0x1e382e31e61e31e8,0xabab1b272dfab81b,0xbab1b81b81bab1b8,0x229ab1e191babab1,0xbbd4b0b20b2ab1b2,0x1b259f21b1babab1,0xc9f77f9b2b112bab,0xb1bbdbd22d6fbd9b,0x1bab1bab2283faba,0xab1bab1bab1bab11,0xe2ab1b2121bd4b22,0x1f12bbd222ab29b1,0xf377712211c1f2bd,0x611677733737372d,0x20b0b20c0b0b3022,0xe0df0b0b7ab31b22,0xdd2f9b37f49f9b70,0x747747f779b779bb,0x2247471b71b9b774,0x21b2ab71bbd79b3b,0xb2bcb87f9b1cb9b7,0x21e7222771712b1c,0x6e910f0e9c99c6e9,0xb997fc5f9b3f9abf,0x9030df9944f9c3f9,0xf9130df994f130df,0x30df999b99b130d,0xc1fd5f9b030df999,0x3c030df99030df9b,0x9b9c1c2b62b6e60e,0xb6969c696969610f,0x5f9b662b69bf2e69,0x6969669669b3b66b,0x62b6e6f2b9b6963c,0xf966cb2b66cb2b9b,0xb6969b69b696030d,0xcb2ba5f9bcb2b969,0xb2b030df992b9b3b,0x996669b2b3c63c69,0x500993c63c66969,0xaa007b07b7b00a,0xe0200b00b3e070f0,0x1e5623df31e00c31,0x53e27e01e53e25e0,0x2df0003e202fe01e,0xb07b7b00a0500067,0x300025e0aa007,0xf92b91e25e01e99b,0xe09cb9cb3e27e095,0x50002b0003e202f,0xe0aa007b07b7b00a,0x1e6cb00200b00b6,0xe63e27e01e61e25e,0xa09003e20702fe01,0xe042e040a07b07b0,0x5e01e69000300012,0x1e63e17e01e61e1,0x7b0a06003e102fe,0xb3e042e040a07b,0x1e15e01e3600100b,0x4fe01e33e17e01e3,0xb7b00a05003e1030,0x3df00040aa007b07,0xc31e012e0441e0e5,0x6e01e5223df31e00,0x4fe05e5157e06e5,0xb07b7b00a05003e1,0x63df00040aa007,0xb000d50df000441e,0xe5e50df300100b00,0x5e5157e05e55e01,0x45070fcb03e102fe,0xe91df00444006d50,0x73001020004400,0xe05b02e500791df3,0x2e051e31e15b5b61,0x510006f05351505,0x5515581e1300161e,0xb152e12586f21151,0x1855811511510b50,0x83385555b1115b2e,0x1515115151151511,0xb0b5b550afe15353,0x250af26e55b50b55,0xbee50b50b55511e5,0x6e512e51555b2e55,0x2e174f306fe15e51]) (by decide +kernel)
def n36_d8_1 := decStates xRoots6 wBank 9 48 [0x3d380a8bd008a8bd,0x517e801517626151,0x2a27c9c2a27cb42,0x180544f800545f80,0x3b068a8b7170a8b7,0x697e1a0e97638151,0x41d2fc141d2fc0e1,0x43a5c8483a5f80,0x7f00074bf000749f,0x7b887f003889f9b0,0x4bd050bcbf078bcb,0x1796e5a1797e0117,0xea52fc1a2f2dc5c,0x78994a5e8054a5e8,0x47f039ecbf002949,0x601ffbe3ff787f3d,0x780e532f81e532ef,0x65e804a65e808a65,0x14c9f1314cbd4994,0x429976002997e00,0x1e11fc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_1 : LevelN true n36_T 8 n36_d8_1 := n36_g8 (decHints n36_P 3091 [0x2df592df00a00e8b,0xc2df00040aa1e08d,0x6b0008b08b441e00,0xe08b2df71e0106b0,0x554f5aa2dfba2df1,0xe8b00e8b06f2e0cb,0x8b05035351151150,0x2b33cb3e10e8b08b,0xe01e8bf5f8b08b8b,0x7b5005003e15e8b5,0x441e04e2df00040,0x3e2df31e0100013e,0x56e01e50e2df31e0,0x5e5157e01e512e50,0x811a58153e104fe0,0x2df21145aa11158d,0xb1151114411250f,0x5ee2df71115110b5,0x585be2dfce2df111,0x15115181e1515158,0x183385557e135351,0x80f500405000afe,0x13e070f000441e,0xf31e0503df31e010,0x12e5056e01e5203d,0x4fe05e5157e01e5,0x4044009b304303e1,0x4441e0b03dfcb04,0x1020004400903df0,0x30035359b3007300,0x5b0311005353110,0x1033e01e15b5b61e,0x1e0e50df51e05001,0xe0163df2e00e2df5,0x10000c32e0203df2,0x16e5056e01e51000,0x104fe01e512e57e0,0x2df81e1bc81e185e,0x11121263df21e11e,0x3dfb23df4e1303df,0xb111023df9b1e104,0x83186e11e3110b10,0x13838ce174f13183,0xc31131133e1906fe,0x63df2112e2df311b,0xf101011403df1123,0xb3b1010143dfc23d,0x31e10c32e10b0b19,0x311313353513119b,0x1111e3115353111e,0x5b65b0105b1e1010,0xe05001333e131e10,0x3e2df51e0b80df51,0x503df2e0463df2e0,0x10001000653df000,0x56e01e5e50df300,0x5e5157e01e512e5,0x5b9e00e5b3e104fe,0x53df300012e07b0e,0xe50e5b1e01e51e06,0xfe05e5157e01e512,0xf90f0000e5b3e104,0x42e04042e042e090,0xe0953df700012e04,0xe63e10c2f7e01e61,0xe63e18e0f5f06c01,0xedb3e1de0100e5b1,0xdf51e0c80df51e00,0x100023e040004e2,0x63df31e0463df31e,0xb00dbdb0db001e51,0xdb3e01e512e5db5d,0xdb000db5e515db00,0x10db0db0db0db6e0,0x6e4031df440443e,0x4441e02e40b40b44,0x4445b0005b02e40,0xf97912211e01e41e,0x12115e01e416e4b7,0x1df9141488141421,0x518511de1df9152b,0x13110b0b12211eb5,0xb40044664225e1df,0x2296662fbb65b005,0x22e163f1eb212611,0xb674343364642e12,0x8876766655656659,0x669b6733366112df,0x2f5b005b40044664,0x76676617f75e6226,0xb454602f66b7f766,0x555bb4bb4972df6b,0xbb55bbbb642df6bb,0xb10b0bbb220ebb55,0x44bbbb4226bb3b,0x11221e6165b005b4,0x10ebb12fbbbb6221,0x411f4f611bb122bb,0x5556464b72df6745,0x6988967666556566,0x6444666c66466633,0xb5b600065b446000,0x6966e1f74e692265,0x4c72df4469996676,0xb9e48b4447b47b2e,0x77e1f63f1112f1e8,0x5e8b1e4c8f8e417f,0xdf1e1e0f71b4f35f,0xab11181118111d72,0x11d23df111222111,0x91b110b20b2119b1,0x4f907f92e12211b9,0xb4f1ab11122f4f1a,0x1221191b91b4e122,0x122212212111e21e,0x2df1171122119c2e,0x14142211713131e7,0x3b1414243dfe23df,0x1e10c32e10b0b19b,0x9791662f6e2f69b7,0x1164641135f1702f,0x110404122191b91b,0x5b2b5b0105b2121,0x5b027611222161e1,0x7b07b0a05bdb4040,0xbdb0070f0005b0a0,0x100b00b3e05bd,0xdb1e01e69b0003,0x1e611221170fdb0,0xdb2e0e5f0280df,0xdbdb1e6112211db,0xb0db5e010db0db00,0x112112110db0db0d,0x1181118111f72df1,0x110f2e1212111ab1,0x9b95e11e93c11191,0x93b93bbe1a9f13b9,0x19b2e19b06fe1,0xb07b0a05000082df,0x10f00042e040a07,0xe61e15e01e690010,0x104fe01e63e17e01,0x90441e09904403e,0x4400900440545,0x5b0696690090301,0x6cb10b0b15b5b91e,0x100f8f0991e062b6,0x112000600191e01,0x6566596903033606,0x3332e68995f97655,0xb005b600cb3e6969,0xf69645f6e60b0b95,0x2df000691e686684,0x692df0a0fbf00018,0x8b6b8b42e040a000,0xf99a2df00070001e,0xb8bf8f2e0cb9011d,0x5f92b91e6b0e8b08,0xe6b0e8b08b8b0904,0x8b08b8b2bcb2bcb3,0x1e01e6b1e8b111df,0xf03e6b4e8b6b0e8b,0xcb0440403430282d,0x3010004004441e09,0xbcb0cb6211df62b0,0x1e05b0611006cb6c,0x63e010b0b15b5bcb,0xb8e054e01121e0,0x3000e5b0b00b0,0x1e63e10e5b1e01e6,0xbee01e63e17e0,0x822df2e03e12e00b,0x4042e041e090f00,0x7000e5b0b40b000b,0x91e2a7f6e01e9000,0x111df06c084f92b,0xe5b9cb9cb3e28e,0x3e22e00b000b8e02,0x5165661010661010,0x110b0b1e12216551,0xb005b10016336116,0x137e131e16336135,0x2b0a02b0002b0001,0x8b08b42e040a000,0x2b60e8b106b06b00,0xe61e11e8b2b2e076,0x3e10e8b08b8b0601,0x4e8b5e03e8b7667,0x1a181112b6e10e8b,0x3e141212141a1118,0x9e1969691e10b10b,0x4fe19667168e11e6,0x1811181113c6e170,0xb5b5e1212111ab11,0x10b1e195b10b15b0,0x9b65e11e63c1110b,0xe162b62bbe1613b6,0x63e19b5b1115b01f,0xb228522dc824eb21,0xdf22121222bd1dfe,0x8eb224e1df2321e1,0x2810018280022eb8,0x6e281122851f88bf,0x7b07b7b00a0dc00,0x2005b2e05b1e0aa0,0xeb88eb9b0003000,0x7e016f8e3f81e25e,0xe202fe08eb8eb3e2,0x7b07b7b00a07003,0x5b2e05b1e0aa0,0xe01e39b00200b00b,0x1e33e27e01e31e25,0xa05003e26e039e0,0xb1e0aa007b07b7b0,0x30002005b2e05,0xe51e21e052e01e53,0x202fe01e53e27e01,0x7b07b7b00a05003e,0xf0005b04d000aa00,0xb0005b5b1e0b43d,0xe25e01e5300200b0,0xfe01e53e27e01e51,0x3e4022df4543e202,0x8202506000502e45,0x504fe4044550350,0x11e456e42e522550,0x8222332830303020,0xb2e20b20b2e218e2,0x521e1422242eb55e,0x33e251513e283382,0xb0b45e21e1de2535,0x20b3e218e2420b20,0x5451e2421e53e20b,0xe21e53e21e52521e,0x1cf3221e1de21e53,0x7c4047c401e42e2,0x6b06b0008b2e08b,0x4e47a2df00070002,0xe435353e21e04440,0x43e25e08e403e42b,0xe0bd2df4047b401e,0xe430003000200028,0xe41e53e21e044404,0x4a1e43e25e0de42c,0x1222424aa1e48d42,0x72e20b20b2221222,0x544424e49e2df222,0xe429e435353e2151,0xc81e285e21e11e2d,0x2213e29d2df81e2b,0x29b222f23df22212,0x82e21e3220b20b22,0xe21cf23283831e12,0x1e100fe238381e18,0x22bc32232232e219,0x2020121222ad2df3,0x3b2020343df033df,0x1e20c32e20b0b29b,0x22323353523229b3,0x32241f441f4221e3,0x66101011e204041e,0x2e42333e231e10,0xb07b444bd2df4040,0x30022e0db000d,0x41e53e21e01e4554,0x4224224040400400,0x4a1e43e202fe0545,0x5055b55e4a47b47b,0x5850b50b5555b50,0x2e586e59e4355535,0x382e31e6de45ce43,0x1e]) (by decide +kernel)
def n36_d8_2 := decStates xRoots6 wBank 9 48 [0xe327fc43fbd47f,0x22fc1e1a2edc63f8,0x345fa40345f8283,0x868bd1a868bf09,0x7ec30d17e430d17a,0x22ec421a2ffc61a2,0x5183f834345d8103,0x5e808cc5f81ccc5f,0x18bd3f198bd00998,0x7f20fe003313e263,0x4465ef987ff28f,0x105e804165acdc7d,0x6804445e8207d008,0x6725f9bc7d091bcb,0x503cbf0383cbf03,0x72120797e020797e,0x727c5c0f2fc020f2,0x41e5d8001e5f8001,0x9120bb09120bf33,0x115cbf240f6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_2 : LevelN true n36_T 8 n36_d8_2 := n36_g8 (decHints n36_P 3320 [0xa447b47b7b24a1e4,0x5b20b0b2e4240b4a,0x20b20b2025b20202,0xe51e424e4322232e,0xe2de42ce41e53e21,0x5b05b0403e21e11,0xaa007b07b7b00a04,0xb0005b2e05b1e0,0xe02e60003000200b,0x7e01e63e21e06062,0x2065e02ce01e63e2,0xc81e28222982df6e,0xf14e26d2dfab1e2b,0x22ab229c11e2c43d,0xe2abfbfbab603df2,0x2cf23b9b9b3b1e11,0xe23bab3bab1e17e2,0xb2e219b1e11e29bd,0xa05000a82df00029,0x1e0aa007b07b7b00,0xb5b1e0d43df0005b,0x788f88f79b002005,0x27e03b773b1e25e0,0x4843e204fe01e73e,0xe480f44454b04b50,0x3034b04446000602,0xb3e408f04e40444b,0x8822890086e40b40,0x2011e4dc6e44cf87,0xb02dc72dcdc09090,0x59b3b4b030334b03,0x16f76fef1dfa21df,0x535e60df735521df,0x12df688702df73cf,0x4773b333b77695f2,0xb0b8c90094004488,0xf78784cf7af888c0,0x7f5cf8c8ce60df56,0xdc4b08c8c998787b,0x6f4b00552e04b000,0xb4b4004b03024e02,0x41e0444b0e0b0444,0xc21df4b74b40b0b,0x2200521df8224b1e,0x82df84b0502222e0,0x2df814f5554b0808,0xf86cf55588558896,0x333b87699688f52d,0x844488a8f884883b,0xdf9800088448000,0x878888c880b0b8d6,0x3e02e879988804f8,0x70df4b0054b04b,0x4b024e0c82df4b0,0x21df14f224b3e04b,0x44b0e0b0444b4b4a,0x74bacf40b0b41e04,0xf0002222e022004b,0x48d4045af000b82d,0x4448b2e08b046b,0x4403e46a2df00070,0x56f7704f1e6b1e04,0xe46b3e403e46bbe4,0xf0003e6b1e01e6b4,0x47b40426f000c82d,0x70004445e046b,0xb1e044403e43d2df,0x6bce43cf776cf1e6,0x1e6b4e46b3e403e4,0xb004b04b03e6b1e0,0xb0003d2df4b009b4,0x4b1e04b00022e034,0x4b44b4004b87cf4b,0x43e022e00b40b422,0x304b0220040b0b,0x4b3e024e074b0033,0x1df4b4b84b09b4b0,0x22e04b44b42200b2,0xb4221e00b40b400,0x75e3fd82df5000b4,0x62b2b6887775356d,0x30334b070733777,0x787879afa03df74b,0x8f78484744c1e78c,0x9990404878772ba,0x70b331df74c74c09,0x4454e0880b70b,0xb000b0004d2df404,0x444db000db00b00,0xe21e01e488400030,0x40040047af89af83,0x6e08484224224040,0x41e03e2ae00b000b,0x5b05d2df4040004,0x5b0b000b05b05b2e,0xdf049941e04445b,0xf92b91e246f6e0d6,0x40040046c040045c,0xe020444949422422,0xb000b1e0d60df5,0x2df4b5e11df3e22e,0x7b4a454b6afc7fe8,0xb440b40b444a47b4,0x224445b4b01015bc,0x49b4b0b0b2d70b20,0x9b2d222dcb11cb5e,0x2102fe42dce49b77,0x28f9b2d9b171cb12,0x208820209b22d72,0x522524af27b81df2,0x1212229d1dfeb228,0x4433422eb220b0b2,0x23b333b231001400,0x7320202237e23112,0x2255225232552020,0xb2121222332dfbb,0x4004433422bb220b,0x22211221e3231001,0x7000228cf3234e23,0x404560df4047000,0x6b06b0008b2e08b,0xe71e21e044406e42,0x44407e403e42be41,0x4700070003e25e0,0xe4200028e04047b4,0xe42ce41e71e21e08,0x822276e25e04440c,0x2424aa1e48d424a4,0x20b20b2221222122,0x9e41e71e21e18e42,0xe21e11e24442ce42,0xbc81e28222f82df6,0x2213e22d2dfab1e2,0xb420b20b0b422212,0x3df2220b20b1e2a,0xb3b1e11e27fbfb76,0x71e17e28cf23b9b9,0x29b422248e23b73b,0x40272e219b1e12e,0x7b07b7b00a040007,0x5b2e05b1e0aa00,0x40003040200b00b0,0x1e31e21e072e01e3,0x6e03be01e33e27e0,0xb00a0500070003e2,0x5b1e0aa007b07b7,0x40200b00b0005b2e,0x72e01e3405b05b0,0xe33e27e01e31e21e,0x522276e26e03be01,0x4aa447b47b7b24a4,0xb202025b20b2e40b,0xe18e4220b20b2025,0xfe42ce41e71e21,0x41df1ea3e21e11e2,0xb1e47c4ecf47b4ae,0xdf58b605068b57b7,0x5792df86b56b8441,0xaaa992df37573aaf,0xe4ecf444aaae41df,0x8f858941df565652,0xccf8ea4aa3757351,0x868e4fcf449cf2ea,0xa41dfb41df633696,0xb2e4aaa1e4871f33,0x22891185e47b4447,0x11e48d6e4baf8788,0x28d728d8d1919122,0xb4448b44a8ba1e8b,0xf44aaa261dfaa5e8,0xf24fd51df444161d,0x51df77e51df0cf24,0xf2ea951df2ea4aac,0x7f51dfd7f5e4a51d,0x41df241df24f81f7,0x8afb31df192df4b4,0xe47b4a6ba122df4b,0xa8b4b01018bcb7b2,0x774b761df461dfaa,0x471dfaaa492df4b7,0x444171df44aaccfa,0x7e61df1e6bcb11cb,0x1df11ea4aab61df7,0x2ea951df31f1ea87,0x1dfaaa771df3ea6b,0x1e6bae4271df4496,0xdf341df3e6b171cb,0x7b4d61dfc31df071,0xa31f1131f7b46b6b,0xf30f571df561dfaa,0x1df42971df24371d,0xdf1e6b31f1131fa6,0xc61df40f671dff61,0x6b442c8f4a71df24,0x131f1e6b24246b44,0xf777aaf73e6b131f,0x77b2e47b4a7a77dc,0x7761df78b707078b,0x44a9cf4ea776b76b,0xcb2b2bcb444f71df,0xf340df340dfd71df,0xa4aac71df2e7b71d,0x61df2eaa51df2b4e,0xbae42b44aaa7aaa9,0x7e71df2e72bcb2bc,0x5381df2e57b5551e,0xdf581df5549e586e,0x81df61e5441e5881,0x558555481df61e57,0x81e61e53be535585,0xa1e382e31e61e31e,0xe41ea092df6ea46e,0x9e43535858565651,0x3681df9b63369686,0xb55eb222022860f3,0x6eb18e1df1eb60ee,0x2d1df33eb3af8eb9,0x44eb28284ebeb422,0x2878a81dfbb88119,0xb48880eeb2828112,0x200b0b40b0beb4e,0xf1eb655eb55eb222,0xe0bebeb96eb19e1d,0xd1df33eb3af8eb0,0x644eb08084455422,0x1252583366f55600,0xeebcafebeb25251,0x33343488338eb668,0x7655355337030434,0xf1df8871e6412df6,0x344554339b372e3d,0x32266f3006443030,0x3535300f36357555,0xcf7663733f81df73,0xe53e23091df36334,0x6bbbb142df1bbbb3,0x223bb3bb80b0bbb6,0x6005450504454554,0x2255125253535eb5,0xbb5bb55191dfbb55,0x33291df38bb38bb6,0xdf6764e57713df57,0x54551e31e81e6762,0x45048f05444556d5,0x25cb650a91df0554,0x5535585655753582,0x388665855391df75,0xe47b47b447c44383,0xfe40d2df9c2df1,0xc191dfcb06ffafcb,0x1df77391dfcaf5c5,0xccb1e4a61df8e4f8,0x91df2b77cbf8f5c5,0x56005c21f75ceaf6,0xb45b5b61e05b0565,0xe15b5b64040005b5,0x1060005000563361,0x11540400faf06661,0x30016004040400,0x2211030602013001,0xbab1b81b81bab1b2,0x1e43df1ab191b881,0x3dfabab1b9c9ab91,0xb2ab1b9babab1b13,0xdfdcab4b0b20b0ba,0x822281b1b881b582,0x81df8891df891182,0xab1b8dc22291df8c,0x11bab1bab22eafab,0x4b22ab1b81b81b81,0xa1df21b921291dc,0xf19dc222ab22ab1b,0x77712211b3f9b91d,0xf43df17633733722,0xdf233df74749c671,0xe0b779b3b7474443,0x37ab71b682dfdc70,0x523239b77ab31b0c,0xdf8783366f5991df,0x545477691df77091,0x1df046681b81bdc7,0x1bdc704744a1df1a,0x2bf062ab31be7f32,0x319190cb2b6d91df,0x1fe4044273732223,0x322330031e434430,0x139e436e4350053e,0x7f30300600303020,0x423003a1df22332e,0x5381df571e505744,0x554551e31e81e64e,0xe558f7544544556d,0x54b5cb6557a1df62,0x6a1df755532e5358,0x381e31e81e6582e5,0x5281df2e54d558f5,0x541e51e31e81e61e,0xdf61e5441e580f55,0x85555a1df61e5aa1,0x586e53be53558555,0x8fe41e382e31e65e,0x6e43535858565650,0x9b633696861e480f,0xb0228f2f339a1df,0xbbbb3e50b0b55222,0xbbb66bbbb242df1,0x54554223bb3bb80b,0x535eb56515525244,0xfbb5522551525253,0x38bb6bb5bb55ba1d,0x33ca1df38bb]) (by decide +kernel)
def n36_d8_3 := decStates xRoots6 wBank 9 48 [0x2c5f9607f09194b7,0x78587f000589f038,0x4bd0101caf0501cb,0x397e5a0397e0103,0x42072fc1a072fc08,0x71a00e5f99c0e5f8,0x7f1701cbe0201cb,0x828bd090289f4f,0x7e150517e260517a,0x227c1a0a2fc080a2,0xfec11fd403f8001,0x1e4ff9c7f760ff41,0x213cbb0013cbf001,0x5723fa407ff40fe0,0x6113fea1ffd23f,0x117e010117ac21fc,0x22fc6e022fcb40,0x447834045f81,0x3e02008be00008af,0x2e011]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_3 : LevelN true n36_T 8 n36_d8_3 := n36_g8 (decHints n36_P 3947 [0xe35e65e5d50df565,0x81df2e5170df5e51,0xb1e53bffa1df1e54,0x55855585555a1dfc,0x1df2e53be5650df3,0x82e31e85e582e5ea,0xb7b67b6acb0001e3,0x5b6465b05b04cbac,0xcbcb5bcb64044cb0,0xbcb572dfcb0b20b2,0xb1e02e62bcb3636c,0x922660c2f000cb6c,0xcb006b1df0ecb1e6,0xdf622cb96006cb6,0x20cb26000601e657,0xf020cb1060cb46f0,0xb1df2b0cb62b06a7,0xc8bb1df33322b627,0xdf6eb22ebeb55eb4,0x3339691ae1df19b1,0x88bf8a81df8332e8,0xdf88838383336986,0xb1df888383898ab1,0x3b4c9b9b88998888,0x29bab3bab3b1e8ab,0xdf19b1c99ab9b23b,0xb8889c99b913b053,0x1df2e8152df8c9b9,0x9b889898c81df8fb,0x8c88cb1df89b889b,0x899b83b8db1df3b8,0x9b8888c883b83b89,0x9b9b3b9a4f1c1df9,0x999b1c998c888c3b,0xc9b9b98893bc3f9b,0x7b37b3a3b4c9b9b8,0x649b03b09b43ba3b,0x603b153df09b1c5b,0xf2e38883335b5b9b,0x833833636366f31a,0x3b3eb1df3b383383,0x39b3838c836369b3,0x8c888c662f0bf61e,0x69339696863b333b,0x30b9b3888c339b3b,0x3553380b30b3330b,0x382e3551e6816f87,0x3116322eb3553338,0xcc1df553330e0b38,0x834bf35353585363,0x50e0b7b0e0b38363,0x50e0b3e31e61e81e,0xaf5e562e5f7f04fe,0xeb0e6b5e31e69e52,0xb8afd31df892df8a,0x18b94eb02024ebae,0x1df6b2af6b8b8010,0x2df87cd78eb1df8b,0x18f8ee1df78feb47,0xfe1df27d1df2ebeb,0xaf6b91e18cafeb22,0xb4bf84d1df82e6b2,0xcf916d1df1eb88e,0x1dfeb5d1dfeb3e6b,0x6b263f18d1df21b7,0x19191e6b2eb2eb1e,0xb844eb4334223e6b,0x444eb6afebf3f8e,0x53b333bbb3600640,0x8eb50f1dfeb3e1df,0x5eb5eb23231122eb,0xe1df1eb6332d0eeb,0x222d0b0beb96eb1b,0x47c7c4222d2d2332,0xb00b44eb44800024,0x5db00db0b40b0020,0x825eb88eb8331af2,0x22f7f251e12eb1e2,0xf28cc1df81f1df82,0x22ad1df2eb227d1d,0x2212131e211e2825,0xdf20b0b20b1e1df2,0x400446642e2322e1,0x2cb295b5b900015b,0x9660bf2682800200,0x9222693e251e1922,0x1df2eb91228d1df2,0x213e2122282522cd,0x26e1df20b0b29122,0x8e3f873553382223,0xb9b388382e3551e6,0xf1df0b30b3330b30,0xdf33353535853631,0x535dd1df333834d1,0x838131636232eb83,0x550b30b30b7e1df3,0x2310014004433422,0x29c1df28c1df1e3,0x2231131e28280020,0x2fd1df231e232252,0x22212211e2328252,0x10011e311230b20b,0x1e3135b5b600015b,0x818001001ac1df19,0x31e13515111333e1,0x12111815150e1df1,0xb130b10b4e131112,0xb242481e242eb88e,0x2f7f21e10b40b220,0xf70df28d0f8ab1df,0xb3e21e18e2fe1df2,0x291fbe211e28eb8e,0x16e20b220b1e212e,0xe15b2e186683e21e,0x5b0b110b15b15b81,0xe602fe186691615b,0xe1903fe121123e11,0x80b8558e10b110b1,0xb7b857b5aa88550b,0x85b648080848a87,0x30b39b885555b608,0x5658582e5880b0b8,0xdf88358358558556,0x58588565685853f1,0x339b1e8699653538,0x6f9b88633686869b,0x2e5357b535888333,0xdf604fe51e386e3,0x86e5cbfee582e565,0x77731e61e81e61e5,0x47a3dcf3ba92df3a,0xb306038b64303b03,0x36b3b6b3eb1df3b8,0x2df3d70dfcbf3ebf,0x3502df102df37300,0xbf3fc36363f81df7,0xb633379d373cbf34,0x9f7c51df67402df2,0x37c61dfb61df7fcf,0xf2b6c71df73302df,0x56f7fc7617f7602d,0x50df645f6fc67337,0x202df3b6550df335,0x8883a77733b11f33,0x613964323b2347a3,0x8c30b80b38c3b931,0x373b02df38383883,0xf778373838383636,0x73336986baf878f9,0x3378c887672b6833,0x38c3b69339696867,0x22344748847788c3,0xc90094004443223b,0x5e02df5888c0b0b8,0xf9f7778787c02df7,0x72b6888c77737575,0x9788772b73378c76,0x3447c7c43378c9,0x4430030034434430,0x35553221afdb00db,0xf33535cc1df37375,0x2df333502df102d,0xb02df33535902df8,0x6337afc02df66553,0x2df16f88d02df1e,0x63012df362e39b3f,0x600065b400446646,0x3006003cbcb65b5b,0x3e65652e6220bf36,0x2df2b2e6602df2b,0xb66676662b36565a,0xdf1e684f6765cf2,0x639b62b95f882b65,0xb34c9b36312df633,0x3b23ab3bab38383a,0x9b3b93161396ab32,0x9b3b8530b80b0b33,0x2df8c330b80b0b33,0x91df3012df2e315,0x3b9b539b9b536363,0x3b3202df3b833833,0x8c833b33b36369b3,0xb602f312df69b383,0xc668c888c3b9b9b3,0x863b650df9b669b1,0x7b37b3a300033396,0x31e05b3431e043a3,0xe30b20b29c1df35b,0xe0331e02e3534342,0x712df5e31e2331,0x3e3225bf3300333,0x30201030302021e,0x30002332912df303,0x431e043a37b37b3a,0x1ac1df35b31e05b3,0x3535b35b2e30b10b,0x5e311331e033002e,0x12df33003330068f,0x30301011e03e311b,0x1bcf303306301010,0xb5a30b51e30b5133,0xb343030343a37b57,0xb30b39b35b303035,0x53535353535e5330,0x535e12df33553553,0x535335358c353533,0x31e61e38c888c1e6,0xb80b2021e39b2e36,0x444a47b47b4a4550,0xb601015b6440b40b,0x3e484b1e39b84445,0x3585225565152e48,0x6122100fe48ce435,0x551e305283288131,0x5b35e4a47b47b4a4,0xb30b39b35b30303,0x355353535358e433,0x31e602fe43ce4355,0x83832221e39b2e36,0x961e183ab81b8383,0x2839b883333df883,0x222821e384b0b20b,0x322338383611381b,0x1b3111b8322ab1b8,0xb2121832281b31b3,0x96222df162e21b21,0x1372e32233312211,0x543df433df343461,0x3380b0b39b3b3434,0x32239b338330c338,0x2e385454374e3535,0x322df062321b0404,0x222331316066696f,0xff12df5e404421e3,0x34482e4db2e4022d,0x1e585225550057e4,0x21e01e456e452e4,0x8303030201030302,0x57b57b5a50002332,0xb51e05b5451e045a,0x53545850b20b2555,0x25500551e02e5455,0x5500555007533e52,0x30302021e03e5228,0x233283030302010,0x5045a57b57b5a500,0x1e05b54550b00b0b,0x555450b20b2455b5,0x555000502e535553,0xaf532e5852255500,0x3e52285500555005,0x30201030302021e0,0xb5a5000233283030,0x5b5451e045a57b57,0x5b55b550b00b0b50,0x55535555b50b50b5,0x4e50005055002e53,0x550055500fbf2e58,0x1600822df005e58,0x8303030101030301,0xa47b47b4a1e41331,0xb51e05b55b2e45b4,0x53555850b50b5555,0xe583e51e057e4355,0x3010100fe45ce41,0x7b5a500013318303,0x5455b05b045a57b5,0xb20b2555b540405b,0xe02e535553555850,0xcb3e522551e0551,0xe03e522855005550,0x3030201030302021,0xc883838832332830,0x28883981df88383b,0xda1dfab8823563df,0xc98613253df18683,0x382e336f8889b889,0x83388839b8863638,0x6368383922df8833,0xb699683838838383,0x969b961e83b9b9b3,0x7b55a1e533386869,0xdf05545aa557b57b,0xf0555b5445505663,0x58555b5b5505353d,0xe586e51bf05fe535,0x2e31e61e31e81e65,0xfb22dfa50e6b1e38,0x245abb441df5d92d,0xfbb021c2df0032df,0x8b605018b544ba1d,0x375731bf56b2af6b,0x742dfc22df5e12df,0x2132df25bb941df5,0x15191dfbb22842df,0x535352af3e6b6151,0x1df6bbf22df1bb55,0xd71dfbb3bb3e6bd5,0x6b212fbb232df2bb,0x13161e6b2bb2bb1e,0x6bd22dfe22df6b6b,0xbb34454bbbb4222e,0x444bb5bb5213df,0xfbb351e3eb360034,0x231122bb5bb5942d,0xebb30ebb5bb5bb32,0xbbb66bbbb342df11,0xf32d2bb32222d0b0,0x2522e52233832d,0x2535352510054252,0x25150b20b2220b1e,0xdf2522032df25522,0x31e211e252522432,0x32232320b0b22121,0x4547c7c41e2932df,0xdb00dbdc25400204,0x251e2522e5353525,0x3535f7f252221515,0x532df2522132df25,0x12131e211e252522,0x6bf32232320b0b22,0x5b5b6400446641e2,0x60020025255b0010,0x251e16221e626cb2,0x22232df26622263e,0x252522632df2bb61,0xb261222bb3e2122,0x22b32df62232620b,0x1df3932df2e30e0b,0x23dfc32df36363ca,0xf6bf2e3cb1df0c38,0xf63291df1cf3a42d,0xfd32df3674f3c42d,0xdfcb1df67f3d42d,0xdf3b40df3d22dfb4,0xdf3b40df3636b40,0x2df6f4fb32df63b4,0xdf62cfd6fe32df73,0xba9f44f6442df042,0x30c9e30c0cce30e0,0xdf3e362e3b42df5e,0x2fe3e22dfae3e42,0x3fbd2ff32dffb1e6,0x2df668cf2e3832df,0x50e0b62e36366654,0x5152dc241e24521e,0x80df235352f7f21,0x25bb5bb8e2842df2,0x3be211e25bb5bb3e,0x16e20b20b22212e2,0xe2a42dfb42df221e,0xb15515b551512e52,0x5151135351611615,0x3151511515151511,0x5555e121123e1535,0x64e10b10b11137e1,0x2e1c42df]) (by decide +kernel)
def n36_d8_4 := decStates xRoots6 wBank 9 48 [0x245e804245ea3c7f,0x6848bf0a848bf130,0x60d0917e040917e2,0x2dc421227c001227,0x783f8b4245d8e424,0x75e8ff451ffd63f8,0x1fe8c3fb007f510f,0x547f1f8fee71fc58,0x2711f5cc3fcf07f1,0x2f408012f418012f,0x25e890025e8b802,0x4bd000049d068,0x22b0097a210097a0,0x2d4d0012f4ce012f,0x25c810025c89002,0x31f4863e9f87d068,0xfa401f408402f52,0x3d268fa0d2697a70,0x4131]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_4 : LevelN true n36_T 8 n36_d8_4 := n36_g8 (decHints n36_P 3649 [0x7b37b3a30b2e30b3,0x3035b343030343a3,0x330b35339b335b30,0xc6e3ebf09fe30b0b,0x1e38c888c1e65e38,0x152df38c2e3631e6,0xf862df3ba57752e3,0xdf7aaf5c63df0a2d,0x52df652df45aa381,0x46a1df7053c2df0c,0x9b2df0a52df68b54,0x1bf58b8bea1df605,0xcbf33f1df86b56b8,0x52df575552df5b6f,0x565391df75d52df7,0xf3757952df385856,0xf67b52df2b6555cb,0x61df88452df7e51d,0x2df2b67337f61dfe,0x33704f8876e1f7e5,0x852df3b633696867,0x8d888a58858f6f33,0x1f2df28845aa8885,0xfe2df18685448825,0x50b885670df98615,0x5858585b6f83880b,0x8385783858565658,0x55568861e8452df8,0x673371e869968338,0x841e833886336868,0x22522844544888d8,0x108844802084448,0x85857880b0b8cb98,0x8585452df788871e,0x973378769962e875,0xf5554d2e58878889,0x7558f75001e5581d,0x225fa1df65000554,0xf652df55536e5358,0x62df062df3e5c52d,0xe31e81e655582e51,0x5455381e31e81e61,0x5445000544450e7c,0x2570fdb50005db77,0x5535857575553582,0xdf555d52df752df5,0x655582e5462df362,0x381e31e81e633886,0x64446690f66466,0x55b5b600065b4460,0x226cbcb600500656,0x52df2b3e65651e69,0x56565562df2b2e6e,0x6696769966676669,0x3838836963369889,0x83681df88383bc88,0xdfab8823863df288,0x613453df186839a1,0x80b30b0b88839c98,0xf8880b30b88839b8,0xb88363638382e336,0x52df883383388839,0x3883838363683838,0x83b9b9b3b6996838,0x33386869969b961e,0xf35582e53c604fe5,0x2df536e567e5d12d,0x1e61e532e586e595,0xdf382e31e61e31e8,0xe5d50df5e52e3662,0x5963df01e5781df2,0x655aa1df7a1df550,0xfe5355855515555b,0x586e5a52df2e5300,0xe31e61e31e81e65e,0x1df2e54d5e51e382,0x63df01e5458f5588,0x52525553bf655059,0x2df2e5300fe53558,0x31e81e65e586e526,0xa1e51e382e31e61e,0x545aa557b57b7b55,0x5b5445505a63df05,0x5b5b5505553df055,0xb0b1e5850b50b555,0x586e576e53550b50,0x586e5a62df2e5355,0xe31e61e31e81e65e,0x4a1e42e3b62df382,0x5444aa447b47b7b5,0x5555b505055b54e4,0x435053555850b50b,0x55535586e51e454e,0xe382e31e6de45ce4,0x45a57b57b5a50001,0x1e05b5455004d050,0x555850b20b2555b5,0x555000502e535454,0xf1e535551e2551e0,0x228550055500d62d,0x1030302021e03e5,0x5000233283030302,0x451e045a57b57b5a,0xb5500d50df0505b5,0x5b555850b50b5555,0x5055002e5355b5,0x500e62df1e535e50,0x62df005e58550055,0x10103030101600f,0x6e3ae41331830303,0x7b47b4a43e3ce1df,0x35b303035b35e4a4,0x3537c1df30b30b33,0xe31e6de43ce41e30,0x38c6e37de3072df2,0x30343a37b37b3a6e,0x3335b303035b3430,0x330b35339b30b30b,0xc6e3172df3330b0b,0x61e38c8871e65e38,0xb852e38c2e3631e,0x363638382e30b853,0xb83a883383383383,0x80848aa887b37b7,0xb3535b608085b648,0x3472df89b1e80b80,0x1e38383883636838,0x6863b333b1e86996,0xdbae488338863368,0xdf911642df6db1e0,0xa47b47b4a41e6de1,0xb1e05bdb5b2e45b4,0xb1872df772df5bd,0x2df2b1df1b1df0b1,0x4449bdaf36369ba7,0xdb6e480fbe4c72df,0xdb0db1e4031df2e4,0x72dfe72df0db0db0,0x9002e6000142f61d,0xa91e698119661e06,0x6491e049a97b67b6,0xb15b95b60b00b05b,0x9936369b95b60b10,0x9860069600182df9,0xdf01011e01e69611,0x9906060101060282,0x20b2dc4b0b81961,0x3af82dc2891187e4,0x7b47b4a4df1df878,0x15b9440b40b444a4,0xb382df4445b4b010,0xc00fe49b4b3734b9,0xdc1919122100fe4d,0xdc72582df682dfdc,0xe04b4b884b000dc2,0x8dc822dc890084b1,0xef1df8d82df962df,0x4b7b4b7b4ba4b76f,0x5b944b0b00b044ba,0xb20b244b5b4b1e0,0xb2f34b9b782df44b,0x4b00b82df4b9b4b3,0x22dc4b8004b070df,0x2021e084b84bdc4b,0xc0909020104b04b0,0x75377532dcdc2dcd,0x1df3a2f363635e40,0xb7b74a49b337330d,0x64e43444aa447b47,0x70b79b75b607075b,0x43ee49b00fe4770b,0x39b763362b62b61e,0x371e02e3000773,0x3a77333734af2236,0xb6471e043a77b37b,0xb2482df75b61e05,0x7747533347770b2,0xe36d322773006730,0x103330702021e01,0x2732f82df7030602,0x1cb444292df441ea,0x9f77452df1e6bcb1,0xdf441ea6b5ea4aaf,0xb171cb1e6b8e4392,0x442eae41df1ea3e6,0x54f1a2dfcb2e47c4,0xacac742dfc22dfcb,0x1e7552dfee1df78f,0xa4aae41dfaa002df,0x71df2ea261df7d4e,0xc47b4aaad63dfaa4,0xf8bcb7b7b1e47c47,0xf8bcb0af0df02a2d,0xbac6bacc92dfb92d,0xdfe92df8afe31df6,0x44dcf041df1e7f92,0xdfcbaccb8e45a2df,0xdf4a2df2b77cb011,0xe405e4ac52f773a2,0x7752df3e2db00db4,0x8e441f02e4102df7,0x44db444044403e42,0xdb04440444044404,0xb06b0208bdb1e08b,0xb0070008a2df0006,0xf63e20db0db0db0d,0xe8bfaf2e0cb61a2d,0xb0601e63e12e8b01,0xf0a000a00e8b08b8,0xe8b2b66cb3e1361d,0x4040cc2df000403,0x8b8b02e8b08b8b7e,0x6b06b0100e8b0,0xea3e1007000ca2df,0xb08b00e8b4440441,0x2b1e1cb2e0cb08b8,0xaa8b8b4ea4aa2b77,0xf8b1e41ea12ea8b,0x47b48b8b447b4e49,0xe8b00e8baaa7e47b,0xb01000e8b00e8b00,0x1007000cb0006b06,0xb01e8b440404e43e,0x772b1e2cb2e0cb08,0x422e4170df08e42b,0x44404448b448b9e,0x2e8b44404440444,0xb06b0200e8b08b8b,0xb3e2007000cb0006,0x2ababa41df3a2dfa,0xd113deafab24c2df,0xdf57fda2df922df3,0xab1e6bd22df6bdb1,0xf3d1ab2df1abbcbc,0x1dfabfa2dfabf51d,0x4f1ac2df213e6b66,0x283fabdc2df2ab2b,0x4f3dcb2df13d1e6b,0x4a2df76bfd2e6b19,0xf725c2df277b41df,0xf1bf3b2b112b691d,0xba3f92f6b2dfea2d,0xe6be22df6beb1df3,0xd70b2df7852df3b1,0xf17bcbc7202df3bd,0xdf3ba7d7f2b1bb2d,0x3e6b761df3ba77b2,0x1df7ab71b2df7ab7,0x47235f1bc2df21e7,0x7f47fc2dfec2df02,0xab722ab71e6b0244,0x2dfdb2df018b2b22,0xe6b018be6f8b2beb,0xb76b113d7113d2b1,0x7737736b6bfd76e6,0xd363637736c2df73,0x737952df34d1df30,0x7677763337b6f373,0x7a7773737671df3e,0xb76081df777a373a,0x4303477332e76772,0x667332b62b62b607,0x30b2df7068b3038b,0x34b2df73b2df7773,0xfaa7736b76b7736b,0x447c2df44aaad63d,0x35d1df398f363634,0x3c62df3302df3373,0xf8ea4aa612df3737,0x42b447aa74ea771d,0xb62b6447b4447bbe,0x7068b3038b663362,0x35b2df777331b2df,0x4403e4aaa6b7736b,0xd62df01e31e21e04,0x3e42be4712df2e0,0x6e402e4044460df,0xe2008b0008b7e044,0x734446b0006b0203,0x10e8b08b8b72e073,0x8f2e0e62df01e31e,0x3e10e8b08b8b0306,0xf070a000a0a07337,0x1d2df8b08b8b181d,0x8b00400046e01e8b,0x3e108b8b06e8b08b,0xea0e8b6b0006b010,0xb00cb4448c2df441,0x2df6d1df11f22dfc,0x8baa4aa402df77b5,0x90f441ea871df2ea,0xb2df070cb01018e4,0xf7c4113f71ab2dfb,0x132dfdb00db1e4ec,0xe1df7d1df22842df,0xdff0f6c2dfd52dff,0x751df41f651df502,0x4161dfdb48c2df04,0x71df171df42292df,0xdbf71df47c2df49,0xf0202dbe5f0cc2df,0xdb0db0db0ad02c2d,0xf24c2df5c2df0db0,0x4fcf5a2df4272ff1,0xc2df0cb8bf5f1e8b,0x22232df6b1dfcb0c,0xdf2b2be52df8d1df,0xcb8b8b490f8b4602,0x392df4170df170df,0x42b4a71df271df42,0x8b111df2e8b4442b,0xb02020e8b1d2df8b,0x2ac2dfbc2df0cb0c,0xcb1e41ea2c4f2b,0x9b9d1df22332dfcb,0xf6ea7baaa7ba9b77,0xcb02019e41ea861d,0x2e8f722d2df9b070,0xcb4444d2df441ea,0xdf77f52df1e6bcb0,0x6b6ea7baaa7ba702,0xe6b8e45d2df441ea,0xf441ea3e6b070cb1,0x582256005444bd2d,0xdf6ea7baaa7ba353,0x30602019e41ea851,0x64f329d2dfad2df0,0xdf3e21e02e405e42,0x47c444802df77362,0xe403e426e47b7c4e,0x26e044404402e402,0x7000dd2df0002000,0xcb1e41ea3e27e0,0xdfad1df22532dfcb,0xaaa7ba902df77462,0x9e41ea551df6ea7b,0xdffd2df070cb0201,0x51e41ea223f72ed2,0xa42ea35358515600,0x1019e41ea451df6e,0x11e2df2e2df03060,0x8b01e8b5e41e4f3,0x2b772b1e2cb2e0cb,0x422e47b0ae48b444,0xb4e402e48b448b7e,0x200e8b08b8b02e8,0xe2007000cb000200,0x632df1e8b1e41ea3,0xdf77562dfcd1df22,0xdf8ea7baaa7baa02,0x2df5e8b9e41ea351,0x5e42d4f725e2df6e,0x2df8783e21e12e42,0xa4a3e4292df444b0,0xe47c3e48d244a444,0x44424422e422e423,0x220b20b2e2122212,0x1e13e27222ae2df2,0x3e2]) (by decide +kernel)
def n36_d8_5 := decStates xRoots6 wBank 9 48 [0x3d06898bd17098bd,0x317a671317a21131,0x47d518fabe1f4d02,0x5d802864fa007b5f,0x307f06854bb02054,0x7001689f17168bfa,0x1fd863fd407fa50f,0x387ff68ffec1fc70,0x63a1ffde3fba07ff,0x20c0bf1b8fe501f,0x7c5a3f9247f180fe,0x5f800085f800084,0x1ffe03fd1c7f1081,0x447f9e8ff401fe7e,0x7f31ffe43f87c7ff,0x3ffd07f270fe4e17,0x29a3fbb4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_5 : LevelN true n36_T 8 n36_d8_5 := n36_g8 (decHints n36_P 3859 [0x64e193e182e18686,0x916181a111a8e11e,0xfe121412142e1866,0x191110b10b1e1903,0x21e1cb15e45e1911,0x442b9791e2cb2e28,0xa444a4a9e4392df4,0x424427e42448d244,0x22171e13e24e422e,0x27222cb2220b20b2,0x836363737383835e,0x777b6f3738378383,0x7833733369867878,0x67768d788a383a7a,0x2743234773377887,0x9313966933969686,0x2df74c787334c716,0x8830b70b8730b3de,0x1e31e21e144423e4,0xa2e429e45bf2e282,0x42be48d244a444a4,0x6e212e2121e12e24,0xe193934440b2220b,0xdf2e1811e31e12b6,0xa1933713178e1b12,0x14ce18d181a111a1,0x110bde175e121412,0x63631e41ea1910b1,0x42ea1e3dd1df31d3,0x63c69e41ea38f6ea,0xc33ef2df0c63363c,0x444003df441ea0c0,0xa1e3fd1df2236003,0xa151df6ea7baaa7b,0xf0c030602019e41e,0x31e41ea20c32ff2d,0xea1e30e1df113600,0x9e41ea051df6ea42,0x1103df0c03060101,0x5851560055e410c3,0x100fe480fce4353,0x303df403df030601,0x1b1babab1b133f31,0xbab1b8ab113dfab8,0xb9b3b2b112b1b221,0x2d2d22732df2d3b9,0x1b81bab1b81bab1b,0x1bab111bab1b22ab,0x9b4b22ab1bab1bab,0x3df1ab191babab1b,0x4b2229c9abab1175,0xb9b22212128f2dab,0x19b2b9b12b3e2ab1,0x12e426e47771221,0x444c02df8783e210,0x3e426e427e4292df,0x444244044db2e42,0x20200b20b0201020,0x15e43e2010102020,0x1e2cb202021100cb,0xde4392df4442b979,0x45b1e45b3e422e42,0x12020224e404424,0x20200b20b020711,0x200272e2521e73e2,0xb2a2a21e71e21001,0x12200227b27b2a27,0x21e00b21e73e2100,0x220005b21e05b20b,0x21e0420b0b220b24,0x1020202202200200,0x652e2603df722010,0x56561106000365,0x5b61e05b03113404,0xe16064040004045b,0x10003000404001,0xbab1b11030602013,0x8ab913dfab81b1ba,0x2b112b1b221bab1b,0x2832df2d3b9b9b3b,0xab1b81bab1b2d2d2,0x11bab1b22ab1b81b,0x2ab1bab1bab1bab1,0xb191babab1b9b4b2,0x9c9abab11853df1a,0x2020b20b0b0eab1b,0xab4b0b20bab2ab1b,0xb9b021b212128f2d,0xb2b9b12b1e202ab1,0xe0501e5777122119,0x351e21e040004052,0xa0a3e0fb2df07035,0xe21e07b07b0a07b0,0xb0035e027e053533,0xb00b0205b2e05,0xe33e25e040300040,0x31e21e072e052e01,0x7b0a07b0a0a4e01e,0x25e01e33e21e07b0,0x205b2e05b0037e0,0xb000b041e00b00b,0xfbfb4b3e25e0400b,0x3df9b54b4b004b4b,0xd2b002b9b4b59bf1,0x2df4b3b773b2d222,0xb7b4ba4b9b4b006a,0x2d4b2b004b7b4ba4,0x44b74b74b9b4b22,0xb02021e00b044b0b,0x2b1e05b4b004b004,0x44b0b20b244b5b,0x729b3b0702b02010,0xe91df2e0501e522d,0xb00db405bdb405b0,0xf0c80df035353e2d,0xa0c80df052e00c2d,0xdb7b07b0a07b0a0,0xbdb00053533e2db0,0x200020dbdb1e0d,0x5bdb003000903df0,0xb00b0205bdb1e0,0xdb0db0030009b00,0x92e01e93e20db0db,0x1e91e21e092e050,0x7b07b0a07b0a0a4e,0x6e027e01e93e21e0,0xb05b05b00b00b05b,0xe030009b05b00b00,0x2428202021e53e27,0x1e25210050b2420b,0xb2a2a22200223535,0x3e250017b27b2a27,0x23e00b2000b25353,0x21e05b2020200200,0x22232229b20005b,0xeb88eb3e2010102,0x1e00b0400b04082e,0x7b0a0a4e01e81e2,0x8eb3e21e07b07b0a,0xb2e05b6e025e08eb,0x9b0000b00b0205,0x453002e53e27e030,0x5532253005334533,0xa335007a2df33553,0x2df350037b5a37b5,0x430043535335229e,0x5b300300302023e0,0x30b20b29b35b31e0,0xb303306302010003,0x4032e01e323329,0x4e01e31e21e03040,0xe07b07b0a07b0a0a,0x5b2e039e01e33e21,0xb00b0205b2e0,0xb88bb3e27e040403,0x1420b2420b22002b,0x13df81e1df2e2100,0x2a2220022d02df80,0xbb7b27b2a27b2a,0x2000b28bb8bb3e21,0x202020020023e00b,0x229b20005b21e05b,0x2201010020022232,0xae42e2e03dff03df,0xe4e02df8783e21e1,0x47b27b4a47b4a4a4,0xbe40b4440b2e426e,0x20b2225b202025b2,0xe13e232229b2020b,0x400b2e0501e53e21,0x35351e21e0400b0,0xa3e01c2df0180df,0x21e07b07b0a07b0a,0x35e027e05bb5bb3e,0xb00b0205b2e05b00,0x3e27e030009b0000,0x13df220745450003,0xc2df0380dff02df3,0xdd2df077c47c4002,0x4340004229b0300,0x1e0db303031e022e,0x23e01e270fdb19f,0x7002e3222e031e02,0x2236003475349b53,0x9b33413df332e1df,0x7b3a79b3008a2df7,0x2ae2df730067b3a7,0x34d9b00471e39b32,0x33300702023e034,0x600a53df09b05b60,0xb20b29b3b5b5b9b,0x60201000d11df9b,0xe42a1f329b3b0030,0xdf3cc942df36363c,0x9b3339b30f1df3e1,0xf7b4a47b4a4a4e4,0x4304fe480f6e47b8,0x60b8f0813df5b644,0xbccd03dfc03df5b,0x339b9b6afe9f0bcc,0x36211df6cc609b53,0x9bb1f33913df9b63,0x405048f2e0501e5,0x4d035351e21e0400,0xa04d052e03c2df0,0x21e07b07b0a07b0a,0x200029e053533e,0xb2e05b00030009b0,0x409b0000b00b0205,0x3e2821e83e27e040,0x1df8a13df81e12ab,0xc3e2a42df26bf2fb,0x2df2ab3e24c2df2b,0xb8ab1e1bc282e2ed,0x15e259f5e217e28a,0xe0df2229b2221222,0xb220b2e03df2e21,0x3f2e21abf1e1220b,0xf5e13df52722232d,0x13df822b42df231a,0x25c2df2bc012df8b,0xc4bc2322fd2df272,0x21228ab8ab227c47,0x34e2040e0df40204,0x209b3b22121201f,0x3df2202089f99f2,0xe29b3b220b0b20bf,0xbfdb010db2220c31,0xd3f33e231e1070f9,0x51f1df3737535332,0x773336c2df71e353,0x37c47c4343733535,0x434339af766557c,0x3f88013df1e60304,0x42e3413df3313dfe,0xdb3603043403043,0xf3c13df3b13df0db,0x2e65523232d13d,0x1169956995660069,0x6009a2df99669669,0x97b6a97b6a960069,0x900491e01e696119,0x5b60602b0101004,0x600601010b05b60b,0x5b90b10b15b600,0xe052e01e51961990,0x1122155b0405b042,0x7b0a07b0a8e03535,0x5b4e05353152211,0x10035e01be05b00,0x100300060000b00b,0x115110015e421121,0xf97912212b1df151,0x7b4a47b4a8e4112d,0x45b40b45b8e412e4,0x1005b2005b17e40b,0x19b1444010100200,0x4b994b21121e1311,0x12213b1df2e056e0,0x7b0a8e0212df92b9,0x4b94b1122117b0a0,0xb05b00b05b4e09,0xb0400d60df5e019e,0x10030009b0405b05,0x775660065e421121,0x7665e1df1169b756,0x7b4a47b4a8e49b66,0x45b4445b8e49b2e4,0x101005b6005b69e,0x70b10b19b7006006,0xe01e617619b74447,0x2215b1df2e0502b6,0x7b0a07b0a8e01e61,0x5b4e01e6112211,0xb012e07002ee05b0,0x405b05b040000b00,0xb2e0cb05e4211211,0x61e1cb05b0005b0c,0xa4abe49c2df4441e,0x412e47b07b4a47b4,0x4445b2e4f80df0ae,0x1000104e402e405b,0xb010007000cb000,0xe1003000cb0000b0,0x5b58101051002e53,0x51551550b15b50b1,0x1a15001150011353,0x15117b17b5a17b5a,0x41100100535315,0x5b1010101010041,0x101001001005b10,0xc31e1023df9b111e,0xb05b086e01e65e10,0x8e01e61e10b05b00,0xe17b07b0a07b0a0a,0x1be0400044e01e63,0x1e05b05b010095e0,0x1000c31e0123df9b,0x6005791df002e53e,0x2dfe50df85153535,0x535006e50df500aa,0xe50df515be2df853,0x30601010309b1e0,0x9f311023df9b0101,0x335b530053002e5d,0x35533553515335b5,0x350033500ba2df33,0x5ce2df37b5a37b5a,0x431e055335533351,0x3009b30101004300,0x101005b3005b3003,0x10b19b3003300630,0x1133119b3000330b,0x5b0005b036e01e3,0x7b0a0a8e01e31e13,0xe01e33e17b07b0a0,0xe030001ee0400044,0x50df31e00b00b013,0x5e43e1005b005b0e,0x155b0005b052e050,0x4a47b4aae4353515,0x5b4445bae412e47b,0xb010035e0108e4,0x63e100300060000b,0x5b10b1100110011e,0x112e62e15b10b1,0x7b1a17b1a1100111,0x4100411e01e63e1,0xb1005b1010101010,0x11e0101001001005,0xe1323df61e131116,2]) (by decide +kernel)
def n36_d8_6 := decStates xRoots6 wBank 9 42 [0x3e391fe903ffd47f,0x61fc002e2fc002e2,0x1fc7f9f0fe3b1fd2,0x7f00034bf000349f,0x1800bf018009fa58,0x6100017e100013e0,0x27c0c002fc0c0027,0x4f99c004f88400,0x51fe923fb947f340,0x7d87f9d0fe051bc0,0x3e061fc203f80c7f,0x45b8e4770f8ee601,0x1a01a5b9fc77340b,0x7703000b70300097,0x42ec5a3d8e07b030,0x19c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l8_6 : LevelN true n36_T 8 n36_d8_6 := n36_g8 (decHints n36_P 3460 [0x5b00b2e052e01e5,0x8e0353515155b00b,0x31515117b0a07b0a,0x1be0400042e0535,0x60005b05b010035e,0x36002e33e1003000,0x1135b6535b653600,0x300ca2df66336336,0x67b3a67b3a630066,0x600461e01e363119,0x5b603060101004,0x1010035b3d50df6,0xb10b16600333006,0xe01e516319600096,0x5b0005b05062e052,0x52e064e035351515,0x1515117b0a07b0a0,0x1be0400046e05353,0x1000300060001000,0x5b05b060000b00b0,0x93e182e11e63e100,0xde1c42df16196961,0x1112ae1696982e19,0x2e1911195e19ce12,0x110b0b110b1323df,0x6136565161113161,0x156563116111e611,0xb3e1010121211e61,0x1934e105b65b0105,0xb611010661010661,0x1931e196110b0b10,0x20021e91633e1311,0xb91e2cb2e2521001,0xa210012200222b92,0x3e27b27b2a27b2a2,0x25b00b21e09cb9cb,0x202020020025b00b,0x1002002405b2405b,0x45e23222cb21e010,0xe2cb2e052e0cb05e,0x47b4a4aae42b9791,0xb8e422e47b07b4a,0xe0208e45b40b45b4,0xcb0005b05b020075,0x67002e63e2003000,0xcb56723dfcb56600,0x662b666e1df226cb,0xa76006cb600cb79b,0x9b622cb77b6a77b6,0x5b0465b0471e01e6,0xb405b60060070202,0x700602014075b64c,0xcb0b20b2cbcb0076,0x422b629b2b00069f,0xb2e050cb2e0cb05e,0x7b4a4ace41e61e1c,0xbce412e47b07b4a4,0x1000108e45b4445,0xb010007000cb00,0x1005b05b0cb0000b,0x821e19c11e21e93e,0xf9423df97b1df2e2,0x26c2e2b32df21c1d,0xab26c2e12e2ac2df,0x9abbc282e25e2df2,0xe12100fe215e29ab,0x279f2229b4e219c1,0x12b22b2220b20b2e,0x60bf6523df62b223,0x2df22b312df92b92,0x226e2df272b122bc,0x9ab9ab226464bc23,0x5b213e204041e212,0x72e12205b2b5b010,0xcb2b2020cb2b219c,0xe29b2b220b0b2020,0x622b63e262220c31,0xdb00070fdb1e01e,0x370df01e63e20cb,0xa0db00db2e0cc2df,0x3e27b07b0a07b0a0,0x1e0dbdb00dbdb1e6,0xdb00db02db8e02,0xb00b020070fdb,0xf2e83e20030009b0,0x889898891df8a13d,0x4cd32df89b9b889b,0xe9b4c84c88d42df,0xc6f8c6f8da2dfc6f,0x8884c889b89b8989,0xf2df3f2dfabc6f4c,0x9bcc6f88abc6f882,0x533df9b907f423df,0x703df4c884c9b77f,0x1dfab09f2633dfab,0x9b53df733df99283,0xf9998899b97fc5f9,0x53f4c1bbf991833d,0xdf923df4c4c8884c,0xb4c0b84c4c0b8823,0x4c39b3b9b39b3b30,0xb3b83b3b4c3e42df,0xbea2df9b3b9b84c9,0xf2df79b4c39b39b9,0x89bbc9b3735f2df4,0x79b49f643df9b89b,0x69bb0f933df9b272,0xf9b6d53df9b843df,0xb9a33df916169bb5,0xca23df4c8851e39,0x53f34c380b30b30b,0x88384c34c0b0b9b8,0xf2e2ab9b9bab0b0b,0x5f533df9b1e10a1d,0x2e282e2e32df29b7,0x2dc2df2140df2dbf,0x4e29bab9bab1e12e,0x2bc282e27f2df2ab,0xe21d5f1e1ae29b3e,0xe2ab2215f212e212,0x9b1a1df20b2220b1,0x2f32df9b93f643df,0xdb33df9b6f1df223,0x9b722ec2df23b9be,0x23228f2df27229b7,0x29b3b29bab9babbc,0x1012e29b3b2e2020,0x272e12210a5f9b10,0xf72220b20b222427,0xb2ab31e20b0b2215,0x9c2e19c2e11e90b0,0x1042df11c9733df9,0x6c4e18f1df2e182e,0xab4e191c91c6c2e1,0xfe1bc182e19f2df1,0xc9c119b112111201,0x110b1e19113cbe19,0x6843df61c111c0b1,0x11c93c91c113161c,0x71162b62b1c113b1,0xc91cbc1311af2df1,0xb2e121210102e191,0x3b4e10109c1c19b3,0x16161119c1c1e19b,0x3c61110b10b1115b,0xb0b1931e10b0b11,0x53636373b13df2e3,0xb9b38338339b534c,0x6750df3730b2df79,0x34c3834c83737363,0x83ab383ef2df0cab,0x7b33df7672b6bc0c,0x7ab323ab74c8879b,0x3c3c66c53df3c662,0x331693139696869b,0x3823df0c4c4c8883,0x21e30b4c0b84c30b,0xb3933df31e1e7f2e,0x2912df2e282e2329,0xf2ab4e237371e13e,0x242e2bc282e2ff2d,0x212e213c1e15e242,0x220b1e2bd223212e,0x33df39c6e11e30b2,0xbcf2e182e1311c3a,0x3df1ab4e137377e1,0x1112ee1bc182e110,0x8e15b9c5b1115b12,0xe40b1110b1e19113,0xb536113444b63df3,0x1df6c1df53a43df4,0xa8e41e3bd322337c,0x8e4bd2e47b4a47b4,0x6015b69e40b4440b,0xc44413161221015b,0xc0b2022330b0bbd0,0x82e520c30c332bd0,0xb8550b855656585,0x2df8835835855855,0x87b5a8565685852b,0x9653538585887b5a,0x3371e80848084869,0x68686085b6085b67,0x83330b0b88555633,0xe380c38333880b83,0xc0b3636373c13df2,0x8339b3c1df0b34c4,0x3833837e1df8334c,0x36780df3733b2df7,0x3a77b3a7e2dfa736,0x2df4c787b780df7b,0x3780df4c337833de,0x70d33df47672b61e,0x4c784c8770121df4,0x603c5b67337331df,0x63c9664c86603c5b,0xb0b4c4c33369339,0xdf0c4c4c0b858333,0xe34c80c34c333823,0x3df3636373d13df2,0x33662df34c1df3e3,0x80df3734b2df730c,0xdf3738e2df736367,0x33df7672b61e3780,0xc63c67337221df7f,0x823df0c60c333c63,0xdf202021e34c0c33,0xc1df2e25210013a1,0x12200221e31e2329,0x27b2a27b2a2a2100,0xb21e01e33e27b,0x22022002002000b2,0x2002005b2005b20,0x2420b0b221e01010,0x11e320c33e20b242,0x5111519c10101100,0x111e31e131ac1df1,0x17b1a1a110011100,0x1001e33e17b17b1a,0x1010100410041100,0x15b110f1005b1010,0x110110011100100,0x15b115b10b0b111e,0x13df2e310c33e10b,0x84c336363991df3e,0x8339b830e9b4c833,0x3c6f36b2dfc6f9b3,0xf4c3834c83636c6f,0xac6f7b3a6f2dfac6,0x23df61e37bc6f7b3,0x803df4c884c6e2f5,0x1df4bc0df0743df4,0x5b696869b339b093,0x60411df5b60943df,0xce33df4c4c69339,0xc334c9b30b3330b8,0x8583330b0b4c9b84,0x4a1df2e079b9b70b,0x7f1df2e0501e21e0,0x2df0140df09b779b,0x7b0a0a03e26e0fc,0xe022e01e77b07b0a,0x4e05b0005b7e09b6,0xb003e20b0000b02,0x2e01e60b0400400b,0xf2e0501e19c2e09c,0xc2e06c4e01e69f1d,0x7b0a07b0a0a03e16,0xe040004ae01e67b0,0x9c1e09b4e0100014,0xe15b0005b010009c,0xb05b005b00b0b003,0x60653df057002e50,0x8b2df7353585153c,0x2df85006b80df500,0x5353b80df515ee,0x30701013c00953df,0xc33df0c030601010,0xdfcb00cb5e410c31,0x7762df9e1df11142,0xe40d2df444412df7,0xdf6e480f2e480f7,0xb01011e408f2e4f8,0x71e43dff43df070c,0xa91df002e511c0df,0x50df353585156005,0x6d50df5009b2dfd,0xd50df515fe2df850,0x309b01011e05353,0x1453df9b03060101,0x10e5b1e01e3173f3,0x1e33e1de0501e33e,0xdf5e0300010afe0,0xe5b1e0103e12e0d5,0x1342dfcb00cb5e40,0xf8e49b779bbe1df1,0xb0101de480f2e480,0x43f71853df9b070c,0x1e61e12b6e01e61,0x1d2df072e0f62df,0x90f073e01e63e18e,0xe0400046e0100e5b,0x4004043e0700013,0x10f0e5b1e0103e10,0xdf11222df10f6c6c,0xf9b39fb53df9bb91,0xfa0fa0f11442dfa0,0xdf10faf1df11252d,0x9b6c9b10f6c11cb2,0x6c10f6c11a0f6c6c,0xf19b10f6c11bf2df,0x9ca0f55fa0f6e1d1,0x2df3b6c6c3b1e10e,0x3df9b9b3b2bf1132,0xdfa0f9b3b85f9bd5,0xc111ca0fa0f11542,0x1f9bc53df9b9b3b1,0x6c11db2df3b9b3b6,0x3b9b3b6c3b9b3b9b,0xf3b9b6c11a0f3b6c,0x3b9b3b9b1c11cf2d,0x19b3b6c3b9b3b6c,0x119b3b5e10187f9b,0xb1c3c9b9b11c0f9b,0xba0f9b9b6e15b9c9,0x9c1c119b3b1155f9,0x96f10f6c6c10f11,0xdfa0f11a0fd91df0,0x3c3c9bbf1df00352,0xf6c00eb2df10f9b,0xf6c10f6c11a0f6c1,0xb6c9b10f6c00df2d,0x103c09b2e01016c9,0xb1a0f3c110f9b100,0xdb02e509c9c0a0f9,0x20af5db00dbe91df,0xdfc80df353586f82,0xb00dbc80df5007d2,0x3c80df5220f2df8d,0x3df0202db00db535,0xdb0db0db0db030f5,0x29f32263df363df0,0x225600548f002e52,0xd500cd2df4d35358,0x4d5221f2df850064,0x309b02021e05353,0x2863df9b03060201,0xe21e01e433427bf3,0x40040043e0501e33,0x443434224224040,0xd5e039e0440003df,0x203e20db00dbbe04,0x4441e0]) (by decide +kernel)
def n36_d8 : List (List Nat) := ((n36_d8_0 ++ (n36_d8_1 ++ n36_d8_2)) ++ ((n36_d8_3 ++ n36_d8_4) ++ (n36_d8_5 ++ n36_d8_6)))
theorem n36_l8 : LevelN true n36_T 8 n36_d8 := (LevelN_append (LevelN_append n36_l8_0 (LevelN_append n36_l8_1 n36_l8_2)) (LevelN_append (LevelN_append n36_l8_3 n36_l8_4) (LevelN_append n36_l8_5 n36_l8_6)))
def n36_x8 := toC16 n36_d8
set_option maxHeartbeats 0 in
theorem n36_len8 : 330 = n36_d8.length := by decide +kernel
def n36_d9_0 := decStates xRoots6 wBank 9 29 [0x7e0e17cdc3f8f87f,0x63f8747f150fe0e1,0xd0fe531fd4a3f8b,0x7c0e3f83c7f330fe,0x7f010fe4f1fc143,0x151fc4c3e8047d09,0x78b87f020fe5a1fc,0xfe001fc002f8347,0x1a07f338fe21]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l9_0 : LevelN true n36_T 9 n36_d9_0 := levelStep_fast (nl := 330) (nx := n36_x8) (decHints n36_P 2652 [0x7b57b5a5d70df0c5,0x5470c5f81df745a5,0xb80c55b60c53c65b,0x50c0c36c1df80b50,0xc585856565759d2e,0x575d0f70ccd30c30,0x58540f85656580df,0x87672b65353580df,0x63369686733751f8,0x51df44480c33dd0c,0xb47b4a4c51df444f,0x5b4443c45b1e4a47,0x445c1df40b40b444,0x6344461f3e4560df,0xfce41e3f0f3bd363,0x63c63c60c00fe480,0x60f0e0c33ed0c633,0x500df5d5d0c50f0c,0xc3c0c11f0cf6f0c,0xd5d500df0bfd0b3c,0xdc0f03f71f500df5,0xf1e0b3c91f42f3ca,0x5d500df5d21f500d,0x5d500df5d3c500df,0xb3cb0f52f3c3e0b,0xcf30c3d7f30c35e,0x1df743a37b37b3a3,0xc33c65b3470c309,0x2f2e31e0b0c0b5b6,0x381f31e0b6363733,0x37322f7e0f30c30c,0xdf33e0b3636500df,0x72b65d30c35d3500,0x70c30c3f2f71e0b6,0xc30c33c61e0b01f,0xb2e0bfd0c0b0b3c6,0x7b7ba80df5a00e5,0x40c71dfa1c0df57b,0x7d1df291dfbc0df0,0x5b881df427f023f0,0x10b00b182f05b65f,0xf0c7bf3b1f09a1df,0xdfca1df25f30c0f7,0xf0e5b05f002e5ba1,0xd3f85153f50e5b65,0xf50015fa80df3535,0xf51573f81e5ba80d,0xb09f5b5b5353a80d,0xe5b03043f01010e5,0x444191f3155f29f5,0x4a4341df444261df,0x445b41e5ba47b47b,0xc4444a1df40b40b4,0x1e5b5e46a1df4440,0x67f7792f37f1157f,0x2e41e5b2e4a3f444,0x40e5b40e5b1e480f,0xf93f5e5b1e4c9f2e,0x1df982f01b0f7175,0xb9a0241df933f036,0xf0391df040a97b07,0xc1f01e5b0b5b40e4,0xf002e9e7f90c00c9,0xe0b0e5b77f5b5bd6,0x83f360dfd2f93c91,0x3e0b1e5b360df900,0x49f5b5b93c9360df,0xb03c047f1e0b0e5b,0x1f03e0b4e5b0b0e5,0x7b6a03c6a1f03c6b,0x40d4f03c040a67b0,0xb00b1c1f05b0c5b,0x5b2b002e60e5b3c1,0x87f2b1e6d1f1161e,0x9f2b1e5bc50df600,0x1e5b1e6c50df6115,0xb0c4e5b0602b0101,0x413c610e0df9b0e5,0x7b07b7b41f41fa1e,0x7cb5f0971dfa9bf4,0x5b023f03a1df05b0,0xf0faf20b00b2b3f0,0xf4691df30c00c3c3,0x44f4b5f044441f41,0x594f822e6f560054,0x40441f444abf4353,0x441f41f42c5f441f,0x40404040441f441f,0x5f97f03060201040,0xdff5fb3f02c0f32d,0xfa4dcf74f99f0561,0xf47b07b7bc60dfa8,0xb00e0b871dfaaf0d,0xb5b0e4f05a1df05,0xf0c00cc8fd9f00b4,0x44a8fa8f4191dfb7,0xd60df06f4062f0,0xfa4f54f1e0bd60df,0x60df444b9f4c2f51,0x4a8f43e0ba8f404c,0x40b0c9f463f04a8f,0x60df1e0b04042e0b,0xc3f03e0b0d60df0d,0x41df789f0761df7,0x47b07b7b460df7a4,0x60df0c0771dfae1f,0xb0d4f07a1df05b05,0x81df20b00b2d9f05,0x2b400449b9b1e4c,0xb779b02f2212f2b0,0x404460df444f4f49,0x4460df9b42b4f42b,0xc04404040404747,0xf9b0702b02010c44,0xb4a47c44201f7235,0x58f445b1e4a47b47,0x40b4445b5b1e43af,0x4440c444461df40b,0x3fcb444f6e4661df,0xbbfdcdc19fcb05fe,0x16f444411df778bf,0xe4f80df6e480fbe4,0xdccb444e9f4406f2,0x7ff3f2b77cbd6fcb,0x7b8a80e0bdcad77c,0xfeaf84211dfa87b8,0x1df85b94899f1e0d,0xb56f0b5b833f9aa,0xc30f0c846f221df,0x86cf5cf2e8161df8,0x9d3f814f98bbf94f,0x8b21df82e0b56f0b,0xdf83cf880df521df,0xe0b8989880df8880,0xdf98880df8880df3,0xdf7af1e0b937fa21,0x4f91e0b02ff0fc21,0xa30c0c33e0bd1f90,0x91df349ba37b37b3,0xa1df35b64389f9b7,0xb346f9b5b3a1f6d,0xdfacf3051df30b9b,0x3411df308f2e3d70,0xacf3521df38c3636,0xf37cfb6f0ccd30c3,0x1dfb6f3636b6f3b6,0xdf61e3b6f3b6f333,0x2f8c8c9af667f631,0xf6d2f68c69b339bc,0x8f9b6650df33650d,0x4a441f449be0f332,0x1df45b1e4a47b47b,0x40b40b4445b444ea,0x1df4440c444b31df,0x565652e48af2e4c3,0xde480fce43535858,0x1dfe31df63369686,0xb5a50e0b871f33d3,0x1df941df45a57b57,0xbf65b541cfb3f5a9,0x50b56f0b5b682f53,0x2e58cf30c50c3ccf,0x9fe6f5e41dfa41df,0xf3e0b653f5baf651,0xf59cf980df353556,0xb5656980df5980d,0x657fb41df653533e,0x1e0b12f3318f1e0b,0xbecffcf0b0b6336,0xbd70df5a50c0c52e,0x1dfa011df57b57b7,0xdfa51df451df4511,0xf6afc3f58d1dfe91,0xdf65b5e11df4d11d,0x1f50d1df2b1df951,0xb8ccf55b5b2cf6b,0xb6facf3031df80b5,0x65658bf5551df2e5,0x30c50c851df38585,0xdf5151dfd70dfacf,0x8f85656d70df5d70,0xdf65353d70df5853,0x4f88351df692f651,0xb633696869b339b5,0x1dfa881f33751df9,0x71dfa61df4ae5f96,0xfb61df8b16f4abf5,0xdf3cf6b6b9cf8b15,0x7b7cfd0f071df151,0x8ba471dfc61dfa0e,0xfa7fa6b861dfaf8f,0x1df484fa171dfa45,0x6b48ba3f4671dfd6,0x8bf4f4271df4b9f4,0x8b371df8b83f8b6b,0xf6be61dff61df87f,0xdf4a8d8da6b21f22,0x81df670df4c5ff71,0x38f1e0b670df73f0,0xdfa331df40f281df,0xb8da8daa9f4a4861,0x4181df48da8da0e7,0x4381df41e0b670df,0x81df670df1e0bb4f,0x4e43e0b59f670df4,0x81df1e479f4991df,0xdf1e0bcb11cb444a,0x861df4a49af77351,0xb7e47b47b4a47b4,0x1df45b40e0b1e43e,0xc4440b40b5b4446b,0x44b81df44b8f4440,0x71cb1e0b2e43e0b4,0x5f4d91df4e43e0b1,0x8fcb43f66fcb3e4a,0xa49b779b7af2d2d1,0xe480fce47b4a47b4,0x42d1df8b1df445b5,0xf40b40b4445b5b1e,0xe40c7e4460df4417,0x2b77cb47fcb2dcb1,0xc7c49bf2f77caf9b,0xf2e4b5f048af447,0xe41dfa41df70f007,0x1df551df6cf5cf22,0xfa61df7c408f9d1a,0x1dfa47c47c44571d,0xb7ca47b7cb71dfa7,0x71df47c47c47b7c7,0xf07c47c47c7c47cf,0x470f04070f4b5f41,0x1df0462f040a81df,0xbb1df05b0061f49d,0xb0891df25b039f0,0x2bfb91df99f00b2,0xf020189f00cb2f0c,0x248f0a1df070f070,0xbe3f002e6203f32f,0x11baf62e5b65f1e5,0x61dfe80df1e614f9,0xa61e5be80df600b,0x611081df97b6a07b,0xf0401e5b1e6e80df,0x6f010195f040bb1d,0xf2e5b65f5b5b0606,0xdf10e5b4af5b5b77,0xdf633f00b10b0fa1,0xdafa1f00c60c01b1,0xf90f4142f613b1df,0x5b09f1e5b4004490,0x3f0bb1df0441dfcb,0xf22b41df121dfcb2,0x1df2b2b651dfa21d,0x671dfd61df90f463,0x90f5b5b90f490f44,0xe71dfd71dfa40e5b,0xf47b90f7bcba47b0,0x42b490f90f42181d,0x81df42e5b41e5b2b,0x45b5b040463f040b,0x5b78f5b5b49f2e5b,0xf00b20b05b1df20e,0xccb0c07b1dfcbe4,0xb29b1dfab1dfd4f0,0xf20fbcbc20f252f2,0xf9cc7fd5f48fd31d,0xb1dfaaf9c55f3b1d,0x1e0becf0b4cf13fc,0xfbc20fbce61df20f,0xc20fbc20fbc20f20,0xb1df9c3e0bbc20fb,0xeb1df981df9c75f9,0xf1af9c1e0b69fc4f,0x2e0b85fe8f9c4d1d,0xdf20fbcbc20f0bfd,0x9cf3f97f0a1dfe31,0x1dfccf9b9c29fdaf,0x46f9bf1f72f4bfdb,0x751df9b1e0bfcf0b,0xf28f9bdd0c0bf0c,0x20fbc20fbcf61df2,0xbbca9bbc20fbc20f,0xf9b3e0b7bbca9b7,0x9cbcbc20f9bbcbc2,0x1df49b9c93fab1df,0xd9f9b4d8fcc1dffb,0x3c1df0ccaf9b1e0b,0x1df5b9b35f9bed0c,0xc6d1df5d1df2af1c,0xe0bc1f9b5b64f5b9,0x9c9c4c1df0c9c9b1,0xc6e0b0c0b0e0df9b,0x31a1df2e30b0bfd0,0xf3b21df34c363637,0xb6f30c30c30c851d,0x680df373071df70c,0xdf373281df73636,0x7b3581df0ca2e368,0xc7672b67b0c7b3a3,0x430c3477337a4f74,0xc333c63c64c607f7,0xc3c65b30c35b660,0x7c1df0c4c0c330bf,0xb4c0c30b38c1df0c,0x443340c0c30b0c0,0x236003e9f409d1df,0xc0d51df2e3c21df2,0x271df4831df30c00,0x1df43404560df444,0xa43434560df34238,0xf7b3a47b0681df0c,0x44040404047b560d,0x10c460df00c0440c,0x5b00c05b00306020,0x220c323c1df0c3c0,0x440b20c00b09c1df,0x5b4af5b5b7002e34,0xe51df2e304f1130e,0x1df7931df30c00c0,0xf71e5bf50df30037,0xa2e3f50df311481d,0xc7b3a07b0781df0c,0x10e5b78f5b5b7b0,0x2f0400c040030701,0x5b0c6e5ba0f5b5be,0x10c314c1df0c0c5b,0xb0b10c00b0ac1df1,0xe5]) n36_cfg n36_l8 n36_len8 rfl (by decide +kernel)
def n36_d9 : List (List Nat) := n36_d9_0
theorem n36_l9 : LevelN true n36_T 9 n36_d9 := n36_l9_0
def n36_x9 := toC16 n36_d9
set_option maxHeartbeats 0 in
theorem n36_len9 : 29 = n36_d9.length := by decide +kernel
def n36_d10_0 := decStates xRoots6 wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l10_0 : LevelN true n36_T 10 n36_d10_0 := levelStep_fast (nl := 29) (nx := n36_x9) (decHints n36_P 51 [0xb91fed21f01f1e7b,0xf0b0bad5b40f22f5,0x7bc0f30f03fe0fb0,0x5b5e7b81f6e7b71f,0x1f0b0b50f5b9df2f,0xb5bb2f51f32f60f6,0xff0f5b42f5bdd5b0,0xbcdd0f0b11ff6]) n36_cfg n36_l9 n36_len9 rfl (by decide +kernel)
def n36_d10 : List (List Nat) := n36_d10_0
theorem n36_l10 : LevelN true n36_T 10 n36_d10 := n36_l10_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 11 := lowSearch n36_B n36_l10 (by decide +kernel)

def raw : Nat := 16927342173059219461
def wit : Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [12, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n36_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 17) (p3 := 25)
    (by decide +kernel) (by decide +kernel) n36_B n36_L h hlt

end PEqualNP.Outside.V_meta_129296__k13

theorem PEqualNP.Outside.V_meta_129296__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927342173059219461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927342173059219461 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129296__k13.upper, PEqualNP.Outside.V_meta_129296__k13.lower⟩
