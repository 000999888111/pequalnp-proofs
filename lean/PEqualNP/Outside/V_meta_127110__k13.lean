import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127110__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 17361641481138401520
def w5 : Nat := 18446744069414584320
def w6 : Nat := 67555025218437360
def w7 : Nat := 17294086455919964160
def w8 : Nat := 17216923606038006988
def w9 : Nat := 18374966855136706560
def w10 : Nat := 280375465148160
def w11 : Nat := 12249977906276641280
def w12 : Nat := 4042322160
def w13 : Nat := 12297641735351828480
def w14 : Nat := 18374686483949813760
def w15 : Nat := 18446742978492890880
def w16 : Nat := 71777214277877760
def w17 : Nat := 6149102336926023680
def w18 : Nat := 4278255360
def w19 : Nat := 17361641477096079360
def w20 : Nat := 47851476196393130
def w21 : Nat := 6125175870115086080
def w22 : Nat := 187647121205930
def w23 : Nat := 18446744073692839680
def w24 : Nat := 67818908009165040
def w25 : Nat := 12297828652328593920
def w26 : Nat := 264913582878960
def w27 : Nat := 17361641477111808240
def w28 : Nat := 281470681743360
def w29 : Nat := 67555029245030640
def w30 : Nat := 3689348595698578176
def w31 : Nat := 71776119077928960
def w32 : Nat := 11574427654092267680
def w33 : Nat := 14766965554206919918
def w34 : Nat := 18446742974197923840
def w35 : Nat := 3689348814738567936
def w36 : Nat := 17361640450346250240
def w37 : Nat := 18374967954631622400
def w38 : Nat := 67818908009103600
def w39 : Nat := 71777218556133120
def w40 : Nat := 18374686483949879040
def w41 : Nat := 18374966855388368640
def w42 : Nat := 72056494543077120
def w43 : Nat := 723401728380766730
def w44 : Nat := 17294086455935693040
def w45 : Nat := 17361376567555584240
def w46 : Nat := 57421771435671756
def w47 : Nat := 18446479155831767040
def w48 : Nat := 1225035174023017216
def w49 : Nat := 12297829379609722880
def w50 : Nat := 17361377598347673840
def w51 : Nat := 12249790990726004480
def w52 : Nat := 48038393173158570
def w53 : Nat := 5832250510525092080
def w54 : Nat := 18446742978492825600
def w55 : Nat := 18374966859430690800
def w56 : Nat := 18374702976624234240
def w57 : Nat := 18398892593229332480
def w58 : Nat := 280379743338240
def w59 : Nat := 6917353101485670400
def w60 : Nat := 17361376567555522560
def w61 : Nat := 18446463693949501440
def w62 : Nat := 6196766165990113280
def w63 : Nat := 18422817605466914560
def w64 : Nat := 18446462598732840960
def w65 : Nat := 263882790727680
def w66 : Nat := 1080880403494997760
def w67 : Nat := 6148914326164296960
def w68 : Nat := 6872316418017198080
def w69 : Nat := 11529390972207169280
def w70 : Nat := 12252792698994076170
def w71 : Nat := 17316604797659443280
def w72 : Nat := 18441958780061024204
def w73 : Nat := 18446463633819894000
def w74 : Nat := 263887068921600
def w75 : Nat := 1157478087220277296
def w76 : Nat := 5787390436101386480
def w77 : Nat := 14757394382794312704
def w78 : Nat := 18374967890207113200
def w79 : Nat := 18374967950353367040
def w80 : Nat := 1034834473200
def w81 : Nat := 67555025202708480
def w82 : Nat := 11529390970613309440
def w83 : Nat := 17216923752066895086
def w84 : Nat := 18446742978476179200
def w85 : Nat := 186916976765440
def w86 : Nat := 12320160764286075120
def w87 : Nat := 18398893327652028160
def w88 : Nat := 18446463698244403200
def w89 : Nat := 18446726485818470400
def w90 : Nat := 1030792151280
def w91 : Nat := 264917625139440
def w92 : Nat := 280375465082880
def w93 : Nat := 3679778665530405632
def w94 : Nat := 3689348595695235840
def w95 : Nat := 5832426431043338480
def w96 : Nat := 12297642465496268970
def w97 : Nat := 12297828652328550400
def w98 : Nat := 17294086451893370880
def w99 : Nat := 18379189044211875840
def w100 : Nat := 18446742974450568960
def w101 : Nat := 67818912035696880
def w102 : Nat := 11596770073971261680
def w103 : Nat := 17294087486712115440
def w104 : Nat := 18378908608601456640
def w105 : Nat := 18442521884633399280
def w106 : Nat := 18446463333172183210
def w107 : Nat := 37529424241186
def w108 : Nat := 281470681808640
def w109 : Nat := 47851479048563370
def w110 : Nat := 67553994426286320
def w111 : Nat := 71776123356119040
def w112 : Nat := 72057589742960640
def w113 : Nat := 1229820467670430464
def w114 : Nat := 5764871407167139840
def w115 : Nat := 5787390434753904640
def w116 : Nat := 6125175868688957440
def w117 : Nat := 11529390971971236080
def w118 : Nat := 11574251046384496880
def w119 : Nat := 12249977903424471040
def w120 : Nat := 18446649520004508160
def w121 : Nat := 18446743042900688640
def w122 : Nat := 263886817259520
def w123 : Nat := 263886832988400
def w124 : Nat := 1081144286285725440
def w125 : Nat := 2459565876494606882
def w126 : Nat := 3688504170768249600
def w127 : Nat := 6149102338352152320
def w128 : Nat := 9838263505978427528
def w129 : Nat := 12249977906287782570
def w130 : Nat := 12297817657212313600
def w131 : Nat := 12297829382461893120
def w132 : Nat := 17294087486712115200
def w133 : Nat := 17361377594321142000
def w134 : Nat := 18374686479671623680
def w135 : Nat := 18432332554901966028
def w136 : Nat := 18432388630850633676
def w137 : Nat := 18442520853841248000
def w138 : Nat := 18446744073423211724
def w139 : Nat := 45036687510794480
def w140 : Nat := 67818907993374720
def w141 : Nat := 768438411859724970
def w142 : Nat := 6845575888801652480
def w143 : Nat := 11577242446809702570
def w144 : Nat := 17293822573129297920
def w145 : Nat := 17294104043811041280
def w146 : Nat := 18374686483966525440
def w147 : Nat := 4294967040
def w148 : Nat := 264913582817280
def w149 : Nat := 45036683478958240
def w150 : Nat := 48038396025285290
def w151 : Nat := 67835465108029680
def w152 : Nat := 1085367505901322240
def w153 : Nat := 1152657617521213440
def w154 : Nat := 2449995581255328256
def w155 : Nat := 2459565730465718784
def w156 : Nat := 3689348608580137728
def w157 : Nat := 5787213829741015280
def w158 : Nat := 12249977907634567920
def w159 : Nat := 12297652773417781770
def w160 : Nat := 12297828652317452800
def w161 : Nat := 17361640450346250480
def w162 : Nat := 18374702976624295680
def w163 : Nat := 18374779942438240000
def w164 : Nat := 18377781652132396810
def w165 : Nat := 730144440490
def w166 : Nat := 1095216660480
def w167 : Nat := 47851480228229370
def w168 : Nat := 48027398056878250
def w169 : Nat := 67553994426286080
def w170 : Nat := 67553998452879600
def w171 : Nat := 67817877217013760
def w172 : Nat := 1229782865232859392
def w173 : Nat := 1229820467385204736
def w174 : Nat := 2459565876492378624
def w175 : Nat := 6148915419949301760
def w176 : Nat := 6149101606781583360
def w177 : Nat := 6194138333215457520
def w178 : Nat := 12297828695278266890
def w179 : Nat := 12321568200725626880
def w180 : Nat := 12610095453590060800
def w181 : Nat := 14754017507706719424
def w182 : Nat := 14757395404996529390
def w183 : Nat := 17216958927849057516
def w184 : Nat := 17221992577981533952
def w185 : Nat := 17361377598347735280
def w186 : Nat := 17365019232399323388
def w187 : Nat := 18229723555195321596
def w188 : Nat := 18378925161421209600
def w189 : Nat := 18379470665201811248
def w190 : Nat := 18433180291251883212
def w191 : Nat := 18446463698227756800
def w192 : Nat := 18446742974214635520
def w193 : Nat := 18446744072852786414
def w194 : Nat := 1030792212720
def w195 : Nat := 187647121162240
def w196 : Nat := 280379507408880
def w197 : Nat := 22519028934246640
def w198 : Nat := 23926468237066240
def w199 : Nat := 67730947078881520
def w200 : Nat := 72041097068544000
def w201 : Nat := 723578337436019370
def w202 : Nat := 759431075163933322
def w203 : Nat := 868082074056920076
def w204 : Nat := 1081056325355482880
def w205 : Nat := 1152640029898506240
def w206 : Nat := 1229782938246189312
def w207 : Nat := 3674993371882992384
def w208 : Nat := 3689329904000901632
def w209 : Nat := 3689348594839584768
def w210 : Nat := 5497853135693827148
def w211 : Nat := 5832250513209487600
def w212 : Nat := 6124988955990490880
def w213 : Nat := 6125164874998805760
def w214 : Nat := 6148926415065579520
def w215 : Nat := 11596945993147351280
def w216 : Nat := 11719107999768421026
def w217 : Nat := 12295013902560832000
def w218 : Nat := 12297641735351872170
def w219 : Nat := 12297641736699310320
def w220 : Nat := 12297641736777957120
def w221 : Nat := 12610095452247822080
def w222 : Nat := 14757395465126071548
def w223 : Nat := 14766402595663432940
def w224 : Nat := 16208667199704973552
def w225 : Nat := 17216960989433360076
def w226 : Nat := 17216961135462248174
def w227 : Nat := 17293822573129236480
def w228 : Nat := 17293822573145026800
def w229 : Nat := 17293822573380960000
def w230 : Nat := 17294087482685521920
def w231 : Nat := 17307597460963651632
def w232 : Nat := 17316604793627607040
def w233 : Nat := 17361464872083148880
def w234 : Nat := 17361640446303928320
def w235 : Nat := 17654379923751630080
def w236 : Nat := 17678305657733775360
def w237 : Nat := 17940362863843014904
def w238 : Nat := 18374779942438196480
def w239 : Nat := 18374967954631557120
def w240 : Nat := 18378908604574924800
def w241 : Nat := 18378909639393607920
def w242 : Nat := 18379190079282282240
def w243 : Nat := 18401707385946112000
def w244 : Nat := 18420003542893920160
def w245 : Nat := 18422817601177518080
def w246 : Nat := 18422817604040785920
def w247 : Nat := 18433176979882626252
def w248 : Nat := 18442520849547264000
def w249 : Nat := 18446462603027804400
def w250 : Nat := 18446480186623918080
def w251 : Nat := 18446726481523507200
def w252 : Nat := 18446742978492829440
def w253 : Nat := 18446743038622433280
def w254 : Nat := 18446744069414649600
def w255 : Nat := 15790320
def w256 : Nat := 1426128640
def w257 : Nat := 4289396480
def w258 : Nat := 1030807879920
def w259 : Nat := 1099494915840
def w260 : Nat := 52777413784320
def w261 : Nat := 56294136361728
def w262 : Nat := 175926138699520
def w263 : Nat := 176609055252640
def w264 : Nat := 187647121205760
def w265 : Nat := 280375465086720
def w266 : Nat := 47851476185251840
def w267 : Nat := 47851478880788650
def w268 : Nat := 67553998452817920
def w269 : Nat := 67818912287358960
def w270 : Nat := 71776119061217280
def w271 : Nat := 71776123104460800
def w272 : Nat := 71776123104522480
def w273 : Nat := 72041097068605680
def w274 : Nat := 1148435428713435120
def w275 : Nat := 1152903912689233920
def w276 : Nat := 3472328296227680304
def w277 : Nat := 3679778518645866496
def w278 : Nat := 5764871410103156480
def w279 : Nat := 5787214514240901360
def w280 : Nat := 5787389748906618960
def w281 : Nat := 5787390436101345360
def w282 : Nat := 5832250509167165440
def w283 : Nat := 5832250509182894320
def w284 : Nat := 6124999948254600960
def w285 : Nat := 6125176965331746560
def w286 : Nat := 6148915421375386880
def w287 : Nat := 6149091298860072960
def w288 : Nat := 6193951373273333760
def w289 : Nat := 6196766170268368640
def w290 : Nat := 6845751809319898880
def w291 : Nat := 6917353101501399280
def w292 : Nat := 11529215050095063040
def w293 : Nat := 11574426968244941040
def w294 : Nat := 11574427651397386240
def w295 : Nat := 11595820078744772844
def w296 : Nat := 11596770075313500400
def w297 : Nat := 12249801985842282240
def w298 : Nat := 12249978636421081600
def w299 : Nat := 12259548201515919906
def w300 : Nat := 12297828652328594090
def w301 : Nat := 12297828653676034800
def w302 : Nat := 12297829382472990720
def w303 : Nat := 12321568203588894720
def w304 : Nat := 12659353634660679680
def w305 : Nat := 13889313184910721216
def w306 : Nat := 14754016683072998400
def w307 : Nat := 14757395465129217276
def w308 : Nat := 14757395478010973388
def w309 : Nat := 14766965554204691660
def w310 : Nat := 17216961135462239436
def w311 : Nat := 17289265985899777228
def w312 : Nat := 17293823603921387760
def w313 : Nat := 17316604794975047760
def w314 : Nat := 17361377254750290080
def w315 : Nat := 17361377594305413120
def w316 : Nat := 17361464872083190000
def w317 : Nat := 17361465559277916400
def w318 : Nat := 17361552489416007680
def w319 : Nat := 17361640446319657200
def w320 : Nat := 17361640450346188800
def w321 : Nat := 17361640793943634000
def w322 : Nat := 17361641477101322480
def w323 : Nat := 17365599783380582400
def w324 : Nat := 18082217421769342960
def w325 : Nat := 18374686479923281920
def w326 : Nat := 18374686483949875200
def w327 : Nat := 18374686483965604080
def w328 : Nat := 18374687514741965040
def w329 : Nat := 18374687579166474240
def w330 : Nat := 18374702972346040320
def w331 : Nat := 18374702972597702400
def w332 : Nat := 18374790937554476800
def w333 : Nat := 18374862405810298880
def w334 : Nat := 18374967885928857600
def w335 : Nat := 18379190075004026880
def w336 : Nat := 18379752153062375168
def w337 : Nat := 18397485888349208560
def w338 : Nat := 18398611856975790080
def w339 : Nat := 18422818335600213760
def w340 : Nat := 18432332554952297676
def w341 : Nat := 18432335853436849356
def w342 : Nat := 18442505391958982640
def w343 : Nat := 18446462603027808000
def w344 : Nat := 18446463629524992000
def w345 : Nat := 18446463629540720880
def w346 : Nat := 18446463633819955440
def w347 : Nat := 18446463698227691520
def w348 : Nat := 18446557152437862400
def w349 : Nat := 18446567460359372800
def w350 : Nat := 18446639212082995360
def w351 : Nat := 18446649515709562880
def w352 : Nat := 18446742974197989120
def w353 : Nat := 18446743339270144000
def w354 : Nat := 18446744069425725610
def w355 : Nat := 18446744070840712960
def w356 : Nat := 18446744072098979840
def w357 : Nat := 16776960
def w358 : Nat := 858993408
def w359 : Nat := 2863311530
def w360 : Nat := 3438202094
def w361 : Nat := 4008627438
def w362 : Nat := 4294901760
def w363 : Nat := 691237089520
def w364 : Nat := 734186762490
def w365 : Nat := 1034834411760
def w366 : Nat := 1095216725760
def w367 : Nat := 35321811050528
def w368 : Nat := 37383395353088
def w369 : Nat := 37529424241152
def w370 : Nat := 56075093029632
def w371 : Nat := 88995764695280
def w372 : Nat := 175921860485120
def w373 : Nat := 175925902766320
def w374 : Nat := 186921019046640
def w375 : Nat := 186959926438410
def w376 : Nat := 224300372118528
def w377 : Nat := 263882790666240
def w378 : Nat := 263882790727920
def w379 : Nat := 263882806456560
def w380 : Nat := 264230430372080
def w381 : Nat := 280375465148400
def w382 : Nat := 280379507405040
def w383 : Nat := 280439889592320
def w384 : Nat := 281251638476748
def w385 : Nat := 281406257299440
def w386 : Nat := 2814792717434890
def w387 : Nat := 2825787833715210
def w388 : Nat := 4223219867320320
def w389 : Nat := 4503805786849328
def w390 : Nat := 14355442855575552
def w391 : Nat := 14411517948605184
def w392 : Nat := 22519030276485360
def w393 : Nat := 22519032971325680
def w394 : Nat := 23926469663194880
def w395 : Nat := 45035996289433840
def w396 : Nat := 45036686163353760
def w397 : Nat := 45036686331783850
def w398 : Nat := 45212605339443360
def w399 : Nat := 45212608192228010
def w400 : Nat := 47851479037422080
def w401 : Nat := 47851480463507200
def w402 : Nat := 48038396014144170
def w403 : Nat := 48115702584504570
def w404 : Nat := 57645195634461696
def w405 : Nat := 57646071807790284
def w406 : Nat := 67555025218498800
def w407 : Nat := 67741985144832240
def w408 : Nat := 67817881243545840
def w409 : Nat := 67818907993436160
def w410 : Nat := 67818907993436400
def w411 : Nat := 67818908009124080
def w412 : Nat := 67835400683585520
def w413 : Nat := 67835465092300800
def w414 : Nat := 69806859392385272
def w415 : Nat := 70932776479359228
def w416 : Nat := 71776119077929130
def w417 : Nat := 71776119077929200
def w418 : Nat := 71776123339407360
def w419 : Nat := 71776123356184320
def w420 : Nat := 71776183485726720
def w421 : Nat := 71776806272696480
def w422 : Nat := 71776849222369280
def w423 : Nat := 71777149870080240
def w424 : Nat := 71777214293475532
def w425 : Nat := 71777214294589440
def w426 : Nat := 72056494526300160
def w427 : Nat := 72056498569547520
def w428 : Nat := 72056498821201920
def w429 : Nat := 72057589743025920
def w430 : Nat := 72057594021216000
def w431 : Nat := 720762857523816960
def w432 : Nat := 723402415575534250
def w433 : Nat := 723577650241251850
def w434 : Nat := 723671108729634570
def w435 : Nat := 768437724664957450
def w436 : Nat := 768438414544120490
def w437 : Nat := 792363097690933770
def w438 : Nat := 868082022517312512
def w439 : Nat := 904252158328474764
def w440 : Nat := 1081144286034001920
def w441 : Nat := 1081144286285664000
def w442 : Nat := 1084258154755919628
def w443 : Nat := 1085086035472220160
def w444 : Nat := 1085097073538173450
def w445 : Nat := 1085103623110656000
def w446 : Nat := 1085366475109171200
def w447 : Nat := 1128907801551876010
def w448 : Nat := 1130139275786977280
def w449 : Nat := 1152656586729062400
def w450 : Nat := 1152921500311879680
def w451 : Nat := 1152974281433427968
def w452 : Nat := 1157442902848180272
def w453 : Nat := 1157477949781323792
def w454 : Nat := 1220529306383417584
def w455 : Nat := 2449995727284216320
def w456 : Nat := 2459002780512166400
def w457 : Nat := 2459565730463490560
def w458 : Nat := 2459566460610159274
def w459 : Nat := 2497847057451721386
def w460 : Nat := 3038287259199220266
def w461 : Nat := 3463320959531888656
def w462 : Nat := 3472328090069250048
def w463 : Nat := 3617008641903833650
def w464 : Nat := 3679497040232985392
def w465 : Nat := 3679497177668793088
def w466 : Nat := 3679497177669841712
def w467 : Nat := 3680341478044873472
def w468 : Nat := 3688504169909452800
def w469 : Nat := 3688504170768249648
def w470 : Nat := 3689292520602206208
def w471 : Nat := 3689292739645538304
def w472 : Nat := 3689329912590836226
def w473 : Nat := 3689348594842927104
def w474 : Nat := 3689348594890113792
def w475 : Nat := 3689348814168142592
def w476 : Nat := 4919131752989213764
def w477 : Nat := 4957412933946328268
def w478 : Nat := 5764871407172382960
def w479 : Nat := 5764871409867223280
def w480 : Nat := 5787213827046133840
def w481 : Nat := 5832250510514606160
def w482 : Nat := 6076574518398440532
def w483 : Nat := 6124988953138320640
def w484 : Nat := 6125175868772847360
def w485 : Nat := 6125175870115042560
def w486 : Nat := 6125175870120329200
def w487 : Nat := 6125175872815169520
def w488 : Nat := 6125176900907237360
def w489 : Nat := 6148820867675914240
def w490 : Nat := 6148915421375430400
def w491 : Nat := 6196766167146579148
def w492 : Nat := 6866968313454157644
def w493 : Nat := 8102099357864587376
def w494 : Nat := 9838262921862875136
def w495 : Nat := 11529390967928913920
def w496 : Nat := 11529390970623795360
def w497 : Nat := 11529390970792225450
def w498 : Nat := 11574251733579264240
def w499 : Nat := 11577066524949217450
def w500 : Nat := 11596770073971302640
def w501 : Nat := 12249790989299875840
def w502 : Nat := 12249790990642114560
def w503 : Nat := 12249801984416156160
def w504 : Nat := 12249977903435612330
def w505 : Nat := 12249977903592245760
def w506 : Nat := 12249977906287127200
def w507 : Nat := 12249977907466793200
def w508 : Nat := 12249978636421081770
def w509 : Nat := 12252616777133591050
def w510 : Nat := 12252792696141250560
def w511 : Nat := 12252792696309680650
def w512 : Nat := 12252792699004562090
def w513 : Nat := 12273717458963070720
def w514 : Nat := 12288259087233755784
def w515 : Nat := 12295014589755599520
def w516 : Nat := 12297642422546596000
def w517 : Nat := 12297642466843750650
def w518 : Nat := 12297653460612549290
def w519 : Nat := 12297817657212272640
def w520 : Nat := 12297828652328550570
def w521 : Nat := 12297828652328552960
def w522 : Nat := 12297828695267781130
def w523 : Nat := 12297828695278223360
def w524 : Nat := 12297828695278225930
def w525 : Nat := 12297829236444146312
def w526 : Nat := 12297829379620864170
def w527 : Nat := 12297829379778152970
def w528 : Nat := 12297829382462507530
def w529 : Nat := 12320160765628313840
def w530 : Nat := 12320171802352028410
def w531 : Nat := 12320347681262840560
def w532 : Nat := 12321568202151755520
def w533 : Nat := 12321568205003882240
def w534 : Nat := 12321568205015023360
def w535 : Nat := 12610271371423911680
def w536 : Nat := 12614493560247418880
def w537 : Nat := 12677650477466259440
def w538 : Nat := 12731870419501494448
def w539 : Nat := 13889313391877615856
def w540 : Nat := 13889365961472012528
def w541 : Nat := 13889366167630442736
def w542 : Nat := 13898320521606512864
def w543 : Nat := 13898320522412880112
def w544 : Nat := 14699973487531969536
def w545 : Nat := 14738254084373531648
def w546 : Nat := 14755134628700669124
def w547 : Nat := 14757170082422194176
def w548 : Nat := 14757382013288497344
def w549 : Nat := 14757394382780943360
def w550 : Nat := 14757448036381425612
def w551 : Nat := 14757451334060670924
def w552 : Nat := 14758239902941105356
def w553 : Nat := 14766402458225528060
def w554 : Nat := 14766965550768717824
def w555 : Nat := 14766965555013287166
def w556 : Nat := 14974415983589772492
def w557 : Nat := 14983423114125036748
def w558 : Nat := 16204163394187620592
def w559 : Nat := 16204163531357077728
def w560 : Nat := 16204198578290221248
def w561 : Nat := 16927600444109941482
def w562 : Nat := 17072280789786094828
def w563 : Nat := 17149931685677170432
def w564 : Nat := 17149966869764041728
def w565 : Nat := 17149969068787289088
def w566 : Nat := 17216923606307503356
def w567 : Nat := 17216923606323232716
def w568 : Nat := 17216923743476960492
def w569 : Nat := 17216923752051297280
def w570 : Nat := 17216961135460019916
def w571 : Nat := 17216961135460142798
def w572 : Nat := 17221427411824856316
def w573 : Nat := 17221708899685420236
def w574 : Nat := 17293822573144965120
def w575 : Nat := 17293910534059520000
def w576 : Nat := 17294102948594384640
def w577 : Nat := 17294104039784448000
def w578 : Nat := 17316428875798958160
def w579 : Nat := 17316604797669929200
def w580 : Nat := 17316605484848967680
def w581 : Nat := 17339122452204154880
def w582 : Nat := 17339122452209398000
def w583 : Nat := 17348130476097859824
def w584 : Nat := 17357137675351552192
def w585 : Nat := 17361377598347673600
def w586 : Nat := 17361640450330521600
def w587 : Nat := 17361640450346189040
def w588 : Nat := 17361641479796162800
def w589 : Nat := 17361656943020670720
def w590 : Nat := 17364192047467724970
def w591 : Nat := 17364456273855836410
def w592 : Nat := 17364467268972116730
def w593 : Nat := 17365599787422842880
def w594 : Nat := 17365862574997893120
def w595 : Nat := 17654204001891144960
def w596 : Nat := 17678317387021086720
def w597 : Nat := 17721934948970067440
def w598 : Nat := 17723341293061797120
def w599 : Nat := 17940362829483276528
def w600 : Nat := 18062513142518968320
def w601 : Nat := 18085043209519168250
def w602 : Nat := 18226345803934399728
def w603 : Nat := 18229723503655714032
def w604 : Nat := 18369897887471434956
def w605 : Nat := 18374686479688335360
def w606 : Nat := 18374686483713945840
def w607 : Nat := 18374686483949857280
def w608 : Nat := 18374686483965542400
def w609 : Nat := 18374687574888284160
def w610 : Nat := 18374687579183185920
def w611 : Nat := 18374873400926535680
def w612 : Nat := 18374873400926579200
def w613 : Nat := 18374950366740541440
def w614 : Nat := 18374966855136768000
def w615 : Nat := 18374966855136771840
def w616 : Nat := 18374966856562791680
def w617 : Nat := 18374966859129736192
def w618 : Nat := 18374966859179028720
def w619 : Nat := 18374966859414896640
def w620 : Nat := 18374966859414900480
def w621 : Nat := 18374966859426103210
def w622 : Nat := 18374966859431673600
def w623 : Nat := 18374967546609729440
def w624 : Nat := 18374967589559402240
def w625 : Nat := 18374967589559402410
def w626 : Nat := 18374967885928919280
def w627 : Nat := 18374967890207112960
def w628 : Nat := 18374967890222841840
def w629 : Nat := 18377512271783528970
def w630 : Nat := 18378344610675883788
def w631 : Nat := 18378909635367137520
def w632 : Nat := 18379084530461941760
def w633 : Nat := 18379188984066604800
def w634 : Nat := 18379190079283200000
def w635 : Nat := 18384537154654240546
def w636 : Nat := 18396359284067467084
def w637 : Nat := 18397485201164926960
def w638 : Nat := 18397485884065710080
def w639 : Nat := 18397485888343965440
def w640 : Nat := 18401707390224367360
def w641 : Nat := 18413248040372076424
def w642 : Nat := 18420002855704395760
def w643 : Nat := 18422730374681112490
def w644 : Nat := 18422817601429835520
def w645 : Nat := 18422817604124675840
def w646 : Nat := 18422817605466914730
def w647 : Nat := 18422817648416587530
def w648 : Nat := 18429010879589711808
def w649 : Nat := 18432332554905308364
def w650 : Nat := 18432332773945298124
def w651 : Nat := 18441921396665679820
def w652 : Nat := 18441923595688927180
def w653 : Nat := 18441958779775798476
def w654 : Nat := 18442240478376099840
def w655 : Nat := 18442241509168251120
def w656 : Nat := 18442258001842671600
def w657 : Nat := 18442505391958978800
def w658 : Nat := 18442510889517121520
def w659 : Nat := 18442520853589524480
def w660 : Nat := 18442520853841248240
def w661 : Nat := 18446462603011031040
def w662 : Nat := 18446462603027786410
def w663 : Nat := 18446462822071074816
def w664 : Nat := 18446463290222510240
def w665 : Nat := 18446463328877281280
def w666 : Nat := 18446463633819893760
def w667 : Nat := 18446463698244468480
def w668 : Nat := 18446474328288463530
def w669 : Nat := 18446480186639646960
def w670 : Nat := 18446480190918819840
def w671 : Nat := 18446518678120772352
def w672 : Nat := 18446568147554140160
def w673 : Nat := 18446638524888227840
def w674 : Nat := 18446649562954181130
def w675 : Nat := 18446650250148904960
def w676 : Nat := 18446650250148948650
def w677 : Nat := 18446706690027867340
def w678 : Nat := 18446708751612169420
def w679 : Nat := 18446726485550100480
def w680 : Nat := 18446726485818408960
def w681 : Nat := 18446727516610621680
def w682 : Nat := 18446742978206551040
def w683 : Nat := 18446743042917335040
def w684 : Nat := 18446744069430374640
def w685 : Nat := 18446744069431361280
def w686 : Nat := 18446744072266754560
def w687 : Nat := 18446744072277852160
def w688 : Nat := 18446744072277893120
def w689 : Nat := 18446744072277895680
def w690 : Nat := 18446744073423211758
def w691 : Nat := 18446744073709486080

def s0_T : Nat := 12442509728149187756
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [4,8,32,128]
def s0_QM : List Nat := [1,2,16,64]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 12460524401540771052
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s1_QM : List Nat := [1,2,16,256,512,4096,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3327647950551526958
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 255020220199601034
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,256,512]
def s3_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_3 : List (List Nat) := [[w20,w2,w4,w0],[w1,w2,w187,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 2 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 2) (nx := s3_x_3) (decHints s3_P 4 [4896]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 4363592284471466
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(14757395258967641292,5,[0,2,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,7,15,16,17,18,19],[0,2,4,6,8,9,10,11,12,13,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,8,32,128,32768,65536,131072,262144,524288]
def s4_QM : List Nat := [1,4,16,64,256,512,1024,2048,4096,8192,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_5 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2016]) s4_cfg (LevelN_nil true s4_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w463,w1],[w482,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w276,w1,w2],[w480,w1,w2],[w1,w2,w601],[w1,w2,w187]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [786]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 1880844493789993498
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,16]
def s6_QM : List Nat := [1,4,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1 : List (List Nat) := [[w1,w538],[w561,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w276,w1,w4],[w476,w1,w4],[w1,w305,w4],[w1,w226,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [531]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12310777428973234904
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,64,128,512,2048,8192,32768]
def s7_QM : List Nat := [1,2,4,32,256,1024,4096,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1504]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 264027556895392682
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
def s8_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,128,256,512]
def s8_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 2893606913523066920
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,32]
def s9_QM : List Nat := [1,2,4,16,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 63 2 6 64 65 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w43,w125],[w128,w32]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w43,w1,w2],[w125,w1,w4],[w128,w1,w4],[w32,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 4 [4352]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [786]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 182398568089780872
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,128,512]
def s10_QM : List Nat := [1,2,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2016]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 10272304543006887566
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,128]
def s11_QM : List Nat := [1,16,32,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 15 4 4 16 4369 65535 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 184087443720241806
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,1,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,7,9],[0,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,128,512]
def s12_QM : List Nat := [1,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,9,10]]
def s12_d_2 : List (List Nat) := [[w46,w216,w4],[w46,w1,w237]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w46,w203,w1,w4],[w46,w125,w1,w4],[w46,w128,w1,w4],[w46,w1,w4,w187],[w415,w1,w2,w4],[w216,w2,w4,w0],[w1,w2,w4,w635],[w1,w2,w237,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12850]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 8 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[w46,w1,w2,w4],[w43,w1,w2,w4,w0],[w203,w1,w2,w4,w0],[w125,w1,w2,w4,w0],[w128,w1,w2,w4,w0],[w1,w2,w4,w187,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 8) (nx := s12_x_3) (decHints s12_P 19 [6098728388080841984,1798]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 6 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 6) (nx := s12_x_4) (decHints s12_P 19 [313072604750812695,3015198]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 770690246033672882
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s13_B s2_B s2_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[2,3,1],true),(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,2,1],false),(3689348814741910323,3,[0,2,3],false)]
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
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,1,2)]),(0,[(3,1,2)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(0,[(3,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,4,5,7,9,11],[0,2,3,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,16,32,128,512,2048]
def s13_QM : List Nat := [1,4,8,64,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 11 11 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,11,12,13,14,4,15,16,18,19,21,25,5],[17,27,6,20,23,24,7,8,9,22,26,28,29,34,36,10],[30,31,32,33,35,37,38,39,40,41,42,43,44,45,46,47],[48,49,50]]
def s13_d_2 : List (List Nat) := [[w46,w6,w202],[w6,w295,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w20,w6,w43,w2],[w20,w43,w4,w136],[w46,w6,w43,w1],[w46,w6,w32,w1],[w46,w6,w1,w231],[w46,w6,w1,w186],[w46,w202,w4,w0],[w46,w1,w4,w164],[w6,w1,w2,w186],[w414,w1,w2,w4],[w43,w210,w4,w0],[w202,w2,w4,w0],[w492,w1,w4,w0],[w295,w1,w4,w0],[w1,w4,w0,w636]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [21573]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 15 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w386,w1,w2,w4,w0],[w149,w1,w2,w4,w0],[w20,w6,w1,w2,w4],[w20,w43,w2,w4,w0],[w20,w1,w4,w136],[w46,w6,w1,w2,w4],[w46,w6,w1,w4],[w46,w43,w1,w4,w0],[w46,w32,w1,w4,w0],[w46,w299,w1,w4,w0],[w46,w1,w231,w4,w0],[w46,w1,w4,w186,w0],[w6,w43,w1,w2,w0],[w6,w32,w1,w2,w0],[w6,w1,w2,w4,w105],[w43,w128,w2,w4,w0],[w43,w32,w2,w4,w0],[w43,w1,w2,w0,w105],[w43,w1,w4,w0,w136],[w460,w1,w2,w4,w0],[w210,w32,w1,w4,w0],[w210,w1,w4,w0],[w493,w1,w2,w4,w0],[w32,w1,w2,w0,w105],[w32,w1,w562,w4,w0],[w32,w1,w4,w0,w136],[w216,w1,w2,w4,w0],[w70,w1,w2,w4,w0],[w299,w1,w2,w4,w0],[w515,w1,w2,w4,w0],[w1,w2,w231,w4,w0],[w1,w2,w71,w4,w0],[w1,w2,w4,w591,w0],[w1,w2,w4,w186,w0],[w1,w2,w4,w237,w0],[w1,w2,w4,w0,w164],[w1,w2,w4,w0,w630],[w1,w2,w4,w0,w641],[w1,w2,w4,w0,w244],[w1,w2,w4,w0,w648]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 15) (nx := s13_x_3) (decHints s13_P 96 [10211217405788635936,6992796171719541168,12178115245817098923,1237090975259649025,144876884338027269,2387447877676962459,144690829959737648,544]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 40 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w20,w1,w2,w4,w0],[w46,w1,w2,w4,w0],[w46,w1,w4,w0],[w6,w1,w2,w4,w0],[w43,w1,w2,w4,w0],[w203,w1,w2,w4,w0],[w128,w1,w2,w4,w0],[w32,w1,w2,w4,w0],[w1,w305,w2,w4,w0],[w1,w2,w4,w0,w105],[w1,w4,w0,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 40) (nx := s13_x_4) (decHints s13_P 232 [8292248694302966289,13993353514124513585,2449993445047869468,2932488951448997920,5407498357159670507,1297084810091935201,6564578517767099313,15074427571618780081,8897830710371397955,16152936536123116316,2306438953643953424,2368913595053518112,1011553131491766195,7724541344088572524,14063249331432700851,2306168263027065381,148957702511575552,2054701023766450434,1360120149588909592,0]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 11 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 11) (nx := s13_x_5) (decHints s13_P 26 [1951238660258201691,106029231958397088]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 3275041412981410
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,7,[0,1,4,2],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,7,[0,1,4,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,5,7,9,13,15,16,17,19],[0,2,3,4,6,8,10,11,12,14,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,32,128,512,8192,32768,65536,131072,524288]
def s14_QM : List Nat := [1,4,8,16,64,256,1024,2048,4096,16384,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_7 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [118752]) s14_cfg (LevelN_nil true s14_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 11020476447301081328
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(14757395258967641292,3,[0,2,3],false)]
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
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [16,32,64,128,2048,4096,32768]
def s15_QM : List Nat := [1,2,4,8,256,512,1024,8192,16384]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4]]
def s15_d_4 : List (List Nat) := [[w128,w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [2]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 1 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 14 [4472602462148109092,480]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 3381691970726276846
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s16_B s2_B s2_L (by decide +kernel)
def s16_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s16_QM : List Nat := [1,16,256,4096,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_3 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 612498895313832064
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [128,2048]
def s17_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 16383 2 14 16384 16385 268435455 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [2784]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 9290504843165597934
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s11_B s11_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,32768]
def s18_QM : List Nat := [1,16,256,512,1024,2048,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [992]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 255173602071711498
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,1,5),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (14757395258967641292,7,[0,2,3,4],false) := mkSlice (w := 2) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,6,[3,4,2,1],true) := mkSlice (w := 1) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (281470681808895,5,[0,3,1,2],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (1085102592571150095,4,[0,3,1,4],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (18374966859414961920,4,[4,2,1,0],true) := mkSlice (w := 8) s19_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (9838263505978427528,4,[3,4,2],true) := mkSlice (w := 3) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s19_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (225176545447116,4,[0,3,2],false) := mkSlice (w := 2) s19_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_11 : SliceProp true s19_R s19_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_12 : SliceProp true s19_R s19_T (12249977906276641280,3,[4,2,1],true) := mkSlice (w := 9) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_13 : SliceProp true s19_R s19_T (12297641735351828480,3,[3,2,1],true) := mkSlice (w := 17) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_14 : SliceProp true s19_R s19_T (1085086035472220160,3,[0,3,1],false) := mkSlice (w := 16) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(14757395258967641292,7,[0,2,3,4],false),(12297829382473034410,6,[3,4,2,1],true),(17361641481138401520,5,[0,1,3,4],false),(281470681808895,5,[0,3,1,2],false),(18446462603027742720,5,[0,1,2,3],false),(1085102592571150095,4,[0,3,1,4],false),(18374966859414961920,4,[4,2,1,0],true),(9838263505978427528,4,[3,4,2],true),(11574427654092267680,4,[1,3,4],false),(13889313184910721216,4,[0,3,4],false),(225176545447116,4,[0,3,2],false),(868082074056920076,3,[0,3,4],false),(12249977906276641280,3,[4,2,1],true),(12297641735351828480,3,[3,2,1],true),(1085086035472220160,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_14
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(1,[]),(8,[]),(5,[]),(6,[]),(10,[]),(0,[]),(9,[]),(12,[]),(14,[]),(7,[]),(4,[(2,0,3)]),(11,[]),(13,[]),(1,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(2,1,2)]),(0,[(1,2,3)]),(0,[(0,0,1)]),(0,[(2,2,3)]),(0,[(2,1,3)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,0,3),(3,4,2)]),(0,[(2,1,3),(3,4,2)]),(0,[(2,0,3)]),(0,[(2,1,2),(3,4,0)]),(0,[(1,2,3),(0,0,4)]),(0,[(2,0,2),(0,0,1)]),(0,[(2,0,2),(0,0,2)]),(0,[(2,0,3),(1,4,2)]),(0,[(2,1,3),(1,4,2)]),(0,[(2,1,3),(3,4,0)]),(0,[(2,2,3),(3,4,0)]),(0,[(2,0,3),(2,0,2)]),(0,[(1,2,3),(2,0,4)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,3,8,9,10,11,15,17,19,23,24,25],[0,2,4,5,6,7,12,13,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,8,256,512,1024,2048,32768,131072,524288,8388608,16777216,33554432]
def s19_QM : List Nat := [1,4,16,32,64,128,4096,8192,16384,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 39 39 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,1,2,4,3,7,6,5,9,10,11,13,8,15,16,14],[50,12,17,18,19,20,47,48,49,51,21,40,41,44,46,22],[23,39,42,43,52,54,56,67,88,24,25,26,27,45,55,98],[28,29,53,59,60,63,68,70,71,72,73,74,75,76,77,83],[90,99,114,30,31,32,33,34,35,36,57,61,62,64,65,66],[78,81,82,86,87,89,92,93,94,95,96,97,100,101,103,104],[105,106,108,110,111,112,115,116,118,120,37,58,69,79,80,84],[85,91,102,107,109,113,117,119,121,38,122,123,124,125]]
def s19_d_4 : List (List Nat) := [[w376,w1,w306,w4,w0],[w20,w204,w2,w4,w3],[w168,w547,w2,w4,w0],[w52,w439,w4,w0,w3],[w52,w204,w2,w4,w3],[w52,w181,w4,w0,w3],[w52,w546,w4,w0,w3],[w52,w2,w4,w164,w3],[w404,w1,w77,w4,w0],[w42,w66,w1,w2,w4],[w66,w1,w77,w4,w14],[w447,w2,w4,w0,w3],[w143,w77,w4,w0,w3],[w1,w77,w599,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [149]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 14 = s19_d_4.length := rfl
def s19_d_5_0 : List (List Nat) := [[w22,w20,w2,w4,w14,w0],[w22,w20,w2,w4,w0,w338],[w10,w31,w66,w1,w2,w4],[w10,w201,w1,w2,w4,w0],[w10,w143,w2,w4,w0,w3],[w10,w1,w181,w4,w0,w3],[w387,w52,w2,w4,w0,w3],[w398,w52,w2,w4,w0,w3],[w20,w52,w2,w4,w0,w3],[w20,w201,w2,w4,w0,w3],[w20,w124,w1,w2,w4,w3],[w20,w82,w2,w4,w0,w3],[w20,w32,w2,w7,w0,w3],[w20,w32,w2,w71,w0,w3],[w20,w1,w2,w4,w56,w3],[w20,w2,w233,w4,w0,w3],[w20,w2,w4,w238,w0,w3],[w168,w1,w2,w4,w0,w3],[w168,w2,w4,w56,w0,w3],[w168,w2,w4,w0,w3],[w52,w6,w2,w4,w0,w3],[w52,w43,w2,w4,w0,w3],[w52,w66,w2,w4,w0,w3],[w52,w32,w2,w4,w0,w3],[w52,w11,w2,w4,w0,w3],[w52,w2,w7,w4,w0,w3],[w52,w2,w578,w4,w0,w3],[w52,w2,w4,w592,w0,w3],[w52,w2,w4,w238,w0,w3],[w52,w2,w4,w0,w105,w3],[w403,w1,w2,w4,w0,w3],[w24,w66,w1,w2,w0,w3],[w31,w143,w2,w4,w0,w3],[w31,w1,w2,w4,w235,w3],[w42,w1,w2,w4,w0],[w431,w1,w2,w4,w0,w3],[w43,w25,w2,w4,w0,w3],[w43,w1,w77,w4,w0,w3],[w43,w1,w2,w103,w0,w3],[w43,w1,w2,w36,w0,w3],[w432,w1,w2,w4,w0,w3],[w433,w1,w2,w4,w0,w3],[w434,w1,w2,w4,w0,w3],[w435,w1,w2,w4,w0,w3],[w141,w11,w2,w4,w0,w3],[w437,w1,w2,w4,w0,w3],[w438,w1,w77,w4,w0,w3],[w66,w1,w77,w4,w0,w3],[w66,w1,w2,w50,w0,w3],[w66,w1,w2,w4,w14,w15],[w204,w1,w2,w4,w0,w3],[w124,w11,w1,w2,w4,w3],[w274,w1,w2,w7,w0,w3],[w274,w1,w2,w0,w3],[w458,w1,w77,w4,w0,w3],[w494,w1,w77,w4,w0,w3],[w499,w1,w2,w4,w0,w3],[w143,w2,w4,w14,w0,w3],[w143,w2,w4,w0,w3,w15],[w503,w1,w2,w4,w0,w3],[w11,w96,w2,w4,w0,w3],[w11,w159,w2,w4,w0,w3],[w11,w1,w2,w4,w56,w3],[w509,w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_0 : LevelN true s19_T 5 s19_d_5_0 := levelStep_fast (nl := 14) (nx := s19_x_4) (decHints s19_P 73 [76755479779724075,13910242946878030051,8957953846931730611,5814342087919504443,14689508052072319845,12235786860483842240,9570943425525775]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5_1 : List (List Nat) := [[w70,w13,w2,w4,w0,w3],[w159,w1,w2,w4,w14,w0],[w1,w221,w2,w4,w0,w3],[w1,w545,w4,w0,w3],[w1,w306,w4,w0,w3],[w1,w181,w4,w14,w0,w3],[w1,w77,w4,w603,w0,w3],[w1,w77,w4,w14,w0],[w1,w2,w233,w4,w14,w0],[w1,w2,w36,w4,w14,w0],[w1,w2,w4,w590,w0,w3],[w1,w2,w4,w594,w0,w3],[w1,w2,w4,w595,w0,w3],[w1,w2,w4,w235,w14,w3],[w1,w2,w4,w598,w0,w3],[w1,w2,w4,w14,w164,w3],[w1,w2,w4,w0,w629,w3],[w1,w2,w4,w0,w655,w3],[w2,w4,w56,w0,w643,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5_1 : LevelN true s19_T 5 s19_d_5_1 := levelStep_fast (nl := 14) (nx := s19_x_4) (decHints s19_P 35 [3920037568276639842,2511719644844598572,756245598563]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_d_5 : List (List Nat) := (s19_d_5_0 ++ s19_d_5_1)
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := (LevelN_append s19_l_5_0 s19_l_5_1)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 83 = s19_d_5.length := rfl
def s19_d_6_0 : List (List Nat) := [[w85,w11,w1,w2,w4,w0,w3],[w22,w20,w2,w4,w0,w3],[w22,w1,w2,w4,w14,w0],[w26,w20,w1,w2,w4,w0,w3],[w26,w11,w1,w2,w4,w0,w3],[w26,w1,w2,w4,w14,w0],[w10,w20,w1,w2,w4,w0,w3],[w10,w31,w1,w2,w4,w0],[w10,w43,w1,w2,w4,w0,w3],[w10,w66,w1,w2,w4,w0,w3],[w10,w11,w1,w2,w4,w0,w3],[w10,w13,w1,w2,w4,w0],[w10,w1,w2,w60,w4,w0],[w10,w1,w2,w4,w0,w105,w3],[w385,w1,w2,w4,w0],[w149,w1,w2,w4,w0,w3],[w20,w32,w2,w4,w0,w3],[w20,w11,w2,w4,w0,w3],[w20,w1,w2,w7,w4,w0,w3],[w20,w1,w2,w71,w4,w0,w3],[w20,w1,w2,w60,w4,w0,w3],[w20,w1,w2,w4,w14,w0,w3],[w20,w1,w2,w4,w0,w338,w3],[w20,w1,w2,w4,w0,w3,w106],[w52,w1,w2,w4,w0,w3],[w52,w2,w4,w0,w3],[w6,w66,w1,w2,w0,w3],[w6,w13,w1,w2,w4,w0,w3],[w6,w1,w2,w7,w0,w3],[w6,w1,w2,w4,w14,w0,w3],[w24,w1,w2,w4,w0,w3],[w31,w43,w1,w2,w4,w0,w3],[w31,w66,w1,w2,w4,w0,w3],[w31,w32,w1,w2,w4,w0,w3],[w31,w1,w2,w7,w4,w0,w3],[w423,w1,w2,w4,w0,w3],[w43,w1,w2,w7,w0,w3],[w43,w1,w2,w4,w14,w0,w3],[w43,w1,w2,w4,w0,w3,w15],[w201,w1,w2,w4,w0,w3],[w141,w1,w2,w7,w4,w0,w3],[w141,w1,w2,w4,w0,w3],[w66,w1,w2,w4,w14,w0,w3],[w66,w1,w2,w4,w0,w3,w15],[w124,w1,w2,w4,w0,w3],[w76,w1,w2,w4,w0,w3],[w53,w1,w2,w4,w0,w3],[w21,w1,w2,w4,w0,w3],[w82,w11,w1,w2,w4,w0,w3],[w82,w1,w2,w4,w0,w3],[w32,w1,w2,w7,w0,w3],[w32,w1,w2,w4,w14,w0,w3],[w143,w2,w4,w0,w3],[w501,w11,w1,w2,w4,w0,w3],[w11,w1,w2,w7,w4,w0,w3],[w11,w1,w2,w60,w4,w0,w3],[w11,w1,w2,w4,w14,w0,w3],[w508,w1,w2,w4,w0,w3],[w70,w1,w2,w4,w0,w3],[w13,w1,w2,w7,w4,w0,w3],[w96,w1,w2,w4,w0,w3],[w159,w1,w2,w4,w0,w3],[w25,w1,w2,w4,w0,w3],[w1,w181,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6_0 : LevelN true s19_T 6 s19_d_6_0 := levelStep_fast (nl := 83) (nx := s19_x_5) (decHints s19_P 927 [800428599600177393,4399466719550304433,16360437188456550884,7001178932239185601,2383338153098428738,10525613147759449074,2607340296965407954,1154352317435289877,5979955719229715378,2234284737895174369,14031280199463673894,2388613424769777960,7644035794175599169,2400836476205081889,16179148771858198294,2162259014134734369,3984407434031564392,1009337905892696334,12989385129150382939,16423379865510288949,10685172308152419393,5021637707478732555,17380316494645625835,2390245287174215331,1324282266031410100,4787334230685299723,13390240864313401636,14043681675313134291,14678269893899272691,15140843691203436060,3725022687169476827,3405128900088656608,16352581564993466659,1546273160687047457,14804764986711343137,12598310814987055121,4859655607689530841,9453374561594005044,9530602424956493826,3183995394308640264,1099177049557343553,17437975024895336322,12818176998558885376,8318276587966762524,4900761093403558771,11760041080844788240,2378480180016708860,1081701587249798961,6782214334891721207,13046647814034031134,8462826791910053213,1013313305683849493,3459785827806179555,2397093692242704215,2369872293407023890,12876883630854394436,8312294776289695058,3540410826168424247,3694995961491901275,3531003246816998455,16365520170681377047,215925795857112581,288284882421079436,5834712451281850183,2184548987394200097,1015106386123845639,301745114975533333,3688274249255100736,2388898679000493421,1459570930338881778,3125773718275428897,1348085982711123746,15055815109645750528,17519795238813757667,5116222584835334722,17448740525780898833,16167414550955725440,3199578141125797505,6]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6_1 : List (List Nat) := [[w1,w548,w4,w0,w3],[w1,w77,w4,w0,w3],[w1,w2,w7,w4,w14,w0,w3],[w1,w2,w7,w0,w105,w3],[w1,w2,w103,w4,w0,w3],[w1,w2,w576,w4,w0,w3],[w1,w2,w71,w4,w0,w3],[w1,w2,w50,w4,w0,w3],[w1,w2,w233,w4,w0,w3],[w1,w2,w36,w4,w0,w3],[w1,w2,w4,w235,w0,w3],[w1,w2,w4,w14,w0,w105,w3],[w1,w2,w4,w14,w0,w15],[w1,w2,w4,w56,w0,w3],[w1,w2,w4,w238,w0,w3],[w1,w2,w4,w613,w0,w3],[w1,w2,w4,w0,w625,w3],[w1,w2,w4,w0,w78,w3],[w1,w2,w4,w0,w164,w3],[w1,w2,w4,w0,w633,w3],[w1,w2,w4,w0,w63,w3],[w1,w2,w4,w0,w654],[w1,w2,w4,w0,w137,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_6_1 : LevelN true s19_T 6 s19_d_6_1 := levelStep_fast (nl := 83) (nx := s19_x_5) (decHints s19_P 563 [16149383942248464867,2172951765356505170,7607159877300886815,8050839613857718934,16321597460200796758,2314870133658649330,17321952511109641985,3528367032729733041,72655802744534359,16515055266285319696,220990850140603665,3474426744689603331,17614549222438220004,4752413335843891,3463288081278312961,7425913205242178574,3400466221682958839,5428897998228637481,8503394235365336247,6365894437270859554,4529547080143602152,2996601437277335485,3039890587637458257,14182948263371284769,5897413337448182011,2483454823876384029,12978460686414909441,2369127657164230883,4837448883274123015,1720419417556312899,17775976096346546466,2337498647730939568,7248140208894435938,8268878737525096692,144504287989338135,7523337123487823888,7867592862220060758,16163795530529575457,7306264946758204949,16214937029293008431,16365520170671858018,1521677253302296081,7306323251588634080,144809329253836863,1516124594913]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_d_6 : List (List Nat) := (s19_d_6_0 ++ s19_d_6_1)
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := (LevelN_append s19_l_6_0 s19_l_6_1)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 87 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[w22,w1,w2,w4,w0,w3],[w26,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w3],[w20,w1,w2,w4,w0,w3],[w6,w1,w2,w4,w0,w3],[w31,w1,w2,w4,w0,w3],[w43,w1,w2,w4,w0,w3],[w66,w1,w2,w4,w0,w3],[w443,w1,w2,w4,w0,w3],[w32,w1,w2,w4,w0,w3],[w11,w1,w2,w4,w0,w3],[w13,w1,w2,w4,w0,w3],[w1,w2,w7,w4,w0,w3],[w1,w2,w60,w4,w0,w3],[w1,w2,w4,w14,w0,w3],[w1,w2,w4,w0,w105,w3],[w1,w2,w4,w0,w3,w681],[w1,w2,w4,w0,w3,w15]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 87) (nx := s19_x_6) (decHints s19_P 1066 [63715660069216481,17357651353200161282,1306347411341370035,2725053624417991188,2022979220797628686,16290347656694337762,16352818797255647824,231159954004963554,362278228905397296,8146500184013401175,1216583301372907632,16307783156694663394,1015613530995303872,13455396289526481122,6489935943824495293,1216636096156648796,2369190472687790538,7308088085110144018,17311558806947805365,140282367605531795,16482099605105052481,7739026302225301702,4543968796123827083,7122052723562591075,6389323846007405255,1661273819931429719,10592522964179756842,7689615385418658659,16198454638409395078,1015182096815567345,1517173274866290196,5827975780815081486,5900162367179320606,15953716997147420206,1010229101758498529,1011690395882438152,4630509787556154882,17717179559176167518,16160074403486568224,3316916540431286065,216703918709727355,2251247756272722718,16203330724669890051,16163665700596015168,2175520588664206323,16509634597728694752,3521865588682333713,16419052098157601612,2180078885776800448,14324700524109888,9568606339010954435,11893728453137048051,6248069080926670554,6050870889469311417,16436210932175204580,11068558378585181129,2264074329511402347,16281511272018842428,1517173274647305657,1175173507887140878,3320307292558597902,2248652263565185845,4050901395553063220,2248478460243885511,15271974350745563146,8464432716425148980,13440913615884891904,2822093465578162055,506374361258590234,1445113779243885871,4094847327820387615,1289560043969139937,1013959787962832158,63347293105816591,17560958944898915856,2241333842761825056,13970513065580556562,2184550474425951505,3387010320598913505,16225376637879677173,16149401258748404000,2162259172483153457,5971900582679045768,12366328425743286704,16146795548106977520,1288906911810354465,9596612451638513187,229410906644682117,2455834072792630574,18087019118670458625,2457107879845013845,18113395943060680481,3400132029285340518,2409978211202313764,12894088178845282834,3794670113]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 18 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 18) (nx := s19_x_7) (decHints s19_P 30 [14185004933044089883,12460261818411277127,13582217712466934924,11292]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 17220338886723170042
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s20_QM : List Nat := [1,4,256,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 200413241481364168
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,64,128,512]
def s21_QM : List Nat := [1,2,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 4095 4 12 4096 68736258049 281474976710655 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s21_d_3 : List (List Nat) := [[w46,w207,w1,w4],[w442,w1,w2,w0],[w459,w2,w4,w0],[w514,w2,w4,w0],[w1,w2,w602,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 5 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w46,w1,w2,w4,w0],[w207,w1,w2,w4,w0],[w1,w544,w2,w4,w0],[w1,w2,w4,w0,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 5) (nx := s21_x_3) (decHints s21_P 10 [210538741794]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 4 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 4) (nx := s21_x_4) (decHints s21_P 13 [16227124895511746016,1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 6 := lowSearch s21_B s21_l_5 (by decide +kernel)

def s22_T : Nat := 12298392341016521388
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s22_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_3 : List (List Nat) := [[w1,w2,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 12298456387568854252
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,3,11),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,6,[3,4,2,0],true) := mkSlice (w := 2) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,5,[0,2,1,4],false) := mkSlice (w := 8) s23_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (12297829382473034410,4,[2,4,1,3],false) := mkSlice (w := 1) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (281470681808895,4,[2,1,0,3],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (14699973487531969536,4,[4,2,0],true) := mkSlice (w := 10) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (1080880403494997760,4,[0,4,1],false) := mkSlice (w := 8) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (723401728380766730,3,[4,1,3],false) := mkSlice (w := 1) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (1085086035472220160,3,[0,1,3],false) := mkSlice (w := 16) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (280375465148160,3,[2,1,0],false) := mkSlice (w := 8) s23_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,6,[3,4,2,0],true),(1085102592571150095,6,[0,4,1,3],false),(18374966859414961920,5,[0,2,1,4],false),(12297829382473034410,4,[2,4,1,3],false),(71777214294589695,4,[0,1,2,4],false),(281470681808895,4,[2,1,0,3],false),(18446462603027742720,4,[0,1,2,3],false),(14699973487531969536,4,[4,2,0],true),(1080880403494997760,4,[0,4,1],false),(723401728380766730,3,[4,1,3],false),(1085086035472220160,3,[0,1,3],false),(280375465148160,3,[2,1,0],false),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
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
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[]),(5,[]),(8,[]),(6,[]),(9,[]),(7,[]),(11,[]),(12,[]),(10,[]),(0,[(0,1,3)]),(0,[(3,1,3)]),(1,[(0,0,1)]),(0,[(1,1,3)]),(0,[(2,1,3)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,13,14,15,18,19,21,23,25,27,29,31],[0,1,4,8,9,11,12,16,17,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,32,64,128,1024,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s23_QM : List Nat := [1,2,16,256,512,2048,4096,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 18 18 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,3,4,5,6,7,8,9,11,10,12,13,14,15],[18,19,20,21,22,23,24,16,17,25]]
def s23_d_5 : List (List Nat) := [[w52,w1,w2,w4,w0,w3],[w405,w1,w4,w0,w3],[w444,w1,w2,w0,w3],[w477,w1,w4,w0,w3],[w1,w2,w4,w612,w3],[w1,w2,w597,w0,w3],[w1,w2,w0,w657,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 34 [7025924457038453010,5866596115583951072,1617]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 7 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[w22,w1,w2,w4,w0,w3],[w10,w1,w2,w4,w0,w3],[w483,w1,w2,w4,w0,w3],[w489,w1,w2,w4,w0,w3],[w11,w1,w2,w4,w0,w3],[w13,w1,w2,w4,w0,w3],[w1,w2,w4,w14,w0,w3],[w1,w2,w4,w0,w3,w676]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 7) (nx := s23_x_5) (decHints s23_P 222 [1306403549339662165,12682595833998214400,824407307706766096,10390050691638235769,7279789539945264640,580313650964865504,6128982438157812228,1592225951797813771,2454499207778078724,1464993876440207889,5407463401612771618,12795591949923932929,2396279701956272406,14636141345465570897,8865336142572585728,125352925659514]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
theorem s23_n_6 : 8 = s23_d_6.length := rfl
def s23_d_7 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 8) (nx := s23_x_6) (decHints s23_P 28 [16981802208492143075,2604257277395569499,10387960804]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 17220356478909218554
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,29,30,31],[0,2,8,16,18,24,28])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s24_QM : List Nat := [1,4,256,65536,262144,16777216,268435456]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_4 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 2956560997974266
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s25_B s12_B s12_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,15,17,19],[0,2,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,32768,131072,524288]
def s25_QM : List Nat := [1,4,256,512,1024,2048,4096,8192,16384,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_6 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [135136]) s25_cfg (LevelN_nil true s25_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 1029873028278442
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,9,13),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,5,7,11,13,15,16,17],[0,2,4,6,8,9,10,12,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,32,128,2048,8192,32768,65536,131072]
def s26_QM : List Nat := [1,4,16,64,256,512,1024,4096,16384,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_5 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2272]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 17920570658106026
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,20,22),(2,18,22),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,9,11,13,15,16,17,18,19,20,21],[0,2,4,6,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def s27_QM : List Nat := [1,4,16,64,256,1024,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 2428271430508672
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s28_B s21_B s21_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[7,13,15,19],[0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [128,8192,32768,524288]
def s28_QM : List Nat := [1,2,4,8,16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 268435455 4 28 268435456 (ofL [72057594306363393,16777216]) (ofL [1152921504606846975,4503599627370495]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_6 : List (List Nat) := [[w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [135136]) s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 63085579456230384
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,8,10),(2,0,4),(3,0,8),(4,9,25),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[2,0,5,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,5,4,1,3],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,5,1,0,4],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,7,[2,0,3,5,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446744069414584320,7,[2,0,4,1,3],false) := mkSlice (w := 32) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (2459565876494606882,7,[2,5,3,4],false) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914691236517205,6,[2,4,1,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,0,5,3],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3472328296227680304,6,[3,4,5,0],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (187647121205930,6,[2,3,5,1],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361641477096079360,6,[0,4,1,3],false) := mkSlice (w := 36) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966859414961920,5,[1,4,5,0,2],true) := mkSlice (w := 8) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4294967295,5,[2,0,4,1,3],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (11574427654092267680,5,[3,1,5,4],true) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (6148820867675914240,5,[2,1,5,3],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (56294136361779,5,[2,3,0,5],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3689292520605548544,5,[2,0,5,3],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (12297829379609722880,5,[2,4,1,3],false) := mkSlice (w := 33) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (5787213827046133840,4,[3,5,1,4],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3674993371882992384,4,[4,5,0,2],true) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17294086455919964160,4,[1,4,5,0],true) := mkSlice (w := 12) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (264913582878960,4,[1,5,3,0],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361376567555522560,4,[3,5,0,1],true) := mkSlice (w := 20) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2863311530,4,[2,1,4,3],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (858993459,4,[2,3,0,4],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,4,5],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (37529424241186,4,[2,3,5],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (2459565875921944576,4,[2,3,4],false) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (11574427651397386240,4,[4,1,3],false) := mkSlice (w := 37) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3472328295419215872,4,[0,3,4],false) := mkSlice (w := 36) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (21845,3,[2,3,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3458817291183992832,3,[4,5,0],true) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (176609055252640,3,[1,5,3],true) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (5787125522518507520,3,[3,5,1],true) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3472275313511104512,3,[3,5,0],true) := mkSlice (w := 20) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (572662306,3,[2,3,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (43690,3,[2,3,1],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (1431633920,3,[2,3,1],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (858980352,3,[2,3,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[2,0,5,3,4],false),(12297829382473034410,8,[2,5,4,1,3],false),(17361641481138401520,8,[3,5,1,0,4],true),(281470681808895,7,[2,0,3,5,1],false),(18446744069414584320,7,[2,0,4,1,3],false),(2459565876494606882,7,[2,5,3,4],false),(6148914691236517205,6,[2,4,1,5,3],false),(18446462603027742720,6,[2,1,0,5,3],false),(3472328296227680304,6,[3,4,5,0],true),(187647121205930,6,[2,3,5,1],false),(17361641477096079360,6,[0,4,1,3],false),(18374966859414961920,5,[1,4,5,0,2],true),(4294967295,5,[2,0,4,1,3],false),(11574427654092267680,5,[3,1,5,4],true),(6148820867675914240,5,[2,1,5,3],false),(56294136361779,5,[2,3,0,5],false),(3689292520605548544,5,[2,0,5,3],false),(12297829379609722880,5,[2,4,1,3],false),(5787213827046133840,4,[3,5,1,4],true),(3674993371882992384,4,[4,5,0,2],true),(17294086455919964160,4,[1,4,5,0],true),(264913582878960,4,[1,5,3,0],true),(17361376567555522560,4,[3,5,0,1],true),(2863311530,4,[2,1,4,3],false),(858993459,4,[2,3,0,4],false),(4294901760,4,[2,1,0,3],false),(2314885530818453536,4,[3,4,5],true),(37529424241186,4,[2,3,5],false),(2459565875921944576,4,[2,3,4],false),(11574427651397386240,4,[4,1,3],false),(3472328295419215872,4,[0,3,4],false),(21845,3,[2,3,1],false),(3458817291183992832,3,[4,5,0],true),(176609055252640,3,[1,5,3],true),(5787125522518507520,3,[3,5,1],true),(3472275313511104512,3,[3,5,0],true),(572662306,3,[2,3,4],false),(43690,3,[2,3,1],false),(1431633920,3,[2,3,1],false),(858980352,3,[2,3,0],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(6,[]),(10,[]),(3,[]),(11,[]),(14,[]),(9,[]),(12,[]),(2,[]),(17,[]),(1,[]),(16,[]),(31,[]),(20,[]),(25,[]),(13,[]),(5,[]),(19,[]),(29,[]),(15,[]),(0,[]),(28,[]),(18,[]),(21,[]),(23,[]),(24,[]),(10,[(0,1,3)]),(22,[]),(8,[]),(32,[]),(7,[(2,0,4)]),(3,[(2,0,2)]),(26,[]),(6,[(2,0,4)]),(10,[(3,1,3)]),(27,[]),(9,[(2,0,1)]),(14,[(2,0,3)]),(3,[(0,0,2)]),(2,[(2,0,4)]),(2,[(0,0,4)]),(3,[(2,2,3)]),(3,[(2,0,3)]),(5,[(2,0,2)]),(39,[]),(9,[(0,0,1)]),(3,[(1,2,3)]),(33,[]),(10,[(1,1,3)]),(37,[]),(29,[(1,0,1)]),(16,[(2,0,3)]),(38,[]),(34,[]),(10,[(2,1,3)]),(5,[(0,1,2)]),(5,[(0,0,2)]),(30,[]),(2,[(0,0,3)]),(3,[(2,2,3),(3,5,0)]),(5,[(2,2,3)]),(2,[(0,3,4)]),(4,[(1,4,2),(0,1,5)]),(5,[(2,1,3)]),(9,[(1,1,2)]),(2,[(1,0,4)]),(3,[(1,2,3),(3,4,5)]),(0,[(2,2,3)]),(1,[(2,1,4)]),(5,[(2,1,2)]),(5,[(1,2,3)]),(9,[(2,0,2)]),(2,[(0,3,4),(3,5,0)]),(0,[(0,2,3)]),(2,[(2,3,4)]),(29,[(3,1,2)]),(2,[(3,0,4)]),(9,[(2,1,2)]),(9,[(2,1,3)]),(2,[(0,3,4),(1,5,2)]),(4,[(1,4,2),(3,3,5)]),(0,[(3,4,2),(3,5,3),(2,0,6)]),(0,[(0,3,2),(2,0,5)]),(5,[(2,0,3)]),(31,[(2,0,1)]),(10,[(1,3,1),(0,0,4)]),(0,[(1,3,4)]),(0,[(2,0,3)]),(0,[(2,0,3),(3,5,2)]),(5,[(3,3,1),(1,4,2)]),(35,[]),(0,[(0,0,3)]),(0,[(0,3,4),(2,0,5)]),(0,[(2,0,3),(0,0,2)]),(0,[(3,2,3),(1,3,4)]),(4,[(3,2,4),(2,2,4)]),(0,[(2,2,4)]),(14,[(1,1,2)]),(0,[(0,0,3),(0,5,2)]),(2,[(0,3,4),(3,5,1)]),(10,[(1,3,1),(3,2,4)]),(0,[(2,0,4),(2,0,3)]),(2,[(1,0,4),(0,3,5)]),(5,[(3,3,1),(3,4,0)]),(0,[(2,3,4)]),(0,[(2,2,4),(2,0,3)]),(0,[(3,4,2),(3,5,3)]),(5,[(2,2,3),(2,0,2)]),(36,[]),(0,[(1,3,4),(0,5,2)]),(0,[(2,0,3),(0,0,3)]),(0,[(2,2,4),(0,0,3)]),(0,[(3,4,2),(1,5,3)]),(5,[(2,0,3),(2,0,2)]),(10,[(3,1,3),(2,1,3)]),(0,[(0,0,2)]),(5,[(0,0,1)]),(0,[(1,3,4),(0,1,5)]),(0,[(2,0,2),(0,2,3)]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,2),(3,5,3)]),(0,[(3,4,2),(3,5,0)]),(1,[(2,0,4),(0,0,4)]),(2,[(0,3,0),(3,5,1)]),(9,[(1,1,2),(3,3,4)]),(9,[(3,2,1),(2,0,4)]),(0,[(0,3,2),(1,3,2),(3,5,6)]),(0,[(1,2,3)]),(0,[(2,0,4)]),(0,[(3,3,4)]),(2,[(3,0,3)]),(0,[(0,4,2),(2,3,5)]),(0,[(1,2,3),(0,2,3)]),(0,[(1,2,3),(0,3,4)]),(0,[(1,2,3),(2,3,4)]),(0,[(1,3,4),(0,0,5)]),(0,[(2,0,3),(0,2,3)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,3,4),(2,0,3)]),(0,[(2,3,4),(3,5,2)]),(0,[(3,3,2),(3,5,0)]),(0,[(3,3,4),(3,5,2)]),(1,[(0,0,4),(3,5,1)]),(2,[(1,0,4),(3,2,5)]),(0,[(0,0,3),(3,4,2),(3,6,0)]),(0,[(0,3,4)]),(0,[(2,0,2)]),(0,[(0,0,3),(2,5,4)]),(0,[(0,0,4),(3,5,2)]),(0,[(0,2,3),(0,0,3)]),(0,[(0,2,4),(2,0,3)]),(0,[(0,3,4),(3,5,2)]),(0,[(2,0,4),(3,5,2)]),(0,[(2,0,4),(3,5,3)]),(0,[(2,3,4),(0,0,3)]),(0,[(2,3,4),(3,5,0)]),(2,[(2,3,0),(1,5,2)]),(5,[(2,0,2),(0,0,2)]),(5,[(2,2,3),(2,1,3)]),(0,[(2,0,3),(0,2,3),(0,0,2)]),(0,[(2,0,3),(2,0,4),(3,6,2)]),(0,[(2,0,3),(3,5,2),(0,0,2)]),(0,[(0,0,4)]),(0,[(0,2,4)]),(0,[(3,2,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,2,3),(0,0,2)]),(0,[(0,2,4),(0,0,3)]),(0,[(0,4,2),(2,0,5)]),(0,[(1,4,2),(0,3,5)]),(0,[(2,0,2),(1,5,3)]),(0,[(2,0,3),(0,3,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,4),(1,5,3)]),(0,[(2,2,4),(0,3,4)]),(0,[(2,3,4),(0,0,4)]),(0,[(2,4,2),(3,5,3)]),(5,[(0,0,2),(3,4,1)]),(5,[(2,0,2),(1,4,3)]),(5,[(2,2,3),(0,0,2)]),(0,[(1,3,4),(0,5,2),(2,0,6)]),(0,[(1,3,4),(2,3,2),(3,6,0)]),(0,[(2,0,2),(1,3,4),(0,0,6)]),(0,[(2,0,2),(1,3,4),(0,6,2)]),(0,[(2,0,2),(1,3,4),(3,5,6)]),(0,[(2,0,3),(3,4,2),(1,6,5)]),(0,[(2,0,3),(3,4,2),(3,6,3)]),(0,[(2,0,3),(3,5,4),(2,0,6)]),(0,[(1,2,4)]),(0,[(0,0,3),(0,5,4)]),(0,[(0,0,4),(3,5,3)]),(0,[(0,3,4),(0,0,3)]),(0,[(0,4,2),(1,3,5)]),(0,[(2,0,2),(2,3,4)]),(0,[(2,0,3),(0,5,2)]),(0,[(2,2,3),(0,2,3)]),(0,[(2,3,2),(3,5,0)]),(0,[(2,3,4),(0,2,4)]),(0,[(3,2,3),(3,3,4)]),(5,[(2,1,3),(2,0,2)]),(5,[(3,3,1),(3,4,2)]),(5,[(3,3,2),(3,4,0)]),(0,[(0,0,3),(0,5,2),(3,6,0)]),(0,[(0,0,3),(2,5,4),(3,6,0)]),(0,[(0,0,3),(3,4,2),(3,6,3)]),(0,[(0,0,3),(3,4,2),(3,6,5)]),(0,[(0,0,3),(3,5,0),(0,5,2)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(2,0,3),(0,4,2),(2,0,6)]),(0,[(2,0,3),(2,0,4),(3,6,3)]),(0,[(2,0,3),(3,5,4),(2,0,4)]),(0,[(3,3,4),(3,5,2),(2,0,6)]),(0,[(3,4,2),(3,5,3),(1,0,6)]),(0,[(0,0,3),(3,5,2)]),(0,[(1,3,2),(0,1,5)]),(0,[(1,3,2),(3,4,5)]),(0,[(1,3,4),(0,3,4)]),(0,[(1,4,2),(3,3,5)]),(0,[(2,0,2),(3,3,4)]),(0,[(2,0,4),(0,3,4)]),(0,[(2,3,4),(3,3,4)]),(0,[(2,4,2),(1,5,3)]),(0,[(3,2,3),(0,3,4)]),(0,[(3,2,3),(2,2,3)]),(0,[(3,2,3),(2,3,4)]),(0,[(3,3,4),(3,5,0)]),(5,[(0,2,1),(2,0,4)]),(5,[(2,1,3),(0,0,2)]),(5,[(3,3,0),(0,4,2)]),(0,[(0,0,3),(0,5,4),(3,6,0)]),(0,[(0,0,4),(3,5,2),(3,6,3)]),(0,[(0,3,4),(2,0,5),(1,3,2)]),(0,[(2,0,2),(1,3,4),(0,1,6)]),(0,[(2,0,2),(2,3,4),(1,5,6)]),(0,[(2,0,2),(3,3,4),(1,5,6)]),(0,[(2,0,2),(3,3,4),(3,6,2)]),(0,[(2,3,4),(3,5,2),(2,0,6)]),(0,[(3,3,4),(2,3,2),(3,6,0)]),(5,[(3,3,2),(3,3,1),(1,5,2)]),(0,[(3,2,4)]),(0,[(0,2,3),(0,0,4)]),(0,[(1,4,2),(0,1,5)]),(0,[(2,0,2),(0,3,4)]),(0,[(2,2,3),(0,0,4)]),(3,[(2,2,3),(2,2,4)]),(5,[(1,2,3),(2,2,3)]),(5,[(2,0,2),(0,0,1)]),(5,[(2,0,3),(2,2,3)]),(5,[(3,2,1),(3,4,0)]),(9,[(0,0,1),(1,2,4)]),(9,[(2,0,1),(2,1,3)]),(0,[(0,3,4),(1,3,2),(0,1,6)]),(0,[(0,3,4),(2,0,5),(0,6,2)]),(0,[(0,3,4),(2,0,5),(2,3,2)]),(0,[(0,3,4),(2,3,2),(3,6,0)]),(0,[(0,3,4),(3,4,2),(3,6,0)]),(0,[(0,3,4),(3,5,2),(2,3,2)]),(0,[(0,3,4),(3,5,2),(3,6,0)]),(0,[(0,4,2),(2,3,5),(3,6,0)]),(0,[(1,3,4),(0,1,5),(2,3,2)]),(0,[(2,0,2),(0,3,4),(1,5,6)]),(0,[(2,0,3),(0,4,2),(2,3,6)]),(0,[(2,0,4),(2,0,3),(0,3,4)]),(0,[(2,0,4),(3,5,2),(2,3,6)]),(0,[(2,3,4),(2,3,2),(3,6,0)]),(5,[(1,1,3)]),(0,[(1,3,2),(0,4,5)]),(0,[(2,2,3),(0,3,4)]),(0,[(3,3,4),(0,0,2)]),(0,[(3,3,4),(0,2,3)]),(0,[(0,0,3),(0,4,2),(2,3,6)]),(0,[(0,0,3),(0,4,2),(2,5,6)]),(0,[(0,0,4),(3,3,2),(3,6,0)]),(0,[(0,3,4),(2,0,5),(2,6,2)]),(0,[(1,3,4),(2,3,2),(3,6,5)]),(0,[(2,0,2),(0,3,4),(2,0,6)]),(0,[(2,0,3),(0,4,2),(1,5,6)]),(0,[(2,3,4),(0,4,2),(2,0,6)]),(0,[(2,3,4),(3,5,2),(2,3,2)]),(0,[(3,2,3),(2,3,4),(3,3,4)]),(3,[(3,4,2),(2,2,3),(3,6,0)]),(0,[(0,2,3),(0,3,4)]),(0,[(0,3,4),(0,0,2)]),(3,[(0,0,2),(2,2,4)]),(3,[(2,0,2),(1,5,4)]),(5,[(1,2,3),(0,0,4)]),(5,[(2,0,3),(0,0,1)]),(5,[(3,2,1),(1,4,3)]),(9,[(0,0,1),(2,1,3)]),(0,[(0,0,2),(0,3,4),(2,0,6)]),(0,[(0,0,4),(1,5,3),(0,1,6)]),(0,[(0,3,4),(1,3,4),(0,6,2)]),(0,[(0,3,4),(2,0,5),(1,6,2)]),(0,[(0,3,4),(2,0,5),(3,3,2)]),(0,[(0,3,4),(2,0,5),(3,6,2)]),(0,[(0,4,2),(1,3,5),(0,1,6)]),(0,[(0,4,2),(2,0,5),(3,6,3)]),(0,[(1,3,4),(0,1,5),(3,6,0)]),(0,[(2,0,4),(3,5,3),(2,0,6)]),(1,[(0,0,4),(3,5,0),(3,5,1)]),(5,[(0,0,2),(3,4,1),(2,0,2)]),(5,[(2,0,3),(2,2,3),(2,0,2)]),(5,[(3,3,1),(3,4,2),(3,5,0)]),(3,[(1,2,3),(2,2,4)]),(5,[(0,2,1),(1,3,4)]),(5,[(1,2,3),(3,4,0)]),(5,[(2,0,3),(1,4,2)]),(5,[(3,3,0),(3,4,2)]),(0,[(0,3,4),(1,3,4),(0,1,6)]),(0,[(0,3,4),(2,0,5),(0,3,2)]),(0,[(0,3,4),(3,3,2),(1,6,5)]),(0,[(1,3,4),(0,1,5),(1,6,2)]),(0,[(2,0,4),(3,5,2),(0,3,4)]),(9,[(2,1,2),(3,4,0),(2,1,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,8,9,12,13,20,21,24,28,45,53,54,55],[1,11,15,16,25,29,30,37,38,41,44,47,50,51,52,56,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,64,128,256,512,4096,8192,1048576,2097152,16777216,268435456,35184372088832,9007199254740992,18014398509481984,36028797018963968]
def stop_QM : List Nat := [2,2048,32768,65536,33554432,536870912,1073741824,137438953472,274877906944,2199023255552,17592186044416,140737488355328,1125899906842624,2251799813685248,4503599627370496,72057594037927936,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 314 314 524287 15 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592,67108992]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,35184372088831]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,0,1,5,4,12,3,6,11,7,9,13,17,18,21,14],[15,26,19,34,16,23,30,29,31,27,33,22,36,25,37,48],[38,43,35,32,24,44,45,28,55,54,41,50,39,42,56,51],[49,40,47,59,8,46,78,52,60,62,66,63,72,53,57,58],[69,64,67,68,80,85,70,75,100,10,61,71,77,79,125,81],[65,82,124,74,84,76,88,89,83,86,92,93,73,87,95,96],[98,99,123,354,433,91,101,103,107,325,428,430,452,97,105,106],[316,319,321,326,340,343,367,372,378,391,431,454,703,104,109,110],[111,112,113,114,314,315,318,323,327,335,338,339,351,352,355,364],[368,369,373,397,411,434,449,453,457,556,102,115,118,120,121,122],[126,228,317,320,322,332,333,334,337,344,345,346,347,348,349,353],[356,359,360,365,394,401,422,424,435,437,444,451,472,473,20,94],[117,119,127,128,130,131,132,134,135,136,137,138,139,140,141,143],[144,324,328,336,341,342,357,366,370,382,383,396,410,412,414,418],[419,423,438,439,440,450,466,471,480,481,487,489,491,500,504,538],[539,569,628,649,686,691,116,129,146,147,148,149,150,151,152,153],[154,155,156,157,158,159,160,161,178,179,329]]
def stop_d_4 : List (List Nat) := [[w260,w6,w226,w3,w5],[w6,w48,w183,w3,w5],[w6,w69,w8,w3,w5],[w1,w8,w36,w189,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w12,w1,w8,w36,w0,w5],[w12,w1,w8,w4,w0,w34],[w12,w1,w4,w0,w135,w54],[w18,w62,w8,w4,w0,w3],[w194,w1,w4,w0,w247,w5],[w80,w1,w8,w4,w0,w5],[w369,w113,w4,w0,w3,w5],[w107,w113,w4,w0,w3,w5],[w107,w8,w27,w0,w3,w5],[w260,w6,w1,w2,w3,w5],[w370,w31,w1,w2,w27,w5],[w262,w6,w1,w2,w3,w5],[w85,w160,w549,w4,w0,w5],[w264,w113,w4,w0,w3,w5],[w65,w24,w35,w1,w3,w5],[w74,w6,w125,w2,w3,w5],[w74,w6,w2,w226,w3,w5],[w74,w38,w1,w2,w3,w5],[w26,w6,w48,w1,w8,w5],[w26,w6,w156,w1,w3,w5],[w26,w6,w1,w8,w72,w5],[w26,w29,w1,w0,w247,w5],[w26,w1,w224,w8,w0,w5],[w10,w31,w125,w2,w27,w5],[w10,w42,w1,w2,w27,w5],[w108,w93,w17,w1,w4,w0],[w394,w1,w2,w4,w0,w3],[w402,w39,w2,w4,w0,w3],[w150,w39,w2,w4,w0,w3],[w110,w21,w1,w2,w4,w5],[w110,w1,w8,w4,w0,w5],[w81,w6,w69,w1,w2,w3],[w81,w291,w1,w2,w0,w3],[w6,w16,w69,w1,w2,w3],[w6,w75,w48,w1,w3,w5],[w6,w48,w32,w8,w3,w5],[w6,w93,w17,w1,w4,w3],[w6,w156,w1,w3,w47,w5],[w6,w278,w1,w2,w3,w5],[w6,w115,w51,w1,w2,w3],[w6,w21,w68,w2,w3,w5],[w6,w21,w1,w2,w36,w5],[w6,w21,w1,w2,w47,w5],[w6,w17,w1,w180,w2,w3],[w6,w142,w8,w0,w3,w5],[w6,w68,w8,w0,w3,w5],[w6,w59,w69,w1,w2,w3],[w6,w69,w13,w2,w3,w5],[w6,w32,w8,w72,w3,w5],[w6,w51,w1,w2,w19,w3],[w6,w297,w1,w2,w3,w5],[w6,w1,w180,w2,w3,w5],[w6,w1,w2,w550,w3,w5],[w6,w1,w8,w36,w0,w5],[w6,w1,w8,w4,w37,w5],[w6,w1,w8,w0,w47,w5],[w6,w1,w311,w0,w3,w5],[w6,w1,w0,w341,w3,w5],[w6,w1,w0,w190,w3,w5],[w6,w8,w183,w0,w3,w5],[w171,w1,w2,w328,w0,w5],[w171,w1,w2,w0,w241,w5],[w408,w42,w1,w2,w0,w5],[w38,w111,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 28 [17964739195550249155,5704832246020353805,15366066476856103674,273117948587275200]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w38,w1,w2,w0,w239,w5],[w38,w1,w2,w0,w634,w5],[w38,w1,w2,w3,w191,w5],[w38,w1,w0,w190,w3,w5],[w24,w39,w1,w2,w0,w3],[w24,w174,w35,w0,w3,w5],[w24,w207,w131,w2,w3,w5],[w24,w131,w2,w136,w3,w5],[w24,w2,w570,w0,w3,w5],[w24,w2,w571,w0,w3,w5],[w101,w39,w1,w2,w0,w3],[w269,w125,w2,w0,w3,w5],[w31,w1,w2,w551,w27,w5],[w39,w97,w2,w4,w0,w3],[w39,w520,w2,w4,w0,w3],[w39,w1,w2,w587,w0,w3],[w39,w1,w8,w4,w0,w3],[w39,w1,w4,w0,w135,w3],[w39,w1,w4,w0,w649,w3],[w42,w1,w2,w27,w0,w5],[w42,w1,w4,w0,w650,w5],[w427,w1,w2,w4,w0,w5],[w452,w8,w4,w0,w3,w5],[w75,w53,w8,w0,w3,w5],[w75,w1,w8,w45,w0,w5],[w75,w1,w8,w36,w0,w5],[w454,w1,w8,w0,w3,w5],[w48,w1,w8,w4,w37,w5],[w48,w1,w4,w336,w3,w5],[w48,w183,w4,w0,w3,w5],[w48,w225,w4,w0,w3,w5],[w48,w310,w4,w0,w3,w5],[w172,w30,w27,w0,w3,w5],[w113,w11,w4,w0,w3,w5],[w113,w1,w4,w0,w15,w5],[w154,w33,w27,w0,w3,w5],[w455,w93,w17,w4,w0,w3],[w155,w30,w27,w0,w3,w5],[w155,w2,w27,w0,w3,w5],[w465,w17,w1,w4,w0,w3],[w93,w17,w11,w4,w0,w3],[w93,w17,w298,w4,w0,w3],[w93,w17,w1,w7,w4,w3],[w30,w67,w27,w0,w3,w5],[w30,w25,w27,w0,w3,w5],[w35,w176,w1,w4,w0,w3],[w35,w17,w11,w4,w0,w3],[w35,w1,w540,w0,w3,w5],[w115,w177,w1,w2,w0,w3],[w283,w59,w1,w2,w0,w3],[w53,w8,w7,w0,w3,w5],[w95,w17,w11,w2,w0,w3],[w95,w17,w1,w2,w0,w3],[w95,w1,w2,w0,w3,w5],[w284,w214,w2,w7,w4,w3],[w21,w1,w2,w7,w45,w5],[w21,w1,w2,w132,w4,w5],[w21,w1,w2,w145,w4,w5],[w490,w2,w4,w9,w0,w3],[w17,w11,w2,w27,w0,w3],[w17,w11,w2,w4,w55,w3],[w17,w1,w553,w4,w0,w3],[w127,w1,w2,w4,w0,w34],[w177,w1,w2,w19,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 15 [16203730935039725111,17562270301460237822,40717]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w62,w8,w4,w0,w3,w138],[w491,w8,w4,w0,w3,w5],[w59,w8,w7,w4,w0,w3],[w117,w8,w4,w0,w3,w5],[w69,w8,w4,w0,w3,w5],[w32,w224,w8,w0,w3,w5],[w215,w8,w0,w3,w5],[w11,w33,w27,w0,w3,w5],[w11,w8,w184,w4,w3,w5],[w11,w8,w27,w0,w3,w5],[w11,w8,w4,w189,w3,w5],[w158,w8,w4,w0,w3,w5],[w513,w1,w2,w4,w0,w3],[w25,w77,w27,w0,w3,w5],[w25,w2,w322,w0,w3,w5],[w25,w2,w27,w0,w3,w5],[w1,w86,w2,w36,w0,w5],[w1,w86,w2,w4,w37,w5],[w1,w532,w2,w4,w0,w3],[w1,w533,w2,w4,w0,w3],[w1,w534,w2,w4,w0,w3],[w1,w537,w2,w0,w3,w5],[w1,w2,w319,w0,w3,w34],[w1,w2,w319,w37,w3,w5],[w1,w2,w4,w0,w631,w5],[w1,w182,w27,w0,w3,w5],[w1,w8,w184,w4,w15,w5],[w1,w8,w7,w45,w0,w5],[w1,w8,w7,w4,w37,w5],[w1,w8,w132,w4,w0,w5],[w1,w8,w145,w4,w0,w5],[w1,w8,w27,w0,w15,w5],[w1,w8,w4,w0,w37,w138],[w1,w8,w4,w0,w34,w23],[w1,w8,w4,w0,w100,w5],[w1,w8,w4,w0,w682,w5],[w1,w8,w4,w0,w121,w5],[w1,w8,w4,w37,w72,w5],[w1,w8,w4,w189,w15,w5],[w1,w569,w4,w0,w3,w5],[w1,w83,w184,w4,w3,w5],[w1,w83,w27,w0,w3,w5],[w1,w4,w0,w340,w252,w5],[w2,w225,w27,w0,w3,w5],[w560,w8,w4,w0,w3,w5],[w564,w8,w4,w0,w3,w5],[w565,w8,w4,w0,w3,w5],[w8,w4,w0,w651,w3,w5],[w8,w4,w0,w652,w3,w5],[w8,w4,w0,w3,w677,w5],[w8,w4,w0,w3,w678,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 42 [8454367360914760691,4265458343955644631,17562333064473753358,4116139371423546147,2470986078405]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 179 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w255,w24,w1,w2,w9,w0,w3],[w357,w42,w1,w2,w4,w0,w5],[w256,w1,w179,w2,w4,w0,w3],[w361,w1,w83,w4,w0,w3,w5],[w12,w107,w8,w4,w0,w3,w5],[w12,w22,w1,w2,w36,w0,w5],[w12,w22,w1,w2,w4,w0,w34],[w12,w10,w1,w2,w36,w0,w5],[w12,w10,w1,w2,w4,w0,w79],[w12,w10,w1,w2,w4,w0,w34],[w12,w150,w2,w4,w9,w0,w3],[w12,w24,w1,w2,w9,w0,w3],[w12,w101,w1,w2,w9,w0,w3],[w12,w42,w1,w2,w4,w0,w5],[w12,w172,w30,w4,w0,w3,w5],[w12,w173,w1,w8,w4,w0,w3],[w12,w154,w33,w4,w0,w3,w5],[w12,w155,w30,w4,w0,w3,w5],[w12,w277,w1,w33,w4,w0,w3],[w12,w209,w30,w1,w4,w0,w3],[w12,w30,w67,w4,w0,w3,w5],[w12,w30,w25,w4,w0,w3,w5],[w12,w30,w1,w36,w0,w3,w5],[w12,w30,w1,w4,w9,w0,w3],[w12,w30,w1,w4,w0,w3,w34],[w12,w116,w1,w2,w4,w0,w3],[w12,w67,w2,w36,w0,w3,w5],[w12,w67,w2,w4,w0,w3,w34],[w12,w176,w1,w2,w4,w0,w3],[w12,w17,w11,w2,w4,w0,w3],[w12,w51,w1,w2,w4,w0,w3],[w12,w11,w2,w4,w0,w57,w3],[w12,w11,w33,w4,w0,w3,w5],[w12,w11,w8,w4,w0,w3,w5],[w12,w13,w1,w2,w36,w0,w5],[w12,w13,w1,w2,w4,w0,w34],[w12,w97,w2,w4,w9,w0,w3],[w12,w25,w2,w36,w0,w3,w5],[w12,w25,w2,w4,w9,w0,w3],[w12,w25,w2,w4,w0,w3,w34],[w12,w25,w2,w4,w0,w3,w5],[w12,w1,w2,w36,w14,w0,w5],[w12,w1,w2,w36,w9,w0,w3],[w12,w1,w2,w36,w0,w3,w34],[w12,w1,w2,w321,w0,w3,w5],[w12,w1,w2,w4,w134,w0,w54],[w12,w1,w2,w4,w14,w0,w34],[w12,w1,w2,w4,w0,w245,w3],[w12,w1,w2,w4,w0,w246,w3],[w12,w1,w2,w4,w0,w3,w351],[w12,w1,w2,w4,w0,w3,w353],[w12,w1,w182,w4,w0,w3,w5],[w12,w1,w33,w4,w9,w0,w3],[w12,w1,w33,w4,w0,w57,w3],[w12,w1,w8,w4,w9,w0,w3],[w12,w1,w8,w4,w0,w15,w5],[w12,w1,w83,w4,w0,w3,w5],[w12,w1,w4,w9,w0,w135,w3],[w18,w107,w8,w4,w0,w3,w5],[w18,w65,w24,w1,w2,w3,w5],[w18,w10,w31,w1,w2,w4,w61],[w18,w10,w42,w1,w2,w4,w5],[w18,w140,w24,w1,w2,w0,w3],[w18,w24,w16,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 55 [8297817659353980727,4667892027345435665,2169133671656926303,10733129946532902207,875885528315578959,11487464343131863407,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w18,w16,w1,w8,w4,w0,w3],[w18,w42,w1,w2,w4,w0,w5],[w18,w172,w30,w4,w0,w3,w5],[w18,w154,w33,w4,w0,w3,w5],[w18,w155,w30,w4,w0,w3,w5],[w18,w30,w67,w4,w0,w3,w5],[w18,w30,w25,w4,w0,w3,w5],[w18,w175,w25,w2,w4,w0,w3],[w18,w175,w1,w2,w4,w0,w3],[w18,w17,w11,w2,w4,w0,w3],[w18,w62,w13,w2,w4,w0,w3],[w18,w11,w33,w4,w0,w3,w5],[w18,w11,w8,w4,w0,w3,w5],[w18,w25,w2,w4,w0,w3,w5],[w18,w1,w179,w2,w4,w0,w3],[w18,w1,w303,w2,w4,w0,w3],[w18,w1,w2,w4,w0,w3,w348],[w18,w1,w182,w4,w0,w3,w5],[w18,w1,w8,w4,w0,w15,w5],[w18,w1,w83,w4,w0,w3,w5],[w257,w25,w2,w4,w0,w3,w5],[w147,w42,w1,w2,w4,w0,w5],[w363,w1,w2,w4,w0,w3,w5],[w165,w1,w2,w27,w0,w3,w5],[w364,w1,w2,w4,w0,w3,w5],[w90,w6,w21,w1,w2,w4,w5],[w90,w6,w1,w8,w4,w0,w5],[w90,w1,w86,w2,w4,w0,w5],[w194,w1,w2,w4,w0,w240,w5],[w365,w10,w1,w2,w4,w0,w5],[w80,w22,w1,w2,w4,w0,w5],[w80,w10,w1,w2,w4,w0,w5],[w80,w30,w1,w4,w0,w3,w5],[w80,w67,w2,w4,w0,w3,w5],[w80,w13,w1,w2,w4,w0,w5],[w80,w25,w2,w4,w0,w3,w5],[w80,w1,w2,w36,w0,w3,w5],[w80,w1,w2,w4,w14,w0,w5],[w366,w39,w1,w2,w4,w0,w3],[w259,w1,w2,w4,w0,w3,w34],[w259,w1,w2,w4,w37,w3,w5],[w367,w75,w8,w4,w0,w3,w5],[w368,w48,w8,w4,w0,w3,w5],[w107,w6,w8,w4,w0,w3,w5],[w107,w8,w7,w4,w0,w3,w5],[w107,w8,w4,w0,w3,w5,w23],[w261,w206,w4,w0,w3,w5],[w371,w1,w2,w4,w0,w3,w5],[w373,w1,w2,w4,w0,w3,w5],[w262,w1,w2,w4,w0,w3,w5],[w85,w35,w1,w4,w0,w3,w5],[w85,w160,w2,w4,w0,w84,w5],[w85,w1,w2,w27,w0,w3,w5],[w374,w1,w2,w4,w0,w3,w5],[w264,w127,w2,w4,w0,w3,w5],[w22,w110,w1,w2,w4,w0,w5],[w22,w6,w1,w2,w36,w0,w5],[w22,w6,w1,w2,w4,w37,w5],[w22,w6,w1,w2,w0,w47,w5],[w22,w39,w1,w2,w4,w0,w3],[w22,w35,w1,w4,w0,w15,w5],[w22,w1,w2,w7,w45,w0,w5],[w22,w1,w2,w7,w4,w37,w5],[w22,w1,w2,w132,w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 135 [17348340528268228991,17347744680027871517,16713105381786343965,14011748882568377100,18257323884543150320,2157418623572892701,2865332975402170173,13969897029697134348,3888211438205916664,7188620953997854268,1603135574736814559,15122973328090340858,8630365596398984688,18097659943259247071,4574386354405915703,12804217284200739703,1419673684303467491,15343924425854430992,1554961]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w22,w1,w2,w145,w4,w0,w5],[w22,w1,w2,w27,w0,w15,w5],[w22,w1,w2,w4,w0,w34,w23],[w22,w1,w2,w4,w0,w100,w5],[w22,w1,w2,w4,w0,w121,w5],[w65,w24,w1,w2,w3,w5,w23],[w65,w205,w1,w2,w50,w0,w5],[w65,w275,w1,w2,w4,w0,w5],[w379,w24,w1,w2,w0,w3,w5],[w122,w58,w6,w1,w2,w3,w5],[w122,w6,w1,w2,w0,w3,w5],[w122,w1,w2,w133,w0,w3,w5],[w123,w10,w1,w2,w60,w0,w5],[w123,w6,w1,w2,w0,w3,w5],[w123,w1,w2,w50,w0,w3,w5],[w123,w1,w2,w4,w9,w0,w3],[w74,w26,w6,w1,w2,w3,w5],[w74,w6,w1,w2,w0,w3,w5],[w74,w6,w1,w2,w3,w47,w5],[w74,w6,w1,w2,w3,w5],[w74,w24,w1,w2,w0,w3,w5],[w74,w24,w1,w2,w3,w5],[w74,w1,w2,w133,w0,w3,w5],[w380,w1,w2,w4,w0,w3,w5],[w148,w6,w1,w2,w14,w0,w5],[w148,w6,w1,w2,w0,w104,w5],[w26,w6,w21,w1,w2,w0,w5],[w26,w6,w21,w1,w2,w5],[w26,w6,w1,w86,w2,w0,w5],[w26,w6,w1,w2,w3,w121,w5],[w26,w6,w1,w8,w0,w5],[w26,w29,w1,w2,w14,w0,w5],[w26,w29,w1,w2,w0,w240,w5],[w26,w48,w1,w8,w4,w0,w5],[w26,w156,w1,w4,w0,w3,w5],[w26,w21,w102,w1,w2,w0,w5],[w26,w1,w8,w4,w0,w72,w5],[w91,w10,w6,w1,w2,w0,w5],[w91,w10,w1,w2,w50,w0,w5],[w91,w6,w1,w2,w0,w73,w5],[w91,w522,w2,w4,w0,w3,w5],[w91,w1,w307,w4,w0,w3,w5],[w92,w39,w1,w2,w4,w0,w3],[w265,w271,w1,w2,w4,w0,w5],[w10,w170,w1,w2,w4,w0,w5],[w10,w6,w31,w1,w2,w19,w5],[w10,w6,w42,w1,w2,w4,w5],[w10,w6,w1,w2,w0,w47,w5],[w10,w171,w1,w2,w4,w0,w5],[w10,w31,w1,w2,w7,w50,w5],[w10,w31,w1,w2,w27,w0,w5],[w10,w31,w1,w2,w27,w5],[w10,w272,w1,w2,w4,w0,w5],[w10,w39,w1,w2,w4,w0,w3],[w10,w42,w1,w2,w7,w4,w5],[w10,w42,w1,w2,w4,w5,w23],[w10,w206,w35,w4,w0,w3,w5],[w10,w174,w35,w4,w0,w3,w5],[w10,w1,w2,w312,w4,w0,w5],[w10,w1,w2,w7,w45,w0,w5],[w10,w1,w2,w44,w60,w0,w5],[w10,w1,w2,w103,w50,w0,w5],[w10,w1,w2,w27,w0,w15,w5],[w10,w1,w2,w4,w0,w192,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 122 [6994343158271734714,11505478289411020985,10064415944066712828,14895849658905889707,868165532681352800,4331337844069835231,2034614067659480124,13890158733486238635,14335454325877490112,12946693336345926255,13184973718934308663,9027091374150431707,9653091086727348703,7502426468257423183,11203854288666359455,577553]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w10,w1,w2,w4,w0,w100,w5],[w10,w1,w2,w4,w242,w5],[w382,w1,w2,w4,w9,w0,w3],[w196,w1,w2,w4,w9,w0,w3],[w58,w6,w1,w2,w7,w3,w5],[w58,w1,w2,w7,w133,w3,w5],[w58,w1,w2,w4,w0,w54,w5],[w384,w1,w8,w4,w0,w72,w5],[w28,w6,w21,w1,w2,w4,w5],[w28,w6,w1,w8,w4,w0,w5],[w28,w38,w1,w2,w14,w0,w5],[w28,w38,w1,w2,w0,w104,w5],[w28,w75,w1,w8,w4,w0,w5],[w28,w48,w1,w8,w4,w0,w5],[w28,w21,w1,w2,w7,w4,w5],[w28,w1,w86,w2,w4,w0,w5],[w28,w1,w8,w7,w4,w0,w5],[w28,w1,w8,w4,w0,w72,w5],[w28,w1,w8,w4,w0,w138],[w108,w24,w1,w2,w0,w5],[w108,w17,w1,w2,w4,w0,w87],[w389,w1,w8,w4,w0,w3,w5],[w391,w35,w1,w4,w0,w3,w5],[w197,w1,w2,w19,w0,w3,w5],[w392,w1,w2,w4,w0,w3,w5],[w393,w1,w2,w4,w0,w3,w5],[w198,w51,w1,w2,w4,w0,w3],[w395,w17,w1,w2,w4,w0,w3],[w139,w11,w2,w4,w0,w3,w5],[w139,w1,w2,w71,w0,w3,w5],[w139,w1,w33,w4,w0,w3,w5],[w399,w24,w2,w0,w3,w5],[w20,w11,w2,w27,w0,w3,w5],[w20,w11,w2,w4,w41,w3,w5],[w20,w1,w33,w27,w0,w3,w5],[w20,w1,w33,w4,w41,w3,w5],[w267,w11,w2,w4,w41,w3,w5],[w400,w39,w1,w2,w4,w0,w3],[w109,w39,w1,w2,w4,w0,w3],[w167,w11,w2,w4,w0,w3,w5],[w167,w1,w33,w4,w0,w3,w5],[w401,w1,w2,w4,w0,w57,w3],[w150,w29,w2,w4,w0,w3,w5],[w150,w2,w4,w9,w0,w3,w23],[w169,w1,w2,w19,w0,w73,w5],[w110,w38,w1,w2,w0,w3,w5],[w110,w13,w1,w2,w4,w0,w5],[w268,w1,w2,w4,w0,w346,w5],[w170,w1,w2,w7,w0,w3,w5],[w81,w6,w68,w1,w2,w0,w3],[w6,w140,w1,w2,w0,w3,w5],[w6,w38,w1,w2,w40,w3,w5],[w6,w38,w1,w2,w0,w3,w5],[w6,w16,w68,w1,w2,w0,w3],[w6,w200,w1,w2,w0,w3,w5],[w6,w273,w1,w2,w0,w3,w5],[w6,w75,w1,w8,w0,w3,w5],[w6,w48,w1,w8,w4,w3,w5],[w6,w208,w1,w4,w0,w3,w5],[w6,w472,w1,w4,w0,w3,w5],[w6,w94,w1,w4,w3,w5],[w6,w30,w1,w19,w0,w3,w5],[w6,w114,w21,w1,w2,w3,w5],[w6,w114,w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 184 [1948681067708488533,14106041764707453723,4339031271623569859,8877645388225265436,8877633731283816927,3142659094858797535,2070562891426364799,8317337028448432527,4574658019812564924,2157453846428836786,2590608626250039213,15371022710192159547,4297389342761210820,356066335000784991,12737724655464918823,12245819255700545295,14573620870523041871,17793861833358162675,9155747358840659563,2880280349671601841,5363737620179844399,12734755737097345803,1121661002017869296,2457477304569]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w6,w280,w1,w2,w0,w3,w5],[w6,w115,w17,w1,w2,w0,w3],[w6,w115,w1,w2,w0,w3,w5],[w6,w281,w1,w2,w0,w3,w5],[w6,w76,w11,w2,w0,w3,w5],[w6,w76,w70,w2,w0,w3,w5],[w6,w213,w1,w2,w0,w3,w5],[w6,w21,w32,w2,w0,w3,w5],[w6,w21,w32,w2,w3,w5],[w6,w21,w49,w2,w4,w3,w5],[w6,w21,w1,w2,w7,w3,w5],[w6,w21,w1,w2,w19,w3,w5],[w6,w21,w1,w2,w4,w15,w5],[w6,w287,w1,w2,w0,w3,w5],[w6,w17,w51,w1,w2,w4,w3],[w6,w17,w11,w2,w4,w0,w3],[w6,w17,w70,w2,w4,w0,w3],[w6,w17,w1,w2,w7,w0,w3],[w6,w17,w1,w2,w19,w0,w3],[w6,w17,w1,w2,w4,w87,w3],[w6,w142,w13,w2,w0,w3,w5],[w6,w68,w11,w2,w0,w3,w5],[w6,w68,w70,w2,w0,w3,w5],[w6,w68,w13,w2,w0,w3,w5],[w6,w59,w1,w2,w7,w0,w3],[w6,w59,w1,w2,w0,w3],[w6,w59,w1,w2,w0,w3,w5],[w6,w291,w1,w2,w0,w3,w5],[w6,w117,w1,w2,w0,w3,w5],[w6,w69,w1,w2,w0,w3,w5],[w6,w69,w1,w2,w3,w5],[w6,w32,w86,w2,w0,w3,w5],[w6,w32,w8,w0,w3,w5],[w6,w51,w1,w2,w4,w3,w5],[w6,w11,w8,w4,w0,w3,w5],[w6,w70,w8,w4,w0,w3,w5],[w6,w13,w1,w2,w36,w0,w5],[w6,w13,w1,w2,w4,w37,w5],[w6,w13,w1,w2,w0,w47,w5],[w6,w130,w2,w0,w3,w5],[w6,w97,w2,w4,w0,w3,w5],[w6,w25,w2,w19,w0,w3,w5],[w6,w523,w2,w4,w0,w3,w5],[w6,w178,w2,w19,w0,w3,w5],[w6,w49,w8,w4,w0,w3,w5],[w6,w1,w530,w2,w0,w3,w5],[w6,w1,w221,w2,w0,w3,w5],[w6,w1,w304,w2,w0,w3,w5],[w6,w1,w2,w7,w40,w3,w5],[w6,w1,w2,w230,w0,w3,w5],[w6,w1,w2,w232,w0,w3,w5],[w6,w1,w2,w313,w0,w3,w5],[w6,w1,w2,w318,w0,w3,w5],[w6,w1,w2,w234,w0,w3,w5],[w6,w1,w2,w320,w0,w3,w5],[w6,w1,w2,w19,w0,w79,w3],[w6,w1,w2,w19,w0,w335,w3],[w6,w1,w2,w19,w0,w57,w3],[w6,w1,w2,w19,w0,w243,w3],[w6,w1,w2,w19,w0,w3,w34],[w6,w1,w2,w19,w0,w3,w253],[w6,w1,w2,w19,w63,w3,w5],[w6,w1,w2,w4,w163,w3,w5],[w6,w1,w2,w236,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 207 [17618004753405379570,6588985449081503731,825222080014064700,3386737967346036571,4394171954584600509,5040477120283476028,11177356424641806123,929181854139293178,17487524656614334395,2576816013337138717,18157302164450381355,3124304200551489340,11727295857189826687,3167989548617509883,2159693413227400332,12747188451676019606,13213407132172468431,2057131408715468735,9198072233497169147,13961388444199993795,8345085965930454787,6896131165015309109,6862407580367199731,12735261313361532918,17130462563452104943,12820076587797581805,18429256599202379555,76562371526680537,222]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w6,w1,w2,w14,w0,w47,w5],[w6,w1,w2,w330,w0,w3,w5],[w6,w1,w2,w331,w0,w3,w5],[w6,w1,w2,w162,w0,w3,w5],[w6,w1,w2,w162,w3,w5],[w6,w1,w2,w332,w0,w3,w5],[w6,w1,w2,w333,w0,w3,w5],[w6,w1,w2,w0,w104,w47,w5],[w6,w1,w2,w0,w188,w3,w5],[w6,w1,w2,w0,w632,w3,w5],[w6,w1,w2,w0,w3,w250,w5],[w6,w1,w2,w0,w3,w669,w5],[w6,w1,w2,w0,w3,w349,w5],[w6,w1,w2,w0,w3,w251,w5],[w6,w1,w2,w0,w73,w47,w5],[w6,w1,w2,w3,w47,w121,w5],[w6,w1,w222,w19,w0,w3,w5],[w6,w1,w223,w19,w0,w3,w5],[w6,w1,w33,w19,w0,w3,w5],[w6,w1,w8,w7,w0,w3,w5],[w6,w1,w8,w19,w0,w3,w5],[w6,w1,w8,w4,w0,w15,w5],[w6,w1,w8,w4,w72,w3,w5],[w6,w1,w568,w4,w0,w3,w5],[w6,w1,w83,w4,w0,w3,w5],[w406,w24,w1,w2,w0,w3,w5],[w29,w24,w1,w2,w0,w3,w5],[w29,w101,w1,w2,w0,w3,w5],[w29,w30,w1,w4,w0,w3,w5],[w29,w76,w1,w2,w0,w3,w5],[w29,w17,w1,w2,w4,w0,w3],[w29,w97,w2,w4,w0,w3,w5],[w29,w25,w2,w4,w0,w3,w5],[w29,w524,w2,w4,w0,w3,w5],[w29,w1,w2,w44,w9,w0,w3],[w29,w1,w2,w103,w0,w3,w5],[w29,w1,w2,w71,w0,w3,w5],[w29,w1,w2,w36,w0,w3,w5],[w29,w1,w2,w56,w0,w3,w5],[w29,w1,w33,w4,w0,w3,w5],[w29,w1,w8,w4,w0,w3,w5],[w29,w1,w4,w0,w135,w3,w5],[w29,w1,w4,w0,w247,w3,w5],[w199,w1,w2,w4,w0,w3,w5],[w199,w1,w2,w163,w0,w3,w5],[w199,w1,w2,w0,w3,w5],[w407,w1,w2,w4,w0,w3,w5],[w171,w42,w1,w2,w4,w0,w5],[w140,w38,w1,w2,w0,w3,w5],[w409,w24,w1,w2,w0,w3,w5],[w410,w1,w2,w0,w55,w3,w5],[w38,w24,w1,w2,w0,w3,w5],[w38,w151,w1,w2,w0,w3,w5],[w38,w16,w1,w2,w40,w3,w5],[w38,w16,w1,w2,w0,w3,w5],[w38,w112,w1,w2,w0,w3,w5],[w38,w152,w1,w2,w0,w3,w5],[w38,w1,w2,w144,w0,w3,w5],[w38,w1,w2,w229,w0,w3,w5],[w38,w1,w2,w7,w40,w3,w5],[w38,w1,w2,w7,w0,w3,w5],[w38,w1,w2,w45,w0,w3,w5],[w38,w1,w2,w326,w0,w3,w5],[w38,w1,w2,w40,w9,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 105 [12721322174421971083,8125853633688432312,16355025115194589104,17432606822481915947,4394142059669954240,4338715820999703355,18189940067613228940,18101417999242318556,1174074661155360047,18108812289672473358,13030281221311353060,7710562539980633787,461357625569]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w38,w1,w2,w40,w0,w3,w5],[w38,w1,w2,w162,w0,w3,w5],[w38,w1,w2,w9,w0,w3,w5],[w38,w1,w2,w0,w37,w3,w5],[w38,w1,w2,w0,w188,w3,w5],[w38,w1,w2,w0,w3,w5],[w411,w1,w2,w0,w3,w5],[w24,w35,w1,w0,w3,w5],[w24,w131,w2,w0,w3,w5],[w24,w528,w2,w0,w3,w5],[w24,w1,w2,w44,w0,w3,w5],[w24,w1,w2,w4,w0,w54,w5],[w24,w1,w2,w162,w0,w3,w5],[w24,w1,w2,w9,w0,w3,w23],[w24,w1,w2,w614,w0,w3,w5],[w24,w1,w2,w41,w0,w3,w5],[w24,w1,w2,w620,w0,w3,w5],[w24,w1,w2,w0,w55,w3,w5],[w24,w1,w2,w0,w249,w5],[w24,w1,w2,w0,w89,w5],[w24,w1,w2,w0,w54,w5],[w24,w1,w0,w190,w3,w5],[w101,w1,w2,w4,w0,w54,w5],[w101,w1,w2,w9,w0,w3,w23],[w101,w1,w2,w41,w0,w3,w5],[w101,w1,w2,w0,w54,w5],[w269,w1,w2,w0,w3,w5],[w151,w1,w2,w7,w0,w3,w5],[w418,w39,w1,w2,w4,w0,w3],[w111,w39,w1,w2,w4,w0,w3],[w111,w1,w2,w185,w4,w0,w5],[w16,w69,w1,w2,w4,w0,w3],[w16,w51,w1,w2,w4,w0,w3],[w16,w220,w1,w2,w4,w0,w3],[w16,w1,w8,w4,w0,w3,w138],[w424,w1,w8,w4,w0,w3,w5],[w39,w119,w1,w2,w4,w0,w3],[w39,w504,w1,w2,w4,w0,w3],[w39,w11,w1,w2,w4,w0,w3],[w39,w129,w1,w2,w4,w0,w3],[w39,w13,w1,w2,w4,w0,w3],[w39,w1,w2,w4,w134,w0,w3],[w39,w1,w2,w4,w605,w0,w3],[w39,w1,w2,w4,w14,w0,w3],[w39,w1,w2,w4,w146,w0,w3],[w39,w1,w2,w4,w0,w3,w88],[w39,w1,w2,w4,w0,w3,w667],[w39,w1,w2,w4,w0,w3,w54],[w426,w42,w1,w2,w4,w0,w5],[w42,w30,w1,w4,w0,w5],[w42,w25,w2,w4,w0,w5],[w42,w1,w2,w312,w4,w0,w5],[w42,w1,w2,w50,w4,w0,w5],[w42,w1,w2,w19,w4,w0,w5],[w42,w1,w2,w4,w609,w0,w5],[w42,w1,w2,w4,w9,w0,w5],[w42,w1,w2,w4,w0,w61,w5],[w42,w1,w2,w4,w0,w34,w5],[w42,w1,w2,w4,w0,w5,w254],[w42,w1,w2,w4,w0,w5,w685],[w428,w1,w2,w4,w0,w5],[w430,w1,w2,w4,w9,w0,w3],[w275,w1,w2,w4,w0,w5],[w451,w1,w8,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 122 [7762916679490451120,16099046879281791775,5829016660129266497,16654304785077325133,1737814583885684688,7713282117566759391,7727136459118780267,12746696622365985613,14159844271854044154,15384823532163370585,16130800888392124375,18357198979816750785,13267035640823381907,12731563971830476827,17542514760052809473,1036257951934375965,27992242304425045]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w453,w1,w83,w4,w0,w3,w5],[w75,w48,w1,w4,w0,w3,w5],[w75,w11,w8,w4,w0,w3,w5],[w75,w49,w8,w4,w0,w3,w5],[w75,w1,w8,w19,w0,w3,w5],[w75,w1,w8,w4,w0,w15,w5],[w48,w173,w1,w4,w0,w3,w5],[w48,w32,w8,w4,w0,w3,w5],[w48,w11,w8,w4,w0,w3,w5],[w48,w49,w8,w4,w0,w3,w5],[w48,w1,w8,w7,w4,w3,w5],[w48,w1,w8,w4,w0,w671,w5],[w48,w1,w8,w4,w0,w15,w5],[w48,w1,w4,w0,w72,w3,w5],[w173,w1,w8,w4,w0,w3,w23],[w113,w127,w1,w4,w0,w3,w5],[w113,w1,w8,w4,w0,w3,w5],[w113,w1,w4,w0,w3,w5],[w154,w33,w4,w0,w3,w5,w193],[w456,w126,w4,w0,w3,w5],[w457,w94,w4,w0,w3,w5],[w174,w35,w4,w14,w0,w3,w5],[w464,w1,w4,w0,w3,w5],[w466,w1,w4,w0,w3,w5],[w93,w17,w1,w4,w0,w87,w3],[w93,w17,w1,w4,w0,w3],[w93,w17,w1,w4,w0,w3,w5],[w93,w1,w4,w0,w3,w5],[w467,w1,w4,w0,w3,w5],[w468,w126,w1,w4,w0,w3,w5],[w126,w217,w4,w0,w3,w5],[w126,w1,w4,w9,w0,w3,w5],[w126,w1,w4,w0,w248,w3,w5],[w469,w1,w4,w0,w3,w5],[w471,w35,w1,w4,w0,w3,w5],[w208,w1,w7,w4,w0,w3,w5],[w209,w94,w1,w4,w0,w3,w5],[w473,w30,w1,w4,w0,w3,w5],[w474,w30,w1,w4,w0,w3,w5],[w94,w160,w4,w0,w3,w5],[w94,w1,w7,w4,w3,w5],[w94,w1,w4,w9,w0,w3,w5],[w94,w1,w4,w9,w3,w84,w5],[w94,w1,w4,w0,w3,w34,w5],[w30,w1,w539,w4,w0,w3,w5],[w30,w1,w27,w0,w3,w15,w5],[w30,w1,w27,w0,w3,w5],[w30,w1,w4,w14,w0,w34,w5],[w30,w1,w4,w41,w0,w3,w5],[w30,w1,w4,w0,w3,w192,w5],[w30,w1,w4,w0,w3,w100,w5],[w156,w1,w4,w0,w3,w47,w5],[w156,w1,w4,w0,w3,w5],[w475,w21,w1,w4,w0,w3,w5],[w35,w21,w1,w4,w0,w3,w5],[w35,w17,w1,w4,w0,w3],[w35,w11,w13,w4,w0,w3,w5],[w35,w13,w1,w4,w0,w15,w5],[w35,w96,w1,w4,w0,w3,w5],[w35,w25,w1,w4,w0,w3,w5],[w35,w25,w4,w0,w3,w5],[w35,w1,w541,w0,w3,w5],[w35,w1,w583,w0,w3,w5],[w35,w1,w4,w0,w79,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 239 [8938610817959970754,12615691490499395451,13895632016963532602,3806069291647821751,2159409722361346956,16072375281381047145,14087221671701725105,3725283422771820327,18360907931951111671,13662640869854397420,13641276654457696891,4284035634494951651,10805174342212153147,12618537560725851707,13960228347762163666,1953429684154577335,8881296659421858628,2250375258894890415,5899515529523055356,12977996715914277310,5671170041815544897,12806444994622331675,4733490727034306737,6493622761612578292,2157699180971692511,1953167052379381633,3147030580900307979,13437381177145646891,2251995190517499849,12977996794751553351,4663231111157727409,14]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w35,w1,w4,w0,w57,w3],[w35,w1,w4,w0,w3,w663,w5],[w35,w1,w4,w0,w3,w106,w5],[w35,w1,w4,w0,w3,w120,w5],[w114,w102,w1,w2,w0,w3,w5],[w114,w1,w2,w4,w0,w89,w5],[w478,w1,w2,w4,w0,w3,w5],[w479,w1,w2,w4,w0,w3,w5],[w278,w1,w2,w4,w0,w3,w5],[w157,w21,w2,w4,w0,w3,w5],[w157,w8,w4,w0,w3,w5],[w115,w51,w1,w2,w4,w0,w3],[w283,w69,w1,w2,w0,w3,w5],[w53,w59,w1,w2,w7,w0,w3],[w53,w117,w1,w2,w0,w3,w5],[w53,w13,w2,w7,w0,w3,w5],[w53,w1,w2,w7,w0,w3,w356],[w53,w1,w2,w44,w0,w3,w5],[w53,w8,w4,w0,w3,w5],[w211,w1,w2,w7,w0,w3,w5],[w95,w17,w51,w1,w2,w0,w3],[w95,w17,w1,w2,w4,w0,w3],[w95,w17,w1,w2,w0,w3],[w95,w17,w1,w2,w0,w3,w5],[w95,w51,w1,w2,w0,w3,w5],[w95,w1,w2,w4,w0,w3,w5],[w95,w1,w2,w0,w3,w5],[w212,w8,w4,w0,w3,w5],[w284,w130,w2,w7,w4,w3,w5],[w213,w102,w1,w2,w0,w3,w5],[w116,w118,w1,w2,w4,w0,w3],[w116,w1,w2,w4,w0,w87,w3],[w116,w1,w2,w4,w0,w3,w355],[w116,w1,w2,w4,w0,w3,w23],[w484,w1,w2,w4,w0,w3,w5],[w21,w488,w1,w2,w4,w0,w5],[w21,w285,w1,w2,w4,w0,w5],[w21,w68,w2,w4,w0,w3,w5],[w21,w32,w102,w2,w0,w3,w5],[w21,w102,w1,w2,w7,w3,w5],[w21,w49,w2,w7,w4,w3,w5],[w21,w1,w2,w7,w4,w89,w5],[w21,w1,w2,w7,w4,w15,w5],[w21,w1,w2,w45,w4,w0,w5],[w21,w1,w2,w36,w4,w0,w5],[w21,w1,w2,w27,w0,w3,w5],[w21,w1,w2,w588,w0,w3,w5],[w21,w1,w2,w4,w0,w78,w5],[w21,w1,w2,w4,w0,w37,w5],[w21,w1,w2,w4,w0,w47,w5],[w21,w1,w2,w4,w0,w34,w5],[w21,w1,w2,w4,w37,w5],[w486,w1,w2,w4,w0,w3,w5],[w487,w1,w2,w4,w0,w3,w5],[w285,w1,w2,w4,w0,w37,w5],[w67,w2,w27,w0,w3,w15,w5],[w67,w2,w4,w0,w3,w100,w5],[w286,w25,w2,w4,w0,w3,w5],[w286,w2,w4,w0,w3,w5],[w214,w130,w2,w7,w4,w0,w3],[w214,w1,w2,w7,w4,w0,w3],[w176,w1,w2,w4,w0,w3,w23],[w17,w177,w1,w2,w4,w0,w3],[w17,w290,w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 175 [7035842037563017755,881335789091446534,3842428323337659195,16094462637570764831,17506084533848189857,8584433863919477259,17518061303108789004,2025552558227721458,11664290178173709075,18312162965585932797,3612100064893090571,17523753347938990878,1130599078396908817,11776281767590096975,11813852766663620655,6337473480646146351,1095480878259298065,18365924887909954358,6858989533835292173,16088016871699116989,11664101685961142449,1018]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w17,w292,w1,w2,w4,w0,w3],[w17,w118,w11,w2,w4,w0,w3],[w17,w296,w1,w2,w4,w0,w3],[w17,w51,w11,w2,w4,w0,w3],[w17,w51,w1,w2,w7,w4,w3],[w17,w51,w1,w2,w324,w0,w3],[w17,w11,w2,w7,w4,w0,w3],[w17,w11,w2,w4,w0,w87,w3],[w17,w11,w2,w4,w0,w3,w23],[w17,w298,w2,w4,w0,w87,w3],[w17,w1,w180,w2,w4,w0,w3],[w17,w1,w2,w7,w4,w87,w3],[w17,w1,w2,w44,w4,w0,w3],[w17,w1,w2,w580,w4,w0,w3],[w17,w1,w2,w582,w4,w0,w3],[w17,w1,w2,w27,w0,w3],[w17,w1,w2,w4,w596,w0,w3],[w17,w1,w2,w4,w41,w0,w3],[w17,w1,w2,w4,w0,w55,w3],[w17,w1,w2,w4,w0,w639,w3],[w17,w1,w2,w4,w0,w642,w3],[w127,w11,w2,w4,w0,w3,w5],[w127,w1,w2,w4,w9,w0,w3],[w127,w1,w2,w4,w0,w15,w5],[w177,w1,w2,w4,w0,w3,w5],[w62,w289,w1,w2,w4,w0,w3],[w62,w8,w4,w0,w3,w5],[w289,w1,w2,w4,w9,w0,w3],[w142,w8,w4,w0,w3,w5],[w290,w1,w2,w4,w0,w3,w5],[w68,w8,w4,w0,w3,w5],[w59,w69,w1,w2,w7,w4,w3],[w59,w69,w1,w2,w4,w0,w3],[w59,w13,w2,w7,w4,w0,w3],[w59,w1,w2,w7,w4,w0,w3],[w59,w1,w2,w44,w4,w0,w3],[w292,w1,w2,w4,w0,w3,w5],[w82,w8,w7,w4,w0,w3,w5],[w117,w13,w2,w4,w0,w3,w5],[w117,w1,w2,w4,w9,w0,w3],[w69,w13,w2,w4,w0,w3,w5],[w118,w51,w1,w2,w4,w0,w3],[w118,w11,w2,w4,w0,w3,w5],[w118,w1,w2,w4,w9,w0,w3],[w498,w1,w2,w4,w0,w3,w5],[w293,w25,w2,w4,w0,w3,w5],[w293,w1,w2,w4,w0,w3,w5],[w32,w8,w4,w0,w72,w3,w5],[w102,w1,w2,w7,w0,w3,w5],[w102,w1,w2,w19,w0,w3,w5],[w500,w1,w2,w4,w0,w3,w5],[w296,w1,w2,w4,w0,w3,w5],[w215,w13,w2,w0,w3,w5],[w502,w1,w2,w4,w0,w3,w5],[w51,w1,w2,w7,w4,w3,w5],[w51,w1,w2,w19,w4,w0,w3],[w51,w1,w2,w4,w0,w87,w3],[w51,w1,w2,w4,w0,w3,w23],[w51,w1,w2,w324,w0,w3,w5],[w297,w1,w2,w4,w0,w3,w5],[w11,w13,w2,w27,w0,w3,w5],[w11,w13,w2,w4,w41,w3,w5],[w11,w13,w2,w4,w55,w3,w5],[w11,w219,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 205 [865810268585771071,14409207374108654748,11458269426307168055,17350935548386745851,3898461377209660026,3096575842729620011,17992407380345418682,2369834026293744923,6003513075995374418,10137072728393742069,6164335190722791623,3714456071455687564,16093461321557966205,10110813513139314353,16381013872117765759,17834177687199383441,17507514028272122871,6751422667481382796,3123635430908359211,87675770666271202,4254808680688693936,3599433711116937787,2501219559729787562,10364458810414780223,665839600]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w11,w220,w2,w4,w0,w3,w5],[w11,w1,w2,w4,w9,w55,w3],[w11,w33,w4,w0,w3,w5,w193],[w11,w8,w7,w4,w0,w3,w5],[w11,w8,w4,w0,w72,w3,w5],[w11,w8,w4,w0,w3,w5,w138],[w11,w8,w4,w0,w3,w5,w23],[w507,w1,w2,w4,w9,w0,w3],[w158,w13,w2,w4,w0,w3,w5],[w158,w1,w2,w4,w9,w0,w3],[w13,w1,w2,w7,w45,w0,w5],[w13,w1,w2,w7,w4,w37,w5],[w13,w1,w2,w132,w4,w0,w5],[w13,w1,w2,w145,w4,w0,w5],[w13,w1,w2,w27,w0,w15,w5],[w13,w1,w2,w4,w0,w34,w23],[w13,w1,w2,w4,w0,w100,w5],[w13,w1,w2,w4,w0,w121,w5],[w219,w1,w2,w4,w9,w0,w3],[w96,w1,w2,w27,w0,w3,w5],[w517,w1,w2,w4,w0,w3,w5],[w519,w2,w7,w4,w0,w3,w5],[w130,w2,w7,w4,w0,w3,w688],[w97,w2,w7,w4,w0,w3,w5],[w97,w2,w60,w4,w0,w5],[w97,w2,w4,w9,w0,w3,w23],[w97,w2,w4,w0,w64,w5],[w521,w2,w4,w41,w0,w3,w5],[w25,w301,w2,w4,w0,w3,w5],[w25,w1,w2,w27,w0,w3,w5],[w25,w531,w2,w4,w0,w3,w5],[w25,w2,w27,w0,w3,w15,w5],[w25,w2,w27,w0,w3,w5],[w25,w2,w4,w41,w0,w3,w5],[w25,w2,w4,w0,w3,w100,w5],[w301,w1,w2,w4,w0,w3,w5],[w525,w8,w4,w0,w72,w3,w5],[w49,w86,w2,w4,w0,w3,w5],[w49,w8,w7,w4,w0,w3,w5],[w49,w8,w4,w0,w72,w3,w5],[w1,w86,w2,w19,w0,w3,w5],[w1,w86,w2,w4,w0,w15,w5],[w1,w529,w2,w4,w0,w3,w5],[w1,w180,w2,w4,w0,w3,w5],[w1,w543,w33,w4,w0,w3,w5],[w1,w2,w228,w4,w9,w0,w3],[w1,w2,w575,w4,w0,w3,w5],[w1,w2,w7,w45,w14,w0,w5],[w1,w2,w7,w45,w40,w3,w5],[w1,w2,w7,w45,w37,w3,w5],[w1,w2,w7,w314,w0,w3,w5],[w1,w2,w7,w133,w0,w3,w5],[w1,w2,w7,w50,w56,w3,w5],[w1,w2,w7,w185,w0,w3,w5],[w1,w2,w7,w316,w0,w3,w5],[w1,w2,w7,w317,w0,w3,w5],[w1,w2,w7,w4,w163,w3,w5],[w1,w2,w7,w4,w0,w3,w672],[w1,w2,w44,w50,w0,w3,w5],[w1,w2,w44,w0,w99,w3],[w1,w2,w132,w45,w0,w3,w5],[w1,w2,w133,w0,w3,w47,w5],[w1,w2,w50,w4,w0,w352,w5],[w1,w2,w161,w14,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 121 [16084460987103770402,6716876933174340273,15123023752194514812,17522218750583018229,1006510474234847178,11167750457703698335,2159615461186916831,9287424892995582782,6020819343698645272,13970062101900515855,8145355817946691575,248738611648472885,1997487120531070454,16395549058371009406,290791040]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w1,w2,w161,w146,w0,w5],[w1,w2,w19,w0,w337,w3,w5],[w1,w2,w322,w0,w63,w3,w5],[w1,w2,w27,w14,w0,w15,w5],[w1,w2,w27,w0,w63,w3,w5],[w1,w2,w27,w0,w3,w106,w5],[w1,w2,w27,w0,w3,w120,w5],[w1,w2,w4,w325,w0,w252,w5],[w1,w2,w4,w606,w9,w0,w3],[w1,w2,w4,w14,w41,w15,w5],[w1,w2,w4,w14,w0,w100,w5],[w1,w2,w4,w40,w0,w239,w5],[w1,w2,w4,w40,w3,w191,w5],[w1,w2,w4,w327,w9,w0,w3],[w1,w2,w4,w328,w0,w5],[w1,w2,w4,w329,w0,w5],[w1,w2,w4,w329,w37,w5],[w1,w2,w4,w610,w0,w5],[w1,w2,w4,w9,w0,w3,w191],[w1,w2,w4,w0,w241,w73,w5],[w1,w2,w4,w0,w241,w5],[w1,w2,w4,w0,w638,w3],[w1,w2,w4,w0,w644,w3,w5],[w1,w2,w4,w0,w246,w3,w23],[w1,w2,w4,w0,w645,w3,w5],[w1,w2,w4,w0,w3,w61,w191],[w1,w2,w56,w0,w656,w3,w5],[w1,w2,w163,w0,w658,w3,w5],[w1,w307,w4,w0,w3,w5],[w1,w552,w4,w0,w3,w5],[w1,w33,w555,w4,w0,w3,w5],[w1,w33,w27,w0,w3,w5],[w1,w33,w4,w41,w0,w3,w5],[w1,w556,w4,w0,w3,w5],[w1,w557,w4,w0,w3,w5],[w1,w558,w8,w4,w0,w3,w5],[w1,w559,w83,w4,w0,w3,w5],[w1,w224,w8,w4,w0,w3,w5],[w1,w563,w8,w4,w0,w3,w5],[w1,w8,w566,w4,w0,w3,w5],[w1,w8,w567,w4,w0,w3,w5],[w1,w8,w572,w4,w0,w3,w5],[w1,w8,w573,w4,w0,w3,w5],[w1,w8,w184,w4,w0,w3,w5],[w1,w8,w7,w4,w0,w89,w5],[w1,w8,w7,w4,w0,w15,w5],[w1,w8,w7,w4,w72,w3,w5],[w1,w8,w44,w4,w0,w3,w5],[w1,w8,w584,w4,w0,w3,w5],[w1,w8,w45,w4,w0,w5],[w1,w8,w36,w4,w0,w5],[w1,w8,w27,w0,w3,w5],[w1,w8,w4,w604,w0,w3,w5],[w1,w8,w4,w9,w0,w3,w23],[w1,w8,w4,w41,w0,w3,w5],[w1,w8,w4,w617,w0,w3,w5],[w1,w8,w4,w0,w55,w3,w5],[w1,w8,w4,w0,w78,w5],[w1,w8,w4,w0,w37,w5],[w1,w8,w4,w0,w189,w3,w5],[w1,w8,w4,w0,w336,w3,w5],[w1,w8,w4,w0,w653,w3,w5],[w1,w8,w4,w0,w47,w5],[w1,w8,w4,w0,w34,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 368 [306553854813746459,18055490967816421855,2158598472148663253,16072002123054530552,9287408785247405681,13524469888022828318,17343837912923484592,13524753833311041309,2158267774207586737,14492462593995399129,16191946719553588057,8309859102015032208,887904701762969074,2825489579089629663,2836483662902316854,15122915456533558117,3975192786855836724,15268061674632278614,2157461405456076080,7957615295645814057,13971217542515858934,8897912453673524795,1104901653776953871,15667807139547558898,3331411441630114736,7431981416479395085,8249296485405071347,1024520172506790755,7398195359727302571,17429881580554245427,2158929801894749024,12474398911283453949,8055520673706933279,12613582086421697342,4383047599996950077,4022747129804386902,6225768724999507509,6715813944555069355,7202798784941536723,14456180766582005]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w1,w8,w4,w0,w15,w5,w138],[w1,w8,w4,w0,w15,w5,w23],[w1,w83,w7,w4,w0,w3,w5],[w1,w83,w4,w0,w3,w5,w690],[w1,w83,w4,w0,w3,w5,w23],[w1,w311,w4,w0,w3,w5],[w1,w4,w9,w0,w135,w3,w23],[w1,w4,w41,w0,w340,w3,w5],[w1,w4,w0,w135,w54,w5],[w1,w4,w0,w341,w3,w5],[w1,w4,w0,w190,w3,w5],[w8,w183,w4,w0,w3,w5],[w8,w225,w4,w0,w3,w5],[w8,w310,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 179) (nx := stop_x_5) (decHints stop_P 137 [3737176192071725948,2552364370264306615,17852834200541908860,14075293559037244707,2157446159395308889,4580413280905977784,11289279008227416517,14468027291688762037,18084046951346150903,10121269263951170700,17852870890414290883,16099838638342048029,3709933781319643281,2159406579255049340,2158263076672191385,14066931253072575374,13239]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 782 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w255,w24,w1,w2,w0,w3,w5],[w358,w30,w1,w4,w0,w3,w5],[w256,w21,w1,w2,w4,w0,w3,w5],[w360,w1,w33,w4,w0,w3,w5],[w12,w165,w1,w2,w4,w0,w3,w5],[w12,w85,w1,w2,w4,w0,w3,w5],[w12,w22,w1,w2,w4,w9,w0,w3],[w12,w22,w1,w2,w4,w0,w15,w5],[w12,w92,w1,w2,w4,w9,w0,w3],[w12,w10,w31,w1,w2,w4,w0,w5],[w12,w10,w1,w2,w4,w9,w0,w3],[w12,w10,w1,w2,w4,w0,w15,w5],[w12,w20,w11,w2,w4,w0,w3,w5],[w12,w20,w1,w2,w4,w9,w0,w3],[w12,w20,w1,w2,w4,w0,w57,w3],[w12,w20,w1,w33,w4,w0,w3,w5],[w12,w109,w1,w2,w4,w9,w0,w3],[w12,w24,w1,w2,w0,w3,w5],[w12,w31,w1,w2,w4,w9,w0,w3],[w12,w111,w1,w2,w4,w9,w0,w3],[w12,w30,w1,w4,w0,w3,w15,w5],[w12,w30,w1,w4,w0,w3,w5],[w12,w21,w1,w2,w4,w0,w3,w5],[w12,w67,w2,w4,w0,w3,w15,w5],[w12,w17,w1,w2,w4,w0,w3],[w12,w119,w1,w2,w4,w9,w0,w3],[w12,w11,w13,w2,w4,w0,w3,w5],[w12,w11,w1,w2,w4,w9,w0,w3],[w12,w13,w1,w2,w4,w9,w0,w3],[w12,w13,w1,w2,w4,w0,w15,w5],[w12,w96,w1,w2,w4,w0,w3,w5],[w12,w25,w1,w2,w4,w0,w3,w5],[w12,w25,w2,w4,w0,w3,w15,w5],[w12,w25,w2,w4,w0,w3,w5],[w12,w1,w2,w36,w0,w3,w15,w5],[w12,w1,w2,w36,w0,w3,w5],[w12,w1,w2,w4,w134,w9,w0,w3],[w12,w1,w2,w4,w14,w9,w0,w3],[w12,w1,w2,w4,w14,w0,w15,w5],[w12,w1,w2,w4,w9,w0,w3,w54],[w12,w1,w2,w4,w9,w0,w3,w15],[w12,w1,w2,w4,w0,w79,w3],[w12,w1,w2,w4,w0,w57,w3],[w12,w1,w2,w4,w0,w63,w3,w5],[w12,w1,w2,w4,w0,w3,w106,w5],[w12,w1,w2,w4,w0,w3,w120,w5],[w12,w1,w2,w4,w0,w3,w34],[w12,w1,w2,w4,w0,w3,w34,w15],[w12,w1,w33,w4,w0,w3,w5],[w12,w1,w8,w4,w0,w3,w5],[w18,w165,w1,w2,w4,w0,w3,w5],[w18,w85,w1,w2,w4,w0,w3,w5],[w18,w22,w16,w1,w2,w4,w0,w3],[w18,w22,w1,w2,w4,w0,w15,w5],[w18,w10,w31,w1,w2,w4,w0,w5],[w18,w10,w31,w1,w2,w4,w5],[w18,w10,w16,w1,w2,w4,w0,w3],[w18,w10,w1,w2,w4,w0,w3,w61],[w18,w10,w1,w2,w4,w0,w15,w5],[w18,w20,w11,w2,w4,w0,w3,w5],[w18,w20,w1,w33,w4,w0,w3,w5],[w18,w24,w1,w2,w0,w3,w5],[w18,w16,w11,w1,w2,w4,w0,w3],[w18,w16,w129,w1,w2,w4,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 772 [4336391856380621029,3312036571260247931,16121597397382949820,12347386620959702210,2159107761684739499,4019396167220154129,12413205879588960527,13900443319096213784,1221172074448130298,1956038927011308511,795759811619393179,1949550344761809867,1971647419333589973,9188171183128778011,4545362404940121016,4556426427479036175,17158141446723700470,16083191478002922230,5725184186230312433,17329576210150338044,18406002951245657334,17592100432281353139,7760814535975358765,2159394070488737387,17779018218811910961,7767634016432725037,142333616762566251,13704226195874451935,17562952087817483462,1149822048067678180,8970097488447443193,13412809600822195379,11507855867432644887,17631786831400908535,6043566146572586966,4463377294607921788,17706253533708824359,8909169166448896665,3942969621073492633,13467716026514488163,14114186795478066163,4465516801596579618,4465951352671925115,6849064499010203708,16074315051126617013,2557807041127512771,4312749776779002847,2842370449423378928,17933579649571295725,16082024964012728292,6407934035467622099,824466308341190357,16135709230599560971,16279709962396719328,621332981360825840,14317188626834388799,17343556865686901956,17743944997345913613,7714090870963661581,14231220836631621817,12930361651418385908,505774695819788035,4633624781402727152,6549674181919044447,6340346152325441520,4943242367038095040,3296087302251875083,15123137090051502111,838876357363668722,3315691366263274035,676067172548927236,16538050235194216561,12759904530126993920,4032886465222275248,9191856865981364335,16112177968477947127,2361281260048152496,1962304234417462171,13056878790368836437,12947989271544049840,2575108255859975923,1318982610364458811,17560156030448794427,4280173428045382477,1025439675568574222,4274147905071102765,15052073799990506764,4303222421779378357,6448880957776466033,5421108799551225471,13142830951998545675,16005221669168936116,8150940692327292740,18430543728507032031,5724389522813963140,17297788232160719608,13879845509298611997,14580436711515405775,16408163615412973757,7758379642950956720,16103561052968297183,13144805981348609520,17778084733439571638,16131627737758621457,6445178194005839344,72442670277343]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w18,w16,w13,w1,w2,w4,w0,w3],[w18,w16,w1,w2,w4,w14,w0,w3],[w18,w16,w1,w2,w4,w146,w0,w3],[w18,w16,w1,w2,w4,w0,w3,w88],[w18,w112,w1,w2,w4,w0,w3],[w18,w30,w1,w4,w0,w3,w15,w5],[w18,w30,w1,w4,w0,w3,w5],[w18,w21,w1,w2,w4,w0,w3,w5],[w18,w67,w2,w4,w0,w3,w15,w5],[w18,w17,w1,w2,w4,w0,w3],[w18,w62,w11,w1,w2,w4,w0,w3],[w18,w62,w1,w2,w4,w0,w3],[w18,w11,w13,w2,w4,w0,w3,w5],[w18,w13,w1,w2,w4,w0,w15,w5],[w18,w96,w1,w2,w4,w0,w3,w5],[w18,w25,w1,w2,w4,w0,w3,w5],[w18,w25,w2,w4,w0,w3,w15,w5],[w18,w25,w2,w4,w0,w3,w5],[w18,w1,w2,w4,w14,w0,w15,w5],[w18,w1,w2,w4,w0,w63,w3,w5],[w18,w1,w2,w4,w0,w3,w106,w5],[w18,w1,w2,w4,w0,w3,w61],[w18,w1,w2,w4,w0,w3,w120,w5],[w18,w1,w33,w4,w0,w3,w5],[w18,w1,w8,w4,w0,w3,w5],[w257,w1,w2,w4,w0,w63,w3,w5],[w147,w30,w1,w4,w0,w3,w5],[w147,w25,w2,w4,w0,w3,w5],[w147,w1,w2,w4,w14,w0,w15,w5],[w90,w22,w6,w1,w2,w4,w0,w5],[w90,w6,w13,w1,w2,w4,w0,w5],[w90,w6,w1,w2,w19,w0,w3,w5],[w90,w1,w2,w4,w14,w0,w5],[w90,w1,w2,w4,w0,w104,w5],[w194,w29,w1,w2,w4,w0,w3,w5],[w258,w91,w1,w2,w4,w0,w3,w5],[w258,w1,w2,w4,w0,w3,w5],[w80,w1,w2,w4,w0,w3,w34,w5],[w80,w1,w2,w4,w0,w3,w15,w5],[w80,w1,w2,w4,w0,w3,w5],[w166,w1,w2,w4,w14,w0,w5],[w166,w1,w2,w4,w146,w0,w5],[w107,w8,w4,w0,w3,w5],[w261,w35,w1,w4,w0,w3,w5],[w372,w1,w2,w7,w4,w0,w3,w5],[w263,w6,w1,w2,w0,w3,w5],[w85,w6,w1,w2,w4,w0,w3,w5],[w85,w1,w2,w7,w4,w0,w3,w5],[w85,w1,w2,w4,w0,w3,w5,w23],[w375,w6,w1,w2,w4,w0,w3,w5],[w195,w6,w1,w2,w4,w0,w3,w5],[w195,w1,w2,w7,w4,w0,w3,w5],[w22,w26,w6,w1,w2,w0,w5],[w22,w28,w6,w1,w2,w4,w0,w5],[w22,w28,w1,w2,w7,w4,w0,w5],[w22,w6,w1,w2,w7,w0,w3,w5],[w22,w6,w1,w2,w19,w0,w3,w5],[w22,w6,w1,w2,w4,w0,w15,w5],[w22,w29,w1,w2,w4,w0,w3,w5],[w22,w35,w1,w4,w0,w3,w5],[w22,w1,w2,w7,w4,w0,w89,w5],[w22,w1,w2,w7,w4,w0,w15,w5],[w22,w1,w2,w44,w4,w0,w3,w5],[w22,w1,w2,w45,w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 965 [10961181763400032991,16071295256281994228,7745678936967608689,7606833414248822701,16141427807606978230,2584910321491031728,5696490162194609083,4019396633345689871,10444046131059030287,1259683308459916559,17082090843279410299,5426571421669101808,4463365368330603332,17347804749772776310,15778910767901644605,17490476521153001258,3704660960152889954,11781943547429827254,4124727714884234027,4150813827613211426,11854001141396452019,16072268122209856299,2158492920019629747,4463646910976221032,2819425043992999308,2682885299432054540,17329075045455569415,2160137737792595997,2159519393254596400,861859606284528944,8149076253307703277,16135605945127526212,6071105104010867073,17346583593915506443,17573022934957944637,10043341605052679967,2158091596784048398,18352170580533436257,12872798735944384589,4268175753270208953,1504132953439457035,15500813448059752025,4255550851641606623,2466581110991372517,14101816840642944891,6711734592610181616,17357917928101722981,13899153543907708355,12740929365061329855,12949489347257436915,4677021171785265331,17631786850024567272,17631847850676274320,15125378046468821392,9502969386280988862,16091665213494178019,2052979493049147265,2160248234424687457,4115714541838517081,14747087511773719356,5505419582274678256,1730754288788103454,4692100693272790292,6115974045958933294,1016418454759807771,1565332865947917067,2158035521383076319,8593619332680678206,9531328609843946052,4508071766526792,13024886974550487473,17636395270570837056,17415220807455463709,16105566237855009850,19150848115209392,12744987993731764241,16089969454961601268,1842499983613990064,10398236606482811726,4689744644089073985,12704079826149903182,1809132803986264292,8948133227608024129,16389547353388753698,11664055544149932881,3869982709224255685,2177268060630505262,17294683742966332413,1953251680351719216,4265186470286524475,12818105586941631485,563499569442435505,8914625276704715743,13795333931673713595,8600568416400291253,3110664963886938908,508926324445854589,3424747667506459615,3310632900159280991,799515237047550346,16071956453905022449,14824644612683989747,17504284900168809393,5570174406616632093,15563236549116046123,13527035967078866416,8267398055598996240,8174497286469300673,18247208118994540037,12042419738856391354,16932755301318918158,13554329782173426352,1664036931107208027,140703966494285063,10592098072679823376,22862671718]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w22,w1,w2,w36,w4,w0,w5],[w22,w1,w2,w27,w0,w3,w5],[w22,w1,w2,w4,w9,w0,w3,w23],[w22,w1,w2,w4,w41,w0,w3,w5],[w22,w1,w2,w4,w0,w55,w3,w5],[w22,w1,w2,w4,w0,w78,w5],[w22,w1,w2,w4,w0,w37,w5],[w22,w1,w2,w4,w0,w47,w5],[w22,w1,w2,w4,w0,w34,w5],[w22,w1,w2,w4,w0,w15,w5,w23],[w377,w1,w2,w7,w4,w0,w3,w5],[w65,w6,w1,w2,w7,w0,w3,w5],[w65,w6,w1,w2,w0,w3,w5],[w65,w24,w1,w2,w4,w0,w3,w5],[w65,w24,w1,w2,w0,w3,w5],[w65,w205,w1,w2,w4,w0,w5],[w65,w1,w2,w7,w50,w0,w3,w5],[w65,w1,w2,w7,w4,w56,w3,w5],[w378,w1,w2,w44,w4,w0,w3,w5],[w122,w91,w1,w2,w4,w0,w3,w5],[w122,w58,w1,w2,w4,w0,w3,w5],[w122,w1,w2,w7,w4,w0,w3,w5],[w122,w1,w2,w4,w0,w3,w5],[w123,w10,w1,w2,w4,w0,w3,w5],[w123,w1,w2,w4,w0,w3,w61,w5],[w123,w1,w2,w4,w0,w3,w5],[w74,w26,w1,w2,w4,w0,w3,w5],[w74,w1,w2,w4,w0,w3,w47,w5],[w74,w1,w2,w4,w0,w3,w5],[w148,w6,w1,w2,w0,w3,w5],[w148,w1,w2,w4,w14,w0,w5],[w26,w10,w6,w1,w2,w0,w5],[w26,w81,w6,w1,w2,w0,w3,w5],[w26,w6,w24,w1,w2,w0,w3,w5],[w26,w6,w16,w1,w2,w0,w3,w5],[w26,w6,w13,w1,w2,w0,w5],[w26,w6,w1,w2,w14,w0,w5],[w26,w6,w1,w2,w56,w0,w3,w5],[w26,w6,w1,w2,w56,w3,w5],[w26,w6,w1,w2,w9,w0,w3,w5],[w26,w6,w1,w2,w0,w78,w3,w5],[w26,w6,w1,w2,w0,w104,w5],[w26,w6,w1,w2,w0,w99,w3,w5],[w26,w6,w1,w2,w0,w3,w47,w5],[w26,w6,w1,w2,w0,w73,w5],[w26,w6,w1,w2,w78,w3,w5],[w26,w29,w1,w2,w0,w3,w5],[w26,w16,w1,w2,w4,w14,w0,w5],[w26,w21,w1,w2,w4,w0,w5],[w26,w1,w2,w4,w14,w9,w0,w5],[w26,w1,w2,w4,w0,w3,w121,w5],[w26,w1,w8,w4,w0,w5],[w91,w10,w1,w2,w4,w0,w5],[w91,w6,w1,w2,w0,w3,w5],[w92,w58,w1,w2,w4,w0,w3,w5],[w92,w6,w1,w2,w4,w0,w3,w5],[w92,w29,w1,w2,w4,w0,w3,w5],[w92,w111,w1,w2,w4,w0,w5],[w92,w1,w2,w7,w4,w0,w3,w5],[w92,w1,w2,w4,w9,w0,w3,w23],[w265,w1,w2,w4,w41,w0,w3,w5],[w10,w196,w1,w2,w4,w0,w3,w5],[w10,w28,w6,w1,w2,w4,w0,w5],[w10,w28,w1,w2,w7,w4,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 989 [1290332114452879409,15438317145824777825,17311602772358871976,13447749493189148465,16080994427850369235,1663832121001769905,1716179534523864086,7385196987265088782,1015015456667424017,15562662670374241807,3559626089451598303,9287408698216927512,2157986622415434424,4040112670522611179,7387862208009832462,12647153625874915199,13168494384168499191,13526240127245276619,18136189998838035679,5570174619495385133,15833437003341400971,12370116845892228981,13072660393818569659,17641958512550198970,17500719553152285469,12324958128163304792,16419851902009461515,16419856089165271230,4661602382042041102,10359959998547340251,2842356282472783712,13573725040132759032,18140780843030461117,6994243127503220765,8586552515586285451,13373665652949180290,1004584260885721096,1006751066447994830,15418519003426950094,18066947527496696203,17586696448889302045,16105566234226314269,1011261218639181569,4522332625359327,17359325982371094001,10761554434742795293,12748478126857518009,8277571232462517471,15263226606622846990,350072222363403204,4978361180708646733,12640290368645203217,12735914469261967643,13527604727486273243,15114577074750140429,13524410551399658708,485170137607680013,13478061141890281643,13455554700811591899,14823265979348153290,8430100492389299137,15122890864758469007,2034567226296503733,7362025797232565308,12046561310203906827,134858037480250141,135067719710133686,7740281190868852214,13527318889358932907,12892323293972642746,13453316254152179382,13164022718975882459,989578106356349786,15833437345596292011,4403940652475922016,15050798017669071583,17421813125954058930,12745979552092335373,16121567280868605373,18139010404529865346,8649918285733834,15834021591253180347,13032208773038719940,13527611170960751549,13524503997036870330,13527322101710303242,7690934306649912538,5425619658938356447,12474395606447596255,2952888786236394182,15365704722364358731,17357882581636756315,9155246231420778045,3963280771962110223,9155246231427015539,13101498313305284879,120260188782112794,773686531506860801,3696878260493987377,3989687014282622435,2447619294317393710,8916315787159003003,2243338805955099405,14775198822905420018,5073183894565358861,13047455134957138196,8885916486479567608,15808959327930125179,16072518037239370742,897025204202762448,7411775954059229982,1004810351182552064,3319102209791823373,13164227779308478460,3195707653780582554,10780660918192889753,7740559926546337817,16075236366572324063,12703445183470044641,3052527376]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w10,w6,w31,w1,w2,w4,w5],[w10,w6,w1,w2,w7,w0,w3,w5],[w10,w6,w1,w2,w19,w0,w3,w5],[w10,w6,w1,w2,w4,w0,w64,w5],[w10,w29,w1,w2,w4,w0,w3,w5],[w10,w412,w1,w2,w4,w0,w3,w5],[w10,w31,w1,w2,w7,w4,w5],[w10,w31,w1,w2,w50,w4,w0,w5],[w10,w31,w1,w2,w19,w4,w0,w5],[w10,w31,w1,w2,w4,w9,w0,w5],[w10,w31,w1,w2,w4,w0,w61,w5],[w10,w31,w1,w2,w4,w0,w5,w254],[w10,w31,w1,w2,w4,w5,w23],[w10,w16,w1,w2,w60,w4,w0,w5],[w10,w42,w1,w2,w4,w0,w5],[w10,w152,w1,w2,w4,w0,w5],[w10,w35,w1,w4,w0,w3,w5],[w10,w1,w2,w7,w50,w0,w3,w5],[w10,w1,w2,w7,w4,w0,w64,w5],[w10,w1,w2,w44,w4,w0,w3,w5],[w10,w1,w2,w103,w4,w0,w5],[w10,w1,w2,w60,w4,w9,w0,w5],[w10,w1,w2,w60,w4,w0,w61,w5],[w10,w1,w2,w45,w4,w0,w5],[w10,w1,w2,w50,w4,w0,w64,w5],[w10,w1,w2,w36,w4,w0,w5],[w10,w1,w2,w27,w0,w3,w5],[w10,w1,w2,w4,w589,w0,w5],[w10,w1,w2,w4,w9,w0,w3,w23],[w10,w1,w2,w4,w41,w0,w3,w5],[w10,w1,w2,w4,w0,w55,w3,w5],[w10,w1,w2,w4,w0,w78,w5],[w10,w1,w2,w4,w0,w79,w5],[w10,w1,w2,w4,w0,w37,w5],[w10,w1,w2,w4,w0,w137,w5],[w10,w1,w2,w4,w0,w3,w347,w5],[w10,w1,w2,w4,w0,w47,w5],[w10,w1,w2,w4,w0,w34,w5],[w10,w1,w2,w4,w0,w352,w5],[w10,w1,w2,w4,w0,w84,w5],[w10,w1,w2,w4,w37,w5],[w381,w1,w2,w4,w0,w55,w3,w5],[w196,w1,w2,w4,w0,w3,w5],[w58,w6,w1,w2,w4,w0,w3,w5],[w58,w6,w1,w2,w4,w3,w5],[w58,w16,w1,w2,w4,w0,w3,w5],[w58,w16,w1,w2,w4,w3,w5],[w58,w1,w2,w7,w4,w0,w3,w5],[w58,w1,w2,w7,w4,w3,w5],[w58,w1,w2,w133,w4,w0,w3,w5],[w58,w1,w2,w4,w9,w0,w3,w5],[w58,w1,w2,w4,w9,w3,w5],[w58,w1,w2,w4,w0,w3,w61,w5],[w383,w6,w1,w2,w4,w0,w3,w5],[w28,w110,w1,w2,w4,w0,w3,w5],[w28,w6,w13,w1,w2,w4,w0,w5],[w28,w6,w1,w2,w7,w0,w3,w5],[w28,w6,w1,w2,w4,w14,w0,w5],[w28,w6,w1,w2,w4,w40,w3,w5],[w28,w6,w1,w2,w4,w0,w104,w5],[w28,w6,w1,w2,w4,w0,w73,w5],[w28,w6,w1,w2,w4,w37,w3,w5],[w28,w38,w1,w2,w4,w0,w3,w5],[w28,w38,w1,w2,w40,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 876 [12804228265533109419,1027716865353366449,13812288316413582107,12734890296912623312,16088735336527278312,5410517156740812753,16117181395013122992,13145088927150944497,811997905757608944,17428697422505046831,5425553196294337639,17434242869822981364,13021647247018598173,7256691940922357316,13066102632454762315,1244313890549158321,811803636754225940,1653348739813429188,3310439399205049110,3399638616110096878,8409541984871178719,2242221838494014963,12427413851588751839,17603182582332876363,16967219745637318429,12807269681078176684,4845304404447935985,39200252368715915,2200904648593891211,17370403053814760701,4463184947468176155,13599946696244027727,14661019925478058992,598709662338716006,5758779060767877889,9287408722355782416,13742155779786674462,12644170373621740724,1765661195842454301,4572262703681549921,17870810244573952672,7750003368226684957,9231808246123381695,16085724103779549663,3570100915723099361,1045085209865793816,18311061088816730379,9448189276930314260,7208917752251421713,5452864385872511254,13022940602635799398,12775332733764115956,4690553327215490068,4936864604661014337,5409175755131236584,2189226295402181364,811803568040778608,3537037665422958868,10031785836427943448,9443507771144560831,13371714282796750097,17372689306655048948,17632565271277440829,16580876651301599517,7368086950223394561,5617925529682187339,3329362867994616224,5407490592941032168,1604177864342843147,1007083242265194164,76666774985685150,10060493984462999553,2158548826883481823,13759023533049744351,17654637549462403768,7547735965834981384,10055161723460110742,484340085013414367,6469867716219017945,10078561118714378540,7926862972817699295,13839546120021958880,10839529824203054587,2301867018011041545,1182629621642793056,10058993563007486816,7753343343074371990,17393196135470530747,10389240646811288109,4324021749838377846,3311284524982394652,13524624917549814182,12975226570104111430,12745586118562504779,7024258581465379862,12971175118267855583,2998]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w28,w38,w1,w2,w0,w3,w5],[w28,w151,w1,w2,w4,w0,w3,w5],[w28,w21,w1,w2,w4,w0,w5],[w28,w13,w1,w2,w7,w4,w0,w5],[w28,w1,w2,w144,w4,w0,w3,w5],[w28,w1,w2,w7,w45,w0,w3,w5],[w28,w1,w2,w7,w4,w14,w0,w5],[w28,w1,w2,w7,w4,w40,w3,w5],[w28,w1,w2,w7,w4,w37,w3,w5],[w28,w1,w2,w132,w4,w0,w3,w5],[w28,w1,w2,w145,w4,w0,w3,w5],[w28,w1,w2,w45,w4,w14,w0,w5],[w28,w1,w2,w4,w14,w40,w0,w5],[w28,w1,w2,w4,w14,w0,w37,w5],[w28,w1,w2,w4,w0,w239,w5],[w28,w1,w2,w40,w0,w342,w3,w5],[w28,w1,w8,w4,w0,w5],[w108,w31,w1,w2,w4,w0,w5],[w108,w1,w2,w4,w14,w0,w5],[w108,w1,w2,w4,w0,w37,w5],[w388,w1,w2,w4,w0,w3,w5],[w390,w35,w1,w4,w0,w3,w5],[w197,w76,w1,w2,w4,w0,w3,w5],[w197,w1,w2,w4,w0,w3,w5],[w198,w17,w1,w2,w4,w0,w3],[w198,w1,w2,w4,w0,w3,w5],[w149,w6,w1,w2,w19,w0,w3,w5],[w396,w29,w1,w2,w4,w0,w3,w5],[w397,w6,w1,w2,w4,w0,w3,w5],[w139,w20,w1,w2,w4,w0,w3,w5],[w139,w1,w2,w4,w0,w57,w3,w5],[w139,w1,w2,w4,w0,w3,w5],[w20,w167,w1,w2,w4,w0,w3,w5],[w20,w6,w1,w2,w19,w0,w3,w5],[w20,w29,w1,w2,w4,w0,w3,w5],[w20,w35,w1,w4,w0,w3,w5],[w20,w1,w2,w27,w0,w3,w5],[w20,w1,w2,w4,w41,w0,w3,w5],[w20,w1,w2,w4,w41,w3,w5],[w20,w1,w2,w4,w55,w3,w5],[w20,w1,w33,w4,w0,w3,w5,w193],[w267,w1,w2,w4,w41,w0,w3,w5],[w109,w6,w1,w2,w4,w0,w3,w5],[w109,w29,w1,w2,w4,w0,w3,w5],[w109,w1,w2,w7,w4,w0,w3,w5],[w109,w1,w2,w4,w9,w0,w3,w23],[w167,w1,w2,w4,w0,w3,w5],[w150,w2,w4,w9,w0,w3,w5],[w169,w6,w1,w2,w19,w0,w3,w5],[w169,w1,w2,w4,w0,w73,w5],[w110,w1,w2,w45,w4,w0,w3,w5],[w110,w1,w2,w4,w0,w3,w5],[w268,w29,w1,w2,w4,w0,w3,w5],[w170,w1,w2,w4,w0,w79,w3,w5],[w170,w1,w2,w4,w0,w3,w5],[w81,w6,w32,w1,w2,w0,w3,w5],[w81,w29,w1,w2,w4,w9,w0,w3],[w81,w1,w2,w44,w0,w3,w5],[w81,w1,w2,w4,w9,w0,w3],[w81,w1,w2,w4,w0,w99,w3],[w6,w24,w1,w2,w0,w3,w5],[w6,w413,w1,w2,w4,w0,w3,w5],[w6,w151,w1,w2,w4,w0,w3,w5],[w6,w31,w1,w2,w19,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1034 [4376217004659031995,16121564757961161915,10212874688405421490,14678290860685320043,3310397358400132035,13525554033610963776,17357909064066407350,4423625164104881725,8072255722520385123,3310684278361044787,4463485311195996032,207060227139559244,4463086725777617672,16419861118994079678,16216246464432640185,7714861237997007024,5620141688307834635,1744266621464523856,16390312173393354433,13541175137097817730,5616801943067209835,3523519375852123058,13219440888821179251,207019760900616407,13847992389830834107,3310385431983486331,6031363697081126192,9548814509504213313,9815677852317691908,4062494534274847755,18074828128218638414,12683457161694597165,4843693154744079700,12973479112885941315,4773820777412756480,5121963984427304055,1243068338033399940,5411931533344325636,4916605064206127541,16072863507754467552,1953358220248304435,14149227406467275588,812971974379992080,18094086233253811780,11027927001572893707,13365437711718082450,3198460279579205522,4727747838428967401,4661230579767907399,5267879306931343716,6613023615090175476,153889602408250352,734001165631352898,1006575267334715970,2371604830052363054,10965717479499727360,17488040466533336073,1005062161927450125,12836067157132482862,14280334755784161859,11673908764799872496,13468346670264722143,5353005019995157570,5752437294860864256,13015889130035613188,11871285342327055425,4292297629088538427,17572920033028352798,5472923168719874047,4296801251860017642,12951528855155203066,12746493296001065650,12053618595788243968,14104345903616207387,297288234002718845,11242990383986991839,2315659045333837098,4652819539690226176,3311194797689083396,3213079901640567314,7636297520675330427,3312844378862088137,16070192995873384786,12974567482923598450,13033503070714007104,16262697612619133364,7353078766248178752,13504913144281793780,4662496766846250676,1953260443959956580,1948812858202458940,4665390223801377204,16802191789462080276,4399440489439459104,17726280358145821080,17006140665975856897,16135321305211982047,11046005990761558992,1132021668531789613,10583178414618848043,311889671654948876,328792508227515359,656147879458374670,367907449929068608,6302149665912068891,12356675671352729467,18110863841829828267,12374690069862211579,2028922202669215147,1183046708836937951,3310545308414769515,1067008621187096413,18086105852678988511,236]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w6,w16,w32,w1,w2,w0,w3,w5],[w6,w112,w1,w2,w4,w0,w3,w5],[w6,w141,w1,w2,w0,w3,w5],[w6,w153,w1,w2,w0,w3,w5],[w6,w30,w1,w4,w0,w3,w5],[w6,w76,w1,w2,w0,w3,w5],[w6,w21,w1,w2,w4,w0,w3,w5],[w6,w21,w1,w2,w4,w3,w5],[w6,w17,w1,w2,w4,w0,w3],[w6,w17,w1,w2,w4,w0,w3,w5],[w6,w288,w1,w2,w4,w0,w3,w5],[w6,w62,w1,w2,w4,w0,w3,w5],[w6,w142,w1,w2,w0,w3,w5],[w6,w68,w1,w2,w0,w3,w5],[w6,w82,w1,w2,w7,w0,w3,w5],[w6,w82,w1,w2,w0,w3,w5],[w6,w294,w1,w2,w0,w3,w5],[w6,w32,w11,w2,w0,w3,w5],[w6,w32,w70,w2,w0,w3,w5],[w6,w32,w13,w2,w0,w3,w5],[w6,w32,w1,w2,w9,w0,w3,w5],[w6,w32,w1,w2,w0,w99,w3,w5],[w6,w119,w1,w2,w4,w0,w3,w5],[w6,w11,w13,w2,w4,w0,w3,w5],[w6,w11,w49,w2,w4,w0,w3,w5],[w6,w11,w1,w2,w7,w0,w3,w5],[w6,w11,w1,w2,w19,w0,w3,w5],[w6,w129,w1,w2,w4,w0,w3,w5],[w6,w510,w1,w2,w4,w0,w3,w5],[w6,w70,w13,w2,w4,w0,w3,w5],[w6,w70,w49,w2,w4,w0,w3,w5],[w6,w70,w1,w2,w7,w0,w3,w5],[w6,w70,w1,w2,w19,w0,w3,w5],[w6,w512,w1,w2,w4,w0,w3,w5],[w6,w13,w49,w2,w4,w0,w3,w5],[w6,w13,w1,w2,w7,w0,w3,w5],[w6,w13,w1,w2,w19,w0,w3,w5],[w6,w13,w1,w2,w4,w0,w15,w5],[w6,w218,w1,w2,w4,w0,w3,w5],[w6,w516,w1,w2,w4,w0,w3,w5],[w6,w96,w1,w2,w4,w0,w3,w5],[w6,w159,w1,w2,w0,w3,w5],[w6,w25,w1,w2,w4,w0,w3,w5],[w6,w25,w2,w4,w0,w3,w5],[w6,w178,w1,w2,w4,w0,w3,w5],[w6,w178,w2,w4,w0,w3,w5],[w6,w49,w1,w2,w7,w0,w3,w5],[w6,w1,w86,w2,w4,w0,w3,w5],[w6,w1,w2,w227,w7,w0,w3,w5],[w6,w1,w2,w98,w7,w0,w3,w5],[w6,w1,w2,w98,w9,w0,w3,w5],[w6,w1,w2,w98,w0,w99,w3,w5],[w6,w1,w2,w98,w0,w3,w5],[w6,w1,w2,w7,w14,w0,w3,w5],[w6,w1,w2,w7,w9,w0,w3,w5],[w6,w1,w2,w7,w0,w104,w3,w5],[w6,w1,w2,w7,w0,w99,w3,w5],[w6,w1,w2,w7,w0,w64,w3,w5],[w6,w1,w2,w7,w0,w3,w73,w5],[w6,w1,w2,w44,w0,w3,w5],[w6,w1,w2,w103,w0,w3,w5],[w6,w1,w2,w71,w0,w3,w5],[w6,w1,w2,w36,w0,w3,w5],[w6,w1,w2,w19,w14,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1046 [1090679318343824826,13164037514517350064,12682344082201161734,849996804860719291,12731872822441003790,12685245673977724095,14631263607193537724,4848059145343000587,5424884026732241931,16087055523816082971,3665854278707464944,3295807289974190263,8876369324401934094,5763406123614559099,9668648685793146103,5700596352593092352,3131399560088464887,4818670210845641771,16090549964845100529,3446082887379433026,4115717056492744189,1220619732561941238,13632145387080134128,3310655565627068671,1142748629502467124,1221956401008344497,3312524929995562971,2496170606162880849,16103601292026371963,3311891074975648578,14430342258445660083,14502400023435415025,12983298178942984945,10655320720582585131,4666624189217798466,12877532704144052959,455671742794324738,16071562605708652379,6575522324548355666,13093574626518610959,13094433287923153855,4340498675343306229,3311752891384933163,6596715771741536261,6610023310565760798,16094726171623010395,13874618543874879826,12851931997339065864,6590373400237235973,13093582292118080347,5971567694534654907,10158096820366690035,2166146482165124651,12707956580536810283,1004305739264540594,8279225181771194223,3314567642978107399,8157669151698164,23993934307617900,13858385274034977644,14321448806657277878,5971767670373266102,8342761928697900985,13096397033055129520,18112276739775540725,18132950012746879711,6582895060071931694,14468032360118018299,13812720109735817667,6627894243087070645,6569361741596130139,3665865423057073986,18087623457532731214,13449350136389641652,12979943338821810959,3837755932976806671,16091135930553728948,13092614685167176258,12880208052110428943,15267197306674480930,4818682473799428655,12807536809932406707,12983297476398443504,12254626582280223995,3313579359411798751,13815991282499247991,17393876195534353346,17925931555924998189,3665651311589909805,17388992055852645821,13669730186673461549,2967293203352855503,4331613862377680923,13096381747109748508,16139770169470465909,18094465143779885122,17820494118040313083,12846274144834890612,5247783326877463567,5120889922366217026,12809376413268006125,18136193659901264304,13989432378134312493,4774310436701975105,1100304436874740763,4733477545732846922,6209896197567235099,12838426354829554699,486117536318430717,2142413623016774619,50630359183831264,18157365867527069534,845475023898460383,801078589832106208,1009001892358587904,811192319831437489,23676887689284528,12736093648047038212,13477899302434718128,7225537445095146496,1948682990892292891,7124428531706159540,2386947672353161403,12732873238547379264,3313436221010615105,1013382154332408774,12804213455190036032,4733488129396043967,3313436221010611739,484337847388867574,462698233439]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w6,w1,w2,w19,w9,w0,w3],[w6,w1,w2,w19,w0,w104,w3,w5],[w6,w1,w2,w19,w0,w99,w3],[w6,w1,w2,w19,w0,w3,w73,w5],[w6,w1,w2,w19,w0,w3,w15,w5],[w6,w1,w2,w4,w40,w0,w3,w5],[w6,w1,w2,w4,w40,w3,w5],[w6,w1,w2,w4,w0,w79,w3,w5],[w6,w1,w2,w4,w0,w335,w3,w5],[w6,w1,w2,w4,w0,w57,w3,w5],[w6,w1,w2,w4,w0,w243,w3,w5],[w6,w1,w2,w4,w0,w64,w73,w5],[w6,w1,w2,w4,w0,w3,w664,w5],[w6,w1,w2,w4,w0,w3,w106,w5],[w6,w1,w2,w4,w0,w3,w344,w5],[w6,w1,w2,w4,w0,w3,w345,w5],[w6,w1,w2,w4,w0,w3,w666,w5],[w6,w1,w2,w4,w0,w3,w61,w5],[w6,w1,w2,w4,w0,w3,w88,w5],[w6,w1,w2,w4,w0,w3,w120,w5],[w6,w1,w2,w4,w0,w3,w674,w5],[w6,w1,w2,w4,w0,w3,w34,w5],[w6,w1,w2,w4,w0,w3,w54,w5],[w6,w1,w2,w4,w0,w3,w253,w5],[w6,w1,w2,w4,w0,w3,w683,w5],[w6,w1,w2,w4,w37,w3,w5],[w6,w1,w2,w4,w63,w3,w5],[w6,w1,w2,w4,w3,w84,w5],[w6,w1,w2,w56,w0,w3,w5],[w6,w1,w2,w0,w3,w47,w5],[w6,w1,w2,w0,w3,w350,w5],[w6,w1,w2,w0,w3,w89,w5],[w6,w1,w222,w4,w0,w3,w5],[w6,w1,w223,w4,w0,w3,w5],[w6,w1,w33,w4,w0,w3,w5],[w6,w1,w8,w4,w0,w3,w5],[w29,w31,w1,w2,w4,w0,w3,w5],[w29,w111,w1,w2,w4,w0,w3,w5],[w29,w16,w1,w2,w4,w9,w0,w3],[w29,w32,w1,w2,w0,w3,w5],[w29,w119,w1,w2,w4,w0,w3,w5],[w29,w11,w1,w2,w4,w0,w3,w5],[w29,w511,w1,w2,w4,w0,w3,w5],[w29,w13,w1,w2,w4,w0,w3,w5],[w29,w1,w2,w98,w7,w0,w3,w5],[w29,w1,w2,w98,w0,w3,w5],[w29,w1,w2,w7,w9,w0,w3,w5],[w29,w1,w2,w7,w0,w3,w5],[w29,w1,w2,w19,w9,w0,w3],[w29,w1,w2,w4,w134,w0,w3,w5],[w29,w1,w2,w4,w14,w0,w3,w5],[w29,w1,w2,w4,w0,w240,w3,w5],[w29,w1,w2,w4,w0,w3,w346,w5],[w29,w1,w2,w4,w0,w3,w54,w5],[w29,w1,w2,w4,w0,w3,w15,w5],[w140,w24,w1,w2,w4,w0,w3,w5],[w140,w24,w1,w2,w0,w3,w5],[w140,w1,w2,w4,w0,w3,w5],[w38,w1,w2,w4,w40,w0,w3,w5],[w38,w1,w2,w4,w0,w3,w5],[w38,w1,w2,w40,w0,w3,w5],[w38,w1,w2,w0,w3,w5],[w24,w16,w1,w2,w4,w0,w3,w5],[w24,w16,w1,w2,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1134 [16158542680793348815,7727365513990432436,16158577865167535311,12734925802084104374,14711912178743822523,17636366818023518943,3314124717210752813,12325783392748792742,17983188591525389023,17777594262223825677,946564091517774605,5405446554065288043,294754812487922758,820463566974894100,4901046873999176415,3116565102787846879,8930855961749372994,6995238449395590148,13478065395550892219,8943568973707718724,93924766928911792,11004836719601890833,1225340553168428528,17416670000159853493,5862310188066751277,7124504592317174038,3311342271342074638,1253430080167604470,32334143126121968,16073174306166933073,7124414330887489138,4734198032876942772,13349810674780344500,13654902172871279025,13477936696533926320,4907556084841188332,13813016929010450955,810652448039416896,5047198179220709339,12808714224425502308,12988629474391215536,14123373852800245569,2108051801558499508,18094634210087119787,13524839443185024251,13524365617425936395,9430405875618985659,14969105905379454449,18428646876267294203,8277347810427223740,16126297332833553403,8481879793573170625,6596747968427023191,14467162916477688763,6559543403757489080,2164924287662369579,16072216476799191808,13596561805657813346,3310352111118581936,4734466364984789880,17636410536967277384,12731873791067862224,3313436238190746433,4930469910665235368,4831870592510702626,4665643115788111685,13885735938233053364,11187716578742906355,4662381517604013211,18094085976476697358,1964045211538310155,848979054692666180,1040827122887356639,16083002945535038175,868170911729565442,4275661285362984667,17446939845924603195,13964627662786503981,17446694706639596984,15795018829397959469,15790166479409962892,18339465931034599387,18280340538316218145,7895618289102368813,3310150900217327632,393831393771847881,12683634864288696176,3101110002917750098,12858538921979676082,2455270274010075282,3310199544790062631,801091894987583609,661001487324872848,4467885330641032462,13897921172545913055,1008999850788782570,5623074373798734892,1097239985798458347,1612547089237204739,7574480707880824304,16093945253021917919,5877280396154895057,13858898463428641046,16082621152481968414,6461307572596897426,6320185310942033259,16092880265334879595,6538768625628478704,8205371393873108238,6396448297088808,13334644310836384097,12391286067052537334,8273725998724246379,1637831988683601959,2252355069574996224,7740365261554234308,2512845225172460575,13476149678898206398,3599436165729297119,5566999804766265148,15473164198647751711,13527435789964064984,17518788120705348319,13496516175052225585,7750056339986112363,3312035488690310587,15285001914284981483,13525368644845040580,2255513924079436747,13496516175052227060,13318304544263589307,16099079813359786939,10064150671667024050,12320359069418629968,13077139546969569109,6134429727199745382,1500634894]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w24,w1,w2,w7,w0,w3,w5],[w24,w1,w2,w19,w0,w3,w5],[w24,w1,w2,w4,w9,w0,w3,w5],[w24,w1,w2,w56,w0,w3,w5],[w24,w1,w2,w9,w0,w3,w5],[w24,w1,w2,w0,w188,w3,w5],[w24,w1,w2,w0,w3,w5,w684],[w24,w1,w2,w0,w3,w5,w23],[w101,w1,w2,w4,w9,w0,w3,w5],[w101,w1,w2,w9,w0,w3,w5],[w151,w1,w2,w4,w0,w3,w5],[w270,w1,w2,w4,w0,w88,w5],[w31,w35,w1,w4,w0,w3,w5],[w31,w131,w2,w4,w0,w3,w5],[w31,w1,w2,w27,w0,w3,w5],[w31,w1,w2,w4,w41,w0,w3,w5],[w31,w1,w2,w4,w0,w73,w5],[w31,w1,w2,w4,w0,w88,w5],[w416,w1,w2,w4,w0,w3,w5],[w417,w1,w2,w4,w0,w3,w5],[w271,w1,w2,w4,w41,w0,w3,w5],[w272,w1,w2,w4,w0,w3,w5],[w111,w1,w2,w4,w9,w0,w3,w23],[w419,w1,w2,w4,w0,w3,w5],[w420,w1,w2,w4,w0,w3,w5],[w421,w1,w2,w4,w0,w3,w5],[w422,w1,w2,w4,w0,w3,w5],[w16,w39,w1,w2,w4,w0,w3],[w16,w124,w1,w2,w4,w0,w3,w5],[w16,w30,w1,w4,w0,w3,w5],[w16,w76,w1,w2,w4,w0,w3,w5],[w16,w53,w1,w2,w4,w0,w3,w5],[w16,w21,w1,w2,w4,w0,w3,w5],[w16,w17,w1,w2,w4,w0,w3],[w16,w68,w1,w2,w4,w0,w3],[w16,w25,w2,w4,w0,w3,w5],[w16,w300,w2,w4,w0,w3,w5],[w16,w1,w2,w50,w4,w0,w3,w5],[w16,w1,w2,w161,w0,w3,w5],[w16,w1,w2,w4,w40,w0,w3,w5],[w16,w1,w2,w4,w40,w3,w5],[w16,w1,w2,w4,w56,w0,w3,w5],[w16,w1,w2,w4,w0,w79,w3],[w16,w1,w2,w4,w0,w99,w3],[w16,w1,w2,w4,w0,w57,w3],[w16,w1,w2,w4,w0,w3,w34],[w16,w1,w2,w4,w37,w3,w5],[w16,w1,w2,w4,w3,w84,w5],[w16,w1,w308,w4,w0,w3,w5],[w16,w1,w309,w4,w0,w3,w5],[w16,w1,w33,w4,w0,w3,w5],[w16,w1,w8,w4,w0,w3,w5],[w39,w1,w2,w4,w9,w0,w3],[w39,w1,w2,w4,w0,w3],[w200,w1,w2,w4,w56,w0,w3,w5],[w200,w1,w2,w4,w0,w3,w5],[w273,w1,w2,w4,w0,w3,w5],[w42,w1,w2,w4,w0,w15,w5],[w42,w1,w2,w4,w0,w5],[w112,w1,w2,w228,w4,w0,w3,w5],[w112,w1,w2,w7,w4,w0,w3,w5],[w112,w1,w2,w4,w40,w0,w3,w5],[w112,w1,w2,w4,w9,w0,w3],[w429,w1,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1599 [14605185368592549563,16203805728712822267,13162802414116272053,7734382311536196528,2440689442960618859,5767615812729833041,6248035759003489629,1635058888139822773,17677915926685587712,9037931340884008930,17848825009130840543,13454147282806743581,18065534232716293482,8463765466539964717,17678435402174897653,6323862384663718957,2895245795628395278,6293593001154373035,16093087561585602037,17786242517278638018,7878315256663370781,9011239640725022293,17850782071108411871,7411441439497732637,7780845743857383083,16096140730946003679,8463040914612180960,17777925304565495659,16103583070421745165,16117728977970706400,7401221101540038594,6393372400905147,9509796546219839641,11049913715605426911,10931020751965898815,10838356512143402681,16105566200663977465,5722839243559926192,7354766319481350929,12955080277533521408,13101779519798113974,5828796216065636022,13063550888282096863,17628244810451412625,16160159071871173745,8210591781228637248,4841318901821341652,3522952904240798530,16452523829216628740,16000713001773206832,10181668902345128845,16000712369546259563,16000712367961930015,2159718883992177934,9245310871816916190,5210455209111946420,3713579653015015691,7360360502744584500,7008974357460961346,4663504082469881344,325530364074593812,4843726978463699120,2158963735048324115,16203861359323476574,7354765292754447754,17497991849078552064,12541960650145980161,2842471951327420205,76643661005898936,5475441103338889494,5475511058075200684,5044146214059405892,12746624644489811044,12683408153696683092,9517024347777416720,5206836429385151617,3722506858536829000,16089743031520465204,3311339803061731810,12817274344123004030,5171288269365707185,12991496302993083203,14144414730054382004,13405533092450656064,11027524841924476405,3211674626407633122,3938793964494886841,6168996002434460771,660941286530754972,11325974621674550046,5976890165718373675,1027018675590378532,16452126301784196881,12973542598603199056,5267894045309472320,5709999963181353230,4662363919203185748,1987406016219767070,628584514520920293,10860873343553286879,16099060015223407839,811803826078093218,16508901302917488708,4612892199951765936,367887871339609584,4733886024710167323,4979647489159479476,1228990892577165748,1969393435114791172,1203659238694716489,1031809491589665024,6968198925330265419,4676174110932362820,4629716124089734324,16432298809446056773,10440630043189465360,1964048971778291010,1987305904538337460,5311224525630846021,4662363891066159652,4979648930712470286,2656932624281707790,4276489862716422996,6725384239865738853,15374395084150560213,17717176727728184540,157057458613088086,16095308093026922938,3311519976571925474,2016818762834173821,7867214466966287727,13034225506109154015,16077299088331468705,12573947779940106466,1970027632556880352,16275804419054765423,3211760509650382927,10813530833301801353,13331549859638696393,1585381743043704614,13459791513719496960,7053068245490937338,9733142796909491057,13538628724303072753,2157575163042902288,1008736907770147320,16347797316837439740,17722473422844748061,18162440565502959524,830693366780344119,17941230374797741240,13826859045460114445,8205349557472318704,483767983598571595,16112027209251646353,8474806968745224163,9401025187454489287,4683768557714557868,12820277067292691222,13021794058928305334,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w436,w1,w2,w7,w4,w0,w3,w5],[w440,w1,w2,w4,w0,w3,w5],[w441,w1,w2,w4,w0,w3,w5],[w124,w1,w2,w4,w323,w0,w3,w5],[w124,w1,w2,w4,w9,w0,w3,w5],[w445,w1,w2,w4,w0,w3,w5],[w446,w1,w2,w4,w0,w3,w5],[w152,w1,w2,w229,w4,w0,w3,w5],[w152,w1,w2,w4,w0,w242,w3,w5],[w448,w1,w2,w4,w0,w3,w5],[w449,w1,w2,w4,w0,w3,w5],[w153,w1,w2,w98,w4,w0,w3],[w153,w1,w2,w4,w9,w0,w3],[w450,w1,w2,w7,w4,w0,w3,w5],[w75,w1,w8,w4,w0,w3,w5],[w48,w1,w8,w4,w0,w3,w5],[w172,w30,w4,w0,w3,w5],[w206,w35,w4,w0,w3,w5],[w173,w1,w8,w4,w0,w3,w5],[w154,w33,w4,w0,w3,w5],[w155,w30,w4,w0,w3,w5],[w174,w35,w4,w0,w3,w5],[w461,w1,w33,w4,w0,w3,w5],[w462,w30,w1,w4,w0,w3,w5],[w277,w1,w33,w4,w0,w3,w5],[w126,w1,w4,w0,w137,w3,w5],[w126,w1,w4,w0,w3,w5],[w470,w35,w1,w4,w0,w3,w5],[w208,w1,w4,w0,w3,w5],[w209,w30,w1,w4,w0,w3,w5],[w94,w1,w4,w0,w3,w84,w5],[w94,w1,w4,w0,w3,w5],[w30,w67,w4,w0,w3,w5],[w30,w25,w4,w0,w3,w5],[w30,w1,w7,w4,w0,w3,w5],[w30,w1,w36,w4,w0,w3,w5],[w30,w1,w19,w4,w0,w3,w5],[w30,w1,w4,w14,w0,w15,w5],[w30,w1,w4,w9,w0,w3,w5],[w30,w1,w4,w0,w3,w34,w5],[w30,w1,w4,w0,w3,w5,w23],[w35,w11,w1,w4,w0,w3,w5],[w35,w13,w1,w4,w0,w3,w5],[w35,w1,w4,w14,w0,w3,w5],[w35,w1,w4,w0,w3,w15,w5],[w114,w76,w1,w2,w4,w0,w3,w5],[w114,w21,w1,w2,w4,w0,w3,w5],[w114,w1,w2,w7,w4,w0,w3,w5],[w114,w1,w2,w4,w0,w3,w5],[w157,w11,w2,w4,w0,w3,w5],[w157,w13,w2,w4,w0,w3,w5],[w279,w25,w2,w4,w0,w3,w5],[w279,w1,w2,w4,w0,w3,w5],[w280,w1,w2,w4,w0,w3,w5],[w115,w76,w1,w2,w4,w0,w3,w5],[w115,w17,w1,w2,w4,w0,w3],[w115,w1,w2,w4,w0,w3,w5],[w281,w1,w2,w4,w0,w3,w5],[w76,w11,w2,w4,w0,w3,w5],[w76,w1,w2,w19,w0,w3,w5],[w76,w1,w2,w4,w9,w0,w3,w5],[w282,w53,w1,w2,w4,w0,w3,w5],[w282,w1,w2,w4,w0,w3,w5],[w481,w1,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1950 [3211760531013763698,40841388288377225,1006597891249511577,1226877615925160869,13741062614639247504,10551574412406995214,11174801958053777639,667817049863035017,10512981086119729422,11027920837549960203,1770698774764280075,10455395401791541504,10730831902377023744,13012219161334449849,11036367794209075382,144159759570100012,6137167559482446921,10553940230892393739,6920137689308498220,6102629955838479897,13835339578857818891,2161923399338464601,10439505329667194369,7752577782173925552,12736874072531906411,3311611236053807335,7471721973939494896,17847984915102776150,16697315301538102305,1043441463181913584,2447619338081661663,16103502211156423391,17849946697952788210,8609882089285705773,13891901567263587826,5782048506834406896,13242055405391556835,16103764225905114583,3476199365411324419,8087892892432956284,17294912247333461627,13627320396517687357,16388649585963566047,1953291962991556544,12751884137414232847,9359375619553012860,12430841841457023790,17418454632538546123,16878271186937300765,13380671348938027087,14408057208694223073,16335032704509798939,1958817286926048931,14230058120123667946,16093108452399046480,6320052644114423844,4465239616147707845,14942052236389758208,2310116089421323487,12736661206052252082,13852497538896739505,14203843883241878811,2157704837840772592,2176902036027487703,12402417157713736168,1994001981206814667,12876830279157792415,13448843264588493746,12804774847979828147,1959343678176866739,12902578946670006043,16076707443685106354,13448788327426798577,12804209488548305699,3699932204740857020,17055356848447372117,2376982170426192304,12934533506741833675,9302408526666676172,2198336630825143115,2427929546764105739,6261093444706062933,1032227268112718661,6132589721980523996,1982725245317003887,9312868026786385691,12973721678467333188,16463768593917588544,5337855512489482160,8942970449546923279,4907545953206737853,13192133044499872539,17852463201700794609,1115744729325913120,17601368115346732994,13623120501956873033,1431949743592558832,18296854162438950729,16154679110129040187,17604526086202392528,13059096416668556232,4259276302914911059,3725516693517307707,16239472179351513118,4840805262528814641,16221492935153279467,795812448954451121,9302265244295767007,13183364641725828910,1062150420694584091,4664555469255359988,2584818004446102539,2584868086311320388,13960600154383388485,4733758956469599191,16230394421092790708,15546620234406891291,14688410778369246283,16088021418301180887,15055740059408971314,4464401246236249867,4312121703352300594,2198286051307953720,4903063415384457955,16216273620403609867,4043724359198524593,4819729569399718632,16216129697819517236,4950547856612177073,828922580168638943,2157426269844716728,5407434997752349698,2157422411446292235,16363240170063596465,13020435436207279636,13303363993059692784,5443383326975725072,4952006081329480620,1083972552353370356,5407498563275140605,13622000408953634063,17387240234266190091,4083784899918664253,822238918818968444,5409187713402105675,3740266442603671780,17631787906522357297,16469932440675409908,9548840484610989584,810853607229637443,2181066371517844292,4271962300448756859,12989423362703571739,3446166308962611202,16115087429404241887,8212066715799822899,13475860787981130555,12682905097411994545,1009345091152924626,2539460827820194557,3737739386019631338,13823552697929478099,18046481146837020145,18435116098408357745,12990844033389567021,13165909563633217542,4465235584771506913,7151140421693321011,18248656107180018244,7195419597725020644,3737724865306692620,912609986288154062,1689233535027035995,14825344058476422904,10837280418095390912,7778014585977293056,2573652380351085346,11685217203235336866,4917354315985918476,4260970612094005474,9370647229731844787,1401823597674225420,12837829456048473393,12778165762487225888,2923432028102790688,2434477718107538546,1536321424431390898,4925850053220532514,13970936320875369996,10777873467411656907,17955174110968575785,3198459844268513341,6168898214602288025,14488081870332768156,1611793836054124690,17490058092982540641,14416621828303471405,6995792559983462848,3310905153144197129,5995489765498823379,4481889823730356725,2314900862773829107,13042471873650881503,6225429694095106642,12725238703309007630,13277701344178286069,8266789415536305554,3102508150345000704,14420001237312809772,675846089494137280,4350722616653392784,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w53,w62,w1,w2,w4,w0,w3,w5],[w53,w82,w1,w2,w7,w0,w3,w5],[w53,w11,w1,w2,w7,w0,w3,w5],[w53,w13,w2,w4,w0,w3,w5],[w53,w1,w2,w7,w0,w3,w5],[w53,w1,w2,w19,w0,w3,w5],[w53,w1,w2,w4,w9,w0,w3,w5],[w211,w1,w2,w4,w9,w0,w3,w5],[w211,w1,w2,w4,w0,w3,w5],[w212,w13,w2,w4,w0,w3,w5],[w213,w1,w2,w4,w0,w3,w5],[w116,w21,w1,w2,w4,w0,w3,w5],[w116,w17,w1,w2,w4,w0,w3],[w116,w1,w2,w4,w0,w3,w5],[w485,w1,w2,w4,w0,w3,w5],[w21,w32,w2,w4,w0,w3,w5],[w21,w102,w1,w2,w4,w0,w3,w5],[w21,w49,w2,w4,w0,w3,w5],[w21,w1,w179,w2,w4,w0,w3,w5],[w21,w1,w2,w7,w4,w0,w3,w5],[w21,w1,w2,w7,w4,w3,w5],[w21,w1,w2,w19,w4,w0,w3,w5],[w21,w1,w2,w4,w9,w0,w3,w5],[w21,w1,w2,w4,w0,w3,w5,w355],[w21,w1,w2,w4,w0,w3,w5,w23],[w21,w1,w2,w4,w0,w15,w5],[w67,w2,w36,w4,w0,w3,w5],[w67,w2,w4,w0,w3,w34,w5],[w175,w25,w2,w4,w0,w3,w5],[w175,w1,w2,w4,w0,w3,w5],[w287,w1,w2,w4,w0,w3,w5],[w176,w1,w2,w4,w0,w3,w5],[w17,w118,w1,w2,w4,w0,w3],[w17,w118,w1,w2,w4,w0,w3,w5],[w17,w51,w1,w2,w4,w0,w3],[w17,w51,w1,w2,w4,w0,w3,w5],[w17,w11,w2,w4,w0,w3],[w17,w11,w2,w4,w0,w3,w5],[w17,w1,w2,w7,w4,w0,w3],[w17,w1,w2,w7,w4,w0,w3,w5],[w17,w1,w2,w19,w4,w0,w3],[w17,w1,w2,w4,w9,w0,w3],[w17,w1,w2,w4,w0,w87,w3],[w17,w1,w2,w4,w0,w87,w3,w5],[w17,w1,w2,w4,w0,w3,w23],[w127,w1,w2,w4,w0,w3,w5],[w288,w1,w2,w4,w0,w3,w5],[w62,w117,w1,w2,w4,w0,w3,w5],[w62,w13,w2,w4,w0,w3,w5],[w62,w1,w2,w7,w4,w0,w3,w5],[w62,w1,w2,w4,w9,w0,w3],[w142,w13,w2,w4,w0,w3,w5],[w68,w11,w2,w4,w0,w3,w5],[w68,w13,w2,w4,w0,w3,w5],[w59,w82,w1,w2,w7,w4,w0,w3],[w59,w1,w2,w7,w4,w0,w3],[w59,w1,w2,w7,w4,w0,w3,w5],[w59,w1,w2,w4,w0,w3],[w59,w1,w2,w4,w0,w3,w5],[w495,w1,w2,w7,w4,w0,w3,w5],[w82,w13,w2,w7,w4,w0,w3,w5],[w82,w1,w2,w7,w4,w0,w3,w356],[w496,w1,w2,w44,w4,w0,w3,w5],[w497,w1,w2,w7,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1585 [2330687433757819049,8376126051396029435,2792446046416938095,4464969751232300914,17549520647325278916,2032620842429223997,8001771029310481180,17961444977769876724,13065845998422118214,2316803900760257202,6134556579777413152,3102508670560417067,31777147431063559,17350150691143987353,10813540731246358029,3318575351560583424,11795536086224946143,11592602091727563550,2463717851911139959,16866529470766583355,6667138786407883056,3900921523853123772,13556605155157654545,16073618028414877922,16835930906148208706,17954611161015154464,10838209618095228733,6469870925207065567,17296506668405168581,11053681873863170621,2457194349337744796,16069015586111283073,42337524481404067,15934470016234301897,3611996710814945245,16072827150822044531,4818585592451161939,3978682018302275057,3952803336446754288,3301665288460723167,15924855220982373842,4466970321500757794,248666526629158694,4463102577288232853,5061470124287155114,1221040660560138076,25972929714183936,7196677510529994684,15799803965155900354,6634072483416129014,12367974231447175903,11674057298543014409,8895331253393974160,2669319424131933151,16073688661773645751,3977649229661074928,17525178367145277230,7162480385272530493,16731222501765823990,5412782168511420435,1205063692065180586,6848650321456935299,16475470760215097529,17657303910964354576,12403530283356748349,5820247356854148130,10453103848382275061,8378817630370892076,10534654150835331350,3686229252715916322,5272308444064977441,2462099421670358516,3131178161441284651,10994070720068397977,6996056442681941760,11500271650627296290,14047486670555004410,16106347755058469935,13560271372142715811,3314231372398066071,3387259095432290129,3072186121631251964,16092555481110785433,2599385756122190755,13312886291129938551,7129971664475340279,6043817772050538283,17924571785172576656,4818824379534137149,10568296119688468808,17657584742649110057,15509822176201389885,13970859707107254755,17852285948162785479,4818583355848254208,4464562631539044553,16317139649287111754,6171040644799139665,17950843679882249183,17691229670633744445,17809242700193261373,17848856998657656893,12879656405233974797,13493593049627243362,12961091348990593938,2317544848178653840,5958741554913907209,14031293580194443890,17489222702046354066,5271790306377450541,11080388293673174162,12220679076076682028,16112788484750631830,3115927728916765011,17465224903639823887,2268536646027851837,2395347788981467068,18249394210148127711,15677792345488324669,18179170488845022826,12259758695342111602,14101860827748610994,2822114468827478703,4465947583896336295,3938003336997776147,12754370138277362230,279007192620972163,11631148854245600139,3115261731126564369,4255526512183754234,12473068752079141435,9884435682265437151,12836966921952997385,3655113896578134562,4464574395568527619,4466094057706583818,14075345554623226441,512905991423349584,1890941384234042800,10561602795970101506,10097690117922171989,12745523565495170907,2525998857553978709,3872606255371204802,5149175741349541843,9897933206070068,13093639969882581794,16093461037824947026,10655389235696194211,2449996883467120168,13057365981770623797,4463823824467703093,10572757777378126708,9286309448005877983,10655282671398882814,17492456900261318139,16101198055546428173,8282881896723166034,17703750192675836639,16297167585633977645,13363017009903250577,9286178469888384914,3202889134331125294,17429804729575256287,12921635965745703794,12684820649984810546,2462099421670342802,5971539539980262947,2177819361063676820,13816080343588158970,16120984466733916016,11834890634401988499,704807993318039339,13199894386311009247,64288]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w117,w11,w1,w2,w4,w0,w3,w5],[w117,w1,w2,w4,w0,w3,w5],[w69,w1,w2,w4,w0,w3,w5],[w118,w1,w2,w4,w0,w3,w5],[w32,w8,w4,w0,w3,w5],[w102,w1,w2,w4,w0,w3,w5],[w215,w1,w2,w0,w3,w5],[w51,w1,w2,w4,w0,w3,w5],[w119,w1,w2,w7,w4,w0,w3,w5],[w119,w1,w2,w4,w9,w0,w3,w23],[w505,w1,w2,w4,w41,w0,w3,w5],[w11,w158,w1,w2,w4,w0,w3,w5],[w11,w13,w2,w7,w4,w0,w3,w5],[w11,w13,w2,w4,w0,w3,w5,w23],[w11,w49,w2,w7,w4,w0,w3,w5],[w11,w1,w2,w44,w4,w0,w3,w5],[w11,w1,w2,w27,w0,w3,w5],[w11,w1,w2,w4,w9,w0,w3,w23],[w11,w1,w2,w4,w41,w0,w3,w5],[w11,w1,w2,w4,w41,w3,w5],[w11,w1,w2,w4,w0,w55,w3,w5],[w11,w1,w2,w4,w55,w3,w5],[w11,w2,w71,w4,w0,w3,w5],[w11,w2,w4,w0,w57,w3,w5],[w11,w2,w4,w0,w244,w3,w5],[w11,w2,w4,w0,w63,w3,w5],[w11,w2,w4,w0,w339,w3,w5],[w11,w33,w4,w0,w3,w5],[w11,w8,w4,w0,w3,w5],[w506,w1,w2,w4,w0,w55,w3,w5],[w129,w1,w2,w7,w4,w0,w3,w5],[w129,w1,w2,w44,w4,w0,w3,w5],[w158,w1,w2,w4,w0,w3,w5],[w217,w2,w4,w0,w137,w3,w5],[w217,w2,w4,w0,w3,w5],[w13,w49,w2,w7,w4,w0,w3,w5],[w13,w1,w2,w7,w4,w0,w89,w5],[w13,w1,w2,w7,w4,w0,w15,w5],[w13,w1,w2,w44,w4,w0,w3,w5],[w13,w1,w2,w45,w4,w0,w5],[w13,w1,w2,w36,w4,w0,w5],[w13,w1,w2,w27,w0,w3,w5],[w13,w1,w2,w4,w9,w0,w3,w23],[w13,w1,w2,w4,w41,w0,w3,w5],[w13,w1,w2,w4,w0,w55,w3,w5],[w13,w1,w2,w4,w0,w78,w5],[w13,w1,w2,w4,w0,w37,w5],[w13,w1,w2,w4,w0,w47,w5],[w13,w1,w2,w4,w0,w34,w5],[w13,w1,w2,w4,w0,w15,w5,w23],[w218,w1,w2,w7,w4,w0,w3,w5],[w219,w1,w2,w4,w0,w3,w5],[w220,w1,w2,w4,w0,w3,w5],[w96,w1,w2,w7,w4,w0,w3,w5],[w96,w1,w2,w4,w0,w3,w5,w23],[w518,w1,w2,w7,w4,w0,w3,w5],[w130,w1,w2,w7,w4,w0,w3,w5],[w130,w2,w7,w4,w0,w3,w5],[w130,w2,w4,w0,w3,w5],[w160,w2,w4,w0,w3,w84,w5],[w160,w2,w4,w0,w3,w5],[w97,w2,w4,w9,w0,w3,w5],[w97,w2,w4,w0,w3,w5],[w25,w1,w2,w7,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1498 [4890675161384558754,10308168835546611752,3109191721188440472,16109109728149712640,10308161971438137507,17954492259841007403,9856347824301218365,11050536327880661851,2497595569400340758,14245628751032061019,5971620471092130498,11084167011194222008,16112063278657052674,12853579521478381203,11808371095615229954,16110135327967064756,8278271758811968931,17789835227053290210,17852866009459624253,2177262837561072189,2243338805947384021,5972744468793994738,3822726326795963660,16112768926239301175,7061685783280716224,18130381531997312529,11808172811400318971,1223751905622823162,17575925773529952746,2242414260928571965,9367528912721265603,16806862664830075103,4463722398155584479,16079558664730697525,13897846706969510835,1963001345951350264,3003107051244068463,10655414177153092128,13232261983676214773,2359239552658175776,16095091867548638987,11238800980369600707,2499694194383270879,13775282535546161696,10208018785112046500,13447760088101029087,12012190529800282803,2369702217507217166,12878707195459565344,12079414762013778034,8578978731177939679,12876999402617704010,17817500351887051426,4465172399044332349,2507109760477477563,2173588099594269508,17795236352642368988,4774415608490176996,4990870501480051820,12804987339061019971,12994068361093843776,12973493147878441505,11178575579421286976,14630800026615002850,13597457242765608091,9154500703149099857,5008529748934275920,4464723526040035811,10655356340222239428,16103974163789694916,5900686519101279923,17351722711160697823,9154782179867018541,9358212010949665617,189789384846046038,9756793219721842,8072581534902336386,16114640028667371798,14114178679696958147,1948910161294465955,4464223110075118619,5147812575026027393,1100359645296215822,1946115936551379530,5900589916123499275,5900572323661068815,5336560238652428043,11684094388083818979,18389287127123718955,2656952006081721917,16117130015879347703,17295016578788407588,18171796989362202685,1009745565562679885,3653311268866175667,1279852134185797675,13025500178649313807,14001125069765547346,13971217397978100963,17909623556392739707,2374899353607331616,4298917287781356255,194186660460575629,7196626788237759152,12214852530510765735,12164480339849915195,15619573309152901902,17371754973797153448,17501796332702053693,4463666799337734989,1707954367513882821,16590682968039837174,11968079287779081712,3329062682528445201,9021655268789412831,9022868456014588723,17514873959045901192,18042509921713708993,17526328862481569341,1024022587703767904,9854434671364109839,17667047134865783839,7373819215703622623,1024627050931942161,3111990850968314847,13296049096527915827,13564264513624485362,4122165600681401877,11255511547405131534,3095530210914613699,16073727242863523829,17887017482839878452,13982306206243304253,13275269751843005897,14212784621940085282,12950701255136796950,11723630394291249058,13263102744138326714,7575894784807240627,16085628820052911633,18145811770104326835,8240562713689637709,16069334079735886268,6067438894568187763,12849327997370659351,803456985242580768,13529388517347539906,6286445447655800304,16071952661905899704,1084053668169298274,1793138718803888986,801220588671853086,17369000774452862731,5900096007492985333,16100845520374337291,2440741777753537953,810842700554286151,4932695386951519044,16317137325755548483,12988870267377922079,811786278555426353,15299911240299270627,14415549970922988366,6103883357312800138,16072873274750423519,2441388776034816979,2107106179918719038,1356673175842381580,17144449384869578014,824847155286236949,12350066]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w25,w1,w2,w4,w0,w3,w5,w23],[w25,w2,w7,w4,w0,w3,w5],[w25,w2,w36,w4,w0,w3,w5],[w25,w2,w19,w4,w0,w3,w5],[w25,w2,w4,w14,w0,w15,w5],[w25,w2,w4,w9,w0,w3,w5],[w25,w2,w4,w0,w63,w3,w5],[w25,w2,w4,w0,w3,w34,w5],[w25,w2,w4,w0,w3,w5],[w25,w2,w4,w0,w3,w5,w689],[w25,w2,w4,w0,w3,w5,w23],[w300,w2,w4,w0,w3,w5],[w178,w2,w4,w0,w3,w5],[w49,w8,w4,w0,w3,w5],[w131,w2,w4,w14,w0,w3,w5],[w1,w86,w2,w4,w0,w3,w5],[w1,w179,w2,w4,w0,w3,w5],[w1,w303,w2,w4,w0,w3,w5],[w1,w221,w2,w4,w0,w3,w5],[w1,w535,w2,w4,w0,w3,w5],[w1,w536,w2,w4,w0,w3,w5],[w1,w304,w2,w4,w0,w3,w5],[w1,w542,w33,w4,w0,w3,w5],[w1,w2,w227,w4,w0,w89,w5],[w1,w2,w144,w7,w4,w0,w3,w5],[w1,w2,w144,w45,w4,w0,w3,w5],[w1,w2,w144,w4,w40,w0,w3,w5],[w1,w2,w144,w4,w0,w3,w5],[w1,w2,w574,w44,w4,w0,w3,w5],[w1,w2,w228,w4,w0,w3,w5],[w1,w2,w229,w4,w0,w3,w5],[w1,w2,w7,w577,w4,w0,w3,w5],[w1,w2,w7,w45,w0,w3,w5],[w1,w2,w7,w50,w0,w3,w5],[w1,w2,w7,w4,w236,w0,w3,w5],[w1,w2,w7,w4,w40,w0,w3,w5],[w1,w2,w7,w4,w40,w3,w5],[w1,w2,w7,w4,w0,w79,w3,w5],[w1,w2,w7,w4,w0,w57,w3,w5],[w1,w2,w7,w4,w0,w3,w106,w5],[w1,w2,w7,w4,w0,w3,w61,w5],[w1,w2,w7,w4,w0,w3,w88,w5],[w1,w2,w7,w4,w0,w3,w668,w5],[w1,w2,w7,w4,w0,w3,w250,w5],[w1,w2,w7,w4,w0,w3,w670,w5],[w1,w2,w7,w4,w0,w3,w673,w5],[w1,w2,w7,w4,w0,w3,w120,w5],[w1,w2,w7,w4,w0,w3,w251,w5],[w1,w2,w7,w4,w0,w3,w680,w5],[w1,w2,w7,w4,w0,w3,w34,w5],[w1,w2,w7,w4,w0,w3,w54,w5],[w1,w2,w7,w4,w37,w3,w5],[w1,w2,w7,w4,w63,w3,w5],[w1,w2,w7,w4,w3,w84,w5],[w1,w2,w44,w60,w0,w3,w5],[w1,w2,w44,w4,w14,w0,w3,w5],[w1,w2,w44,w4,w146,w0,w3,w5],[w1,w2,w44,w4,w9,w0,w3],[w1,w2,w44,w4,w0,w3,w88,w5],[w1,w2,w230,w103,w4,w0,w3,w5],[w1,w2,w230,w4,w0,w3,w5],[w1,w2,w132,w4,w0,w3,w5],[w1,w2,w103,w4,w9,w0,w3,w5],[w1,w2,w145,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1383 [8445339497770107394,831970449048779953,1256698584463621304,17343560355026897751,9313023046139918496,17080836038731238161,6539520322779026501,5830689867437068882,17678618078205992661,9948203433840533408,8148192460078060003,5858306663094554807,14234409841575746241,2735191935551232714,2428659618869771989,4661705311093269534,4990291041158120459,1022935123496960479,9175478538452938369,9378149250637254996,1748573690705877218,13050887136531834910,16234983272807236336,2670117873568128497,15039015340108963541,3563770298589173086,16079016296753275185,9548108073598403443,4662364035104381764,1447704000559599796,16293487862998166804,835568493226372737,2169025329503472452,16252972232225385801,2198286051307953697,6489418034360042507,16078446693614637537,16081831193315518276,13891290645337613651,17852800946885570032,17670782785812639805,3976896598919351869,12949382624261158174,2532077482126046035,18154255640068939603,3183470351615377165,6067268990714045264,12758693195731441427,14978119264118895055,7411552806276094861,18288994981737209329,17370153131363523548,2821789802013867581,4890628375645346244,17983657908417724449,6151166525076244509,305664256243736056,1019385907983491074,17680249046130876309,17873798468709226525,2453335949221573405,1012342386209479692,9947391235874906847,10813541424313154363,3101045621850814720,16184001931196010725,3139785992573119120,14524871114977577218,5269214349745147378,13373035442084265460,11176697473694838258,1016419451468980658,3862756541318499083,1948663475730625875,14684861525474283278,16072041725556362035,10317166984789147074,16968206550993415665,18068278887274700779,16106885669776776205,7758559687009603008,1585379293892882767,2819536899032877899,17775991263661776775,6996037458204364829,1294424132252426246,16203816593667842271,1010696037295251334,6995947386484077279,12725285008117030918,17297097112039764224,17919625271287586649,18261837379288665,18006481936723935249,13898033743167250205,12686094924539360059,1059670483316817598,49705819603254960,3310146923071770807,16126279734758697835,7124446997279620288,17775876027539588794,17334558378384448301,13378235166150599213,928831624969259776,5875942973283633931,16419931922718458134,626110861455108876,78339909467441337,16126276877300382475,8659847845317270803,18175947603600343216,13330848827944844123,1538855849545436048,17709243573306347792,811825282444626842,3108337635365131,14631011075619998667,14752862056701692740,12731883665180638149,795842201979318460,5995800733680337049,16076531332515175925,1228146658690224145,3316178875085358149,456203725406505734,125182376493320961,6056377086422338507,12884804375354347744,10965303394291784848,1252019400346879307,13597692968998717846,9921957110062982956,1226178582896490507,49737821536522592,14685069801306475531,17053757363948843634,17055339287505662175,459672830791979186,723808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w1,w2,w232,w71,w4,w0,w3,w5],[w1,w2,w232,w4,w0,w3,w5],[w1,w2,w313,w4,w0,w3,w5],[w1,w2,w71,w4,w9,w0,w3,w5],[w1,w2,w71,w4,w0,w57,w3,w5],[w1,w2,w579,w4,w0,w3,w5],[w1,w2,w581,w4,w0,w3,w5],[w1,w2,w60,w4,w0,w88,w5],[w1,w2,w60,w4,w0,w54,w5],[w1,w2,w45,w4,w14,w0,w5],[w1,w2,w45,w4,w40,w0,w3,w5],[w1,w2,w45,w4,w0,w37,w3,w5],[w1,w2,w314,w4,w0,w3,w5],[w1,w2,w315,w50,w4,w0,w3,w5],[w1,w2,w315,w4,w0,w3,w5],[w1,w2,w133,w4,w0,w3,w5],[w1,w2,w585,w4,w0,w3,w5],[w1,w2,w50,w19,w0,w3,w5],[w1,w2,w50,w4,w9,w0,w3,w5],[w1,w2,w50,w4,w0,w3,w61,w5],[w1,w2,w185,w4,w9,w0,w3,w5],[w1,w2,w185,w4,w0,w3,w5],[w1,w2,w316,w4,w0,w3,w5],[w1,w2,w317,w4,w0,w3,w5],[w1,w2,w318,w4,w0,w3,w5],[w1,w2,w234,w36,w4,w0,w3,w5],[w1,w2,w234,w4,w0,w3,w5],[w1,w2,w586,w4,w0,w3,w5],[w1,w2,w320,w4,w0,w3,w5],[w1,w2,w36,w4,w14,w0,w5],[w1,w2,w36,w4,w9,w0,w3,w5],[w1,w2,w36,w4,w0,w3,w34,w5],[w1,w2,w161,w4,w0,w3,w5],[w1,w2,w161,w0,w3,w5],[w1,w2,w321,w4,w0,w3,w5],[w1,w2,w19,w4,w14,w0,w15,w5],[w1,w2,w19,w4,w0,w79,w3],[w1,w2,w19,w4,w0,w57,w3],[w1,w2,w19,w4,w0,w63,w3,w5],[w1,w2,w19,w4,w0,w3,w34],[w1,w2,w27,w14,w0,w3,w5],[w1,w2,w27,w0,w3,w15,w5],[w1,w2,w4,w323,w0,w3,w5],[w1,w2,w4,w593,w0,w3,w5],[w1,w2,w4,w236,w0,w3,w5],[w1,w2,w4,w600,w0,w3,w5],[w1,w2,w4,w134,w9,w0,w3,w23],[w1,w2,w4,w134,w0,w54,w5],[w1,w2,w4,w325,w41,w0,w3,w5],[w1,w2,w4,w14,w9,w0,w3,w23],[w1,w2,w4,w14,w9,w0,w15,w5],[w1,w2,w4,w14,w41,w0,w3,w5],[w1,w2,w4,w14,w0,w55,w3,w5],[w1,w2,w4,w14,w0,w78,w5],[w1,w2,w4,w14,w0,w37,w5],[w1,w2,w4,w14,w0,w249,w5],[w1,w2,w4,w14,w0,w343,w5],[w1,w2,w4,w14,w0,w47,w5],[w1,w2,w4,w14,w0,w89,w5],[w1,w2,w4,w14,w0,w34,w15,w5],[w1,w2,w4,w14,w0,w34,w5],[w1,w2,w4,w14,w0,w54,w5],[w1,w2,w4,w607,w0,w3,w5],[w1,w2,w4,w326,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1364 [144769092743671280,4623957854941647541,13574657605197960708,4621428244563582498,7124461033156056580,765210473370003981,13106085630703614368,4900515292279999360,13372089206740226400,13261835024197954748,10813529879510560956,1045266198939584768,78251012461511697,1290300179252067896,76562950674665752,1006187159558680607,18378616902490578943,16081627931384572689,290112744711436771,13466853030912650219,13708377000264810774,7089290433545040863,1604514123291824355,5845317053267839262,2820832947135962885,471638872147111063,2157726358636138592,2314279059899707936,14263465029459254776,16109385767278610059,2560499513231457763,16239986927967724323,14610586258617467025,4521280811612346,1029936229745623275,11362879050278241931,471785040845144299,2560528243663374736,16933652320720315171,1291405260295803361,4463370593144547481,4465038044668118158,16722232827677059855,16109385891943837971,3901845182660788723,13142930334347747598,2189558571682307605,2710200177179823697,5416753483914499879,5519443986657332373,8271928665082651359,14631011568158792818,10378827984590095374,3617015070817258308,16214753136693117214,16505982003418038417,1219543877188045584,12990000585291186353,16071955915952174576,833359448219582354,9312936270730228655,10511687678470029662,13887163983066085632,3545535650108345236,9430964517587530209,10511695392138661513,5268677149280783371,77661040973583436,797493994440233028,6468855913063539167,10757851438616696183,3314304493027345453,2473237835097411607,5375376198464615093,248506306091082244,536736514039668889,3182934815289709279,16213262419182667083,5427005799662570496,3601346909906870016,4318685908105662970,12712517216574168973,10190356235229686534,17572881920577801611,16094473046616762589,4466359029156672944,12104177430207651709,12745005586070322682,13092209562789737397,9384928931953184243,4321447881950412876,13836399182636510349,10577129001576454596,1049357430651128585,10041034334932393355,40551114120106005,13367467792580616889,4654239260271643026,849996375170029060,828909408406778123,2164863768904907960,3313118845842358816,12813549088167747410,10617732975682334200,2202898894768395155,10844548961634669279,16112031385078727391,16107989189114704196,16347868169096945924,1629227678246579701,13529621434634035472,1963819143101374792,4993953655748758299,16263653958208396059,4998454674991009968,17496738204113320038,4683764300809751597,1639247256790906902,3699655855193586702,7670439041138438623,4972067507319974742,16192834378336900181,13898405369143489984,16082950160972603669,16083293051466676515,1693177065032799009,1237988594386607697,6828265544481723784,2748182404422258913,3311670770307859254,1252007560147808268,482984732728113237,7710531496225189995,4664091873]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w1,w2,w4,w40,w9,w0,w3,w5],[w1,w2,w4,w40,w9,w3,w5],[w1,w2,w4,w40,w0,w37,w3,w5],[w1,w2,w4,w40,w0,w3,w5],[w1,w2,w4,w608,w0,w55,w3,w5],[w1,w2,w4,w327,w0,w3,w5],[w1,w2,w4,w330,w0,w3,w5],[w1,w2,w4,w331,w0,w3,w5],[w1,w2,w4,w56,w9,w0,w3,w5],[w1,w2,w4,w162,w0,w3,w5],[w1,w2,w4,w163,w0,w3,w5],[w1,w2,w4,w332,w0,w3,w5],[w1,w2,w4,w333,w0,w3,w5],[w1,w2,w4,w611,w0,w3,w5],[w1,w2,w4,w9,w618,w0,w3],[w1,w2,w4,w9,w0,w55,w3],[w1,w2,w4,w9,w0,w78,w3,w5],[w1,w2,w4,w9,w0,w37,w3,w5],[w1,w2,w4,w9,w0,w63,w3,w5],[w1,w2,w4,w9,w0,w137,w3,w5],[w1,w2,w4,w9,w0,w3,w61],[w1,w2,w4,w9,w0,w3,w84,w5],[w1,w2,w4,w9,w0,w3,w54,w23],[w1,w2,w4,w9,w37,w3,w5],[w1,w2,w4,w9,w3,w84,w5],[w1,w2,w4,w41,w0,w3,w252,w5],[w1,w2,w4,w41,w0,w3,w15,w5],[w1,w2,w4,w0,w623,w3,w5],[w1,w2,w4,w0,w624,w3,w5],[w1,w2,w4,w0,w334,w78,w3,w5],[w1,w2,w4,w0,w334,w3,w5],[w1,w2,w4,w0,w626,w3,w5],[w1,w2,w4,w0,w627,w3,w5],[w1,w2,w4,w0,w628,w3,w5],[w1,w2,w4,w0,w79,w37,w3,w5],[w1,w2,w4,w0,w79,w3,w23],[w1,w2,w4,w0,w37,w3,w5],[w1,w2,w4,w0,w188,w3,w5],[w1,w2,w4,w0,w242,w3,w5],[w1,w2,w4,w0,w637,w3,w5],[w1,w2,w4,w0,w337,w3,w5],[w1,w2,w4,w0,w57,w3,w23],[w1,w2,w4,w0,w87,w3,w5],[w1,w2,w4,w0,w243,w3,w5],[w1,w2,w4,w0,w640,w3,w5],[w1,w2,w4,w0,w245,w63,w3,w5],[w1,w2,w4,w0,w245,w3,w5],[w1,w2,w4,w0,w246,w3,w5],[w1,w2,w4,w0,w646,w3,w5],[w1,w2,w4,w0,w647,w3,w5],[w1,w2,w4,w0,w248,w137,w3,w5],[w1,w2,w4,w0,w248,w3,w5],[w1,w2,w4,w0,w659,w3,w5],[w1,w2,w4,w0,w660,w3,w5],[w1,w2,w4,w0,w64,w73,w5],[w1,w2,w4,w0,w64,w88,w5],[w1,w2,w4,w0,w64,w54,w5],[w1,w2,w4,w0,w3,w665,w5],[w1,w2,w4,w0,w3,w106,w5,w23],[w1,w2,w4,w0,w3,w344,w5],[w1,w2,w4,w0,w3,w345,w5],[w1,w2,w4,w0,w3,w61,w5],[w1,w2,w4,w0,w3,w347,w5],[w1,w2,w4,w0,w3,w47,w121,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1578 [7781121748389015024,11181864725001755081,10378177009198798521,4692103057822880025,7727755723649810657,12688041696368985776,17336907344658699958,134828690155620909,16106000226910152484,482003083253429249,1252282263034835033,2710159205858672742,3768942433088907159,3313154442664515736,10849419539039041975,9042509462964664281,12351878900425563640,7546551327167261446,10422138414714361361,1022935284336623873,18136804301824504808,8277571232445411348,5631919634736823838,5858603183994300433,8803964025971551728,521881488471309808,8207829348268970352,8277350570289625040,7089290411516706335,12706255782747312435,670496875248219573,1239442496481989008,10378912668398408168,14685018802233600529,12805065515243517920,5765816250316656129,18199395686193303493,11005062432342514693,4297851933489694993,4463071952499844063,14218767395323771453,18008943598535789458,2186990220518625610,10721173221765630876,16068926295945864780,13636325799704372691,9440916926302647226,16214092532991427810,13277887430834520213,8205920389516233536,8246752567169975296,11037289942518173925,4921116082817270480,8246843723900805398,480560573067053995,1606565777575201542,1383240892030196065,50677652738295940,665992099167211780,15760105160142691136,13862189651690472583,4653451053879935166,1973785413536551936,2169455688249486619,4662364241262811972,3712204445031982080,16724192568240448548,10511754543309209776,8751155732879237444,4962846707121091218,7567780401787799940,687653304959340649,2617068269132112278,9346124862386263844,16430258113836096324,1243385240032769202,2324495855075590246,89495965568106560,5048926928935855115,4903025929883747337,17589728105503662146,13780434455657910589,5618599050046661643,2468610431258738928,13417313188156912052,16443255716552379200,4620766077962105904,1968422630776407168,16469914543136705307,3107554258834243936,11037082629028588322,1252251402285679280,6576861025158771238,12990712572117262402,810843309748772673,10715172797956160,2822003630859656274,17943206089522162839,4927243949172626973,6275507789282235741,1359811488056735790,17438512122607490306,4975955964758135117,9520927513960913749,10813532070946216772,4760887633698206720,7070721831417971124,1431912256462951953,6157109370439382282,5479003577412824108,1226180544348310672,6157109046464304192,1579453862984605675,1059859256692330512,801906479203389457,12735812575698240066,1995444228540630145,810665611295460126,4617333122563525867,10037258114073363465,9300839236176123460,4035754755669670296,14520053873696960798,2168782288512961684,11063259705532035968,8241046789476392432,4039752055433412088,6956664600402670130,4692172218984796256,4692179345349309042,1154617550869934299,10991371556844732688,16252242423907551640,6368967250941203925,1158621969978709387,6003402480847696,5285185072422988593,9113611]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w1,w2,w4,w0,w3,w250,w5],[w1,w2,w4,w0,w3,w348,w5],[w1,w2,w4,w0,w3,w349,w5],[w1,w2,w4,w0,w3,w351,w5],[w1,w2,w4,w0,w3,w120,w5,w23],[w1,w2,w4,w0,w3,w251,w5],[w1,w2,w4,w0,w3,w679,w5],[w1,w2,w4,w0,w3,w34,w84,w5],[w1,w2,w4,w0,w3,w34,w5],[w1,w2,w4,w0,w3,w34,w23],[w1,w2,w4,w0,w3,w192,w15,w5],[w1,w2,w4,w0,w3,w192,w5],[w1,w2,w4,w0,w3,w100,w15,w5],[w1,w2,w4,w0,w3,w100,w5],[w1,w2,w4,w0,w3,w253,w5],[w1,w2,w4,w0,w3,w121,w5],[w1,w2,w4,w0,w3,w353,w5],[w1,w2,w40,w0,w342,w3,w5],[w1,w182,w4,w0,w3,w5],[w1,w222,w4,w0,w3,w5],[w1,w308,w4,w0,w3,w5],[w1,w223,w4,w0,w3,w5],[w1,w554,w33,w4,w0,w3,w5],[w1,w309,w4,w0,w3,w5],[w1,w33,w7,w4,w0,w3,w5],[w1,w33,w71,w4,w0,w3,w5],[w1,w33,w19,w4,w0,w3,w5],[w1,w33,w4,w9,w0,w3,w5],[w1,w33,w4,w0,w57,w3,w5],[w1,w33,w4,w0,w3,w5,w354],[w1,w33,w4,w0,w3,w5,w193],[w1,w33,w4,w0,w3,w5,w23],[w1,w8,w7,w4,w0,w3,w5],[w1,w8,w19,w4,w0,w3,w5],[w1,w8,w4,w9,w0,w3,w5],[w1,w8,w4,w0,w72,w3,w5],[w1,w8,w4,w0,w3,w5,w138],[w1,w8,w4,w0,w3,w5,w23],[w1,w8,w4,w0,w15,w5],[w1,w83,w4,w0,w3,w5],[w1,w4,w9,w0,w135,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 782) (nx := stop_x_6) (decHints stop_P 1416 [10058957482148115000,12725124194108736223,10656098533387057416,10430523782557436296,2383114356796229383,8539633221784602942,3119765147261571184,9323121991201873433,2159768087137196169,6157060475024119222,3711249154833595896,3311493214528283425,6779612891764754808,14684956847083670475,12731746575647998136,11254777016807196160,4040856227714055672,5479078138018411027,13105831571344411792,16263711563842449841,1026821694481806401,2158866074259362833,6704155460853030689,16106316054944751845,16092703992698995217,4786192386165233,10019931325459152369,10019929380882228191,3292658733451620575,16107318541447722791,16074685831538772144,1157531072605320196,9908255845843996673,4629723835519469976,16121828874357432590,9345452217947401905,12973711907287155844,73188518592250880,10995689458997657921,4629777352695602953,14182080748629385486,13164601294992754096,16487924304362470598,7758345355220399792,16622797978608513359,1793138692353605296,16725832747217707550,9795528330264723633,3594236998787079701,16725860909414998915,811786058489496642,12817539006492619233,5036013058586906436,16250186920166023476,13339117512684046481,16233523138545684720,12805390071635558945,17662609438860423344,13050922320904133568,3801306727991066864,13065423165196685854,6463868104718228305,1090449800323720499,795759850323680805,1962322467251035083,10642209458793758905,14684864219653423939,4398763440124666034,811997084345109403,4903104637744395531,14681999426887737099,12807305713410947042,12733116715991347744,17677282042728105043,4275535580223305152,18162751572755412037,2728267619442083885,17344868168272467237,5995763747909868077,6044635692167155940,9308360665483025211,2441811106916417365,1969166205627642674,3835671961788855221,17560137356071425091,12869919653519933501,17358310376630894841,12803931312265051072,3834010187383655873,2604245741522394651,5833302927581230235,811786205454965572,3761714964040275013,8284721102202848315,14822436797723163762,13550836467483658443,16113648533825183611,9430410472579790884,1024046507092921789,17446677035093419612,8236505510032758829,6186260196492119388,16527460582806418002,4278123735864029396,3919553691521864973,963351264816882485,6184938540578694412,16527462239350105557,17349338377844116980,7184743294739753517,2656944376519134773,17854982377931746911,8246914717985860413,8943654014893410172,8087892871243304571,16071427289042090875,16103479118295779876,7384632014004534993,13059096785900809715,16085465318091140599,13971204978232246195,12742855136619150119,12740920500595413223,8909050184339796179,4268026297538764603,13847992370361914079,4286154932356343734,1025426800377910959,8338176269364378541,13237125730738835003,15781702966420830131,17348907761560899792,16517900670287590221,12914975962967552944,16389412089421312947,8934910727593884538,11185168375489215247,16126681782001578723,17519283488025540388,15447101517129302605,14774897732053962348,6786311256511041011,18290774166780175069,14396586198637011277,3809853848889974231,10583191682310043389,6746124312677003458,3856768158951789283,18066570092875998141,14554670213046549037,7392980180556741522,62549974937]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ (((stop_d_7_7 ++ stop_d_7_8) ++ (stop_d_7_9 ++ stop_d_7_10)) ++ ((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ stop_d_7_14))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_7 stop_l_7_8) (LevelN_append stop_l_7_9 stop_l_7_10)) (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 stop_l_7_14))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 937 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w12,w22,w1,w2,w4,w0,w3,w5],[w12,w10,w1,w2,w4,w0,w3,w5],[w12,w20,w1,w2,w4,w0,w3,w5],[w12,w31,w1,w2,w4,w0,w3,w5],[w12,w11,w1,w2,w4,w0,w3,w5],[w12,w13,w1,w2,w4,w0,w3,w5],[w12,w1,w2,w4,w14,w0,w3,w5],[w12,w1,w2,w4,w9,w0,w3],[w12,w1,w2,w4,w0,w3,w15,w5],[w18,w22,w1,w2,w4,w0,w3,w5],[w18,w10,w1,w2,w4,w0,w3,w5],[w18,w20,w1,w2,w4,w0,w3,w5],[w18,w31,w1,w2,w4,w0,w3,w5],[w18,w16,w1,w2,w4,w0,w3],[w18,w11,w1,w2,w4,w0,w3,w5],[w18,w13,w1,w2,w4,w0,w3,w5],[w18,w1,w2,w4,w14,w0,w3,w5],[w18,w1,w2,w4,w0,w3,w15,w5],[w147,w1,w2,w4,w0,w3,w15,w5],[w165,w1,w2,w4,w0,w3,w5],[w90,w6,w1,w2,w4,w0,w3,w5],[w90,w1,w2,w4,w0,w3,w5],[w166,w16,w1,w2,w4,w0,w3,w5],[w166,w1,w2,w4,w0,w3,w5],[w263,w1,w2,w4,w0,w3,w5],[w85,w1,w2,w4,w0,w3,w5],[w195,w1,w2,w4,w0,w3,w5],[w22,w26,w1,w2,w4,w0,w5],[w22,w28,w1,w2,w4,w0,w5],[w22,w6,w1,w2,w4,w0,w3,w5],[w22,w16,w1,w2,w4,w0,w3,w5],[w22,w1,w2,w7,w4,w0,w3,w5],[w22,w1,w2,w19,w4,w0,w3,w5],[w22,w1,w2,w4,w9,w0,w3,w5],[w22,w1,w2,w4,w0,w3,w5,w23],[w22,w1,w2,w4,w0,w15,w5],[w65,w1,w2,w7,w4,w0,w3,w5],[w65,w1,w2,w4,w0,w3,w5],[w148,w1,w2,w4,w0,w3,w5],[w26,w10,w1,w2,w4,w0,w5],[w26,w6,w1,w2,w0,w3,w5],[w26,w16,w1,w2,w4,w0,w3,w5],[w26,w13,w1,w2,w4,w0,w5],[w26,w1,w2,w4,w14,w0,w5],[w26,w1,w2,w4,w56,w0,w3,w5],[w26,w1,w2,w4,w9,w0,w3,w5],[w26,w1,w2,w4,w0,w78,w3,w5],[w26,w1,w2,w4,w0,w3,w47,w5],[w91,w1,w2,w4,w0,w3,w5],[w92,w1,w2,w4,w9,w0,w3,w5],[w92,w1,w2,w4,w0,w3,w5],[w10,w28,w1,w2,w4,w0,w5],[w10,w6,w1,w2,w4,w0,w3,w5],[w10,w31,w1,w2,w4,w0,w5],[w10,w16,w1,w2,w4,w0,w3,w5],[w10,w1,w2,w7,w4,w0,w3,w5],[w10,w1,w2,w60,w4,w0,w5],[w10,w1,w2,w50,w4,w0,w3,w5],[w10,w1,w2,w19,w4,w0,w3,w5],[w10,w1,w2,w4,w9,w0,w3,w5],[w10,w1,w2,w4,w0,w64,w5],[w10,w1,w2,w4,w0,w3,w61,w5],[w10,w1,w2,w4,w0,w3,w5,w254],[w10,w1,w2,w4,w0,w3,w5,w23]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 937) (nx := stop_x_7) (decHints stop_P 4453 [2842353695603532048,16118015690520699834,11734874753500605873,141369892227718715,15256682613457419087,11723630392437837474,1056216166852175290,298046262416552208,13897971523036688523,13263909641916221617,7389015112934305272,16085704458289277931,10016158657261990336,17919832489953553197,2021545250087967757,3399456770371586955,2450214068341818622,3029242920112041466,5378891947293439758,7124682713344336607,18227117192907273072,12682895092271406907,11735060554051672738,4556417415707037194,15345270311481974440,3246818113440450058,14614426546551022288,1254538228668323214,16085452670068895926,14041871806561966800,17018273972192981716,17497991780359074655,12469903056107003649,17499949307507290293,4464689970872904870,2495248871746216109,18357762428849857466,15870118580124843069,3106986386740900663,3270728780488518400,12123424813867507722,17679544073890736447,11591770604149279385,11797780248326628000,7341957725424690600,3259377815311225626,12682895092288184123,16149530715417604818,10662882603097367248,12950728803291943146,12246090303672066738,9706084989710840042,12751746575302156373,17779759289647655686,7715076138169980493,3255836380586814310,4264642712513937914,12712261738798476077,12346256298535154390,12684022019184055723,64934266461300214,16183770954286292910,2164567806814692276,5740294753658839135,17560063436126855085,17559938566462730006,8015025197745650454,17973663795479834113,8333619325452771254,4955284193663318071,5477714570007629300,14186176433314926609,4585779941394657463,18065338986016012023,4280939411231275734,5540830997004924559,13856453998178256527,17497152278200273668,16355020818671873506,13836395576629486047,8584170982237409540,13450034765705657250,7395158692745387506,17487480316132785322,4117805363437447,16335597845840935850,1057395565320159138,8291561246959382800,13310591606069262391,5422665972605432286,10055243340457752139,16203735440106891391,18197639317311852016,16072793709532168043,17357119220633613169,6195897539968568845,10037355856732250108,13419498147433794187,5971539642626914985,17562479388911695278,194186649091663645,14150283769764553392,4260026325003796655,14900797794079877947,7786152247830855167,17008866473060255980,14143010806769639404,13818944571634219695,14321381736867434435,14219764937781067791,17208184798516810239,4924228779955441601,4471832397049884677,2162784312461611231,16148573132752286884,11654315139618955078,2164820807270781151,12438851184671355359,18234496211828716000,5436371957737119515,16330175907968863647,12293599627678115744,6533665272130441051,3106986382982804279,9795489580733573888,2160118264710081276,16115954308032477784,6489171646481344129,18431581853579082405,11594412660906585661,12317615162900331042,7643482016421502763,10511186009825200806,9655650187320878002,12664368574329118716,7502427617860223455,3326817874578751722,8290754452998906874,13165913334342350903,6928310798779070170,7399714179659056816,7399738878462747990,12668292458337449654,14104940740162724127,7712061216237882879,14116164107690297008,18162461729203669183,17777131579793907563,10341240246250092317,13886039159451976900,6995861857572353220,10323477735728799564,17978897151597431028,9358379281505443735,17560818331814236066,13871614591920716616,18161597573201920228,17921147024333327423,5484964209416490179,12817608917211876107,17379729066458144532,1419065003168848157,14172847046676836737,16232133870226054644,9358797019803423921,1156890432850674911,16214050959386795790,2441388771748105712,801220589305128990,16238659791451392836,12990145071176610899,5161933770050520773,13027817803853197748,296474648630734320,9519276187119857136,14165507152786899124,10511132408086743876,4675215916436889080,4663919279220670644,5616584770254359566,13267074283680686432,1170401673899798809,3766666816097935118,16250186920166023473,13020435436207287938,14144432115987559616,4936220363244822852,5342358891204263413,16072011027166851508,16110594685373005859,4662496766862903075,1987313344982410251,2168815587081629925,17878750681375039859,1153451037598805069,16073827891578986270,16394002889698057876,4821136600680444997,4903163314852520324,1490437816085242123,1733342964422035742,16238095628430809102,5616236142112820720,16725845517760144075,17879109659351588373,5959868960151613313,1013941126751277537,6115622281111146008,13496708507522658577,1578544808850237218,14735510361846442014,4473591690612840208,16244862636240270615,16213206602189168931,16242599228051115504,10243193754278710768,11144471832344536033,10511731327714042335,16214614087795874218,78652534542504291,2157529961020339169,16775406357237326331,12700012376886051321,12876552972791035061,8782425088693640724,17501417928751382753,3904076351834004253,2159628348489130867,12273903631840783115,8194895394787234837,13482488777445989236,14407507839371900959,2431960494850645060,6610319948741640823,6201871331376897115,13095834121589081514,6598609945181474229,4592407163053809499,3110611681535829488,5122025813970992924,4998151512391421527,12430628939483489748,5865475249534252421,14174335068457489937,6173484721657656666,13254599743860661340,9365161143843621745,13529007591952202752,4448637243780625845,9500444961382625906,13092466797801377341,6531739792447090533,17879216147177938779,5814674593183153290,1157432908520467470,12276062533319677847,9631606578724179977,12273070626908624939,6152221751895610037,6103972179053535019,6701448285270201013,6184983190868160913,2834775913534171741,6103882367970727717,12137012658573533019,9175157723527779690,12948888768945740463,1100191254587638449,1157432912920972966,2822104308801841063,13450185261244987303,645627330349137827,7665384199044986383,13697435900426953057,16252988797914406423,16256613762291609907,17432264271687786114,5436969227198245661,12615914335579189601,2251225549638671898,17752165866390077388,13555266520516242461,5615990105610874221,17923266329691733842,356308146369329387,6871379299293522923,14263426362633663677,16222213457847225323,16243658247540629888,10247997762921619715,15125372427961250273,12817784420942601905,10055213185603518132,16249234986886291787,1016288351660020096,64039062668018911,2199410412813935390,1210045396473119457,1288062554191552542,16072809125702930462,1382075202056100114,1013329036832924033,15122720148228552755,5425584018805172465,16099192051816172427,12662835381301634674,5605919605207577030,17316265580113410863,12681325092835110429,57134682393619965,2025560440749547999,12745412014548962364,2161089790355684205,14186865495191189054,14108875136387183052,13527649026617492417,12897396463323951167,18139596804868328239,12893819799982558386,15792148877153525723,2165594605412552367,12764113890110947771,5429833862940478228,2584859800132864940,16178261130508189187,12395232618010987363,16070163624408894892,16162094202407115985,1382942709543691106,3681661768138910131,1036075984055636785,16574939768687557919,3918237232798768627,13290935532905685875,9419509487250214021,2161463873750634445,3156279155627875293,17430761799660195115,12803486783747331745,3707834319213006618,2190780456273572727,7893324102917911395,13622817188687699814,7768955126932114936,7885147007250466310,1924931184727347679,17777592014605411854,12329362099656536331,12329364711698995743,6965668400290946616,15780562375283508907,5417291705665825553,13090374991242545920,5425457734012418756,9574534822003053791,181515401040884912,14432855326584515646,2158546799450344330,16234180196611063950,1010127650413765808,1923460907739971659,12802341857051913022,17359890100700701578,7689345166685974045,1923566640655544592,1376607571800698390,1016320014193006611,2175576723620421888,16145423760050105985,5556875562289142451,2814204538456826187,1047665233805124327,945190505929902203,12947806176511582123,1215989564055244282,8205691153402459104,12817379977103271454,17755618412618976759,1144441375163845133,16172111660338110560,16069005893984164503,8421633781544885828,3834143179330393499,11038074191581031577,17428747015072487791,1373053530903804307,1156888603092980238,16273561476533640974,3594310349651398130,12880181173985601566,10082312590297341438,16214614079467757081,17154226470153359670,2462894772165087967,2160576556097037281,13312276279706250143,7926086806103700660,1957427521385168749,22269212609867935,17428724794011746491,718385110783488001,5674168138747314335,17634047427257385318,17424921479820123913,15122734313182793225,15920751524845837233,10055323136380128689,17762247465940939231,15050890810942899005,206902462640086812,4624617719049817697,13776054833417943782,3978710149647005492,4939525250971285316,850351266886187035,16072132238388495071,4828666992136335874,5425507551375917791,13022937557021307871,667753139372295345,16954791159924224912,4712534001192197963,3311468347416426001,13663722581373832048,16419943215401922788,6997781031916731599,1009318510110769408,6655389297675010783,14925577808292809483,6699311963290426613,13741005769959955704,13309463325187312494,2156026981959775416,12682945087044017181,3970470489808042168,18018323740457703217,16933832228957511528,8286955298431373542,3707361784309538615,16048610700791592759,10349517751669693825,16283342763855945951,10389230286845900384,16972918606853434141,3562397851524727519,2211514870262759729,10179506354903964446,16961082545208722659,3311474755239076193,17371708338767391664,13090364469852311597,72140165114804932,1010130919960319153,10715388817023404875,13297870996020840704,13022357010828150964,13119349749058155704,16954798943843693748,13021349279362780747,13022937557021013176,27463345048126643,340386033770782977,8335227124096518926,16954835078168103027,5425694256268243423,7255546713689339551,16092209051589719222,17876811358480414226,17405031968553393165,5410514398687404333,3989078709271572496,13291093499718350647,16106491708614696840,206967158458967488,2157759184905304252,3311945320513189614,2167560424117036562,15298149088954422035,1014630296558035281,13020189294582050360,1441960096079617534,5409792781256976566,9331794006076239382,5410149032147857665,12793387898360018143,12776762656308117172,5417290168162543796,1098309494915419670,10016158522724355867,1359958446941957037,12954882021578897597,10055569897199974200,10061092113884350648,16117614155200719662,1030070095653500418,10022956002639776651,139]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w10,w1,w2,w4,w0,w15,w5],[w58,w1,w2,w4,w0,w3,w5],[w28,w6,w1,w2,w4,w0,w3,w5],[w28,w16,w1,w2,w4,w0,w3,w5],[w28,w13,w1,w2,w4,w0,w5],[w28,w1,w2,w7,w4,w0,w3,w5],[w28,w1,w2,w45,w4,w0,w3,w5],[w28,w1,w2,w4,w14,w0,w5],[w28,w1,w2,w4,w40,w0,w3,w5],[w28,w1,w2,w4,w9,w0,w3,w5],[w28,w1,w2,w4,w0,w37,w3,w5],[w108,w1,w2,w4,w0,w3,w5],[w108,w1,w2,w4,w0,w5],[w149,w6,w1,w2,w4,w0,w3,w5],[w149,w1,w2,w4,w0,w3,w5],[w266,w16,w1,w2,w4,w0,w3,w5],[w266,w1,w2,w4,w0,w3,w5],[w20,w6,w1,w2,w4,w0,w3,w5],[w20,w16,w1,w2,w4,w0,w3,w5],[w20,w11,w2,w4,w0,w3,w5],[w20,w1,w2,w7,w4,w0,w3,w5],[w20,w1,w2,w71,w4,w0,w3,w5],[w20,w1,w2,w19,w4,w0,w3,w5],[w20,w1,w2,w4,w9,w0,w3,w5],[w20,w1,w2,w4,w0,w57,w3,w5],[w20,w1,w2,w4,w0,w3,w5,w354],[w20,w1,w2,w4,w0,w3,w5,w23],[w20,w1,w33,w4,w0,w3,w5],[w109,w1,w2,w4,w9,w0,w3,w5],[w109,w1,w2,w4,w0,w3,w5],[w169,w6,w1,w2,w4,w0,w3,w5],[w81,w6,w1,w2,w4,w0,w3,w5],[w81,w16,w1,w2,w4,w0,w3,w5],[w81,w1,w2,w4,w0,w3,w5],[w6,w31,w1,w2,w4,w0,w3,w5],[w6,w16,w1,w2,w4,w0,w3,w5],[w6,w32,w1,w2,w0,w3,w5],[w6,w11,w1,w2,w4,w0,w3,w5],[w6,w70,w1,w2,w4,w0,w3,w5],[w6,w13,w1,w2,w4,w0,w3,w5],[w6,w49,w1,w2,w4,w0,w3,w5],[w6,w1,w2,w7,w0,w3,w5],[w6,w1,w2,w19,w0,w3,w5],[w6,w1,w2,w4,w14,w0,w3,w5],[w6,w1,w2,w4,w9,w0,w3,w5],[w6,w1,w2,w4,w0,w104,w3,w5],[w6,w1,w2,w4,w0,w99,w3,w5],[w6,w1,w2,w4,w0,w64,w3,w5],[w6,w1,w2,w4,w0,w3,w73,w5],[w6,w1,w2,w4,w0,w3,w15,w5],[w29,w1,w2,w4,w9,w0,w3,w5],[w29,w1,w2,w4,w0,w3,w5],[w24,w1,w2,w4,w0,w3,w5],[w24,w1,w2,w0,w3,w5],[w270,w16,w1,w2,w4,w0,w3,w5],[w31,w16,w1,w2,w4,w0,w3,w5],[w31,w1,w2,w7,w4,w0,w3,w5],[w31,w1,w2,w19,w4,w0,w3,w5],[w31,w1,w2,w4,w9,w0,w3,w5],[w31,w1,w2,w4,w0,w3,w5,w23],[w111,w1,w2,w4,w9,w0,w3,w5],[w16,w32,w1,w2,w4,w0,w3,w5],[w16,w11,w1,w2,w4,w0,w3,w5],[w16,w129,w1,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 937) (nx := stop_x_7) (decHints stop_P 4474 [1156886816386790113,16374546479525147422,4661762442697911937,813777224940327092,1496308104547057199,8872908371068392159,16135304518016346360,16118996527460430033,2157331292362795332,16132507326342541583,8207368843595511732,12175405243035253534,10339010730466643835,3312602184873553402,2200886277981790034,17922282674603815910,17384209469237326381,17383962698938561325,15433259792561467949,4547239441272782639,17501211287241831411,4887214042539564829,12682350814060360415,16105786184847291149,17357263487915393586,14069020874873656109,4540122053322399491,12817283219757925091,986292438126424075,12205988167247020302,16089551535479114073,154212081702881315,7196903029083680912,10380332874827632153,1011355024403006795,3545198433167021622,16082668995736711579,17358577279490529507,7796539845131820800,3989687013791367182,9227737890292643630,1106197734363201551,5958599716082232816,6583095102542599594,2073150429911114719,10614404553788821823,16078217898859892913,1503937511732151572,15154032969588354042,1504150933255413515,8319086349252935694,5731886104739394271,2534951884979261317,158434394394157280,16166797445755323103,63331973243015952,1244205095957950945,137412646862553104,16135239876442851352,17522927670048763954,3531351334499385616,3310544955969208625,17395227087929139028,3311464111239296045,4029048155964237412,3995664233829132087,1006113203987855479,11592140787470624490,16865406172505533326,12912628732349248486,6944662836080241494,12790646464990066357,5619494936518123286,10359371814004646377,3310400898314999267,13799924194494771427,3665670809246182902,27832356126454036,7714131326074629622,1806471472022641065,13280545301344097942,8421633781547504863,10400345853746253835,1830115734097330889,689297357066889486,16073542239861682462,8421481116493288772,1577256924256620028,16079027082328533043,1153816439227807538,8371621687299681777,16279402240696050017,16249235399201841456,16278628025069789440,1024624994094932320,9646766344600695264,1288173394208063774,3322604150954405392,16213206053449056991,3310428307073347888,16114724998759707092,4193379739427092432,9011131645427211786,14156020757251879648,14707424587418809414,3311371975706669236,6576595618906354796,4662381483244274796,18094085976208261902,4662423756038947851,16297190819798924299,2493729630575261380,16312620664015757885,16315453321306497536,2002706601628018377,4662662862083398468,4846808542887162036,12989867058110147397,20001333137522161,7079088265206842379,4734439079163727780,5888814142067880971,17658418602183301956,16285265410098601293,2387204851620859376,9293708349502505510,12988870267377923554,16360244887983562289,2176545476365101713,5099328504940479042,4957367272142139828,16072862953703686368,4772740214002763714,4662522220732630135,13813016924315403022,4734438844148331584,13887784994665611444,4908958795992052801,1964908908744295751,4923649232990127887,4933484906521641184,16432298809834452002,1964875954158597168,2309829968383395099,15267042370556762894,2107107254009492000,12734409405628586786,13381635100987996592,4542814684721711961,16377163320789316440,3264543140722495665,818259902606347019,13096662488313629440,8246877940446261248,795900445646850827,8302116581107502027,13529011849643383461,14637276298614059184,2308978664745981151,3108366791146081038,13380396677628906994,2175436809980129456,16121745257812744869,2307295656335987924,12261894802175399200,13786890190566298085,11181121461470523986,3117716507497067189,11581941985171567415,6723308827949342298,16920953918246894421,6280029834630995538,13104591293735361706,12488291219228929520,17448258071083561850,12837181845802196285,11719179104286354883,16346956321236656928,6186918659693096385,5351817826838699787,4259880995762947123,3107522997580715231,3088522269227627170,11936046053645494814,4765902738817299290,4259073315017176138,12485302937087684612,4774442661551595588,11863679587470934528,11176707338074735170,4664975907859220916,8390738974952080395,2725767451326497604,16072827890381207986,2525994984737481684,2798106520394718990,12732157606432221618,3311586334187568304,13050922320904133414,2158441669772836080,376993699027891303,41065683953035712,6758119809617320393,17488976802492274076,3700457243734791725,15870163550957596901,14073169264070787298,7066729328161222882,6786293715282559202,13674584548724368092,4450609505172107955,3310909211841045790,11898006271193983814,12978324865911219034,2253043558648126273,6085537572296383301,16130502161419944372,1953248237165235042,16263653888884411164,13430543170651862080,3311371960233758272,410635724774290617,3116576380518528014,4950597301186966612,17415900738990906885,295832073581631277,5351648822887046942,4991468193440865093,1964049186795175408,4990234914725052896,328792481547939909,16076588591231607822,3310288330857333440,16070621661380075575,1005758530205320562,136562936136080172,5427317220223016814,5016450062338622795,290029718470591563,5206640781594853652,7368346653256205323,12978039062798880452,16459299774991828033,13957132170720988592,12977978969763725489,8277575481506939105,17026687284982726841,16159394967201663456,5926156854711569216,122753075476645300,3311287043662742574,12046550323755332812,16077292233798458112,8558457437579906257,8558457467103311287,7812844613718226779,17806173257020268748,14703706888172738349,13312635393612213339,18115780034437297589,3124208413061603163,14733576714186293983,9430532514818845787,15577387846611219899,14245413573455772507,14108870289786324684,14106331517224272332,2064669471056342513,2843022763962874880,12957862041957985435,13957857743037756853,18088918189222246086,18285423570301185024,6353998534544448455,18138298025498078316,17780654291841997676,13092970028950366509,4680527400230732021,2470043367760403484,17926233932425442395,6139344955934480685,12805641125730003755,7812620531764510975,13411155378312010496,7802536863345074139,7853090474944363372,7820832765839073092,4341740201636454190,2606224367445794620,15801166127114628594,17358874135944581855,10583325837663303981,10511144715761857997,15788244647121609496,13601360972266790764,17811172544884903357,3314003144391056347,990147285063229192,2028922156026419982,2088500544280722284,17707517897959641823,16108490890906749229,1142748758429515154,17365478703372303807,3314001381571924703,10583364886877840403,2488570781792669222,1011237197613657243,12805636658957415223,12723477286112911106,17506263268957891394,10583180633317595947,410074044754162354,16157822585539595884,12978047646358073153,1958490016706743809,12818457417510416388,3310340033651158513,17613371680044117959,3311394302981036333,812038478860583050,5700224860562935755,17294302295932334516,15194876493314449476,13815405318685836793,5738394990505144329,17590497962806211039,3117948835282747563,14708196717792255787,16115618829175616992,6776706737725373874,3102420434877723359,3119074733810265584,6857831241156874975,3387547772095693498,14700590036043365568,10234921635688611887,16946475519507827887,12334779486539936223,1007575823491217632,2151345532171057338,13069920094415793067,12808742707016783542,1006222196939539901,1008157311016836026,13173269762087641018,12370255876716965373,18361703289300179821,61717914925767469,13165909417034216159,18342945067808009725,13021382070333553640,16789013888745014356,3311747245854851807,17419517758750612294,3317393475610087144,3310161871402742495,17428663574128156843,16103561053738126769,13957463917938474144,5599773265382521525,1004801257033523163,7879923153858469066,2002428316026183903,988217663634464731,13668538316297261275,15830961098044847837,12990271060482788790,6139215375749738509,17495112026593504043,17313327129397570349,3313276799988815661,13137808646692794616,2241580891160387333,13824412523038453243,14640621867411389961,17450871118643284960,9353726803479561435,15824573726936926911,1039684656871945439,7411535980791186143,14248738430861296096,17415668038246446513,16189312225651661596,15780853891616079285,18281556605116743092,12817489859399934509,17940143823914737165,5674168107625582479,13118663631902531547,14109654456995461300,15401081331401764339,17938329412148590833,15830664919796462303,2092960092291726257,12988906560628477883,6642233618614721805,2512727719162557151,7223972281788352335,1243293003584638484,12952829392971382880,11736336646631529536,823109472466689860,17589728413694931995,4664516126401947437,13741290621401346783,14042014545223146304,7058863805734141967,8277427775243946299,387861656707251970,17306020748446589663,10403863861595934561,12684637798398419679,13703876287967129604,18434041618240627423,5971507221410876973,1091246459060693797,16347794178688032643,2225586831072652807,3527972645676978863,135916141425336107,3153977634466225950,16153087080492557023,7058001954383815158,17501095848524772111,17645259599367937581,16136148910595886637,13293257101309513426,13969900411030532602,1217781330571471639,12339632021203543574,2242369941861500592,12356605373311266431,17435614624089865069,2268525013846925179,16099644827065251551,17500824730181744242,7902608011937897147,17500824787766604262,13771992231666196072,3311960879918751223,17294912387760121567,3350430863643041684,17435614624318648806,2193006160753701350,17830277660589093599,12994191231782657837,10537847261784972097,1965055170402292820,4464490276669047220,6102629401703629904,27026427072104731,18493902705803585,4465671837477561355,12973542598604256322,5072208783767528512,16452130042760483253,845563315698590800,50981103087651787,17387817622187401392,13572736281006558155,811790098072567992,4903116801092687371,6827650561477451275,6239239600122844586,13836574616712119808,5618610934623062878,10288506708665130469,17031489951320899269,14219572040905862485,2318776448721563134,13101004255645789269,6651241983889047635,8319087327189488821,14996412320184238565,14242340659219336021,4985535319203254639,4734439095991419989,14127233782769781504,4613392556151623166,1129635064274570740,1965618121636967478,6934967399170656302,16117554312493708299,17588269885153428994,13063629334176904237,16790909254818791508,12397942856808697856,6196159217138972027,17696163147225167179,16501538630811336477,2691837953531070864,11192869294382675214,13054616869329400800,373237902903365793,5959846567215895519,16163518512047132165,5833612273413000864,4011190208050190773,22998832430470515,1121406333189952479,5832695486208865624,9736212908868809998,1105650908288807146,6532985690596391765,22999156146627891,6469702966317155740,18038412915384797637,694045]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w16,w13,w1,w2,w4,w0,w3,w5],[w16,w49,w1,w2,w4,w0,w3,w5],[w16,w1,w2,w7,w4,w0,w3,w5],[w16,w1,w2,w44,w4,w0,w3,w5],[w16,w1,w2,w60,w4,w0,w3,w5],[w16,w1,w2,w4,w14,w0,w3,w5],[w16,w1,w2,w4,w146,w0,w3,w5],[w16,w1,w2,w4,w9,w0,w3],[w16,w1,w2,w4,w9,w0,w3,w5],[w16,w1,w2,w4,w0,w64,w3,w5],[w16,w1,w2,w4,w0,w3,w88,w5],[w16,w1,w2,w4,w0,w3,w15,w5],[w425,w1,w2,w4,w0,w3,w5],[w112,w1,w2,w4,w0,w3,w5],[w141,w1,w2,w7,w4,w0,w3,w5],[w141,w1,w2,w4,w0,w3,w5],[w124,w1,w2,w4,w0,w3,w5],[w152,w1,w2,w4,w0,w3,w5],[w205,w1,w2,w7,w4,w0,w3,w5],[w153,w1,w2,w7,w4,w0,w3,w5],[w153,w1,w2,w4,w0,w3,w5],[w30,w1,w4,w0,w3,w15,w5],[w30,w1,w4,w0,w3,w5],[w35,w1,w4,w0,w3,w5],[w157,w1,w2,w4,w0,w3,w5],[w76,w1,w2,w4,w0,w3,w5],[w53,w11,w1,w2,w4,w0,w3,w5],[w53,w1,w2,w4,w0,w3,w5],[w212,w1,w2,w4,w0,w3,w5],[w21,w1,w2,w4,w0,w3,w5],[w67,w2,w4,w0,w3,w15,w5],[w17,w1,w2,w4,w0,w3],[w17,w1,w2,w4,w0,w3,w5],[w62,w11,w1,w2,w4,w0,w3,w5],[w62,w1,w2,w4,w0,w3,w5],[w142,w1,w2,w4,w0,w3,w5],[w68,w1,w2,w4,w0,w3,w5],[w82,w1,w2,w7,w4,w0,w3,w5],[w82,w1,w2,w4,w0,w3,w5],[w294,w1,w2,w4,w0,w3,w5],[w32,w11,w2,w4,w0,w3,w5],[w32,w13,w2,w4,w0,w3,w5],[w32,w1,w2,w4,w9,w0,w3,w5],[w119,w1,w2,w4,w9,w0,w3,w5],[w119,w1,w2,w4,w0,w3,w5],[w11,w13,w2,w4,w0,w3,w5],[w11,w49,w2,w4,w0,w3,w5],[w11,w1,w2,w7,w4,w0,w3,w5],[w11,w1,w2,w19,w4,w0,w3,w5],[w11,w1,w2,w4,w9,w0,w3,w5],[w11,w1,w2,w4,w0,w3,w5,w686],[w11,w1,w2,w4,w0,w3,w5,w23],[w129,w1,w2,w4,w0,w3,w5],[w70,w1,w2,w4,w0,w3,w5],[w13,w49,w2,w4,w0,w3,w5],[w13,w1,w2,w7,w4,w0,w3,w5],[w13,w1,w2,w19,w4,w0,w3,w5],[w13,w1,w2,w4,w9,w0,w3,w5],[w13,w1,w2,w4,w0,w3,w5,w23],[w13,w1,w2,w4,w0,w15,w5],[w218,w1,w2,w4,w0,w3,w5],[w96,w1,w2,w4,w0,w3,w5],[w159,w1,w2,w4,w0,w3,w5],[w25,w1,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 937) (nx := stop_x_7) (decHints stop_P 4802 [5971584747115467300,5834451048132043347,7375384240337565061,15149534167363367249,6346661492448762709,10740528323161743172,6511455011004421087,14829602954175112613,5150185330146802261,4292538536974756215,12181684432536471993,11140402764781314217,11027360600221393050,832389610183110880,3624817947644267467,13428147204435696651,345383749643448497,49614226673677582,12734442376285326110,248506137967374524,2543954021306010446,11936170461014913035,345369915794590491,1010287222675518766,6048580055291977739,3311629400546829896,14881912128955876,15012297532730447200,4543552465519617365,378036235091772699,386753300420382805,17885891086622141941,5851547396546605085,17384288490506374645,17358462468297676362,5788726538767413277,13785693479123234288,6144410244224404304,13090932186957967839,7733055645292014423,11915052735966500452,337864170696652197,4940458980146173109,12994103842528419669,3809775906486229825,4327389442891599363,6168172292824894965,11290526129390896217,12952598345196560172,3310309876736046145,10511484015196811278,10577083783393334677,10784249487868354619,16181443982516654089,3995695663777420696,5618687367403049673,1967494216876627067,10761732383192999569,10705584699737709356,9380427867675501535,6140972591672281940,6067720195840257155,6982005785423205515,14216539500159806549,5405801714657047898,4103677356668240,810846412412766025,1226778338842986052,13605851338935501076,5192450554810201172,1964819531169483547,4629712834147728884,8232009765619453509,13277235432246214720,16179354344592575985,11771853424736603669,3594059217205055711,12990736492417135683,3317412257503646081,1158797577698861073,14957245102637115175,17334472884847478706,650402458649973565,1590024480862188511,8207368810309513958,3240255061114977086,8875735911252545403,13199477345307536633,17950901074832516715,12963222984971748157,8120197664134443984,16071940454069501963,13929053108366783524,4398709564408777675,14631011062746127883,3697649617498737419,4477337657741609813,2580811079911268925,2747513592223770382,2581167751117545486,849876462644378974,5900783185088465675,16072107854725983019,16380349086641994866,2515021927604226897,18356303605802072187,1058604429608741645,16935247732550278635,15221587207836611551,7961995663572755679,8871383092302868966,12819191834580267231,16941730268626532535,13312280622776655133,4465522157591412334,17494393480706909793,17959793499951593979,17945241368127320893,16177297035112735789,9205109631412604945,517358093456011744,8052290980885282606,13695375196161506294,4469310285935407590,14703068659741055755,795730515086871307,14668591154521817264,795865808096294347,821394607069400011,16192107568835812363,836330259857063622,7083582482939644875,13045622711085915147,13596561557046746882,60567629006048432,16164613063731097781,10903938039261561011,1006938306183205463,1807466282736954461,15050796103706210405,5815587490807996245,2165810166849725739,16164743655428131628,16201468701363211762,9081020323784756056,3321431406302953955,1374517276474645272,16074242189921555246,17501282013810670163,8001571943933400381,12807461219583594684,16219219234277793604,17934527730272509424,11493559942246555568,4465338309531279236,4255685109449291893,4255676321986722575,16658239563759483663,11521683373451629727,4466393372929549556,1431872131240812294,12318538997633457111,17561662631028933599,2158268018272760877,3313020115630439258,18305698697507109589,206996524178333440,2458404808292318714,17359703278860087530,1399159667424893517,2496035062343035411,17485835465431056928,12961394923271341629,3467491329082340067,12835382569274966515,17357585107801541767,3048357274849343037,351012581062759135,16070881923699904108,17315760850455409267,17470068933605140338,8246762042714179389,2268561298752764795,17488242277742671805,3314385378357481425,6581797493034867703,13147097059029900075,2316453186920903346,3005801773831162910,16310530549673122674,6565726748398069440,2795173920933818930,895128969626651694,2537025434146824044,7785748223164614066,7783829132687182862,16096077485327544512,865447779407624051,2717573195806672095,16079454149140424114,10113718836440218995,10118616860633820251,7794371460863331436,1106597275427009551,13795615460871254468,16076780966247772853,12906350327387828355,11795184857887941170,16081133854384891918,8820883794263154883,3038305952915393034,3617379920216498730,12913196384730622506,17431792807045701283,8152539308576682769,16107038227411182110,76280885413804131,1036077482999710687,6358504219432162271,17317448983374169055,9066440022204336189,8225581139576241650,8896623261160464994,15959593647853108189,4466963615788951261,17330659580157616088,7701682159350650925,16578023590419465183,16071444854407249392,3344507522179265171,1388302991588340447,16725861062604428078,3321881369698731074,811786058631208728,13021510578277839585,4949864877558322928,16238078057716548063,67571016027738528,4464808182588628859,5971573260905865129,68247931853553138,2842473488393381671,17847782344240903718,17339948311860181760,8153176013073997666,70088311948058736,16071379710719793275,16102688610997631891,16083812192940324259,7356085621858631059,17470151730139722210,8584532014767012157,17847782001356797730,1128073771791383296,17487939006245731232,11719456473073006637,17950897519467669039,4043663374661859901,5900281373372005881,16092968522229961330,5832973086803786419,3648662532621280178,1090575831859782194,5833602028238540584,2464392714606825669,1122820366052493578,17334402825609380789,17334539252928584253,18022884888943171456,3038287259201761920,2495601189249000415,13046711864370836409,17988801506521207027,3123296862134853456,3851415127809676085,10773137708277430611,2483092371608412985,13212295655957313627,1019913263830992309,12686177692671882843,6596689016499428101,17463589754872997298,16551391798017382973,16551259388740036802,3340320016093949427,2464228957004575613,6600242650394141408,7660048702074914907,1374558632916923833,144863690743734885,11808198229502868978,12961397111544033855,10101016732329294019,374740915114078688,13884794661535735598,8349521657584669660,17708406340971348219,16094525819229008461,3115911172542302131,2580762370440803295,4434987263863403019,13781288100725407116,13054575589796984248,2500260547218325749,6566930102106602814,2170737092212166882,16302223863988925407,15620952691814031933,4418790675369416899,2176849126471503707,3831203538714932661,16285623243702002206,7066729328868729520,3666541004819931170,4304301814176423970,16188239394633563071,11186413838291443254,3954773166842344162,279956701111513826,11172903056807457762,11212645733450341211,9430327561710944501,5900650877168793019,16290084872833542955,3288717542229420465,1022215819920220430,16099841238059179931,11177406513347176835,11191976632835070811,16136677906300597659,13093422306333932930,16389534396433228626,6136471850465316865,5959717329076114011,8463003535103090718,11230939554547855954,9430256274357169669,6436172007619092574,11031635388400374473,14745875454663174807,12882922297087531609,10403202087867562387,2371492915665253274,17357436886664272958,2747513592392853565,12817875534015004914,4450609505172107955,3310905230410557726,12186241046465948425,2387476108789539738,2820052977805597470,1020808445036667150,2626688671877947291,16090837268437393166,16389547492657463187,16072340183547878225,10660237051551596946,7502424974906830389,3004993874102728501,11186413769526749038,5565869571010590178,11898006543475554018,3110067538181218138,16382588143681556963,4408113449998004401,4680321225522806898,16662742544945115360,11105305093415394139,4447935683029622620,15280557452916650557,4425980659239007667,16418351664162456543,8302204886296636912,10583249066317798053,13767032038526535091,17965424063942900571,8349439860529268541,2676593451169897135,3340073033193183015,6531674920801639211,3310908062200673579,15856702262033931081,515979383064777653,16165985712130695200,8276584621974354256,15865717896147784309,6044639233393411483,16533619862874172203,12842874317318143473,11809056365969350691,2526002801459859362,6510698019334007326,11593206243324549797,1962227050943229495,18353540318418894891,1128168886704646685,8952586807102094248,11795973777557954794,7196650751668165435,13564267401261933235,3072479087168213226,1017829080984522558,1019799371462046687,2886541417006899489,2886563823444197618,17488237906143093598,5900648944430431056,13083765245610948010,3866993266971188786,2309827700132667934,1216658965323213838,9961382804281516562,6784323360464727074,10127570110805454371,17666261593998789740,3124180803444824896,2171266439694327349,2811617924436004384,16285264957678018478,16081840126847494579,16840962459212587907,13678522073664599861,12272840543356661234,6637803604421324341,14252438026039643324,5616188581705731269,4465710316489060982,17344987032987917478,4466871400766628429,17708400422111894504,16078936715072313917,18144738447995643571,16094559245084421181,14465812520999046611,4464856530673020408,17705244798128042477,16136667694506369008,15217088932525494227,14102278778025406949,8349556199376890156,17678666974895146322,16166140320591185485,2820701608940009808,9609086912260953943,11901671705492019243,6210834861036743514,6531823328941699765,14793759368787219917,10549468753238440789,4465691020244153682,12252392387074979192,6151136703908208729,6171573564789117533,16094549731683632474,1543233423761823202,11881585831742694675,5617038570203975258,3098524076490832893,15051063638286615725,2314861384621612970,16114640030181227181,2822104308798891971,12293604581940901799,6605142566889191995,5830558695693214687,1016304579444891882,16117926652527309030,8494759988893737875,3330146053905412835,1120006022266752903,12751957948946946875,17955273439883164888,18217958874846016015,16420068228255596320,3544805962823885819,1020080846453743841,11880229887457300000,7070108430238682666,8494477356350702050,9419408234672976610,9444382736703782927,12727980876139197866,12273172331703243058,16492143481941209397,16072819365333442081,2166836212945268579,2493091973519434338,4477107062977289767,1242387518303243399,3310374303728983427,16641017446260739114,17362466537949303605,16288977874960353309,6981143345202647536,5205581600889106658,16072819365273264418,1329373835965900947,15129997454104322590,17362927666005791224,3869615587546042203,5985623840084144403,1084841811319794475,7196486260400590379,7070108423968656942,8134197183925846242,8134187994843345122,2814225445571162338,17920096356266706702,17572861788124418992,14209159242835685577,17572855741263771376,1310864186874]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w25,w2,w4,w0,w3,w15,w5],[w25,w2,w4,w0,w3,w5],[w49,w1,w2,w7,w4,w0,w3,w5],[w49,w1,w2,w4,w9,w0,w3,w5],[w526,w1,w2,w4,w0,w3,w5],[w527,w1,w2,w4,w0,w3,w5],[w131,w1,w2,w4,w0,w3,w5],[w131,w2,w4,w0,w3,w5],[w302,w1,w2,w4,w0,w3,w5],[w302,w2,w4,w0,w3,w5],[w1,w2,w227,w7,w4,w0,w3,w5],[w1,w2,w98,w7,w4,w0,w3,w5],[w1,w2,w98,w4,w9,w0,w3,w5],[w1,w2,w98,w4,w0,w3,w5],[w1,w2,w7,w4,w14,w0,w3,w5],[w1,w2,w7,w4,w9,w0,w3,w5],[w1,w2,w7,w4,w0,w64,w3,w5],[w1,w2,w7,w4,w0,w3,w89,w5],[w1,w2,w7,w4,w0,w3,w15,w5],[w1,w2,w44,w4,w0,w3,w5],[w1,w2,w103,w4,w0,w3,w5],[w1,w2,w71,w4,w0,w3,w5],[w1,w2,w60,w4,w9,w0,w3,w5],[w1,w2,w45,w4,w0,w3,w5],[w1,w2,w50,w4,w0,w3,w5],[w1,w2,w36,w4,w0,w3,w15,w5],[w1,w2,w36,w4,w0,w3,w5],[w1,w2,w19,w4,w14,w0,w3,w5],[w1,w2,w19,w4,w9,w0,w3],[w1,w2,w19,w4,w0,w3,w15,w5],[w1,w2,w27,w0,w3,w5],[w1,w2,w4,w134,w9,w0,w3,w5],[w1,w2,w4,w14,w9,w0,w3,w5],[w1,w2,w4,w14,w0,w3,w5,w23],[w1,w2,w4,w14,w0,w15,w5],[w1,w2,w4,w40,w0,w3,w5],[w1,w2,w4,w56,w0,w3,w5],[w1,w2,w4,w9,w0,w64,w3,w5],[w1,w2,w4,w9,w0,w3,w54,w5],[w1,w2,w4,w9,w0,w3,w15,w5],[w1,w2,w4,w9,w0,w3,w23],[w1,w2,w4,w615,w0,w3,w5],[w1,w2,w4,w41,w0,w3,w5],[w1,w2,w4,w616,w0,w3,w5],[w1,w2,w4,w619,w0,w3,w5],[w1,w2,w4,w0,w621,w3,w5],[w1,w2,w4,w0,w55,w3,w5],[w1,w2,w4,w0,w622,w3,w5],[w1,w2,w4,w0,w78,w3,w5],[w1,w2,w4,w0,w79,w3,w5],[w1,w2,w4,w0,w37,w3,w5],[w1,w2,w4,w0,w99,w3,w5],[w1,w2,w4,w0,w57,w3,w5],[w1,w2,w4,w0,w244,w3,w5],[w1,w2,w4,w0,w63,w3,w5],[w1,w2,w4,w0,w339,w3,w5],[w1,w2,w4,w0,w137,w3,w5],[w1,w2,w4,w0,w661,w5],[w1,w2,w4,w0,w3,w662,w5],[w1,w2,w4,w0,w3,w249,w5],[w1,w2,w4,w0,w3,w343,w5],[w1,w2,w4,w0,w3,w106,w5],[w1,w2,w4,w0,w3,w73,w5],[w1,w2,w4,w0,w3,w61,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 937) (nx := stop_x_7) (decHints stop_P 4755 [1382063109121652787,9332269336039530039,16768376895076129009,2086256441344409777,17368985118290435886,5296027215755079485,6421553493132047841,17475531320562610705,8214651425695593205,7583483636841853202,6410971893229745656,17572862094690775319,8149252486098580987,1726551564056654815,9358269254450012017,3155897538063711739,3029693687101795133,12881384679322395147,17489096807822831794,2820329446549740061,197546914135948791,16072851857094695694,3311236936496973986,8255694097815363722,12293044234028749433,8255794598967355817,16184164345513551269,16331145789941691253,16316789943382893216,16285265163409482400,154017572837794304,15997317070377058530,16330301442350776803,16330301429459771904,2450206690715505168,154017570958106154,15997317070377058530,16330301442350776803,16316790630577660416,16285264745997668880,16285264746001785504,16298775751042327200,135985653274960384,2796981257051956190,3648656777641644255,13173274355326648882,491137770516712947,16172494376713641950,63790239958830613,16222705702964166882,8134065947160749601,8134064847661986018,2314325886933037282,1239536888178569246,4468434169781911043,17356628807336984833,157927951646720673,16105418585200947232,8349692942127034864,12745112182983624465,18214623243657393613,13668670590000356109,15402624481807240695,795761771107266038,15828514380365889628,13096772140924644267,3312075048703710816,16092194002562689962,5959770438572029363,3399183064351362091,7939266563227710149,11695274016102034928,13766275764661371199,17296951801933418505,11244938113744655421,11041467948506634901,17335926807288425516,17296042343792665661,10511565999929608749,8442326611785872053,2185007966889998629,3429539851014803936,13065772397669129733,10511540266096153780,3316131325791015254,14402604743445580223,13572543552947949051,1006830554143571035,1005935284184927483,6691216746859257851,13452357713573298278,6224169604834462570,17710071678333447019,12392267862917558061,25907840222522716,13164221571750310879,11893145487897654726,6586002038365347749,13893547731461394235,13100409134313770236,451449581761221812,17357046884172226350,13817692324674669357,11592190722077406658,14251003053716485943,13900255656815943563,14384742799481900540,17708354282964691957,945181769477327949,16189301430540101131,2512993533745477058,206985312917648841,4376572782194728460,4465230989043155723,13092158403703147311,13901680474373981136,11325973279777271996,12758892447545429515,12708607619721027808,5479485469207759616,13596560828351318813,12681360277224503100,12735040510618451448,12735256205892564400,13596561599765463276,6995791214192967152,12733013928932477707,13096661277696111680,50188242025497312,4463824668057127691,17429056666945499787,12746276746350533693,11460408372372413170,2162465604710924466,18208791941046012875,16156432697734127657,2072182566439439862,5615995001145001483,206896285422706691,17431039434997825725,16608837882164485645,2165651670965319281,795865128174925835,16203783006552030155,7052882739803655777,49833861033495310,5617454244309635302,12989470988851743587,6968954144445034672,3310680139973258302,16576602387658962656,50144000111106849,16079453898093386530,12840380726689968339,14663918095753239333,795953832085146429,4407664814348028875,13838278211491901666,16114809610804859755,3764429502977981236,827305468481178379,13549971230841058236,13885354927819000627,8288212818773355323,16070315781185922419,1084793019411955952,7308960524386525269,16095166738134720405,5616364965970447923,16208505589287244068,4050692332191940688,12906756911413818034,12816981886105758514,16107184534935691321,3960976289044036176,16156373475590158072,1503975011388569330,3313632139954486965,16149362958393142230,15339293397250821624,202964207484030450,14931349334582493486,16948014901701059462,12912122618462805043,1006702744285223992,7850293248500617125,9851766126780378360,12690315503521896143,8380619374218767214,4467201991692010719,16046851842388204804,13494156175546916529,5619842651124578494,15788985960706575300,3538971546629825409,15632425400662572529,13141698452186404881,814038049415175696,16216098797987946820,10758522347235184816,4096291974355817665,14064938688239071410,17371197260641274683,17345767637609851677,9592398433953220824,15632430503675400139,12745706981383049089,16217092871121406720,812141015306535089,17343572394510058688,2170366377760590673,808383785602862091,806476321777835868,6635421508560245983,13282704806024271313,11609705486772254086,10398924337071961403,6248018051002740213,12704670311760613734,6463474066085044054,17942505106438466411,16080962659971093837,6439587500592682656,16099807801682081173,16110157211298993824,11592032799887115936,5622673139051481942,16086306888543504319,6103702790349916850,17633083261816384684,13307154711705214781,13602194389311605444,5452985303100474548,13357982486576712779,337789286793694708,5405672720397241099,13102464387123556528,5618537726686727764,5480311455306002454,12411342095242026811,2160107407200824826,17560872912030665403,1005345882305678349,17538388204497789004,10780594996535836973,8464965624556543130,11086898779232637641,17951416218126220076,17986218987118145597,15145040808334976285,16094013044834670937,16827222792082135396,17358407279306954192,6163477216743887133,5831930576234213456,1582201584729907115,6103812426581431958,7734989395380274581,16092881343558316374,1093912248294726756,3844491861680459254,17417508227557678955,1005851789957486605,7744902205330647896,483402346241986040,16622804083011924075,483091027406011058,15768390089672677040,13164273960061558602,13565650678618418022,3978803886863890102,17239202629316451943,7407155541840196369,16105351964025999583,15050906070090324176,811786195507928968,16071969317982625547,17753437169091919188,7268614515873231677,7443875641423867724,4544681002196868593,17451764350837866292,3679989788388243217,13263650019326636319,17907507579496710022,4897739311082127171,16087975434625582143,13568765596053402644,8011329735639379440,5619670858151228127,18188644911527455713,13970570393282308881,8304057630405885039,5618931990454476742,2467393307243408311,5544860193505325564,12331831949417229112,7724536717335057207,14937587322125518803,5546267570433865860,12351883731428475160,15036232670804358864,12352579865635632854,16261209263541260715,9574559807552187056,3737709780306429616,13164730756940831409,3862991930760773110,14526409618044393271,17984678289365242802,5616429530258943053,18012232441668210987,13086654436038617421,3867626573679627780,15878102938794779957,13066267109811915464,5785723967410941438,1268155680520164479,16091443952114557157,12442478212692201620,18392125512748987251,14611006142349097562,14174162579768394938,17500719093840213178,3407822699233145008,4464391824699868344,4676226648295556113,11653346149484743499,14114032788603911055,11838771410826878883,17417637128244093919,4736537457602564024,18305882459607249332,17428659313431600907,4463315986371657205,17313546567724359666,8120235450051869709,136865498270953952,13293230879784061790,1004497190792138228,16576358180877990667,16169635773955177985,2808622867475202066,11694790441439489851,16126332499494579703,18016137933972549059,4277868632265612861,2806428129230268152,12857560499649408827,17772978675870869235,16158336497621219661,16089476894472232454,3299493522448447250,11684486016592259804,144153822013596199,15896725635935517502,16167134569520946235,7336699378579415151,16114862455145223648,11687369527156226464,221021850173940279,9843195301368662110,1006723901513403893,4467869965705353370,16237130756455289057,17474241569813291089,4767660822927256144,12889337468820103719,1982798747028010049,16286984403403519247,1374835746929853904,17562526579236135012,4467223243447249421,2869883271806665980,12817146562156831860,17618558605004759214,17418411388908644877,16081803005440797197,16090909427749489312,5617080105008384018,16070604004093150951,566624460743772548,16606782232248731422,17416788710948298241,13280500533591530765,16576059187635490289,1216084144348872195,11592051727028532704,4022633880106349453,1260513061606934338,9275301111290376671,5593716239700871371,2134951521204171192,13664167073790168568,315446287350931952,13888750167746677604,1017642952619331774,5675846483154899679,117639916315533227,17006869060817051492,2193722624651288384,2190845150115034015,8879400539103946599,12943112821980771231,14487626587563489671,14921796905477028338,17033543951448813054,2188908241960185328,690000639109189113,7030379505105278175,17066758019593060126,4099988772605804025,17513153582191670799,2626763381969007456,13969903871748961807,10139867231433966384,7274589265243432180,5728971189495208836,821051853504507014,795797026742543583,53307481593951455,16216314419226546605,17391759235302161104,4725647891693314605,6950426061246952684,10727402796437336289,5885389795557639276,13050871772874481451,136648565491051346,11177701942951092078,5429968514170614472,16164743652357047627,17322279121502486004,3088393790661089069,2512061508093946410,10532268277542494730,15869519861625072443,5995941025311108233,17487517896977079465,17306123140575476781,10751025354914104621,9061411053416436959,11791795642701281546,16313466199312842233,13313303895451775888,2606807869541190437,6566938774472078770,13093567596150859191,13007998486484201648,12806200158748784709,12733281732870189490,12732579601729193072,12985141125247774901,6585409533449087810,3653311393649329195,16078539455682520946,17295193808130163667,2748920799375401037,1099367251119814439,9561410846933850955,17418532592934391579,5561369731335654320,5971562275694119691,11460260608614990001,17638433650528624827,8812970943934522501,16086920669715539167,3038305952909386578,11685330459964600874,11718984373513627456,1964611891242928923,12912299220855458363,13405856287578332835,2206960847705227330,12270702203838197986,12051808832435859782,4926504376188433315,5137714232829014647,800266852854275698,4907615235070801183,1005599427894188827,3836492528876225626,12746974811333612511,4980712194303964353,12772284542854320628,6800634177088906752,4955323319372747487,17321338044989964390,17583390284872403533,8791553269456888877,16103568254842073568,15997320926768642561,144734381471039974,171947275715686962,9327765299381940256,16153866703546122977,16081818209626232594,1013328628812745731,1288906907523952912,1290384660992503315,2164030233619470382,5616320800207593729,4463878220641657111,63333039300796624,3539321195540787985,16221550105807889121,1165893407548211586,16081811612554682414,1226352517620571508,2531922885569678864,2751156411450991395,9430961425097851683,16968488067942113070,13043235291739119985,16240287286689144318,6809969626084372851,63397075733279201,3666249923805328145,15197447623949019182,1284336358939287217,16081814103092670510,13310587367473945091,13033186495922380308,11471125219076214293,1413067895389930369,13300065904306234161,1261464749716119432,14490887638987491480,10025661420640147954,4962849216121258719,13333255370792962232,3310299010565511352,17922284195016644322,1265810910624741405,11797]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w1,w2,w4,w0,w3,w88,w5],[w1,w2,w4,w0,w3,w47,w5],[w1,w2,w4,w0,w3,w350,w5],[w1,w2,w4,w0,w3,w120,w5],[w1,w2,w4,w0,w3,w675,w5],[w1,w2,w4,w0,w3,w89,w5],[w1,w2,w4,w0,w3,w34,w15,w5],[w1,w2,w4,w0,w3,w34,w5],[w1,w2,w4,w0,w3,w84,w5],[w1,w2,w4,w0,w3,w54,w5],[w1,w2,w4,w0,w3,w15,w5,w23],[w1,w2,w4,w0,w3,w687],[w1,w33,w4,w0,w3,w5],[w1,w8,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 937) (nx := stop_x_7) (decHints stop_P 1047 [3328970614509549619,5617369919909664232,4962719110457715506,16956103287409421841,3320871478675510667,1275889914756172624,3112286470203039534,12910467597141488591,5923277982048444210,4393328473927029303,14928457759779442456,563758498258589827,16073689353037938960,17993251638012894738,17973054629530803277,1157757161374228797,2531922885600153089,3319173051892048675,1735906852999410198,6596979546131720238,6580043697859387761,16081816079322453339,16225165527543927571,3617008646014243072,16222051555889717554,9327765574281011554,2199537685665552817,16279347368165909727,7493625853962964466,17660353665490097941,5617643846375566157,3617278021695758811,16213280682853675570,8278001507659620706,1662358991247958401,16081811016154950446,16221583313090779012,4049599185416282481,16235263287575523726,9332269173887430962,17344803672180032225,5905029803488812333,5616282631542604513,5479556259680280903,1225227568105775371,3535612538603639608,1239881048194104817,729003373564780312,2158548862863990539,7261573973043109782,5409369807116125205,3817296624417431809,14095204446065145075,5923265887437315897,3816884836383560247,17875718311350121720,10614870536472004916,18171449224843991084,17315290868530353484,7268687278759737629,1618163741490463937,14275370614560730609,17963799319191054596,5843720704948269629,4917491816814506721,4464742745372040807,12731871541401515119,16576639680296272316,13897907998587584944,17893890987339659328,12736425054537749821,6968707854801980912,12947638120234289950,3310961612265573376,4797705760609068562,438544639008306252,17421294580147609366,16394001220781747277,3321672864594006808,1736188327974811411,15195122887535290414,6115657474992185008,8421473248315715094,1534685506050207255,1352451177093324574,10357784301276303374,5351472960784776688,4269660624038147130,5195776446164114244,810848472990331976,12890618526854852672,4702146569762971204,1605040703191441228,17471473188579837456,2821258884535521309,134962020096157222,71496733856495545,4890673597887939046,13102061111134071229,11180663478591134505,377730414295389407,17353741267875208859,15339019803921714509,3728273491844103410,18041947309999447997,5617630167631641980,4310997910284828573,16950971155238299506,7095183088089724711,8585954694680961639,16103610294276857723,7616121969229413844,16124080700161056635,16582814385083382484,17446871624008474097,16577272999000913437,2962805419632578032,2888276091151327]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 270 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[w359,w1,w2,w4,w0,w3,w5],[w12,w1,w2,w4,w0,w3,w5],[w18,w1,w2,w4,w0,w3,w5],[w362,w1,w2,w4,w0,w3,w5],[w22,w1,w2,w4,w0,w3,w5],[w26,w1,w2,w4,w0,w3,w5],[w10,w1,w2,w4,w0,w3,w5],[w28,w1,w2,w4,w0,w3,w5],[w20,w1,w2,w4,w0,w3,w5],[w6,w1,w2,w4,w0,w3,w5],[w31,w1,w2,w4,w0,w3,w5],[w16,w1,w2,w4,w0,w3,w5],[w32,w1,w2,w4,w0,w3,w5],[w11,w1,w2,w4,w0,w3,w5],[w13,w1,w2,w4,w0,w3,w5],[w49,w1,w2,w4,w0,w3,w5],[w1,w2,w7,w4,w0,w3,w5],[w1,w2,w60,w4,w0,w3,w5],[w1,w2,w19,w4,w0,w3,w5],[w1,w2,w4,w14,w0,w3,w5],[w1,w2,w4,w9,w0,w3,w5],[w1,w2,w4,w0,w64,w3,w5],[w1,w2,w4,w0,w3,w15,w5],[w1,w2,w4,w0,w3,w5,w23],[w1,w2,w4,w0,w3,w5,w691]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 270) (nx := stop_x_8) (decHints stop_P 2247 [3003903816202325762,2820061508331905248,2608392325916974848,2853925432742249984,16150791339747836416,15998812765602111601,18383114100887548727,16086305574305394912,16072788667949516834,15851046769901045042,6051348000275283771,13779710884412285946,15849220142687581117,17973733058521330400,1010932803141332900,1010109096311845343,581772690710519963,6980688471390163696,1005345744873566432,14964951008774326858,5336189095987924911,4272242536872992571,18032939586912821471,15344573737787700253,18306552907088033248,1011377934877438176,16077411828745052895,6773948332975882208,16644756630535200635,7063454020010049025,9173576777412877078,8894353560479166480,8248062374610827031,1596287642040245031,13302377349655979879,13302373924939930505,1686632849553225465,2275716523890219505,17473711430476231016,5700043195621994436,9869809092497184575,9157490461533309169,17753717380470681079,17298328776043782445,17548547781677782557,1549070283682363272,9930447997378140657,10331689590587361423,3431071156739702920,13399930752641099272,1600449153297841937,2158193385275461856,11205605762913644927,16084357511076713969,6853950678047285778,13796528900379450868,3978709427642758966,17878594766930798391,17897610742184867876,2146512600440305700,17427874358878132726,17776823544310013348,16097377351866900341,1673438110988768881,17384730856592105271,2157241823881967682,5196578234200940296,1359849721760259679,4824273255288668189,17374499678098751543,9524832318618875561,3414083597058933807,18011072774306721924,16096674383418301936,15795543375679873,9651783548854432223,17993448275803057679,17906838934444467245,9152123649517428888,7185196832022290958,10511122269661534194,2853925432756153842,2534980263799105319,16840985913100543779,10356060300836871665,6051024843669189497,10511304736537803151,16133005967308612340,16071691168738887809,11226381106695426017,7535048902955085725,16500185743981453791,17429095457050551983,7792061664779755463,11357234088598356527,16099445206777041375,13836376836331192737,3444166271373740502,3444166238610924274,18001502341024644290,3431071156760862810,2159987158035591176,13254849935349768026,17296533826685497824,17358685948785116957,16095970683241162443,17727861273358921218,2191256081838617133,13600725335257769831,16630656995925150711,2280506685678942128,11672625577820367610,2159110927203563375,16077403372558122827,16102637475995318657,8140739080496216497,2157752631096744750,6967595349959696347,16129352479995195711,8138338460276580545,9293652274373504830,8034697377094889647,1117156640607404286,8138128704874278919,2157462944130529039,6916154581738451179,1012007729204516348,204665224707378511,8770120026135698208,16082111137077457422,3311098852877383809,144373514855838403,8769318776690827099,8246902216224415856,3318926648809565711,8208296099028861440,11357244665864238899,3706990740756693935,2522148484347207159,1052471126021699679,17641126415138020082,3256910904115551517,14852298596109660255,17810841385224237088,17809253957616906976,12621188830919096288,8248591066195767871,17431665264363683343,3707605955856568075,8363101993378389495,8790430396060234551,11172975985093212591,7361619235340501727,3665760925733838880,17297871032869152288,2952903263114122285,8247183691203946354,1036504558248898343,16599876212592942578,17361923979083475377,17750922430491238879,17757428777900519197,17491768875558526749,13122870636044284,16929765102387440050,18045393685276393984,7092357950306652973,2370973215920172531,2157912526421156087,2526270844971722638,12684871517674201331,2159951052075660009,3707271941926351055,34816993485856247,18215423584626793667,17924853680644816157,4398884132971036117,8015597125295309279,11226415044811944927,11743751324521658927,14745623213167673501,11744484234920917551,16185192664993300684,3665842333154291184,17783621951112420863,13969917584588361773,409719388764904957,16104922788650617296,16181484014507785218,16715655417750878193,8531901330634706417,7422062417472811015,15032283948793257742,3030350470865460489,16585083929613098875,16617550530875492272,16189347680980512240,15032377968101820000,15704586529595067913,16172058883269930486,12610836384575114337,17490540451244486158,572716854530476317,3314771569266581547,18212679815167524975,2161850064504343558,436296517763400415,11386403738894884622,15563384167620481759,10439095952892571120,7198835188261334641,1805371390320305950,17849570403954847974,8871635590819027213,64766792424329439,3310268044105705942,11465714769061703040,7380703759024971627,7476502461436289615,16094726795293364959,1737812105104325185,16130788846411439324,16275831061244544225,15886762105372638662,4548070244884421623,15852916008248508380,3392048062748623068,1368462269716479425,13920586947350310876,8083387398392836109,206885044688465664,468092967321304841,16077295686929952240,16083530678647351570,13112986124899711841,16102041174810556175,18063672032744113329,16661099738339401653,1036644853434945009,34744599234635623,16103528724258070751,16616984792701756320,1004311173261823473,7352585845976784698,3316344775461697024,16624789492467626214,10304501127133470195,7353821856587451904,8319119922210676595,17538001086497814131,8196302810474585885,8319240264781903601,16283012911817314808,16283249208371060502,2161199547439772059,18311510875868094460,7286747359938068525,1158571753953162769,17662960705689747023,15272106639703220118,2158423647267451622,1591692555984854964,751820848975856351,12073934516783929073,18034979146087395808,808338785303083,2165684994322793183,13226856021281443643,11171654384186587379,5755632338205209312,9193850099231316976,4469557914186735374,396843630900469510,4373240923426292191,1254031708605165791,206886319237312006,17878743028412190739,16168229198605372173,16068861172984253938,16145428716229364912,1159152296039682400,4823637835632365312,480]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 25 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w1,w2,w4,w0,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 25) (nx := stop_x_9) (decHints stop_P 62 [16209457380675424155,16212202061286725695,18108939980823918959,11232251592134610912,10347927213924392349,4105509964690815411,15875080539706986395,12031883448214101497,9725699003531284381,18315950557506238111,7969160777700]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 63085579456230384
def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [3, 9]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 40) (p2 := 45) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127110__k13

theorem PEqualNP.Outside.V_meta_127110__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (63085579456230384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (63085579456230384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127110__k13.upper, PEqualNP.Outside.V_meta_127110__k13.lower⟩
