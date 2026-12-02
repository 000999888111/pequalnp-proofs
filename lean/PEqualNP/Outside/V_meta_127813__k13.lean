import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127813__k13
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


def w0 : Nat := 0xaaaaaaaa

def w1 : Nat := 0xcccccccc

def w2 : Nat := 0xf0f0f0f0

def w3 : Nat := 0xff00ff00

def w4 : Nat := 0xffff0000

def w5 : Nat := 0xfffff0f0

def w6 : Nat := 0xaaaa0000aaaa

def w7 : Nat := 0xcccc0000cccc

def w8 : Nat := 0xeeee0000eeee

def w9 : Nat := 0xeeeeeeeeeeee

def w10 : Nat := 0xf0f00000f0f0

def w11 : Nat := 0xfafafafafafa

def w12 : Nat := 0xff000000ff00

def w13 : Nat := 0xff00ff00ff00

def w14 : Nat := 0xffaaffaaffaa

def w15 : Nat := 0xffff00000000

def w16 : Nat := 0xffff0000aaaa

def w17 : Nat := 0xe000e00ee00ee

def w18 : Nat := 0x33330033003300

def w19 : Nat := 0xaa00aa00aa00aa

def w20 : Nat := 0xae00ae00ee00ee

def w21 : Nat := 0xcc00cc00cc00cc

def w22 : Nat := 0xee00ee00ee00ee

def w23 : Nat := 0xeeeeeeeeeeeeee

def w24 : Nat := 0xf000f000f000f0

def w25 : Nat := 0xfe00fe00ee00ee

def w26 : Nat := 0xff000000000000

def w27 : Nat := 0xff000000ff0000

def w28 : Nat := 0xff0000ffff0000

def w29 : Nat := 0xff00ff00000000

def w30 : Nat := 0xffff00ff00ff00

def w31 : Nat := 0xffffff00000000

def w32 : Nat := 0x4040404cccccccc

def w33 : Nat := 0x5050000ffff0000

def w34 : Nat := 0x505ffff00000000

def w35 : Nat := 0xa0a0a0a0a0a0a0a

def w36 : Nat := 0xa0a0a0aaaaaaaaa

def w37 : Nat := 0xc0c0c0c0c0c0c0c

def w38 : Nat := 0xc0c0c0ccccccccc

def w39 : Nat := 0xe000e00ee00ee00

def w40 : Nat := 0xe0e0000ffff0000

def w41 : Nat := 0xe0e0e0e0e0e0e0e

def w42 : Nat := 0xe0e0e0eeeeeeeee

def w43 : Nat := 0xe0effff00000000

def w44 : Nat := 0xf000f000f000f00

def w45 : Nat := 0xf000f00ff00ff00

def w46 : Nat := 0xf00ff000f00ff00

def w47 : Nat := 0xf0f000000000000

def w48 : Nat := 0xf0f00000f0f0000

def w49 : Nat := 0xf0f0f0f00000000

def w50 : Nat := 0xf0f0f0f0a0a0a0a

def w51 : Nat := 0xf0f0f0f0c0c0c0c

def w52 : Nat := 0xf0f0f0f0f000f00

def w53 : Nat := 0xf0f0f0f0f0f0000

def w54 : Nat := 0x10f010f010f010f0

def w55 : Nat := 0x11110000ffff0000

def w56 : Nat := 0x1111ffff00000000

def w57 : Nat := 0x11ff000000000000

def w58 : Nat := 0x11ff000011ff0000

def w59 : Nat := 0x11ff11ff00000000

def w60 : Nat := 0x2222222222222222

def w61 : Nat := 0x3030303030303030

def w62 : Nat := 0x3300330033003300

def w63 : Nat := 0x3333000000000000

def w64 : Nat := 0x3333000033330000

def w65 : Nat := 0x33330000ffff0000

def w66 : Nat := 0x3333330033003300

def w67 : Nat := 0x3333330033333300

def w68 : Nat := 0x3333333300000000

def w69 : Nat := 0x3333333333003300

def w70 : Nat := 0x33ff000033ff0000

def w71 : Nat := 0x4400ff004400ff00

def w72 : Nat := 0x4444444444444444

def w73 : Nat := 0x44444444cccccccc

def w74 : Nat := 0x4444cccc4444cccc

def w75 : Nat := 0x4444eeee4444eeee

def w76 : Nat := 0x44cc44cc44cc44cc

def w77 : Nat := 0x4c4c4c4c4c4c4c4c

def w78 : Nat := 0x5050505050505050

def w79 : Nat := 0x5050f0f05050f0f0

def w80 : Nat := 0x50f050f050f050f0

def w81 : Nat := 0x5500000055000000

def w82 : Nat := 0x5500550000000000

def w83 : Nat := 0x5500550055005500

def w84 : Nat := 0x5500ff005500ff00

def w85 : Nat := 0x5555000000000000

def w86 : Nat := 0x5555000055550000

def w87 : Nat := 0x55550000ffff0000

def w88 : Nat := 0x5555444444444444

def w89 : Nat := 0x5555444455554444

def w90 : Nat := 0x5555505055555050

def w91 : Nat := 0x5555550055555500

def w92 : Nat := 0x5555555500000000

def w93 : Nat := 0x55ff000055ff0000

def w94 : Nat := 0x7777000077770000

def w95 : Nat := 0x8888888888888888

def w96 : Nat := 0xa0a0a0a0a0a0a0a0

def w97 : Nat := 0xaa00aa00aa00aa00

def w98 : Nat := 0xaa00ff00aa00ff00

def w99 : Nat := 0xaa88aa88aa88aa88

def w100 : Nat := 0xaaaa0000aaaa0000

def w101 : Nat := 0xaaaa2222aaaa2222

def w102 : Nat := 0xaaaaaa00aaaaaa00

def w103 : Nat := 0xaaaaaaaa00000000

def w104 : Nat := 0xaaaaaaaaaaaaaaaa

def w105 : Nat := 0xaaaaeeeeaaaaeeee

def w106 : Nat := 0xaaaafafaaaaafafa

def w107 : Nat := 0xaaaaffaaaaaaffaa

def w108 : Nat := 0xaaaaffaaffaaffaa

def w109 : Nat := 0xaaaaffff00000000

def w110 : Nat := 0xaaaaffffaaaaaaaa

def w111 : Nat := 0xae00ae00ee00ee00

def w112 : Nat := 0xaeaeaeaeaeaeaeae

def w113 : Nat := 0xaeaeaeaeeeeeeeee

def w114 : Nat := 0xaf00af00af00af00

def w115 : Nat := 0xafaaafaaafaaafaa

def w116 : Nat := 0xafafaaaaaaaaaaaa

def w117 : Nat := 0xb0b0b0b0b0b0b0b0

def w118 : Nat := 0xbabababababababa

def w119 : Nat := 0xbbbb0000bbbb0000

def w120 : Nat := 0xbbbbaaaa00000000

def w121 : Nat := 0xbbbbaaaaaaaaaaaa

def w122 : Nat := 0xbbbbaaaabbbbaaaa

def w123 : Nat := 0xc0c0c0c0c0c0c0c0

def w124 : Nat := 0xc4c4c4c4c4c4c4c4

def w125 : Nat := 0xcc00cc00cc00cc00

def w126 : Nat := 0xcc00ff00cc00ff00

def w127 : Nat := 0xcc00ff00ff00ff00

def w128 : Nat := 0xcc0ccc0ccc0ccc0c

def w129 : Nat := 0xcc44cc44cc44cc44

def w130 : Nat := 0xcccc0000cccc0000

def w131 : Nat := 0xcccc4444cccc4444

def w132 : Nat := 0xcccccc00cccccc00

def w133 : Nat := 0xcccccccc00000000

def w134 : Nat := 0xcccccccc44444444

def w135 : Nat := 0xcccccccccc00cc00

def w136 : Nat := 0xcccccccccccccccc

def w137 : Nat := 0xcccccccceeeeeeee

def w138 : Nat := 0xcccceeeecccceeee

def w139 : Nat := 0xccccffff00000000

def w140 : Nat := 0xcceecceecceeccee

def w141 : Nat := 0xccfcccfcccfcccfc

def w142 : Nat := 0xcececececececece

def w143 : Nat := 0xcf00cf00cf00cf00

def w144 : Nat := 0xdcdcdcdcdcdcdcdc

def w145 : Nat := 0xdddd0000dddd0000

def w146 : Nat := 0xe0e0e0e0e0e0e0e0

def w147 : Nat := 0xe0eee0ee00ee00ee

def w148 : Nat := 0xeac0eac0eac0eac0

def w149 : Nat := 0xeaeaeaeaeaeaeaea

def w150 : Nat := 0xecececececececec

def w151 : Nat := 0xee00ee00ee00ee00

def w152 : Nat := 0xeeaaeeaaeeaaeeaa

def w153 : Nat := 0xeecceecceecceecc

def w154 : Nat := 0xeee0eee0ee00ee00

def w155 : Nat := 0xeeee000000000000

def w156 : Nat := 0xeeee0000eeee0000

def w157 : Nat := 0xeeeeaaaaeeeeaaaa

def w158 : Nat := 0xeeeecccceeeecccc

def w159 : Nat := 0xeeeeeeee00000000

def w160 : Nat := 0xeeeeeeeeaaaaaaaa

def w161 : Nat := 0xeeeeeeeecccccccc

def w162 : Nat := 0xeeeeeeeeeeeeeeee

def w163 : Nat := 0xf000f000f000f000

def w164 : Nat := 0xf0f00000f0f00000

def w165 : Nat := 0xf0f0f0f000000000

def w166 : Nat := 0xf0f0f0f00000f0f0

def w167 : Nat := 0xf0f0f0f000f000f0

def w168 : Nat := 0xf0f0f0f030303030

def w169 : Nat := 0xf0f0f0f050505050

def w170 : Nat := 0xf0f0f0f0a0a0a0a0

def w171 : Nat := 0xf0f0f0f0c0c0c0c0

def w172 : Nat := 0xf0f0f0f0f000f000

def w173 : Nat := 0xf0f0f0f0f0f00000

def w174 : Nat := 0xf0f0f0f0f0f0f0f0

def w175 : Nat := 0xf0f0f0f0fafafafa

def w176 : Nat := 0xf0f0f0f0fcfcfcfc

def w177 : Nat := 0xf0f0f0f0fff0fff0

def w178 : Nat := 0xf0f0f0f0fffff0f0

def w179 : Nat := 0xf0fef0fe00ee00ee

def w180 : Nat := 0xf0ff0000f0ff0000

def w181 : Nat := 0xf0fff0ff00000000

def w182 : Nat := 0xf1f10000f1f10000

def w183 : Nat := 0xf1f1f1f100000000

def w184 : Nat := 0xf2f2f2f2f2f2f2f2

def w185 : Nat := 0xf300f300f300f300

def w186 : Nat := 0xf3f30000f3f30000

def w187 : Nat := 0xf5f50000f5f50000

def w188 : Nat := 0xfa00fa00fa00fa00

def w189 : Nat := 0xfaaafaaafaaafaaa

def w190 : Nat := 0xfaf0faf0faf0faf0

def w191 : Nat := 0xfafa000000000000

def w192 : Nat := 0xfafa0000fafa0000

def w193 : Nat := 0xfafaaaaafafaaaaa

def w194 : Nat := 0xfafaf0f0fafaf0f0

def w195 : Nat := 0xfafafafa00000000

def w196 : Nat := 0xfafafafaaaaaaaaa

def w197 : Nat := 0xfafafafafafafafa

def w198 : Nat := 0xfcccf000fcccf000

def w199 : Nat := 0xfcccfcccfcccfccc

def w200 : Nat := 0xfcfcfcfccccccccc

def w201 : Nat := 0xfcfcfcfcfcfcfcfc

def w202 : Nat := 0xfe00fe00ee00ee00

def w203 : Nat := 0xfef0fef0ee00ee00

def w204 : Nat := 0xfefefefecccccccc

def w205 : Nat := 0xfefefefeeeeeeeee

def w206 : Nat := 0xff00000000000000

def w207 : Nat := 0xff000000ff000000

def w208 : Nat := 0xff000000ff00ff00

def w209 : Nat := 0xff000000ffff0000

def w210 : Nat := 0xff000f00ff000f00

def w211 : Nat := 0xff00aa00ff00aa00

def w212 : Nat := 0xff00cc00ff00cc00

def w213 : Nat := 0xff00f000ff00f000

def w214 : Nat := 0xff00ff0000000000

def w215 : Nat := 0xff00ff000000ff00

def w216 : Nat := 0xff00ff000f000f00

def w217 : Nat := 0xff00ff00aa00aa00

def w218 : Nat := 0xff00ff00cc00cc00

def w219 : Nat := 0xff00ff00f000f000

def w220 : Nat := 0xff00ff00ff000000

def w221 : Nat := 0xff00ff00ff00ff00

def w222 : Nat := 0xff00ffff00000000

def w223 : Nat := 0xff0cff0cff0cff0c

def w224 : Nat := 0xff330000ff330000

def w225 : Nat := 0xff33ff00ff00ff00

def w226 : Nat := 0xff33ff00ff33ff00

def w227 : Nat := 0xff550000ff550000

def w228 : Nat := 0xffaa0000ffaa0000

def w229 : Nat := 0xffaaaaaaaaaaaaaa

def w230 : Nat := 0xffaaaaaaffaaaaaa

def w231 : Nat := 0xffaaff00ffaaff00

def w232 : Nat := 0xffaaffaa00000000

def w233 : Nat := 0xffaaffaaaaaaaaaa

def w234 : Nat := 0xffaaffaaffaaffaa

def w235 : Nat := 0xffcc0000ffcc0000

def w236 : Nat := 0xffcccccccccccccc

def w237 : Nat := 0xffccffcc00000000

def w238 : Nat := 0xffccffccffccffcc

def w239 : Nat := 0xfff00000fff00000

def w240 : Nat := 0xfff0fff000000000

def w241 : Nat := 0xfff0fff0ff00ff00

def w242 : Nat := 0xfff0fff0fff0fff0

def w243 : Nat := 0xffff000000000000

def w244 : Nat := 0xffff000000ff0000

def w245 : Nat := 0xffff000033330000

def w246 : Nat := 0xffff000055550000

def w247 : Nat := 0xffff0000aaaa0000

def w248 : Nat := 0xffff0000cccc0000

def w249 : Nat := 0xffff0000f0f00000

def w250 : Nat := 0xffff0000ff000000

def w251 : Nat := 0xffff0000ffff0000

def w252 : Nat := 0xffff0000ffffff00

def w253 : Nat := 0xffff00ff00000000

def w254 : Nat := 0xffff111100000000

def w255 : Nat := 0xffff4444ffff4444

def w256 : Nat := 0xffffaaaa00000000

def w257 : Nat := 0xffffaaaaaaaaaaaa

def w258 : Nat := 0xffffaaaaffffaaaa

def w259 : Nat := 0xffffcccc00000000

def w260 : Nat := 0xffffcccccccccccc

def w261 : Nat := 0xffffccccffffcccc

def w262 : Nat := 0xffffee0000000000

def w263 : Nat := 0xffffee00ee00ee00

def w264 : Nat := 0xffffee00ffffee00

def w265 : Nat := 0xfffff0f000000000

def w266 : Nat := 0xfffff0f0f0f0f0f0

def w267 : Nat := 0xfffff0f0fffff0f0

def w268 : Nat := 0xffffff0000000000

def w269 : Nat := 0xffffff00ff00ff00

def w270 : Nat := 0xffffff00ffffff00

def w271 : Nat := 0xffffffff00000000

def w272 : Nat := 0xffffffffaaaaaaaa

def w273 : Nat := 0xffffffffcccccccc

def w274 : Nat := 0xfffffffff0f0f0f0

def w275 : Nat := 0xffffffffff00ff00

def w276 : Nat := 0xffffffffffff0000

def n3_T : Nat := 0x1a1a1a1a1a1a1a1a
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,8,16]
def n3_QM : List Nat := [1,4,32,64,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_d1_0 : List (List Nat) := [[w104,w117],[w149,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1_0 : LevelN true n3_T 1 n3_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_d1 : List (List Nat) := n3_d1_0
theorem n3_l1 : LevelN true n3_T 1 n3_d1 := n3_l1_0
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2_0 : List (List Nat) := [[w104,w162,w174],[w72,w104,w174],[w104,w123,w174],[w61,w104,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2_0 : LevelN true n3_T 2 n3_d2_0 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 64 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_d2 : List (List Nat) := n3_d2_0
theorem n3_l2 : LevelN true n3_T 2 n3_d2 := n3_l2_0
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 4 = n3_d2.length := by decide +kernel
def n3_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 :=
  levelStep_fast (nl := 4) (nx := n3_x2) (hintWords 4 32 [0xe4]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)

def n6_T : Nat := 0x2828282828282828
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,32]
def n6_QM : List Nat := [1,2,4,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 63 2 6 64 65 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w95,w96],[w35,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 2 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w95,w104,w174],[w35,w104,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 2) (nx := n6_x1) (hintWords 2 64 [2]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n8_T : Nat := 0x288028802880288
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n3_B n3_L (by decide +kernel)
def n8_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[3,7,9],[0,1,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,0x80,0x200]
def n8_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4_0 : LevelN true n8_T 4 n8_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_d4 : List (List Nat) := n8_d4_0
theorem n8_l4 : LevelN true n8_T 4 n8_d4 := n8_l4_0
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)

def n10_T : Nat := 0x3e3e3e3e3e3e3e3e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,16,32]
def n10_QM : List Nat := [1,64,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 7 5 3 8 0x1249 0x7fff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w136,w184]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w136,w162,w174],[w35,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 64 [1]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 32 [0x6c]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n12_T : Nat := 0x2e2e2e2e2e2e2e2e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32]
def n12_QM : List Nat := [1,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 15 4 4 16 0x1111 0xffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d2_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 1) rfl rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 1 = n12_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 3 :=
  lowSearch n12_B n12_l2 (by decide +kernel)

def n13_T : Nat := 0x2eea2eea2eea2eea
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n13_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n13_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n13_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s3 : SliceProp true n13_R n13_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n13_B n12_B n12_L (by decide +kernel)
def n13_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
  · exact n13_s3
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def n13_QM : List Nat := [1,4,16,0x100,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d4_0 : List (List Nat) := [[w104,w136,w163,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [1]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
def n13_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 :=
  levelStep_fast (nl := 1) (nx := n13_x4) (hintWords 8 21 [0x200024069364b000,0x51802]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)

def n15_T : Nat := 0x2aea2aea2aea2aea
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n12_B n12_L (by decide +kernel)
def n15_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n15_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0xacacacacacacacac
def n16_R : List Nat := [0,1,2]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,32,0x80]
def n16_QM : List Nat := [1,2,16,64]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 15 4 4 16 0x1111 0xffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d2_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l2_0 : LevelN true n16_T 2 n16_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 1) rfl rfl (by decide +kernel)
def n16_d2 : List (List Nat) := n16_d2_0
theorem n16_l2 : LevelN true n16_T 2 n16_d2 := n16_l2_0
def n16_x2 := toC16 n16_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len2 : 1 = n16_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 3 :=
  lowSearch n16_B n16_l2 (by decide +kernel)

def n18_T : Nat := 0xbf80bf80bf80bf8
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n18_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n18_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n18_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n18_B n16_B n16_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(1,[(2,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(3,0,1)]),(1,[(2,0,1)]),(0,[(0,1,2)]),(1,[(2,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x800]
def n18_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w104,w136,w174,w223],[w104,w136,w174,w185],[w37,w104,w174,w223],[w37,w104,w174,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xb2c]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 4 = n18_d3.length := by decide +kernel
def n18_d4_0 : List (List Nat) := [[w104,w174,w201,w221],[w37,w104,w136,w174,w221],[w37,w104,w174,w221],[w104,w125,w136,w174,w221],[w21,w104,w136,w174,w221],[w104,w136,w174,w221,w242],[w44,w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 4) (nx := n18_x3) (hintWords 16 16 [0x76076ba23010011,0x9811dc0]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 7 = n18_d4.length := by decide +kernel
def n18_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 7) (nx := n18_x4) (hintWords 32 12 [0x8c421044200062,0x340c5a80110842,0x2017840e]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0xaac0aac0aac0aac0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n16_B n16_L (by decide +kernel)
def n19_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n19_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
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

def n20_T : Nat := 0x8f808f808f808f8
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n12_B n12_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [8,16,32,64,0x80,0x800]
def n20_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n22_T : Nat := 0x8b808b808b808b8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n22_B n16_B n16_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n22_s0
  · exact n22_s1
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16,32,0x80,0x800]
def n22_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d3_0 : List (List Nat) := [[w95,w136,w174,w221],[w24,w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 2 = n22_d3.length := by decide +kernel
def n22_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 2) (nx := n22_x3) (hintWords 4 32 [0xd2]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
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

def n24_T : Nat := 0x2c2c2c2c2c2c2c2c
def n24_R : List Nat := [0,1,2]
def n24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [4,8,32]
def n24_QM : List Nat := [1,2,16,64,0x80]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 31 3 5 32 0x421 0x7fff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d1_0 : List (List Nat) := [[w136,w146],[w144,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l1_0 : LevelN true n24_T 1 n24_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 0) rfl rfl (by decide +kernel)
def n24_d1 : List (List Nat) := n24_d1_0
theorem n24_l1 : LevelN true n24_T 1 n24_d1 := n24_l1_0
def n24_x1 := toC16 n24_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len1 : 2 = n24_d1.length := by decide +kernel
def n24_d2_0 : List (List Nat) := [[w136,w162,w174],[w60,w136,w174],[w96,w136,w174],[w78,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l2_0 : LevelN true n24_T 2 n24_d2_0 :=
  levelStep_fast (nl := 2) (nx := n24_x1) (hintWords 2 64 [2]) n24_cfg n24_l1 n24_len1 rfl (by decide +kernel)
def n24_d2 : List (List Nat) := n24_d2_0
theorem n24_l2 : LevelN true n24_T 2 n24_d2 := n24_l2_0
def n24_x2 := toC16 n24_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len2 : 4 = n24_d2.length := by decide +kernel
def n24_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 4) (nx := n24_x2) (hintWords 4 32 [0xe4]) n24_cfg n24_l2 n24_len2 rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n26_T : Nat := 0xefa0efa0efa0efa
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n26_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n26_B n10_B n10_L (by decide +kernel)
def n26_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n26_s0
  · exact n26_s1
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n26_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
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

def n27_T : Nat := 0x1ac01ac01ac01ac0
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s2 : SliceProp true n27_R n27_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n27_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s3 : SliceProp true n27_R n27_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s4 : SliceProp true n27_R n27_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n27_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s5 : SliceProp true n27_R n27_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n27_B n3_B n3_L (by decide +kernel)
def n27_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n27_s0
  · exact n27_s1
  · exact n27_s2
  · exact n27_s3
  · exact n27_s4
  · exact n27_s5
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[]),(1,[]),(5,[]),(0,[]),(3,[]),(3,[(0,0,2)]),(2,[(0,0,1)]),(0,[(0,0,1)]),(4,[(0,1,2),(1,0,3)]),(5,[(0,1,2),(1,0,3)]),(1,[(0,0,2)]),(5,[(0,1,2)]),(0,[(0,0,2),(0,0,1)]),(2,[(0,0,2),(0,0,1)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(0,[(0,0,2)]),(2,[(0,0,1),(0,0,2)]),(5,[(3,1,2)]),(3,[(3,0,2)]),(2,[]),(2,[(0,0,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[0,2]],[6,7,9,11,12],[0,1,2,3,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [64,0x80,0x200,0x800,0x1000]
def n27_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 24 24 2047 5 11 2048 0x100200400801 0x7fffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d2_0 : List (List Nat) := [[w148,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l2_0 : LevelN true n27_T 2 n27_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n27_cfg (LevelN_nil true n27_T 1) rfl rfl (by decide +kernel)
def n27_d2 : List (List Nat) := n27_d2_0
theorem n27_l2 : LevelN true n27_T 2 n27_d2 := n27_l2_0
def n27_x2 := toC16 n27_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len2 : 1 = n27_d2.length := by decide +kernel
def n27_d3_0 : List (List Nat) := [[w148,w174,w221],[w97,w123,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 :=
  levelStep_fast (nl := 1) (nx := n27_x2) (hintWords 32 12 [0x1cec3dca5616a]) n27_cfg n27_l2 n27_len2 rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
def n27_x3 := toC16 n27_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len3 : 2 = n27_d3.length := by decide +kernel
def n27_d4_0 : List (List Nat) := [[w97,w123,w174,w221],[w61,w97,w174,w221],[w97,w136,w163,w174],[w61,w83,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 2) (nx := n27_x3) (hintWords 32 12 [0xcb400385894e109,0x948000c4073c000,0xa80800641390060,0x2310d681]) n27_cfg n27_l3 n27_len3 rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 4 = n27_d4.length := by decide +kernel
def n27_d5_0 : List (List Nat) := [[w97,w136,w174,w221],[w61,w104,w174,w221],[w104,w136,w163,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l5_0 : LevelN true n27_T 5 n27_d5_0 :=
  levelStep_fast (nl := 4) (nx := n27_x4) (hintWords 32 12 [0x190a0014a5394e5,0x21084264e006104,0x118468c4c02101a,0xa53301084235286,0x248651944210b71,0x10bc2b9ac6b109a,0x1104210844]) n27_cfg n27_l4 n27_len4 rfl (by decide +kernel)
def n27_d5 : List (List Nat) := n27_d5_0
theorem n27_l5 : LevelN true n27_T 5 n27_d5 := n27_l5_0
def n27_x5 := toC16 n27_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len5 : 3 = n27_d5.length := by decide +kernel
def n27_d6_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l6_0 : LevelN true n27_T 6 n27_d6_0 :=
  levelStep_fast (nl := 3) (nx := n27_x5) (hintWords 32 12 [0x213051884519865,0x31096c9842ddb83,0x1105a]) n27_cfg n27_l5 n27_len5 rfl (by decide +kernel)
def n27_d6 : List (List Nat) := n27_d6_0
theorem n27_l6 : LevelN true n27_T 6 n27_d6 := n27_l6_0
def n27_x6 := toC16 n27_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len6 : 1 = n27_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 7 :=
  lowSearch n27_B n27_l6 (by decide +kernel)

def n28_T : Nat := 0x6a6a6a6a6a6a6a6a
def n28_R : List Nat := [0,1,2]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,32,64]
def n28_QM : List Nat := [1,4,16,0x80]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 15 4 4 16 0x1111 0xffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d1_0 : List (List Nat) := [[w104,w123]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l1_0 : LevelN true n28_T 1 n28_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 0) rfl rfl (by decide +kernel)
def n28_d1 : List (List Nat) := n28_d1_0
theorem n28_l1 : LevelN true n28_T 1 n28_d1 := n28_l1_0
def n28_x1 := toC16 n28_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len1 : 1 = n28_d1.length := by decide +kernel
def n28_d2_0 : List (List Nat) := [[w104,w123,w136],[w104,w123],[w37,w104,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2_0 : LevelN true n28_T 2 n28_d2_0 :=
  levelStep_fast (nl := 1) (nx := n28_x1) (hintWords 2 64 [0]) n28_cfg n28_l1 n28_len1 rfl (by decide +kernel)
def n28_d2 : List (List Nat) := n28_d2_0
theorem n28_l2 : LevelN true n28_T 2 n28_d2 := n28_l2_0
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 3 = n28_d2.length := by decide +kernel
def n28_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 3) (nx := n28_x2) (hintWords 8 21 [0x5458]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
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

def n29_T : Nat := 0x1e1e1e1e1e1e1e1e
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,4,8,16]
def n29_QM : List Nat := [1,32,64,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 4 4 16 0x1111 0xffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w162,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w104,w162,w174],[w162,w174],[w60,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 3 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w104,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 3) (nx := n29_x2) (hintWords 8 21 [0x5458]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0x1aea1aea1aea1aea
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n30_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n30_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n30_B n3_B n3_L (by decide +kernel)
def n30_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n30_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x18209092649120c2,0x124c208]) n30_cfg (LevelN_nil true n30_T 4) rfl rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 1 = n30_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 :=
  lowSearch n30_B n30_l5 (by decide +kernel)

def n32_T : Nat := 0x2ce02ce02ce02ce0
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n32_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n32_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n24_B n24_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n32_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d3_0 : List (List Nat) := [[w104,w123,w125,w174],[w104,w136,w143,w174],[w61,w104,w125,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x175]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 3 = n32_d3.length := by decide +kernel
def n32_d4_0 : List (List Nat) := [[w104,w123,w136,w174,w221],[w61,w104,w136,w174,w221],[w104,w125,w136,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 3) (nx := n32_x3) (hintWords 16 16 [0x5755575a91238432,0xa81157]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 3 = n32_d4.length := by decide +kernel
def n32_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 :=
  levelStep_fast (nl := 3) (nx := n32_x4) (hintWords 16 16 [0x1111220032232222,0x1011111a19008]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)

def n33_T : Nat := 0xaf80af80af80af8
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n33_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n33_B n12_B n12_L (by decide +kernel)
def n33_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n33_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x3ec03ec03ec03ec
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n34_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n34_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n34_B n24_B n24_L (by decide +kernel)
def n34_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n34_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d3_0 : List (List Nat) := [[w104,w174,w199,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
def n34_d4_0 : List (List Nat) := [[w104,w136,w163,w174,w221],[w104,w136,w174,w221,w242],[w24,w104,w136,w174,w221],[w44,w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 :=
  levelStep_fast (nl := 1) (nx := n34_x3) (hintWords 8 21 [0xa09042cc1]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len4 : 4 = n34_d4.length := by decide +kernel
def n34_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 4) (nx := n34_x4) (hintWords 16 16 [0x100100000000100,0x9876222222222200]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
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

def n36_T : Nat := 0xac00ac00ac00ac0
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n36_B n24_B n24_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [64,0x80,0x200,0x800]
def n36_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4_0 : LevelN true n36_T 4 n36_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8d1000]) n36_cfg (LevelN_nil true n36_T 3) rfl rfl (by decide +kernel)
def n36_d4 : List (List Nat) := n36_d4_0
theorem n36_l4 : LevelN true n36_T 4 n36_d4 := n36_l4_0
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 1 = n36_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 5 :=
  lowSearch n36_B n36_l4 (by decide +kernel)

def n38_T : Nat := 0x2ee02ee02ee02ee
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n38_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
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

def n39_T : Nat := 0x2eefaaa02eefaaa
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n39_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n39_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n39_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xf0f0f0f,4,[0,1,4,3],false) :=
  mkSlice (w := 0) n39_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n39_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s5 : SliceProp true n39_R n39_T (0xff00ff00,4,[0,2,1,4],false) :=
  mkSlice (w := 8) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s6 : SliceProp true n39_R n39_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
  · exact n39_s5
  · exact n39_s6
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(6,[]),(3,[]),(5,[]),(0,[]),(2,[]),(4,[(0,1,3)]),(3,[(0,1,2)]),(4,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1,3]],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,25],[0,2,4,6,8,10,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def n39_QM : List Nat := [1,4,16,64,0x100,0x400,0x10000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 9 9 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d2_0 : List (List Nat) := [[w104,w198,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 1) rfl rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 1 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w104,w198,w221,w251],[w104,w130,w163,w207]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 1) (nx := n39_x2) (hintWords 16 16 [0x99]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 2 = n39_d3.length := by decide +kernel
def n39_d4_0 : List (List Nat) := [[w104,w130,w163,w221,w251],[w104,w130,w174,w207,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 :=
  levelStep_fast (nl := 2) (nx := n39_x3) (hintWords 16 16 [0xaa9]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 2 = n39_d4.length := by decide +kernel
def n39_d5_0 : List (List Nat) := [[w104,w130,w174,w221,w251],[w104,w136,w174,w207,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 2) (nx := n39_x4) (hintWords 16 16 [0xca1a7769100000]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 2 = n39_d5.length := by decide +kernel
def n39_d6_0 : List (List Nat) := [[w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 :=
  levelStep_fast (nl := 2) (nx := n39_x5) (hintWords 16 16 [0x4114433424420440,0xb255019050302050,0x313a82128823]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)

def n40_T : Nat := 0x3eee3eee3eee3eee
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n40_B n10_B n10_L (by decide +kernel)
def n40_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n40_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0xeac8eac8eac8eac8
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
def n41_Z : List SliceD := []
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by simp [n41_Z]
def n41_C : List (Nat × List (Nat × Nat × Nat)) := []
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n41_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n41_cfg (LevelN_nil true n41_T 2) rfl rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 1 = n41_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 4 :=
  lowSearch n41_B n41_l3 (by decide +kernel)

def n42_T : Nat := 0xab80ab80ab80ab8
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n42_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n42_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n42_B n16_B n16_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,2,1],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(0,[(1,0,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,16,32,0x80,0x200,0x800]
def n42_QM : List Nat := [1,2,4,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d3_0 : List (List Nat) := [[w99,w174,w221,w238],[w24,w104,w174,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 2) rfl rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 2 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w104,w174,w221,w238],[w104,w136,w174,w221,w242],[w24,w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 2) (nx := n42_x3) (hintWords 8 21 [0x5428718]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 3 = n42_d4.length := by decide +kernel
def n42_d5_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 3) (nx := n42_x4) (hintWords 8 21 [0x2510492048249249,0xd40]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n45_T : Nat := 0xefe0efe0efe0efe
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n45_B n12_B n12_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n45_s0
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n45_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 4 :=
  lowSearch n45_B n45_l3 (by decide +kernel)

def n48_T : Nat := 0xeaffc800eaffc8
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n48_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xa0a0a0a,4,[1,3,4],false) :=
  mkSlice (w := 1) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n48_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n48_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n48_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n48_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n48_B n41_B n41_L (by decide +kernel)
def n48_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false),(0xa0a0a0a,4,[1,3,4],false),(0x3030303,4,[0,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[]),(3,[]),(1,[]),(4,[]),(5,[]),(4,[(2,0,2)]),(5,[(2,1,2)]),(5,[(1,0,2)]),(4,[(1,1,2)]),(2,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23],[0,1,2,4,5,16,18,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def n48_QM : List Nat := [1,2,4,16,32,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 11 11 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w19,w136,w174,w221,w251],[w104,w174,w221,w238,w251],[w104,w136,w174,w221,w251,w270],[w27,w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x1111981111761000,0x2122]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 4 = n48_d5.length := by decide +kernel
def n48_d6_0 : List (List Nat) := [[w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6_0 : LevelN true n48_T 6 n48_d6_0 :=
  levelStep_fast (nl := 4) (nx := n48_x5) (hintWords 16 16 [0x1b03304405403020,0x2aac212542443030,0xd144441445412a2a,0xe1]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_d6 : List (List Nat) := n48_d6_0
theorem n48_l6 : LevelN true n48_T 6 n48_d6 := n48_l6_0
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 1 = n48_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 7 :=
  lowSearch n48_B n48_l6 (by decide +kernel)

def n49_T : Nat := 0x1aa01aa01aa01aa
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n49_B n3_B n3_L (by decide +kernel)
def n49_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,8,32,0x80,0x100]
def n49_QM : List Nat := [1,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4600000440]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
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

def n51_T : Nat := 0x3fe03fe03fe03fe
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n51_B n10_B n10_L (by decide +kernel)
def n51_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n51_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4_0 : LevelN true n51_T 4 n51_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_d4 : List (List Nat) := n51_d4_0
theorem n51_l4 : LevelN true n51_T 4 n51_d4 := n51_l4_0
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 5 :=
  lowSearch n51_B n51_l4 (by decide +kernel)

def n53_T : Nat := 0x3ee03ee03ee03ee
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n53_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n10_B n10_L (by decide +kernel)
def n53_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n53_s0
  · exact n53_s1
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n53_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w104,w136,w174,w221]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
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

def n54_T : Nat := 0x3eefeee03eefeee
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n54_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xf0f0f0f,5,[0,1,3,4],false) :=
  mkSlice (w := 0) n54_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n54_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n54_B n53_B n53_L (by decide +kernel)
def n54_Z : List SliceD := [(0x33333333,6,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(3,[]),(4,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n54_QM : List Nat := [1,16,0x100,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 5 5 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d6_0 : List (List Nat) := [[w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x206491b6c8052492,0x20b0413248db648,0x1b6db]) n54_cfg (LevelN_nil true n54_T 5) rfl rfl (by decide +kernel)
def n54_d6 : List (List Nat) := n54_d6_0
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := n54_l6_0
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 1 = n54_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 7 :=
  lowSearch n54_B n54_l6 (by decide +kernel)

def n57_T : Nat := 0xbf8f8000bf8f8
def n57_R : List Nat := [0,1,2,3,4]
def n57_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x55555555,5,[2,1,3,4],false) :=
  mkSlice (w := 0) n57_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n57_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n57_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s3 : SliceProp true n57_R n57_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n57_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s4 : SliceProp true n57_R n57_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n57_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s5 : SliceProp true n57_R n57_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n57_B n18_B n18_L (by decide +kernel)
def n57_Z : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,6,[0,1,2,4],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
  · exact n57_s3
  · exact n57_s4
  · exact n57_s5
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(4,[]),(2,[]),(5,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[3,4,5,6,7,11,12,13,14,15,16,17,19],[0,1,2,8,9,10,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000]
def n57_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 6 6 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d6_0 : List (List Nat) := [[w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l6_0 : LevelN true n57_T 6 n57_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x3249249289249011,0x36db6d88208206d8,0xb6db5b]) n57_cfg (LevelN_nil true n57_T 5) rfl rfl (by decide +kernel)
def n57_d6 : List (List Nat) := n57_d6_0
theorem n57_l6 : LevelN true n57_T 6 n57_d6 := n57_l6_0
def n57_x6 := toC16 n57_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len6 : 1 = n57_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 7 :=
  lowSearch n57_B n57_l6 (by decide +kernel)

def n74_T : Nat := 0x3eefaaa03eefaaa
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,8,12),(3,4,12),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n74_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n74_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0xcccccccc,5,[0,2,4,3],false) :=
  mkSlice (w := 2) n74_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xf0f0f0f,6,[0,4,1,3],false) :=
  mkSlice (w := 0) n74_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s4 : SliceProp true n74_R n74_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n74_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s5 : SliceProp true n74_R n74_T (0xff00ff00,5,[0,2,1,4],false) :=
  mkSlice (w := 8) n74_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s6 : SliceProp true n74_R n74_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n74_B n53_B n53_L (by decide +kernel)
def n74_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f,6,[0,4,1,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
  · exact n74_s4
  · exact n74_s5
  · exact n74_s6
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(2,[]),(4,[]),(6,[]),(1,[]),(3,[]),(0,[]),(0,[(3,0,3)]),(0,[(3,1,2)]),(0,[(0,2,3)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[],[1,3,5,7,9,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,2,4,6,8,10,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n74_QM : List Nat := [1,4,16,64,0x100,0x400,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 10 10 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d7_0 : List (List Nat) := [[w104,w136,w174,w221,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_0 : LevelN true n74_T 7 n74_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x6336600652254114,0x5571334410041214,0x30923358200]) n74_cfg (LevelN_nil true n74_T 6) rfl rfl (by decide +kernel)
def n74_d7 : List (List Nat) := n74_d7_0
theorem n74_l7 : LevelN true n74_T 7 n74_d7 := n74_l7_0
def n74_x7 := toC16 n74_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len7 : 1 = n74_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 8 :=
  lowSearch n74_B n74_l7 (by decide +kernel)

def n106_T : Nat := 0x501fef0eeaaee00
def n106_R : List Nat := [0,1,2,3,4,5]
def n106_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,32,36),(3,1,9),(4,1,17),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_B : baseOK n106_T n106_R n106_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s0 : SliceProp true n106_R n106_T (0x2222222222222222,5,[3,2,4,5],false) :=
  mkSlice (w := 1) n106_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s1 : SliceProp true n106_R n106_T (0xcccccccccccccccc,7,[3,0,2,5,4],false) :=
  mkSlice (w := 2) n106_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s2 : SliceProp true n106_R n106_T (0xf0f0f0f0f0f0f0f0,7,[0,3,1,5,4],false) :=
  mkSlice (w := 4) n106_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s3 : SliceProp true n106_R n106_T (0xff00ff00ff00ff00,7,[1,0,2,5,4],false) :=
  mkSlice (w := 8) n106_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s4 : SliceProp true n106_R n106_T (0xffff0000ffff0000,7,[3,1,0,2,5],false) :=
  mkSlice (w := 16) n106_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s5 : SliceProp true n106_R n106_T (0xf0f0f0f,4,[0,3,1,4],false) :=
  mkSlice (w := 0) n106_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s6 : SliceProp true n106_R n106_T (0x11001100110011,4,[5,2,4],false) :=
  mkSlice (w := 0) n106_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s7 : SliceProp true n106_R n106_T (0x4444444444444444,4,[3,2,5,4],false) :=
  mkSlice (w := 2) n106_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s8 : SliceProp true n106_R n106_T (0x8888888888888888,5,[3,2,4,5],false) :=
  mkSlice (w := 3) n106_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s9 : SliceProp true n106_R n106_T (0x505050505050505,4,[3,4,5,1],false) :=
  mkSlice (w := 0) n106_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s10 : SliceProp true n106_R n106_T (0x202020202020202,3,[3,4,5],false) :=
  mkSlice (w := 1) n106_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s11 : SliceProp true n106_R n106_T (0x5050505050505050,4,[1,3,5,4],false) :=
  mkSlice (w := 4) n106_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s12 : SliceProp true n106_R n106_T (0x2020202020202020,4,[3,4,5],false) :=
  mkSlice (w := 5) n106_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s13 : SliceProp true n106_R n106_T (0x55005500550055,5,[5,2,1,4],false) :=
  mkSlice (w := 0) n106_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s14 : SliceProp true n106_R n106_T (0x22002200220022,4,[2,4,5],false) :=
  mkSlice (w := 1) n106_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s15 : SliceProp true n106_R n106_T (0x5500550055005500,6,[1,5,2,4],false) :=
  mkSlice (w := 8) n106_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s16 : SliceProp true n106_R n106_T (0x5555000055550000,5,[3,1,5,2],false) :=
  mkSlice (w := 16) n106_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s17 : SliceProp true n106_R n106_T (0x5555555500000000,6,[3,1,2,4],false) :=
  mkSlice (w := 32) n106_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s18 : SliceProp true n106_R n106_T (0x303030303030303,6,[3,4,0,5],false) :=
  mkSlice (w := 0) n106_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s19 : SliceProp true n106_R n106_T (0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false) :=
  mkSlice (w := 2) n106_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s20 : SliceProp true n106_R n106_T (0x3030303030303030,5,[0,3,5,4],false) :=
  mkSlice (w := 4) n106_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s21 : SliceProp true n106_R n106_T (0xc0c0c0c0c0c0c0c0,5,[3,0,5,4],false) :=
  mkSlice (w := 6) n106_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s22 : SliceProp true n106_R n106_T (0xcc33cc33cc33cc33,8,[1,0,2,5,4],false) :=
  mkEqSlice (src := 1) (dst := 3) n106_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s23 : SliceProp true n106_R n106_T (0xcc00cc00cc00cc,5,[0,2,5,4],false) :=
  mkSlice (w := 2) n106_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s24 : SliceProp true n106_R n106_T (0x3300330033003300,6,[0,2,5,4],false) :=
  mkSlice (w := 8) n106_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s25 : SliceProp true n106_R n106_T (0x33000000330000,4,[0,2,5],false) :=
  mkSlice (w := 16) n106_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s26 : SliceProp true n106_R n106_T (0xcccc0000cccc0000,4,[3,0,2,5],false) :=
  mkSlice (w := 18) n106_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s27 : SliceProp true n106_R n106_T (0x3333333300000000,6,[3,2,0,4],false) :=
  mkSlice (w := 32) n106_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s28 : SliceProp true n106_R n106_T (0xcccccccc00000000,4,[3,2,0,4],false) :=
  mkSlice (w := 34) n106_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s29 : SliceProp true n106_R n106_T (0xf000f000f000f,5,[4,0,1,5],false) :=
  mkSlice (w := 0) n106_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s30 : SliceProp true n106_R n106_T (0x30003000300030,4,[0,5,4],false) :=
  mkSlice (w := 4) n106_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s31 : SliceProp true n106_R n106_T (0xf000f000f000f00,5,[1,0,4,5],false) :=
  mkSlice (w := 8) n106_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s32 : SliceProp true n106_R n106_T (0xf000f000f000f000,4,[0,1,5,4],false) :=
  mkSlice (w := 12) n106_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s33 : SliceProp true n106_R n106_T (0xf0f00000f0f0000,6,[3,1,0,5],false) :=
  mkSlice (w := 16) n106_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s34 : SliceProp true n106_R n106_T (0xf0f0f0f0,4,[0,3,1,4],false) :=
  mkSlice (w := 4) n106_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s35 : SliceProp true n106_R n106_T (0xf0f0f0f00000000,6,[3,1,4,0],false) :=
  mkSlice (w := 32) n106_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s36 : SliceProp true n106_R n106_T (0xff000000ff0000,5,[0,1,2,5],false) :=
  mkSlice (w := 16) n106_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s37 : SliceProp true n106_R n106_T (0xff000000ff000000,5,[1,0,2,5],false) :=
  mkSlice (w := 24) n106_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s38 : SliceProp true n106_R n106_T (0xff00ff00000000,5,[2,0,1,4],false) :=
  mkSlice (w := 32) n106_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_s39 : SliceProp true n106_R n106_T (0xff00ff0000000000,5,[1,0,2,4],false) :=
  mkSlice (w := 40) n106_B n51_B n51_L (by decide +kernel)
def n106_Z : List SliceD := [(0x2222222222222222,5,[3,2,4,5],false),(0xcccccccccccccccc,7,[3,0,2,5,4],false),(0xf0f0f0f0f0f0f0f0,7,[0,3,1,5,4],false),(0xff00ff00ff00ff00,7,[1,0,2,5,4],false),(0xffff0000ffff0000,7,[3,1,0,2,5],false),(0xf0f0f0f,4,[0,3,1,4],false),(0x11001100110011,4,[5,2,4],false),(0x4444444444444444,4,[3,2,5,4],false),(0x8888888888888888,5,[3,2,4,5],false),(0x505050505050505,4,[3,4,5,1],false),(0x202020202020202,3,[3,4,5],false),(0x5050505050505050,4,[1,3,5,4],false),(0x2020202020202020,4,[3,4,5],false),(0x55005500550055,5,[5,2,1,4],false),(0x22002200220022,4,[2,4,5],false),(0x5500550055005500,6,[1,5,2,4],false),(0x5555000055550000,5,[3,1,5,2],false),(0x5555555500000000,6,[3,1,2,4],false),(0x303030303030303,6,[3,4,0,5],false),(0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false),(0x3030303030303030,5,[0,3,5,4],false),(0xc0c0c0c0c0c0c0c0,5,[3,0,5,4],false),(0xcc33cc33cc33cc33,8,[1,0,2,5,4],false),(0xcc00cc00cc00cc,5,[0,2,5,4],false),(0x3300330033003300,6,[0,2,5,4],false),(0x33000000330000,4,[0,2,5],false),(0xcccc0000cccc0000,4,[3,0,2,5],false),(0x3333333300000000,6,[3,2,0,4],false),(0xcccccccc00000000,4,[3,2,0,4],false),(0xf000f000f000f,5,[4,0,1,5],false),(0x30003000300030,4,[0,5,4],false),(0xf000f000f000f00,5,[1,0,4,5],false),(0xf000f000f000f000,4,[0,1,5,4],false),(0xf0f00000f0f0000,6,[3,1,0,5],false),(0xf0f0f0f0,4,[0,3,1,4],false),(0xf0f0f0f00000000,6,[3,1,4,0],false),(0xff000000ff0000,5,[0,1,2,5],false),(0xff000000ff000000,5,[1,0,2,5],false),(0xff00ff00000000,5,[2,0,1,4],false),(0xff00ff0000000000,5,[1,0,2,4],false)]
theorem n106_Z_ok : ∀ s ∈ n106_Z, SliceProp true n106_R n106_T s := by
  simp only [n106_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n106_s0
  · exact n106_s1
  · exact n106_s2
  · exact n106_s3
  · exact n106_s4
  · exact n106_s5
  · exact n106_s6
  · exact n106_s7
  · exact n106_s8
  · exact n106_s9
  · exact n106_s10
  · exact n106_s11
  · exact n106_s12
  · exact n106_s13
  · exact n106_s14
  · exact n106_s15
  · exact n106_s16
  · exact n106_s17
  · exact n106_s18
  · exact n106_s19
  · exact n106_s20
  · exact n106_s21
  · exact n106_s22
  · exact n106_s23
  · exact n106_s24
  · exact n106_s25
  · exact n106_s26
  · exact n106_s27
  · exact n106_s28
  · exact n106_s29
  · exact n106_s30
  · exact n106_s31
  · exact n106_s32
  · exact n106_s33
  · exact n106_s34
  · exact n106_s35
  · exact n106_s36
  · exact n106_s37
  · exact n106_s38
  · exact n106_s39
def n106_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(5,[]),(13,[]),(9,[]),(32,[]),(10,[]),(26,[]),(28,[]),(11,[]),(29,[]),(39,[]),(23,[]),(17,[]),(0,[]),(27,[]),(37,[]),(4,[]),(31,[]),(20,[]),(1,[]),(4,[(1,1,2)]),(37,[(1,0,1)]),(21,[(3,1,3)]),(12,[]),(21,[]),(15,[]),(6,[]),(3,[(1,0,1)]),(33,[(1,1,2)]),(3,[(2,0,1)]),(4,[(2,1,2)]),(25,[]),(33,[(2,1,2)]),(2,[]),(33,[]),(3,[]),(16,[]),(36,[]),(24,[]),(4,[(0,3,4)]),(38,[]),(4,[(3,3,4)]),(34,[]),(8,[]),(4,[(0,1,2)]),(30,[]),(18,[]),(23,[(0,0,3)]),(31,[(1,0,1)]),(13,[(3,2,3)]),(37,[(2,0,1)]),(14,[]),(27,[(0,0,2)]),(36,[(3,0,1)]),(20,[(0,0,1)]),(38,[(3,1,2)]),(21,[(0,1,3)]),(27,[(0,2,3)]),(1,[(0,1,4)]),(29,[(0,0,1)]),(38,[(0,1,3)]),(17,[(0,0,1)]),(23,[(3,0,3)]),(38,[(3,1,3)]),(29,[(2,0,1)]),(13,[(0,0,1)]),(36,[(0,2,3)]),(36,[(3,2,3)]),(8,[(0,1,3)]),(4,[(1,1,2),(0,3,4)]),(37,[(0,2,3)]),(0,[(3,1,3)]),(27,[(3,2,3)]),(19,[]),(29,[(1,1,2)]),(29,[(2,0,2)]),(11,[(0,0,1)]),(13,[(3,1,2)]),(36,[(2,1,2)]),(38,[(3,0,2)]),(36,[(1,0,1)]),(38,[(1,1,2)]),(13,[(0,2,3)]),(29,[(0,0,2)]),(38,[(0,2,3)]),(36,[(0,1,3)]),(13,[(0,0,2)]),(29,[(0,2,3)]),(22,[]),(1,[(0,2,3)]),(25,[(0,1,2)]),(29,[(0,0,3)]),(13,[(0,0,1),(0,0,3)]),(1,[(0,2,3),(0,3,4)]),(13,[(2,0,1)]),(23,[(3,1,2)]),(13,[(0,0,3)]),(1,[(0,3,4)]),(17,[(3,0,1)]),(27,[(3,0,2)]),(31,[(0,2,3)]),(37,[(3,2,3)]),(17,[(0,1,3)]),(4,[(0,3,4),(1,1,2)]),(6,[(0,0,1)]),(9,[(0,1,2)]),(6,[(0,0,1),(0,0,2)]),(4,[(3,3,4),(1,1,2)]),(6,[(0,0,2)]),(13,[(2,0,3)]),(31,[(3,2,3)]),(23,[(0,1,2)]),(14,[(0,0,2)]),(15,[(0,1,2)]),(16,[(0,2,3)]),(15,[(0,1,2),(0,1,3)]),(17,[(2,1,3)]),(15,[(2,1,2)]),(15,[(0,1,3)]),(27,[(2,2,3)]),(4,[(1,1,2),(1,2,3)]),(17,[(0,2,3)]),(33,[(1,1,2),(0,0,4)]),(17,[(0,0,1),(0,1,3)]),(33,[(1,1,2),(3,0,4)]),(16,[(2,2,3)]),(4,[(1,1,2),(3,3,4)]),(14,[(3,0,2)]),(17,[(0,1,2)]),(6,[(2,0,2)]),(17,[(2,1,2),(2,3,4)]),(17,[(2,1,2)]),(17,[(0,0,1),(2,1,2)]),(39,[(1,0,1)]),(27,[(3,1,2)]),(17,[(2,1,2),(0,0,1)]),(21,[(1,0,2)]),(6,[(2,0,1)]),(15,[(0,1,3),(1,0,4)]),(31,[(1,0,1),(0,2,3)]),(17,[(0,1,3),(0,0,1)]),(31,[(0,2,3),(1,0,1)]),(17,[(3,1,3),(0,0,1)]),(35,[(1,1,3),(0,0,4)]),(17,[(0,0,1),(1,2,4)]),(35,[(1,1,3),(3,0,4)]),(17,[(3,0,1),(1,2,4)]),(17,[(3,0,1),(2,1,2)]),(17,[(2,1,3),(3,0,1)]),(16,[(3,0,1)]),(4,[(3,3,4),(2,1,2)]),(17,[(3,1,3)]),(35,[(1,1,3)]),(32,[(1,0,1)]),(17,[(2,0,2)]),(17,[(1,2,3)]),(17,[(2,2,3)]),(17,[(3,2,3)]),(15,[(3,2,3)]),(21,[(1,1,2)]),(27,[(1,1,2)]),(21,[(2,0,2)]),(27,[(3,1,2),(1,1,2)]),(12,[(2,0,2)]),(17,[(2,1,2),(0,0,4)]),(17,[(2,1,2),(3,0,4)]),(27,[(1,1,2),(3,1,2)]),(27,[(1,0,1),(1,1,2)]),(17,[(1,0,2),(0,1,4)]),(17,[(1,0,2)]),(39,[(1,1,2),(1,0,1)]),(39,[(1,0,1),(1,1,2)]),(17,[(1,1,2)]),(27,[(1,0,1)]),(17,[(2,0,2),(2,1,4)]),(27,[(2,0,1)]),(15,[(0,1,3),(0,1,2)]),(15,[(0,1,3),(2,0,4)]),(15,[(2,1,3)]),(29,[(3,1,2)]),(0,[(2,0,2)]),(20,[(2,1,3)]),(27,[(2,0,3)]),(4,[(2,1,2),(1,2,3)]),(31,[(2,0,1)]),(39,[(2,0,1)]),(27,[(1,1,3)]),(27,[(3,1,3)]),(4,[(2,1,2),(0,3,4)]),(4,[(0,3,4),(2,1,2)]),(35,[(2,1,3)]),(27,[(0,1,3)]),(35,[]),(4,[(1,2,3)]),(3,[(1,1,2)]),(37,[(1,1,2)]),(8,[(2,1,2)]),(15,[(0,2,3)]),(15,[(0,1,2),(1,0,4)]),(33,[(0,2,3)]),(2,[(3,3,4)]),(4,[(1,2,3),(0,4,5)]),(4,[(2,2,3)]),(24,[(0,1,2)]),(33,[(1,0,2)]),(13,[(0,0,3),(0,0,1)]),(24,[(0,1,2),(0,2,3)]),(31,[(2,2,3)]),(8,[(3,1,3)]),(12,[(2,0,1)]),(24,[(0,2,3)]),(20,[(2,0,1)]),(33,[(2,0,2)]),(29,[(2,0,3)]),(4,[(3,2,3)]),(13,[(1,1,2)]),(4,[(3,2,4)]),(4,[(0,2,4)]),(33,[(1,2,3)]),(18,[(0,2,3)]),(4,[(1,2,4)]),(4,[(2,2,4)]),(18,[(0,1,3)]),(4,[(2,1,3)]),(38,[(3,2,3)]),(17,[(1,0,1)]),(24,[(3,1,2)]),(7,[(0,1,2)]),(27,[(1,0,3)]),(17,[(3,1,3),(1,0,4)]),(33,[(3,0,1)]),(20,[(1,1,3)]),(0,[(1,0,2)]),(33,[(0,0,1)]),(4,[(0,1,4)]),(25,[(3,1,2)]),(33,[(1,1,3)]),(4,[(2,1,4)]),(0,[(1,0,1)]),(37,[(0,2,3),(1,1,4)]),(8,[(1,0,1)]),(39,[(1,1,2)]),(17,[(1,1,2),(1,0,2)]),(27,[(1,1,2),(1,0,1)]),(8,[(0,1,3),(1,0,4)]),(39,[(1,1,2),(1,0,4)]),(27,[(0,0,2),(1,1,4)]),(17,[(3,0,3)]),(27,[(1,2,3)]),(33,[(3,2,3)]),(17,[(1,1,3)]),(33,[(3,1,3)]),(24,[(0,2,3),(0,1,2)]),(17,[(1,0,3)]),(17,[(1,0,3),(3,1,4)]),(4,[(1,3,4)]),(35,[(3,0,2)]),(17,[(0,0,3)]),(37,[(1,0,3)]),(39,[(1,0,3)])]
def n106_t : Tabs := (n106_C.map (mkCut true n106_Z),[],[[]],[9,10,11,13,14,15,17,19,21,23,25,26,27,29,30,31,36,37,38,39,41,42,43,44,45,46,47,48,56,58],[0,1,2,3,4,5,6,7,8,12,16,18,20,22,24,28,32,33,34,35,40,49,50,51,52,53,54,55,57,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_tp : TabsP true n106_R n106_T n106_t :=
  mkTabsP (cutsGood n106_Z_ok (by decide +kernel)) (by decide +kernel)
def n106_PM : List Nat := [0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x100000000000000,0x400000000000000]
def n106_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x10000000,0x100000000,0x200000000,0x400000000,0x800000000,0x10000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n106_C16 := toC16 n106_t.cuts
def n106_K16 := toC16 (n106_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_cfg : DagCfg true n106_R n106_T n106_E n106_t 260 260 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n106_PM n106_QM n106_C16 n106_K16 := mkDagCfg n106_B n106_tp (by decide +kernel)
def n106_d5_0 : List (List Nat) := [[w86,w151,w156,w174,w243,w271],[w86,w151,w156,w165,w271],[w55,w86,w151,w174,w251,w271],[w43,w104,w151,w174,w251,w271],[w40,w104,w151,w174,w251,w271],[w104,w151,w174,w183,w243,w251],[w41,w104,w203,w251,w271],[w58,w104,w162,w165,w221,w243],[w58,w104,w151,w162,w165,w243],[w104,w151,w156,w165,w243],[w162,w196,w203,w251,w271],[w42,w151,w196,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l5_0 : LevelN true n106_T 5 n106_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x498481470505057a,0x7a057a4988498805,0x8d7a7b7a5a7b8b7a,0x54949497a7a7a7a,0x4990497a4a494949,0x4a494949907a057a,0x877a4947]) n106_cfg (LevelN_nil true n106_T 4) rfl rfl (by decide +kernel)
def n106_d5_1 : List (List Nat) := [[w42,w104,w203,w251,w271],[w104,w151,w155,w165,w243,w251],[w42,w104,w179,w251,w271],[w22,w42,w196,w251,w271],[w9,w22,w104,w165,w243,w251],[w39,w42,w196,w251,w271],[w17,w42,w196,w251,w271],[w154,w162,w196,w251,w271],[w23,w104,w165,w221,w243,w251],[w108,w162,w165,w221,w243,w251],[w17,w196,w205,w251,w271],[w42,w196,w202,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l5_1 : LevelN true n106_T 5 n106_d5_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x4988497a05494949,0x4949077b7a7a057a,0x937c49497c7c057c,0x4aa47a49a3494a94,0xa8494aa57c054949,0x5494a5c5ca87a49,0x494949f57c057c49,0x7a7a49474a]) n106_cfg (LevelN_nil true n106_T 4) rfl rfl (by decide +kernel)
def n106_d5_2 : List (List Nat) := [[w25,w42,w196,w251,w271],[w196,w203,w205,w251,w271],[w104,w113,w203,w251,w271],[w18,w30,w104,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l5_2 : LevelN true n106_T 5 n106_d5_2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0x57a49057c7c4949,0x7a7a498f497a494a,0x49f6497a057a4905,0xf67a]) n106_cfg (LevelN_nil true n106_T 4) rfl rfl (by decide +kernel)
def n106_d5 : List (List Nat) := (n106_d5_0 ++ (n106_d5_1 ++ n106_d5_2))
theorem n106_l5 : LevelN true n106_T 5 n106_d5 := (LevelN_append n106_l5_0 (LevelN_append n106_l5_1 n106_l5_2))
def n106_x5 := toC16 n106_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len5 : 28 = n106_d5.length := by decide +kernel
def n106_d6_0 : List (List Nat) := [[w86,w136,w151,w165,w251,w271],[w104,w136,w151,w165,w243,w251],[w22,w104,w136,w165,w243,w251],[w104,w136,w156,w165,w221,w243],[w9,w104,w136,w165,w221,w243,w251],[w86,w151,w156,w174,w251,w271],[w86,w151,w156,w174,w271],[w86,w151,w159,w174,w251,w271],[w86,w151,w162,w165,w251,w271],[w86,w151,w162,w174,w243,w251,w271],[w22,w86,w162,w165,w251,w271],[w22,w86,w162,w174,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_0 : LevelN true n106_T 6 n106_d6_0 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x1008205028140a05,0xfc0a42028140a05,0xf48442218140a05,0x1707a422e16cb65a,0x174b45b2d96cb642,0x16cb65b2d96c8442,0x190c8070396cb65b,0x190c66232190c864,0x18cba6432118c464,0x1980e07321900864,0x19ccc660e1a4d239,0x70725d350e4721c,0x70380705190c81c,0x180c053a1180e72,0x18a41503018a406,0x680c060b018a006,0x5cf416030180a06,0x141a05031ec0d04,0x140a52030180a52,0x1481a05068140a05,0x14a416028cc0c06,0x580c05199486652,0x4140a063d8183406,0x1580a050b8580a16,0x582c33198546656,0x142e3d0301a0c1a,0x1040a05028140a05,0x140a05028140a70,0x140a3d028160a7a,0x4100c1a300f4f447,0x140a0502814e07a,0x140a05310140a05,0x18c4623e11c0a05,0xf81a]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_1 : List (List Nat) := [[w86,w156,w162,w174,w221,w243,w271],[w86,w156,w162,w165,w221,w271],[w55,w86,w162,w174,w221,w251,w271],[w104,w151,w174,w182,w251,w271],[w43,w104,w162,w174,w221,w251,w271],[w104,w151,w174,w183,w251,w271],[w40,w104,w162,w174,w221,w251,w271],[w104,w162,w174,w183,w221,w243,w251],[w41,w104,w151,w165,w251,w271],[w41,w104,w151,w174,w243,w251,w271],[w57,w104,w162,w174,w221,w251,w271],[w58,w104,w162,w165,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_1 : LevelN true n106_T 6 n106_d6_1 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x703406820182860,0x140a67028140605,0x140a05829c00a05,0x13092058311c0a05,0x54921802930347a,0x60924c260009849,0x160e8283924984c,0x150849249240a49,0x124928524860984c,0x1309249001309249,0x130990824860304c,0x20e1003028010909,0x1289205248208b09,0x149218248609249,0x1280a87249241a49,0x1e8984c249261449,0x14f487849249887,0x859240000]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_2 : List (List Nat) := [[w49,w58,w104,w162,w221,w251,w271],[w58,w104,w162,w174,w221,w243,w271],[w59,w104,w162,w174,w221,w243,w251],[w104,w151,w162,w165,w221,w243,w251],[w104,w162,w174,w221,w251,w263,w271],[w49,w104,w151,w162,w251,w264,w271],[w104,w151,w162,w174,w243,w264,w271],[w104,w151,w162,w174,w251,w262,w271],[w57,w104,w151,w162,w174,w251,w271],[w58,w104,w151,w162,w165,w251,w271],[w49,w58,w104,w151,w162,w251,w271],[w58,w104,w151,w162,w174,w243,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_2 : LevelN true n106_T 6 n106_d6_2 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x114b8600342c0e07,0xc114733d1a8e70b,0x1800e894491cbc00,0x1e8001a361e8d81a,0x124606c000c00005,0x1d0a8903a161868,0x2181a]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_3 : List (List Nat) := [[w59,w104,w151,w162,w174,w243,w251],[w56,w104,w151,w174,w251,w271],[w104,w151,w156,w165,w251,w271],[w49,w104,w151,w156,w251,w271],[w104,w151,w156,w174,w243,w251,w271],[w104,w151,w156,w174,w243,w271],[w15,w104,w151,w156,w174,w271],[w55,w104,w151,w174,w251,w271],[w104,w162,w174,w203,w251,w271],[w151,w162,w165,w196,w251,w271],[w104,w162,w165,w203,w251,w271],[w39,w104,w162,w165,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_3 : LevelN true n106_T 6 n106_d6_3 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x180a0636068c006,0x18004c260190a06,0x230340603018f606,0x1680a053d8180c8c,0x414f405029ecf67a,0x1e8d07a3d1e8607a,0x60307b3d924927a,0x130987b3dc34f67a,0x1ec2e47239ecf618,0x2250a890b85c8e47,0x1ecf67b3d81c0e89,0x18f406001ee087b,0x1b10a6c028143e7b,0x180c00031b1186c,0x180c7b3dc34f67a,0x18a006030340a06,0x180c063d8180c06,0x1c2a07029ecf615,0x2380e003d81c984c,0x1c0e07038680f06,0x1240a90248149205,0x1249249851249249,0x104924948124f44a,0x129207a441251049,0x1249249871249449,0x1249249879249249,0x1492491e924f405,0x1e80a7a23924927a,0x1261c49029240a3d,0x1249249248152049,0x124f44a249249310,0x124f449209249290,0x124824920a40f488,0x1240a41249249205,0x178924928924f449,0xa27a]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_4 : List (List Nat) := [[w42,w104,w151,w165,w251,w271],[w104,w151,w162,w165,w243,w251],[w104,w151,w162,w174,w251,w263,w271],[w104,w151,w155,w174,w243,w251,w271],[w104,w162,w165,w179,w251,w271],[w22,w162,w165,w196,w251,w271],[w22,w42,w104,w165,w251,w271],[w22,w104,w162,w165,w243,w251],[w9,w22,w104,w174,w243,w251,w271],[w104,w156,w162,w165,w221,w243],[w104,w162,w174,w180,w221,w243,w271],[w104,w162,w174,w181,w221,w243,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_4 : LevelN true n106_T 6 n106_d6_4 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x1249249029249249,0x12430493d124924a,0x150e4924c3c9205,0x60924924c40924a,0x1707a7a2d1690e7a,0x1e8c4733d1707a3d,0x176227a3d430f47a,0x60307a3d434f46a,0x6cd88a0381cf47a,0x16220603800f600,0x1249205491249249,0x128924924c489249,0x1f0be49249f06049,0x1246049249249492,0x1262649249249271,0x124f805248149249,0x124c47c029f08e49,0x1262449181248249,0x1249205249249249,0x15264924c4c9205,0x1f07a73499f03049,0x188f86331a2d167c,0x1f0f87c31188c462,0x1f030183e1aa285d,0x1a628940001c0e7c,0x7072391c9a41866,0x22d161c0e19cce66,0x434d46a0e0700e0e,0x22c381c35174d46a,0x4114c008]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_5 : List (List Nat) := [[w42,w162,w196,w221,w251,w271],[w42,w196,w221,w251,w271],[w162,w196,w241,w251,w271],[w39,w42,w104,w165,w251,w271],[w17,w42,w104,w165,w251,w271],[w104,w154,w162,w165,w251,w271],[w104,w147,w162,w165,w251,w271],[w104,w155,w162,w165,w221,w243,w251],[w9,w104,w162,w165,w221,w243,w251],[w104,w162,w165,w206,w221,w243,w251],[w13,w104,w162,w165,w221,w243,w251],[w23,w104,w174,w221,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_5 : LevelN true n106_T 6 n106_d6_5 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x12492490180c0603,0xc924739124e230,0x1261e4a2480c0a49,0x70921c24c4c6049,0x20c3849511250649,0x1262a4a018149203,0x12438490e1262c30,0xc0a0324a989217,0x140605018140605,0x128604a181280a03,0x289441c418c09430,0x29c0a1c2480d0683,0x124e23024c5c9403,0x2a892a924870921c,0x140605018140649,0x1280a030280c0a03,0xc09430250c09430,0x12952a955aac38a9,0x1249249881249449,0x1245a493d1249205,0x15484924c549205,0xc0924a521e94849,0x1240a49249262449,0x29492498b1240a49,0x1240aa53e2949205,0x15504924c5c9205,0x1e8924924924924a,0x2a0f488249255049,0x1040aae249249205,0x17c9249249249249,0x1140f11039995c7c,0x216305d2e1aa2874,0x181605c0722ce519,0x96318]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_6 : List (List Nat) := [[w108,w162,w174,w221,w243,w251,w271],[w33,w104,w174,w204,w221,w251,w271],[w32,w33,w104,w174,w221,w251,w271],[w104,w136,w165,w221,w228,w243],[w13,w104,w136,w165,w234,w243,w251],[w14,w104,w136,w165,w221,w243,w251],[w104,w120,w136,w165,w221,w251],[w104,w196,w205,w241,w251,w271],[w42,w196,w205,w221,w251,w271],[w196,w205,w221,w241,w251,w271],[w196,w205,w241,w251,w271],[w165,w196,w202,w205,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_6 : LevelN true n106_T 6 n106_d6_6 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x190b85c008063260,0x190c86934970b8cd,0x190b85c669919a64,0x1900e642e190d25c,0x402e3719700e5c,0x4b401008040201,0xc060100b8c0a01,0x140605018800a03,0xc0a030280c0a03,0x140605018140605,0x125e41c028140a03,0x12492030180c9203,0x1248e1c24c686049,0x46c9449028709205,0x12438498e0c09249,0x7092a224a60921c,0x14060501a9d661c,0xc0924a380700603,0xc09403018c09449,0xc0604a18128604a,0x29c0af50e0c0944a,0x7006050181406a7,0xc0a030e0140605,0x126343024c749405,0x3d4929824870921c,0xc09430250c09449,0x71eaf50e070604a,0x1263a4a24814921c,0x124927a8d9249249,0x12494053d1240a47,0xf47a24a3c927a]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_7 : List (List Nat) := [[w25,w165,w196,w205,w251,w271],[w104,w111,w113,w165,w251,w271],[w20,w104,w113,w165,w251,w271],[w13,w27,w104,w136,w165,w243],[w88,w104,w136,w165,w221,w243,w251],[w104,w121,w136,w165,w221,w243,w251],[w104,w136,w165,w225,w243,w251],[w104,w127,w136,w165,w243,w251],[w104,w136,w165,w221,w229,w243,w251],[w104,w165,w221,w236,w243,w251],[w66,w104,w165,w221,w243,w251],[w104,w108,w136,w165,w221,w243,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_7 : LevelN true n106_T 6 n106_d6_7 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x124951a248c09249,0x124f91c249240a49,0x1f00a7c248148e49,0x154849249240a7c,0x124931e24928924a,0x1249234249e89249,0x1249249250d0f447,0x1240aa5249249205,0x190b6633e11c9249,0x2c0b65b3216cb65b,0x38d7a5b2d96cb65a,0x25c025d719747246,0x5c8733483802bd,0x190c80100919ca01,0x40201008040201,0x168ba0700990c801,0x16c02012e1700201,0x4020100804025b,0x1a4b85a2e9700e01,0x4b85c2d1740201,0x40201008040201,0x190e67303804b65b,0x190c8e423390c864,0x1900864321908cfe,0x172320703990c864,92]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6_8 : List (List Nat) := [[w30,w104,w136,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l6_8 : LevelN true n106_T 6 n106_d6_8 :=
  levelStep_fast (nl := 28) (nx := n106_x5) (hintWords 512 7 [0x2010f9da3e1f]) n106_cfg n106_l5 n106_len5 rfl (by decide +kernel)
def n106_d6 : List (List Nat) := (((n106_d6_0 ++ n106_d6_1) ++ (n106_d6_2 ++ n106_d6_3)) ++ ((n106_d6_4 ++ n106_d6_5) ++ (n106_d6_6 ++ (n106_d6_7 ++ n106_d6_8))))
theorem n106_l6 : LevelN true n106_T 6 n106_d6 := (LevelN_append (LevelN_append (LevelN_append n106_l6_0 n106_l6_1) (LevelN_append n106_l6_2 n106_l6_3)) (LevelN_append (LevelN_append n106_l6_4 n106_l6_5) (LevelN_append n106_l6_6 (LevelN_append n106_l6_7 n106_l6_8))))
def n106_x6 := toC16 n106_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len6 : 97 = n106_d6.length := by decide +kernel
def n106_d7_0 : List (List Nat) := [[w86,w162,w174,w221,w251,w271],[w104,w119,w162,w174,w221,w251,w271],[w72,w104,w151,w174,w251,w271],[w119,w162,w174,w221,w251,w271],[w100,w136,w151,w174,w251,w271],[w86,w136,w151,w174,w251,w271],[w86,w136,w162,w165,w221,w251,w271],[w86,w136,w162,w174,w221,w243,w251,w271],[w104,w162,w174,w186,w221,w251,w271],[w37,w104,w151,w174,w251,w271],[w70,w104,w162,w174,w221,w251,w271],[w104,w130,w151,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_0 : LevelN true n106_T 7 n106_d7_0 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x142805030181a05,0x80a15028140a05,0x340a0d028080402,0x181a02030140c05,0x180c0d030181a15,0x140c0d030340c14,0x500c06028080a15,0x82e16028581805,0x540415010540c06,0x80000030500c14,0x2c0000,0x1a00068000000,0xc00000bc000d,0x34000d000341a00,0x80000000000000,0xc00000018001000,0x14000201000001b,0x7c62000f8000e00,0x146400000000000,0x2c00240705c1c05,0x405010000a02,0x14000d028600005,0x340a1f00014000d,0x80a001a0000a00,0x140005000140400,0x1a05000140400,0x140402028140005,0x80402010080402,0xd00a36028d40a02,0xdc6a1f0b8d80a37,0x7c0000000080035,0x7c3e000f8002400,0x1a0d0687c5e00,0x24001c07c001f,0x180026178003e2f,0x1c000f818001a,0x7c5e1f090bc000e,0x381c120f8180c2e,0x180c2f070481c12,0x383e1f1787c5e1f,0x800000f8183e06,0x402000080000,0x80002010000402,0x400128080402,0x402010000402,0x18001f068e8003b,0x7c1a25000180025,0x804021e8007800,0x80402030180402,0xec4a06030ec0402,0xf44a3d1c0ec783d,0x181a05128184a06,0x80a25028141a06,0x80402028140a05,0x940c05068147e05,0x145606028184a05,0x180c06128180c0d,0xac0c05030340a25,0x180c02028088005,0x180a25010940425,0x580a3f820144a06,0x140a06128184a17,0x140a05028140a0e,0xe40a050289c0a05,0x140a05028140a05,0x1100a45029100a44,0x140a05220148805,0x140a05028160840,0x1203847028140a46,0x180a06028e41e1f,0x920d0e0680c25,0x20341f041240005,0x12c920024800060d,0x20064924924921f,0x1243049040200003,0x1c9208040089230,0x34980d261303e49,0x124124c04924984c,0x130920d26024164c,0x1249849069303e49,0x1309805260149834,0x1498050f930984c,0x130920526014980d,0x134124d049249809,0x1309209268249a09,0x130924c049249849,0x14004e279383e18,0xc16000002c0005,0x80c060000c1008,0x1c1c05028080402,0x8a00205808a007,0x1804170702c160b,0x340c05280380c02,0x14a405290340a06,0x184a52028140a05,0x14a405290940a06,0x140c25028940c05,0x2c0c06068143006,0xd00c05030340a0b,0x180c5202948a605,0x180a2529094a425,0xd80a541a0144a06,0x6128184a17]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_1 : List (List Nat) := [[w105,w162,w174,w221,w251,w271],[w65,w104,w162,w174,w221,w251,w271],[w104,w133,w151,w174,w251,w271],[w104,w136,w151,w165,w251,w271],[w49,w104,w136,w151,w251,w271],[w104,w136,w151,w174,w243,w251,w271],[w22,w104,w136,w165,w251,w271],[w22,w49,w104,w136,w251,w271],[w22,w104,w136,w174,w243,w251,w271],[w56,w104,w136,w174,w221,w251,w271],[w104,w136,w156,w165,w221,w251,w271],[w49,w104,w136,w156,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_1 : LevelN true n106_T 7 n106_d7_1 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x140a05028343c05,0x180414028540a3e,0x141a05068500a06,0x181a3e030140c05,0x180c14030181a15,0x140c0d030342806,0x500c06028f80a15,0x542e12028481c05,0x547c151f0540c06,0x1c0a00030500c14,0x200607000000e00,0x1c04071801c0608,0x1c1a07038180005,0x1c0e1f2a81c1a1f,0x140e070381c0e07,0x14ac0d0281c1a07,0x1580a05028140a56,0x1cac0d029580a1f,0xa00a28038140a07,0x1c1a050c01c0a07,0x1c3e070281c1a05,0x1580a562b814160b,0xa00e072b154ac55,0x1c50051b014aa05,0x1540e07140a05007,0x1046805248f49205,0x141205248148205,0x1482051e9049209,0x1240a050381c8304,0x249249248240a09,0x149234029241249,0x1240e491401cb249,0x1241241048249228,0x1c0e41049041241,0x241209248249209,0x108500703c145028,0x1c30472f11c8e5e,0x17850282f11c3007,0x2412090c10c8636,0x1782e47038600e5e,0x178863d2f178bc5e,0x1785007039782e47,0x5c8e071417c5007,0x1c50070c01c8607,0x10cbc432f0a00e07,0x1c0e281401c0e5e,0x1400050007c7a43,0x944a25300f44a60,0x14000d0f8143e61,0xa050251282cc200,0x944a25128084a02,0xa0b636248d89225,0x180c07038a0b705,0x140a110301c0e06,0x440a49089240a11,0x449211088442249,0x440e07088442211,0x124c605249889205,0x14c449088142205,0x1240a07038280a46,0x1240a49089242249,0x12492072481c9205,0x281411088449211,0x1008460501c0f06,0x101404050100804,0x194080a0501c1407,0x10140703810ca04,0x11c0e07020600847,0x4422110c010ca04,0x5c2e47038600e47,0x280e070511cca65,0x1c0e07039940e47,0x3c1e650381c1407,0x188c864078101e04,0x3cc405000140063,0x34c605059840005,0x28c804248109200,0x180c0703828c906,0x40a010301c0e06,0x40206008000200,0x40401020040201,0xe40c01008180206,0x1980c01008040c39,0x1983805018140639,0x141866248140a05,0x124d0391c8700667,0x4381c009248a45,0x49249208442241,0x60301c0e0040e07,0x6002391cc1c721c,0x202e181c8603001,0x1c52472391c1047,0x602e08359943018,0x10085e039acd607,0x40e070081c0e5e,0x7239]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_2 : List (List Nat) := [[w104,w136,w156,w174,w221,w243,w251,w271],[w104,w136,w156,w174,w221,w243,w271],[w15,w104,w136,w156,w174,w221,w271],[w55,w104,w136,w174,w221,w251,w271],[w104,w136,w162,w165,w221,w243,w251],[w9,w104,w136,w174,w221,w243,w251,w271],[w104,w162,w174,w192,w221,w251,w271],[w75,w162,w174,w221,w251,w271],[w100,w151,w162,w174,w251,w271],[w86,w151,w162,w174,w251,w271],[w22,w86,w162,w174,w251,w271],[w86,w156,w162,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_2 : LevelN true n106_T 7 n106_d7_2 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x1c0c010a0340c14,0xe4cc060e0040c01,0xe4286602814c060,0x190c8001c984006c,0x1c0c00038281406,0xe473071c8700c07,0x180000030140c06,0x18da24030e40c06,0x18dc06031400c06,0xe05000e47207,0x201001038000007,0x40202038100e01,0x12090070081c0c01,0x168e4010081c0e07,0x70b45a071681c72,0x1c8380c06030180c,0x1cc1c1c070701c72,0x38ba0e2e838ba0e,0x4381c008708a45,0x418c85d32414b65d,0x70d40184174025b,0x703827230708d07,0x1cc381c0e048301c,0x1d01e07000900e07,0xc060d01c20c277,0xc0600018080600,0x341a030180c060d,0x34000d0000c060d,0x80603018140a0d,0xc0678018000603,0xc04031800c3003,0x90f2790181c0608,0x70000f8080400,0x34001f0f8003e02,0x3e1f00018000d,0x80038000e0001f,0x7c0c000d0bc001f,0x1dc000c0f8000c00,0x183e020f8e00400,0xe0ee38060307006,0x7c041f03018040c,0x183e060607c3e02,0x8040001008001f,0x4020007c0400,0x8000d010080402,0x80462010080400,0x80406030080402,0xe074001c0080402,0xc000d018001a,0xf4003d000f47a3a,0xe07a3d1c0180c7a,0xf40c3d1e8f4703d,0x140405068147a06,0x340a0d030181a0d,0x80402028140a05,0x34663e068141a05,0x180c02028082c05,0x180a33010cc0450,0x4241a060305c0a0d,0x341a06068180d0a,0x180a0d030340d0b,0x580a16860142c06,0xf80a061e81a1a17,0xf80a0d198f80a15,0x542a06030540a15,0x180c0d028f82a3e,0x340a05028141a05,0x141a0506814c40d,0x180c0d030180a06,0x140c0d030340c0d,0x142d0e028580c06,0x140c620343c2e16,0x180406010181a06,0x180c0d0a0182806,0x1804060b0180a06,0x1200c1a030180c15,0x180c06849400c06,0x140c14030182806,0x187c170e0580c06,0xc66034406606]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_3 : List (List Nat) := [[w86,w156,w162,w174,w221,w271],[w8,w86,w162,w174,w221,w271],[w86,w159,w162,w174,w221,w251,w271],[w86,w162,w165,w221,w251,w271],[w49,w86,w162,w221,w251,w271],[w86,w162,w174,w221,w243,w251,w271],[w104,w162,w174,w182,w221,w251,w271],[w104,w162,w174,w183,w221,w251,w271],[w41,w104,w151,w174,w251,w271],[w41,w104,w162,w165,w221,w251,w271],[w41,w104,w162,w174,w221,w243,w251,w271],[w58,w104,w162,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_3 : LevelN true n106_T 7 n106_d7_3 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x14040d030500c05,0x140a0d028182806,0x147c05068140a05,0x142814030340a0d,0x1866061f0182c06,0x140c05031980c1a,0xf80d0a198347c06,0x181a06068340c0d,0x5a22051f0142c05,0xcc7c331f05c2c05,0x181a14030342814,0x540c15030140c14,0x180c050a0182806,0x540a05028140a05,0x141a05068147c05,0x540c0d1f0180a06,0x140c0d030340c0d,0x142c1c028f80a15,0x142a3e0a8f82e16,0x301a0d068340a0d,0x80a160b0141a48,0x4480c060d0082a15,0x341b0b198340c06,0x300c48068181a0d,0x380a05028380a17,0x140a1c028700a05,0x14180c391c80a72,0x143805029c80a72,0x438e005861c00a1c,0x14386702c443805,0x703805029200a0c,0x700a4502870e005,0x708a453805c2e17,0x114380c061209070,0x11c2c7d239141848,0x582e160b11c8e16,0x5c2e173f1f82c17,0x5c8e47358488e0c,0x302e7d3e91cfa47,0x11c2e173e91cfa47,0x1acd6170b91c2e17,0x1fc8e172385c8e17,0x3090483f9d4d66b,0x14281f35920d60c,0x901814120080a24,0x1834060d43e1a24,0x702c050b0142910,0x82a0206030380c,0x180c14241d82815,0x9205031202806,0x20341c041240005,0xb49200248000605,0x200649249249313,0x1243049040200003,0x1c9208040089230,0x9205248162849,0x1240449000349205,0xc9249040200a83,0x1240083249249200,0x1249249249262a2d,0x608071240686,0x1243018040209249,0x804492486c6049,0x45c10088b1240c49,0x1301a4c069309883,0x1309218260b4924c,0x12498490c130160b,0x454924c248609913,0x34984c029300a4c,0x1300a1a26034984c,0x1240a4c029302e05,0xb49a2d24930304c,0x1245a4d169345a4d,0x124991824930924c,0xcf48743c64304c,0x12492030180c0a49,0x1149218248c09241,0x1240a49039243049,0x150649248349205,0x12892002482c9200,0x1249286249249318,0x209208418701008,0x68931941c5c1c49,0x600002814001c,0x6080400c1600,0x80402010080c06,0x2c04500381e3402,0x46c160b05808a002,0x1423a0601018051c]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_4 : List (List Nat) := [[w59,w104,w162,w174,w221,w251,w271],[w104,w151,w162,w165,w221,w251,w271],[w49,w104,w151,w162,w221,w251,w271],[w104,w151,w162,w174,w221,w243,w251,w271],[w54,w104,w151,w162,w174,w251,w271],[w104,w151,w162,w174,w251,w264,w271],[w58,w104,w151,w162,w174,w251,w271],[w59,w104,w151,w162,w174,w251,w271],[w104,w151,w156,w174,w251,w271],[w104,w151,w159,w174,w251,w271],[w104,w151,w162,w164,w174,w251,w271],[w10,w104,w151,w162,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_4 : LevelN true n106_T 7 n106_d7_4 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x40528814a200,0x20060b000006002,0x80407038000608,0x8a206034680402,0x2c04330102c0402,0x80e0228944160b,0x140605019463c07,0x1040a4120928de41,0x1280630209c08205,0x1048a41249240641,0x12894510381c831b,0x1a09271209bc8249,0x104924a249bca26f,0x104e2413d104bc4a,0x6010518f9440e07,0x60305e2f860bc08,0x178105e04104945e,0x178bc5e2f178be5e,0x1acbc0703a14bc17,0x1ca2070397a385e,0x17d12073a978be5e,0x178ea5e3a978be51,0xa4002301440e07,0x68ed1e07474291a,0x6c041b0147cd80b,0x124004902800ec76,0x124000b001249202,0x1240c49249245a49,0x1240a2d2481c922d,0x1249202028089205,0x1249249249240449,0x6092490d124f42d,0x180c02010083049,0x140006010180006,0x180c02030081a06,0x180c2d030180406,0x3406030180c1a,0x1240c1a058180006,0x180d213d0609206,0xc070348c0d22,0x2ca006030000a05,0x124160b0002c001b,0x1e4802011243050,0x8a00205808a007,0xb4160601018040b,0x2c340b05868a00b,0x14a2002849e4d25,0x1c0e02000080a51,0x2c000b0006c1651,0x1a48490c144920b,0x8160201008a206,0x1c04070102c0433,0x68a20b058685a0b,0x148a32828944160b,0x340c1a29148a452,0x1481a520f8341a06,0x340c0d03068a40d,0x34a40d2942a120d,0x148361a030680c52,0x183406291e8a418,0x1e83452461483450,0x2c0c060c0603006,0x4a40c7b03068340b,0x62547a0c0180c7a,0x1ec0d2d964ac307b,0x158ac562b15a5c06,0x34ac0d0681c1a07,0x34ac0d1e9581a56,0x341a070681cad0b,0x158361a038f40e56,0x68ac1a2b068ac18,0x683451038f40e56,0x6834070c0603007,0x2c16079781c3407,0x1c7a3d0c23c308f,0xf40e071e8f43007,0x1e89200028009205,0x124044a249249405,0x124164900124924a,0x124f449248003449,0x124304924924928f,0x124920624a3c9207,0x1241a05248003049,0x8924a248080049,0x1249200058009249,0x1c920624924921a,0x189205248151e49,0x1240c49249249406,0x1240c4924924928f,24]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_5 : List (List Nat) := [[w104,w151,w162,w165,w174,w251,w271],[w104,w151,w162,w165,w251,w271],[w49,w104,w151,w162,w251,w271],[w104,w151,w162,w174,w243,w251,w271],[w15,w104,w151,w162,w174,w251,w271],[w22,w104,w162,w164,w174,w251,w271],[w10,w22,w104,w162,w174,w251,w271],[w22,w104,w162,w165,w174,w251,w271],[w22,w104,w162,w165,w251,w271],[w22,w49,w104,w162,w251,w271],[w22,w104,w162,w174,w243,w251,w271],[w15,w22,w104,w162,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_5 : LevelN true n106_T 7 n106_d7_5 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x1a49028009205,0x1240a05249240449,0x1249449249280a3d,0x1289249011240530,0x1241649001249241,0x1649249248003449,0xf4927a24c609249,0x1e89206249249249,0x12430490c1243049,0xf4f4180c1249207,0xd06805029040a41,0x104923d02cc40a49,0x1c830c029040a3d,0x1289262389bc0a07,0x104f44124ccc8332,0x12492510381c8325,0x126546824cd09259,0x1c923d03964927a,0x60f4493d1247a49,0xf40e079a8f43018,0x60bc5e2391cbc3d,0x600e070c060bc18,0x6030180c0603018,0x5c8e5e2f178bc3d,0x5c8e5e238f4bc18,0x60ea5f2381c0e5e,0x1c0e5e9317a425e,0x600e1803cac3051,0xf430070381c7a07,0x14001f0f8f40e07,0x434c03d1e9800a00,0x48a48029b008c476,0x4dc351930ca07b27,0x1b0166100068001a,0x1247a3d309b25b2c,0xf66a3d3d0609218,0x1c0c060301c0e3d,0x181a05030000c07,0x80c50030080006,0x180c00058000c06,0x180c4903060921a,0xf40c6d030d47a06,0x18a006030540c06,0xf40c06970180c7a,0x1c0c06030f47a06,0x14923018124924a,0x14f849000140049,0x1249249001240049,0x1892912481c9218,0x12460490c1249249,0x124920d029240030,0x124920000124c400,0x2449207248189249,0x149205248c0924a,0x189249248180c49,0x1246049249283049,0xc092490d924600b,0x1240a00248149230,0x14924931124000d,0x1240049029889205,0x12492000d124920b,0x1240c49249249249,0x60921824860927c,0x1f03018249240e49,0x1c4de6f028146062,0x124e2309c0c0923d,0x1c0e30378c0de30,0x4e40a493198c0a85,0x1880a6231124c405,0x1240a070398a1c05,0x124d0499d124b249,0x12492072481c927c,0x18830180c1f0927c,0x17d0a623101c0f3b,0x17cbe852fa14be85,0x214be852fa143075,0x608e470c2140e07,0x6030180c01c0e18,0x602e47310603018,0x5c2e470b91cc417,0x1c30070c11c0e07,0x1c0e620381c0e07,0x2c600b180f4ec62,0xa003198d0a85,0x6a1e6231188c405,0x353c0d02cc200,0x1f030490c124d86c,0x180e073118a7662,0x540c060381c0c06,0x181a05030006006,0x180000031880006,0x180c06248183049,0x1864060a8182a62,0x180c06031880c95,0xe0603018c462]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_6 : List (List Nat) := [[w56,w104,w162,w174,w221,w251,w271],[w104,w156,w162,w165,w221,w251,w271],[w49,w104,w156,w162,w221,w251,w271],[w104,w156,w162,w174,w221,w243,w251,w271],[w104,w156,w162,w174,w221,w243,w271],[w15,w104,w156,w162,w174,w221,w271],[w104,w162,w174,w221,w251,w254,w271],[w8,w49,w104,w162,w221,w251,w271],[w8,w104,w162,w174,w221,w243,w271],[w55,w104,w162,w174,w221,w251,w271],[w162,w174,w189,w221,w251,w271],[w104,w162,w174,w180,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_6 : LevelN true n106_T 7 n106_d7_6 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0xc06068140c00,0x200606000000c02,0x406180180608,0x187266030180c06,0x180d290d0180c06,0xc0c06331980c06,0x387205018141866,0x140a66330707239,0x7038033399e221c,0x1249241180c08203,0x1a0381c3301c0e66,0x1148a49341a25468,0x19838180c0703849,0x60101804198cd3d,0x208e0c33020cc18,0x11ccc180b8482e47,0x214bc6b3585c2e47,0x1c0e660381cbc85,0x1c301895a243066,0x7c28663301cd66b,0x1800070319a2066,0x1838140d01a5806,0xe4723930030cc60,0x190a850a0500a05,0x1c0e060001c160e,0xd86c969b0d806,0x19a7a660e000d861,0x181a05030180c66,0x1980c00000180c06,0x184806030500c6d,0x180e060a8180c06,0x78cc660301a5c50,0x14000500050281f,0x68007400198341a,0x1d03808018200674,0xc00430011d0e81c,0x180007030502a15,0x20fc18040180c06,0x20d66b0b91cd608,0x1790a852f060d60c,0x60e807039ac0e07,0x1ac8e6b358612c45,0x1ac0e07358603017,0x30c0140a180d674,0x1c0e0742a14cc14,0x1b0d8050287c3c07,0x1d0e81c3a0700000,0x1c0007028000c06,0xc10080181c0000,0xcc070101c6007,0x4492e072401c0e06,0x1c0e0703cbc3407,0x12492030381c0e07,0xc1699248080603,0x2c920b4c9240402,0x1241649059241649,0x932030180c0603,0x264069901a640403,0xc2e9901a643803,0xd320201a640699,0x932034c80c1a99,0x2640499012640499,0x160228144a01c,0x6050010140005,0xc100318008000b,0x180618180201008,0x1c0e30040200402,0x509f0080450]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_7 : List (List Nat) := [[w104,w162,w174,w181,w221,w251,w271],[w44,w104,w162,w165,w221,w251,w271],[w44,w104,w162,w174,w221,w243,w251,w271],[w90,w162,w174,w221,w251,w271],[w104,w162,w174,w221,w251,w265,w271],[w104,w162,w174,w221,w251,w265],[w106,w162,w174,w221,w251,w271],[w162,w174,w196,w221,w251,w271],[w42,w104,w174,w221,w251,w271],[w45,w104,w162,w174,w251,w271],[w49,w104,w162,w165,w221,w251],[w162,w165,w196,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_7 : LevelN true n106_T 7 n106_d7_7 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0xa230028001602,0x6017010140402,0x38600318008000b,0xc00402180200608,0x1c60030c1441008,0x180c30010080402,0x80430010201051,0x10406050280ca33f,0xc064a208c09249,0x1c0e41181046041,0x5c8241251bc8230,0x6c824a18104944a,0x708230040208241,0x4f82830040c01051,0x1404300e1827e0e,0x20101404018100d,0x141005040141008,0x200a02040181014,0x1400c08040141005,0x180c06068540c0d,0x140c0d030340c06,0x200c08028200a08,0x543008028203805,0x54a015280540c06,0x60241e030500c14,0x140005000502824,0x603018120204808,0x1830060c0003000,0xc100e4d80c2814,0x60101c4d8603008,0xc00430010603008,0x1c0c140a9402a50,0x2010060a0182803,0x203008040483c12,0x20a0080a8204808,0x9010140a0200c14,0x1400c08040604808,0x180c060c0540c18,0x1400c18030600c06,0x1810140a0202a08,0x2030080e0602808,0x54a015030182a18,0xc0c14030502a50,0xc060d0280c9214,0xc0a030280c0603,0x1406140280c0c02,0x12806492480c0a03,0x1240c49068c0920d,0xc920d248349206,0x50060601928064a,0x1282e16018583803,0xc09430250c00c06,0x1241a03030500c14,0x34920d0180c1a49,0x1241a4a018341a05,0x1241a49069241a30,0xc1a0324834920d,0xc2e4a018340603,0x7006174f80c9433,0x5d3e034f830069f,0x1438030280c0a03,0x140605018340a03,0x128604a18128604a,0x20c060c502801830,0xc060d430141a49,0x689483019243449,0x70921c248686049,0xc0649431243049,0xc0a034180c0683,0x700a0302a0c0605,0xc94030280c0a03,0x20c061801860064a,0x128604a418600618,0x2190630250c09430,0x806050280d0686,0x8060b011249202,0x804020100c0402,0x80a02010080402,0x806030180c060b,0xc0a03198140605,0x1241603249240605,0xc920b2482c920b,0xca29a01a840650,0xca0512826934a1,0x6010490400c1008,0x1281030040383018,0x143818040603008,0x3006170180c2412,0x300605018140603,0x6092030b8140605,0xc092182500c3849,0xc9218248609218,0x70061c2500c384a,0xc604a181283803,0x504394024870921c,0x380a1c248380603,0x4e460499892806a0,0x12418490e1243849,0x128060c0600c92a0,0x70941c01d08e21c,0x5c381c018703803,0xc0a030280c2e17,0x14061c0280c0a1c,0x128604a181280a03,0x281401c060c09430,0x180c]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_8 : List (List Nat) := [[w104,w165,w205,w221,w251,w271],[w42,w104,w162,w165,w221,w251,w271],[w42,w104,w165,w221,w251,w271],[w104,w162,w165,w241,w251,w271],[w45,w104,w162,w165,w221,w251,w271],[w45,w104,w162,w165,w251,w271],[w104,w162,w165,w207,w221,w251,w271],[w104,w162,w165,w221,w243,w251],[w49,w104,w162,w207,w221,w251,w271],[w12,w49,w104,w162,w221,w251,w271],[w31,w104,w162,w174,w221,w251,w271],[w104,w162,w174,w207,w221,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_8 : LevelN true n106_T 7 n106_d7_8 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x1406ac018700603,0xc0a030280c5cac,0x1c061c0280c0aac,0x1280659419240a03,0xc38030e128061c,0x124b24a0c060301c,0x12438490e124b230,0x128604a2481c9207,0x7158300381c9430,0x300649562b00e07,0xc0603070149249,0x1249333209249249,0x1248a490e124e230,0x21892052481c9218,0x15064924d009205,0x12406492c9249203,0x126743024926684a,0x218928324870921c,0x20c3818249249249,0x390c05071250603,0x126864a561649203,0x12438490e1268830,0x20c060324a189283,0xd06034180e821c,0xc0a83018140605,0xc0a030280c3805,0x70061c2500c384a,0xc094830e20c3803,0x20c604a18128604a,0x2b40a8341a190c1c,0xe841c5480c06ad,0x14060501aa406a9,0xc3805018155203,0x1243849018140605,0x1c46049a2928061c,0x12552490e1243849,0x7006714d1289285,0xc094a90e2a43803,0x2a4604a18128604a,0x1406a954a150a1c,0x1046049249040605,0xc082302080c064a,0x128de411801c0e41,0x1c08205018140641,0xc923024904944a,0x1789441019c4824a,0x1046041181046041,0xc0a05019443830,0x12a8c30249266641,0x1046041181055271,0xd5eaf028c08230,0x26806034d00c3803,0xc0a030e0140605,0xc38490e1240605,0x144929a24870921c,0x71341c018700649,0x269345128871349a,0xc0a0320928de41,0x124824a251c08205,0xc940337904926f,0x104825e251049441,0x104a207039046041,0x381c510e1048245,0x3018720e030e40e,0x1c81872061c81872,0x1148a0c06030e40c,0x70381c0e070e40c,0x4ece6739ac7c381c,0x4f4385da41768e5d,0x70381c0e070ce67,0x114381c0e070381c,0x708a1c22870301c,0x1143873a51ce921c,0x381c0e398708a1c,0x178824a2f0205a08,0x1fcbc5e04178105f,0x178be5e0397c0e5e,0x1440e072f214bc5e,0x1785a082f178d65e,0x178bc172f1781008,0x178be07039781808,0x1440e072f214bc5e,0x178bc5e2f978824a,0x1acbc5e2f17cbc6b,0x405288142a00,0x20060b000002a02,0xc00402038180608,0x2c0402010540c06,0x8a2510a8082a02,0x70c0150a8080402,0x542a851801c2a02,0x415]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_9 : List (List Nat) := [[w107,w162,w174,w221,w251,w271],[w104,w162,w174,w221,w251,w253,w271],[w28,w104,w162,w174,w221,w251,w271],[w104,w155,w162,w174,w221,w243,w251,w271],[w9,w104,w162,w174,w221,w243,w251,w271],[w104,w162,w174,w221,w243,w251,w266,w271],[w47,w104,w162,w174,w221,w243,w251,w271],[w104,w162,w174,w206,w221,w243,w251,w271],[w13,w104,w162,w174,w221,w243,w251,w271],[w110,w162,w174,w221,w251,w271],[w71,w104,w136,w174,w251,w271],[w72,w104,w126,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_9 : LevelN true n106_T 7 n106_d7_9 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x141605030180405,0x140405010140a05,0x82805030180402,0x180a06028140405,0x180c0b010180402,0x181606058180c06,0x180c05010140405,0x5c2e05288700a14,0x80402010180c02,0x2c0406288182802,0x80a00028002802,0x16000582c0402,0x12810030400c0c06,0x80402289283851,0x182802010080407,0xc06030180c07,0x2c0000428000a05,0x80c07018201003,0x2140e06180080402,0x2150a02280081602,0xcc85428080485,0x28e1a30cdc0c07,0x1b0c21a9e1d02807,0x50061c040713748,0x70109d0e1e4060e,0x2146149a5984c01c,0x2146024a6008ec15,0x14ec7601528c00e,0x140a0d028180c14,0x500a15029400a05,0x500a1403018040d,0x140c05028340a0d,0x181a1503034a006,0x340c14030181a06,0x1400a15028181a06,0x5c18050a0180c05,0x540c060a85c2e05,0x500c140a9402a50,0x400010080006,0x80402010080400,0x80402010080402,0x400000080000,0x80002000080002,0x240009010000400,0x1600058001600,0x24120904824000b,0x944a28048241209,0x402058004a25,0x2d000b4002cc0002,0x6e005a0006a00,0x400010000400,0x80002000080002,0x80402010080400,0x80402010080402,0xdd6cb35aacc6ab3,0xd46e350fad96ab3]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_10 : List (List Nat) := [[w71,w72,w104,w174,w251,w271],[w72,w104,w174,w192,w221,w251,w271],[w72,w104,w174,w181,w221,w251,w271],[w72,w104,w174,w221,w251,w265,w271],[w72,w104,w174,w221,w251,w265],[w72,w104,w165,w207,w221,w251,w271],[w72,w104,w165,w221,w243,w251],[w31,w72,w104,w174,w221,w251,w271],[w72,w104,w174,w221,w251,w253,w271],[w72,w104,w174,w221,w243,w251,w266,w271],[w47,w72,w104,w174,w221,w243,w251,w271],[w104,w136,w174,w191,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_10 : LevelN true n106_T 7 n106_d7_10 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 256 8 [0x2020002000002,0x202020202020202,0xb3020b0002020202,0xb4003500b400b400,0x2000200003700,0xb302000200020002,0xb5b337b6b3b5b335,0x3030d3537351fb6,0x3000d0d000500,0x302030303030303,0x12030303b7030003,0xb90308030203b803,0x5020b24797903,0x500050012370005,0x2b80803080eb803,0xb80312370808b802,0xb832b80202020202,0x1f0202b802080837,0x1200050005141237,0x5002412121212,0x31e1e2408240805,0xba12120803080eba,0xb802121208120820,0x321e32353235b802,0x808321e321e03b9,0x3512080812141212,0x121e32321e353232,0x808120808121212,0x832083508320824,0x320835240824081e,0x121e0832081e1e08,0x3232321208120820,0x1e321e3235323532,0x55a05b3b3416f32,0x3050341b35a3741,0xb341b34103b30305,0x41b941b84141415e,0xe375a4141bc4137,0xe0e5a200e5a0c0e,0x5a0e0e5a5a5a5a5a,0xe5abd0ebd5a0e0e,0xc720c0c72200c72,0xc720c720c725a72,0x2020205a720cbcbc,0x1220bc202020205a,0x735a2020bc20bc20,0x735abc20bc5a735a,0x50000050e0e0e,0x203080803000505,0x2323232b8020202,0x202023737020b02,0x50005020b323202,0x2050005001f3700,0x2037b30803080302,0x2020202020237b3,0x3232b8b9321e0202,0xe1e032008200202,0x30320200820bf03,0x101010009010301,0x1010d01050b0100,0x12a010101020101,0x101110401010101,0x1019d010202]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_11 : List (List Nat) := [[w34,w104,w136,w174,w192,w221,w251,w271],[w34,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w192,w221,w243,w271],[w104,w174,w195,w204,w221,w251,w271],[w32,w104,w174,w195,w221,w251,w271],[w33,w104,w136,w174,w195,w221,w251,w271],[w33,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w195,w221,w243,w251],[w11,w104,w136,w174,w221,w251,w271],[w86,w153,w174,w221,w251,w271],[w104,w136,w165,w221,w228,w251,w271],[w104,w136,w165,w221,w234,w243,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_11 : LevelN true n106_T 7 n106_d7_11 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x4542a0401c2403,0x205008a80601,0x40201028040001,0x40801008480201,0x4020d008180202,0x40201008a8f279,0xa80a60301e4f279,0x21822a150ac542a,0x1a4442a34820542a,0x1c142a06990c82a,0xa8542a0381cf208,0x5601018040601,0x402030180c0201,0x40201560040201,0x45401150a80201,0x340218008040201,0x18020b00b18020d,0x4022b008069a01,0x41a011500c06ac,0xc0203008041a0b,0x406010080c1a01,0x4020e008040201,0x4022a008a80201,0x46601090040201,0x4034e0087c021f,0x2800206008a94001,0x402c84ed3a9ac7,0xa00028140001,0x2741008390040a00,0x40404020081201,0x2753a01038180201,0x3002014ea7592c9,0x40a01008a8020c,0xac0201349a40201,0xa80201138040201,0x45401008040201,0x1802010083c0201,0x1400139b1c0201,0xa80000018040203,0xc0803008000601,0x20022a01820062a,0x3454030180c0203,0x1001a2b200ac0c06,0x80402010542a02,0xac0c40158fc7e0d,0x181a15030940406,0xfc0c2b030180c06,0x188002201000406,0x58803f061004a06,0x54041503018040c,0x1040c25030942a02,0x140641209042241,0x142211028140a03,0x440241089240a49,0x10482412f0448201,0x1042241019048211,0x40e07008140a41,0x3018462353c1446,0x16cb6642d9c8c864,0x190b46432170b85b,0x4c801321919c64,0x190c86432010c864,0x1908c6432192a064,0x53c8c5c00d44c801,0x33c146413918b864]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_12 : List (List Nat) := [[w12,w49,w104,w136,w234,w251,w271],[w49,w104,w136,w221,w228,w251,w271],[w104,w136,w174,w221,w228,w243,w271],[w13,w104,w136,w174,w234,w243,w251,w271],[w14,w104,w136,w174,w221,w243,w251,w271],[w83,w86,w136,w165,w221,w251,w271],[w83,w104,w136,w165,w221,w243,w251],[w86,w136,w174,w221,w243,w251,w257,w271],[w87,w104,w136,w174,w201,w221,w251,w271],[w104,w136,w165,w221,w235,w251,w271],[w104,w136,w165,w221,w238,w243,w251],[w62,w104,w136,w165,w221,w243,w251]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_12 : LevelN true n106_T 7 n106_d7_12 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x2408042f1781008,0x194bc5e2f178bc41,0x44bc0132804ca5e,0x178105e2f178bc41,0x1940e5e2f178bc08,0x178bc0a2f010bc07,0x1008042f1940808,0x180ca0a0081c0e01,0x140a6030180c060,0x180c00a3253c1464,0x10c00f02180c00a,0x1cc004038441e60,0x540c8043683cc007,0x544c007021800201,0x140a05028440a05,0x148c05200140a05,0x140a40028140a05,0x140a05028148205,0x190b642211008443,0x16cb6012d16cb45b,0x4b6730096cb601,0x108b65b13918b65b,0x16cb65b2d9681873,0x108b80c21170b672,0x16cb65b2d96cb65b,0x16da8422d96ce65b,0x4180100b54145b,0x14000002809b401,0xc0a0308844b470,0x1240a53298442205,0x42211249249205,0x448265088440211,0x49249088440a41,0x168e646230040e07,0x384b464321c8c864,0x16cc85b2d190c846,0x4c8642d174b65b,0x190c804321900264,0x168c80132190c864,0x1c0e64231908c01,0x4c85b3916d9c5b,0x338025b2d804b65b,0x16c4e462d96c025b,0x16cb65a2eb38845b,0x168b65b2d96cb85c,0x16cb64221174b45b,0x1cb65b2d96cb65b,7]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_13 : List (List Nat) := [[w104,w120,w136,w174,w221,w251,w271],[w104,w122,w136,w165,w221,w251,w271],[w104,w136,w165,w226,w251,w271],[w49,w104,w136,w226,w251,w271],[w104,w136,w174,w226,w243,w251,w271],[w104,w126,w136,w165,w251,w271],[w49,w104,w126,w136,w251,w271],[w104,w126,w136,w174,w243,w251,w271],[w136,w196,w221,w242,w251,w271],[w45,w104,w136,w242,w251,w271],[w104,w136,w174,w221,w240,w243,w251],[w104,w115,w136,w174,w221,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_13 : LevelN true n106_T 7 n106_d7_13 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x8000001,0x201000040201,0x100201008040202,0x43e01030040401,0x6a401008001a01,0x124b249029249201,0x1406052d0140a05,0x14020e028149249,0x1680a11029040205,0x1ea401718140605,0x140a05008280ee3,0x11c0a05028157844,0x110927124910b45a,0x12422110884492e4,0x1188ce5088442211,0x124920a0381c1444,0x1242211248449211,0x1248c492d0449211,0x4422492481c9207,0x449211248442249,0x442211088282211,0x1dcc0a0881c0e11,0x6008d0021181407,0x1008047381c0e04,0x442218021940804,0x391a0070c01da011,0x194cae505010080a,0x28140a0381c14d0,0x1940ee70501c0807,0x10ca070381c0e07,0x280807038280865,0x3a0001f3b1940e07,0x3a01e0f07b95d000,0x3e1f7402cc200,0x1900849021241e1f,0x3c080f05191cc0a,0x180c0703990c804,0x10482410301c0e06,0x2d888492c9248241,0x1049209208241249,0xa00e07209108242,0x241249049249241,0x248209209241241,0x2492490481c0e41,0x12484492d1241249,0x12412492481c9207,0x1dd228140241209,0x179a0d02f1085007,0x1c0eb52f0a0505e,0x2412182190d6ab5,0x1cbc5e2f178bc09,0x178865e5b3400e18,0x1cbc280381cbcd0,0x178865e21978be07,0x1c86075a8a00e07,0x1c0e280381c0e07,0x2d000b40007cc243,0x944a0212808c060,0x2d492005a0016825,0xa0b6e91416d6a49,0x1c0e06030180e07,0x3b82eee0bbb9dc06,0xa85409048241209,0x3c454f077bbddc09,0x2412090482454f1,0x3bc2e09088a85409,0x2454f1788a9dcef,0xa81209048241209,0xa8122a048242209,0xa8122a150241211,0xa9e2ef15044542a,0x80402010080402,0x80402048080402,0x8042a010085402,0xa85402010080402,0x85402010080402,0x2c122a150245402,0xa8140a1502c8c46,0xa8122a150245409,0xa8144615044542a,0x41ea9008a8ec76,0x4020113804022a,0x40201020040201,0x4021100804b65b,0x5aa01008040c01,0x44c860300041005,2]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_14 : List (List Nat) := [[w104,w136,w174,w180,w221,w243,w271],[w104,w136,w174,w181,w221,w243,w251],[w174,w196,w205,w221,w251,w271],[w104,w113,w174,w221,w251,w271],[w104,w165,w196,w205,w221,w251,w271],[w104,w136,w196,w241,w251,w271],[w165,w196,w205,w221,w251,w271],[w136,w196,w221,w241,w251,w271],[w136,w196,w241,w251,w271],[w104,w113,w165,w221,w251,w271],[w45,w104,w136,w241,w251,w271],[w104,w136,w165,w221,w230,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_14 : LevelN true n106_T 7 n106_d7_14 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0xa81008301803f3e,0x8c864150a8c82a,0x1c0e640401c042a,0xa8542a010a8542a,0x9c0201301803f3f,0x40201008a80201,0x40201010040201,0x40401008040206,0xc1a0367804c864,0xc920d018340603,0xcc06172500c1a49,0x27c38030ba7c064a,0x142e9f01a7c3803,0xc0a030280c1a0d,0x14060d0280c0a1c,0x346049069280a03,0x1241a49069241a49,0x128604a18128920d,0x7140a00e0c09430,0xc0603018341a05,0x1506030280c0a03,0x140605018340a03,0x1241a4a019249203,0x1241a49069241a30,0xc940324834920d,0x38061201848064a,0x128604a0b8480612,0x7c1c30250c09430,0x2b006030180c3e0e,0xc40050180c0603,0x140605018140605,0xc06030280c0a03,0xc07533800d0605,0x380a032380c061c,0xc0a030280c0a03,0x140a050181c0605,0xb952057980d581c,0xb9e6a902aa40742,0x440a09018241203,0x155203048142203,0x2a4062202aa40622,0xd52057880de205,0x440a0317016a605,0x15e8057a0141205,0xc0a0901bd00af1,0xc0a030280c1205,0x4412a90280c0aa9,0x2a42209088242209,0x2b006a954bc5e222,0x1280741aa07092ac,0x70941c01d5aaa1c,0x5c381c018703803,0x1406a0500142e17,0x1406050e00c0a03,0x55c940501814061c,0x70921c24d606049,0xc09449501253049,0x70604a18128604a,0x1c14e1c0e281401c,0x241209380b94f55,0x241209048441211,0x3c444ef77bcc1209,0x44120904bc5e2f1,0x241209048242209,0x1c1deef110242209,0x24120978bc5e2f1,0x241209088241209,0x241211048241211,0x241211048242209,0x441209048241209,0x29ddef178bbc44f1,0x44122e1729eac2e,0x3cc44f3113cc1211,0x24221104bcde2f1,0x3c5e2c0110884422,0x4412110484412c0,0x89e2f1110882209,0x700603070380a22,0x1406050180d0603,0xc3805018150603,0x1255849018140605,0x5686049ac9280683,0x1241c490e1243849,0x128061c2500c920e,0x5c2e1c01870061c,0xc09430250c09417,0x381c0e0e038604a,0x104124108904820e,0x241209049041241,0x241241049041241,0x104e26f208441241,0x104124104904e25a,0x28820a209c08246,0x1188c5a048241209,0x24120a05028146f,0x248209048241209,0x118140a230881411,0x140a41028140a05,0x1240a05028148205,0x40a01028149205,0xc0a05209780a05,0x40a03029048246,0x46230040e07]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_15 : List (List Nat) := [[w27,w104,w136,w165,w221,w243],[w104,w136,w165,w214,w221,w243,w251],[w29,w104,w136,w165,w221,w243,w251],[w104,w136,w165,w221,w243,w251,w257],[w85,w104,w136,w165,w221,w243,w251],[w104,w136,w165,w221,w243,w251,w260],[w63,w104,w136,w165,w221,w243,w251],[w104,w136,w165,w206,w221,w243,w251],[w104,w136,w165,w221,w243,w251,w269],[w13,w104,w136,w165,w221,w243,w251],[w26,w104,w136,w165,w221,w243,w251],[w49,w91,w136,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_15 : LevelN true n106_T 7 n106_d7_15 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x190186432190c864,0x190c8642d990c864,0x190c86432190b664,0x1cce65a2d990c80e,0x190c8642d9ccb4f7,0x3dcb6643216cb664,0x190c8642d9cdee73,0x168b6643216cb664,0x16cc85b2db38b4ce,0x16cc85b3216cc85b,0x1681864ad96cc864,0x170020a050040201,0x4140a00804025c,0x40201008040201,0x4025b008040201,0x40201008042201,0x16c140a008041446,0x354025b2d8040201,0x45001140045001,0x1900201008040228,0x40201048040201,0xa08c01009180201,0x48c0c008041c0c,0x40201008040201,0x4c864009040201,0x4e40c6d03018cf,0x368180c060300272,0x168ba5a6d3680201,0x369b4170bb69b45d,0x16ce6da6d005b401,0x1c8e4f87c190b664,0x308c0a23038180e,0x168025d008300227,0x4c801008040201,0x30180c00804025b,0x4e40100804020c,0x4020100804180c,0x12002b07c8040201,0x3e9c6e3763b01c5d,0x39d95c39174e4fa,0x38025a009681c5d,0x6030ec7600402ec,0x3b1d80176005d8ec,0x1c0e642d990b6ce,0x48c0a23038b45a,0x4020e009c8035d,0x6bc64008040201,0x38020100d7cb601,0x38c020100838ba0e,0x4ba0e008052e97,0x4020100804b401,0x5240e017e3ec0201,0x4e56000804025a,0x4b40100804b85c,0x4020107004b561,0x40201008040201,0x2802010096c0201,0x16cb60100804b60a,0x190c864399cdaa01,0x1ccc86439119fa73,0x38c85a32390c864,0x190c96232338c864,0x4c801321900864,0x1908c012d804b664,0x33c140100990c864,0x190c86432118b65b,0x1c8b7632d96cc864,0x16cb6012d16cb45b,0x16cb6642d8040201,0x5281c422d96cc864,0x170b85ba816cb65a,0x16cb65b2d16cb65b,0x4b65b0096cb65b,0x354155b2116cb65b,0x59c0139004e601,0x190020100804025a,0x1cce628230040201,0x40201233dc0201,0x40201008040201,0x119e0132190025b,0x11c08d00211c087d,0x10ca04020100804,0x11c2e47088442229,0x2808040511c2e47,0x28140a14994ca29,0x194520a02010140a,0x194140a050285265,0x10140405010ca04,0x32828ca0a]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_16 : List (List Nat) := [[w49,w67,w104,w221,w251,w271],[w27,w104,w136,w174,w221,w243,w266,w271],[w27,w47,w104,w136,w174,w221,w243,w271],[w13,w27,w104,w136,w174,w243,w271],[w88,w104,w136,w174,w221,w243,w251,w271],[w104,w121,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w225,w243,w251,w271],[w104,w127,w136,w174,w243,w251,w271],[w104,w116,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w221,w229,w243,w251,w271],[w104,w174,w221,w236,w243,w251,w271],[w104,w136,w174,w206,w251,w269,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_16 : LevelN true n106_T 7 n106_d7_16 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x11a004038103007,0x1940804020100818,0x3400e11088445204,0x280807680600e17,0xa40e65038601407,0x10080a0381c0e07,0x1c142932994520a,0x280865021941407,0x1940e07050100e07,0x2ecc8252d990c8ba,0x1901425320884a64,0x7cec0a050080464,0x3c1e0a2dd6c145b,0xe41e0102800021e,0x186b800028000a61,0xa010f25c0201,0x1daba05001801c01,0x3dca01000ac02e4,0x7c1601000041e0f,0x4020100805c801,0x10020100d780201,0x40e0132190020f,0x7cc201008040c01,0x4c060008005601,0x225128040425,0x4020100804021f,0x40e0100806be01,0x40201008040c01,0x1813a0100014029d,0x184c00100b680a08,0xa01011dac01f,0xac021f30980c001,0x40201301800200,0x40201b08040201,0x303818040502,0x18020103804021f,0x4ec1f3b0040201,0x3c1ee40087c0201,0x41e01008040201,0x806c80f]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7_17 : List (List Nat) := [[w66,w104,w174,w221,w243,w251,w271],[w104,w108,w136,w174,w221,w243,w251,w271],[w13,w26,w104,w136,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l7_17 : LevelN true n106_T 7 n106_d7_17 :=
  levelStep_fast (nl := 97) (nx := n106_x6) (hintWords 512 7 [0x4c007203cec76,0xac002b003901e1f,0x1900849021241efe,0x3c080f05192c40a,0x180c0703990c804,0x80b4c0301c0e06,0x58cc060008080801,0x4660a325900225,0x41e01008043e01,0x10087cec01]) n106_cfg n106_l6 n106_len6 rfl (by decide +kernel)
def n106_d7 : List (List Nat) := ((((n106_d7_0 ++ n106_d7_1) ++ (n106_d7_2 ++ n106_d7_3)) ++ ((n106_d7_4 ++ n106_d7_5) ++ (n106_d7_6 ++ (n106_d7_7 ++ n106_d7_8)))) ++ (((n106_d7_9 ++ n106_d7_10) ++ (n106_d7_11 ++ n106_d7_12)) ++ ((n106_d7_13 ++ n106_d7_14) ++ (n106_d7_15 ++ (n106_d7_16 ++ n106_d7_17)))))
theorem n106_l7 : LevelN true n106_T 7 n106_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n106_l7_0 n106_l7_1) (LevelN_append n106_l7_2 n106_l7_3)) (LevelN_append (LevelN_append n106_l7_4 n106_l7_5) (LevelN_append n106_l7_6 (LevelN_append n106_l7_7 n106_l7_8)))) (LevelN_append (LevelN_append (LevelN_append n106_l7_9 n106_l7_10) (LevelN_append n106_l7_11 n106_l7_12)) (LevelN_append (LevelN_append n106_l7_13 n106_l7_14) (LevelN_append n106_l7_15 (LevelN_append n106_l7_16 n106_l7_17)))))
def n106_x7 := toC16 n106_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len7 : 207 = n106_d7.length := by decide +kernel
def n106_d8_0 : List (List Nat) := [[w104,w162,w174,w221,w251,w271],[w72,w104,w174,w221,w251,w271],[w86,w104,w136,w174,w221,w251,w271],[w104,w136,w165,w221,w251,w271],[w49,w104,w136,w221,w251,w271],[w104,w136,w174,w207,w221,w251,w271],[w104,w136,w174,w214,w221,w251,w271],[w104,w136,w174,w221,w243,w251,w271],[w94,w104,w136,w174,w221,w251,w271],[w72,w104,w162,w174,w221,w251,w271],[w72,w162,w174,w221,w251,w271],[w100,w136,w162,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_0 : LevelN true n106_T 8 n106_d8_0 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x34040d010381c0d,0x501802010080402,0x34040d014101a02,0x2c2602058601618,0x2c280b0d008320b,0x6c300205838160c,0x3018180a0503802,0x82802060601c18,0x50181b0106c041b,0x481a0c07034280e,0x34040d0e808240d,0x381a0e0687c3c1e,0x80402068081a02,0x34040d010780402,0x80041d090081a02,0x38240e070483c1e,0x83a020f0081c12,0x781c1e07074041d,0x2c0a0d0283c1e05,0x141205068141605,0x80a09028340a12,0x8040208814220f,0x14140d068140402,0x341a05028901a0a,0x140a0d028340b04,0x140405128080a05,0x8040f028080425,0x140a0501014040f,0x140405078140a05,0x340a0d028400a0f,0x141e05010141e05,0x5c2e050b8300a10,0x81e02078081e02,0x381c0f0803c200f,0x881809070381c0c,0x24221104824180c,0x28140e0609c4e0c,0x241c0e11038120e,0x9c4e0e048442209,0x24120e050281c0e,0x244e09110241222,0x242209070881c22,0x881c11048441211,0x482e1213838140a,0x285012090482417,0x38422914848500a,0x48300c0c0481c22,0xa4182805028500e,0xa02e0a050382e29,0x605229090a0140a,0xa014280c0281412,0x281c0a05028140a,0x8040201008520a,0x80402010080402,0x80402010080402,0x80402010080402,0x241209010080402,0x3c040f010080409,0x3c0402010080402,0x2c140a0583c1e0f,0x81202048080402,0x241202010080402,0x241209048241209,0x440402010080428,0x80402078080402,0x8040207808040f,0x3c1e02010080402,0x80402010081e0f,0x80201150a80202,0x80401010080402,0x80402010080402,0xa85401008080401,0x28040a010080201,0x2c0402010080401,0x4140a0082c1e0f,0x41201048040401,0xa8022a008a80202,0x40201048045401,0x8040101008040a,0x8020a01008020f,0x80402010080411,0x3c020200808040a,0x7c480c07090020a,0x3c4a01150a8020e,0x901a0c010044a0f,0x3c1e0c080340202,0x4020a050042010,0x941e0f12804542a,0x41a1f058381a01,0x2802100783c200b,0x4540115004020a,0x480209008480209,0x384401150045401,0x41c01070040222,0x440202128441e02,0x4140f078281e0f,0x4140a05004140f,0x28140a0783c1e0f,0x341e2c010081e01,0x3c580d068080410,0xac122b06834162b,0x80409158ac5612,0x80402088ac222b,0xac142b158ac0402,0xac560d01090560a,0x81a02158345602,0x8040201008040d,0x81a0206808042c,0xac042b068ac1a0d,0x34582c06834040d,0x48042b068ac1a2b,0x38242c16090041f,0xb0040e09038240e,0x903e020f8084802,0x60000d028b0482c,0x4050b8001a05,0x340a02000340a1b,0x160a000a0142800,0x38000d02838000d,0x142400068142e00,0xcc000d0282c000d,0x1a05060001605,0x340a0e000340a1f,0x2e05068141c00,0x34040d000480a0d,0x741a0b068020c02,0x78001a068080019,0x1c0d068003c0d,0x480a0d000381a0d,0x142405090140405,0x90041709014240e,0x381c02070083e02,0x34180e068901c24,0x2c1a1f058481a12,0x360e1f0687c1c0d,0x2c240b0c0381a0e,0x6816260582c260b,0x2c1c0b0702c3e0b,0x7c242e058b4240b,0x38240e090381c12,0x2c1c0b0f82c3e0b,0x8001f0707c1c0e,0x30000200030000d,0xe0001f0f8001c0d,0x30040006030000c,0x1a0d068300400,0x340402000300039,0x70001a068e8001c,0x342f0d0000402,0x500c14000680c02,0x341800060347400,0x70001c030000c,0x685e00840083402,0x3c0c0f000180400,0xe004001c8001800,0x30700603070041c,0x18040c1c0e4700c,0x3018021c8083e06,0xc030e40c0c]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_1 : List (List Nat) := [[w86,w136,w162,w174,w221,w251,w271],[w104,w123,w162,w174,w221,w251,w271],[w37,w104,w162,w174,w221,w251,w271],[w104,w125,w162,w174,w221,w251,w271],[w104,w130,w162,w174,w221,w251,w271],[w7,w104,w162,w174,w221,w251,w271],[w104,w133,w162,w174,w221,w251,w271],[w104,w136,w151,w174,w221,w251,w271],[w104,w136,w151,w174,w251,w271],[w22,w104,w136,w174,w251,w271],[w104,w136,w156,w174,w221,w251,w271],[w104,w136,w159,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_1 : LevelN true n106_T 8 n106_d8_1 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x181a06070341a05,0x181a05068340a0d,0x14200d080140c0f,0xf80a0d028140a05,0x340a0d028301a0d,0xac0c0d028341a06,0x181a05158181a05,0x340c2b030340a2b,0x1456060a0182806,0xac0c0d028ac0c0d,0x941a3e030140c05,0x184a06068f80d09,0x181e0d0303c0c0d,0x142c05030340c0d,0x4280a16030180a3e,0x180c3e0b8580a16,0x1a16331f1207c1f,0xc1a030100c0c48,0xc1a0d028340602,0x1406050180c0603,0xc1a05018143803,0xc1a0d248140605,0xc304a0100c160b,0x501a0d01808940d,0x341a030c0342803,0x1240618068340618,0x1241a4a01848920d,0x1241a49069241a30,0xc940324834920d,0x38061201848064a,0x128604a0c0480612,0x7c1c30250c09430,0x201a08010203e0e,0x201a0d24808100d,0x20364901020160b,0x50920d04008920d,0x1241a08861242808,0x340a0e24834100e,0x14100804020100d,0x1410050d0200a08,0x24920504014100d,0x241a0b049241008,0x3412490682c930d,0x341a49069241a49,0x124104904124920e,0x124100e248209208,0x2c3e0b0f82c3008,0x7c1c1f07038160e,0x140405010140405,0x140a05058080a02,0x140402028080405,0x81a05010140402,0x141602028140405,0x5c0a02028600a02,0x500402028080402,0x80405870080405,0x140a0e010080a0e,0x140402028480a0b,0x2c0a230102c0402,0x38160b0282c0a1a,0x140405058141605,0x380a12029400a02,0x6404020b8480a51,0x80402010080402,0x34040528144a00e,0x341a05010181a06,0x140a05068340a0e,0x681a05068141605,0x340a0d068140c06,0x181a05068340c05,0x80a17030340a18,0x180406068143606,0x141c0606814160b,0x180a06028380c0d,0x341606878941a0b,0x3c0c0f030184a06,0x480a06068181a06,0x142406030141605,0x18161709014240e,0x381c0b0702c3e06,0x500a02030181c06,0x828050a01a200d,0x142806068500c0c,0x80c17028500c18,0x1804150a0183615,0x181c140a018160b,0x141a1e028382814,0x142a05058140a05,0x342805030182814,0x180a06028141a05,0x180c0d0a8181a0b,0x181a14030180c14,0x1416050a8140c0d,0x14240e028500c06,0x2c2a06030542e12,0x1828060a0541615,0x1404070681c0405,0x140a05068340a0d,0x301a05068141605,0x1c0e0d068141a05,0x1c1a05068340e05,0x80a17038340a18,0x140407068143607,0x4440e14028500e0d,0x1c0a070282c1607,0x341607890a01a0b,0x1c0e0d038345007,0x480a070501c1407,0x142405090141605,0x7c16170901c0e0e,0x381c070382c3e0b,0x804020107c0e07,0x80402010080402,0x80402010080402,0x80402010080402,0x940402010080402,0x80402010080402,0x8041101030040b,0x241209048241202,0x2c0402058080402,0x2c4a0b010083202,0x2c16280582c160b,0x8120201008160b,0x80402010240402,0x9404020103c0402,0x80402050080402,0x240409010080428,0x241209048240402,0x80428048241209,0x84a02010084a02,0xa00402010a00402,0x4c1602128944a25,0x80402014181a02,0x961002048081a02,0x340428014241a02,0x240419059601602,0x43c1a0986834260b,0x2e240d0982c4a0b,0x2404090104c1628,0x85002128084a02,0x44c1218048941228,0xa04b158a0601228,0x2c220b0882c2225,0x4422111182c2223,0x28220f0883c2211,0x341619058341411,0x3cc4110c0342219,0x441a0a051881a0f,0x2c1e0f068441a0b,0x441e1105828140d,0x45c3011054582218,0x680c0d078281f18,0x340c02120681a06,0x601a24068340406,0x18480b12034160d,0x901a24068340c0d,0x30340b030400c0d,0x181a02030501e06,0x1816060d02c0c0d,0x500c14058180c1a,0x700c0d030341606,0x240c120c0480c09,0x18221a08818040b,0x18341a0582c0c02,0x60171903028720a,0x70300603070161c,0x18171b0c0e4311a,0x470340b1c82c3e06,0x1c1b1e030e40d1d,0x1c0401070340e0c,0xa8020d008080e0d,0x3016330682c022a,0x1c1a0700834180d,0x301607068041a01,0x40401070280e0c,0x2c0e0e058045407,0x40e0d038343407,0x2c020e038381607,0x42401090041201,0x440211038080209,0x41e070d0040407,0x4160b00c7c0e0f,0xa8022a008a8022a,0x2c1c01008041c01,0x40e0700868161a,0x81c0e01]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_2 : List (List Nat) := [[w104,w136,w162,w165,w221,w251,w271],[w49,w104,w136,w162,w221,w251,w271],[w104,w136,w162,w174,w221,w243,w251,w271],[w15,w104,w136,w162,w174,w221,w251,w271],[w104,w162,w174,w197,w221,w251,w271],[w78,w104,w162,w174,w221,w251,w271],[w100,w162,w174,w221,w251,w271],[w104,w162,w174,w221,w251,w258,w271],[w86,w104,w162,w174,w221,w251,w271],[w86,w162,w174,w221,w251,w271],[w104,w146,w162,w174,w221,w251,w271],[w41,w104,w162,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_2 : LevelN true n106_T 8 n106_d8_2 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x380a0c248381c05,0x14920e070141c0e,0x1c00a6f248300a2e,0x4280a0c028301805,0x301c490281c0e0e,0x1241c49171241c49,0x380a71248380a1c,0x14384907014b249,0x38920e03964920e,0x1241249071241c07,0x164de09248b8922e,0x44b26f089262609,0x9c931a340249316,0x1241c072c9244e1c,0x1c4920e248280e0a,0x1243849171bc922e,0x1bc386f0c060301c,0x4801c0e0381cde71,0x11c8e12070380e07,0x600e18038608e18,0x1c3007090483047,0x17c24182f8603012,0x3830180c0483012,0x5c8e18038482e47,0x11cbe120911c1c12,0x11c2e470605cbe17,0x600e470381c2e17,0x5cbe180385cbe18,0x11c30070b91c3007,0x600e17038600e17,0xa0305f0c01c2e07,0x45c14182f8280f14,0x6052078d8605007,0x280e0e038600e29,0x17cea5f0c01c1407,0x1c1c0e0381cbe75,0x7c1c240f8901c07,0x1400050007c3e0e,0x90490b06030180c,0x38ec0e0e038c20e,0x2cc200068380a61,0x381661000341c05,0x381c0e071842814,0x4544a61008a85401,0x434258c03cc20f,0x6a421a05984001a,0x3e3b1c3602c0200,0x281401308401e6c,0x383812248489201,0x6c041b010381d20,0x180c060381cec76,0x340a06000180e07,0x500c06060000c06,0x1816000302c0006,0xc0f030041a06,0x680c0607800020b,0x183606248182449,0x18480e030180c02,0x900c1e0f8184806,0x7c0c06030181806,0x182a06280183e06,0x7c0c1f030180c06,0x940c01150180206,0x180c0f078180c25,0x181e060301a3c06,0x181c0e008280c01,0x340a07030180c1f,0xc04030c008060d,0x340a0306834060d,0xc0a0c018146603,0x30060d0280c1a05,0xc1a08040340605,0xc1a08058201a03,0x141a0d02834040b,0x340a0d028340a0d,0x601003010080605,0xc3008018206603,0x2006080600c1024,0x6c060d040080618,0xc28089100c0408,0x34100c018341014,0x84802068201c03,0x901833010cc0433,0x34060d0680c480c,0xc1a080580c1608,0xc36080100c0402,0x50100d01808100d,0x201a030e0202803,0x340a0c04034060e,0x8060d01808060d,0x300605018140618,0xc0a03068140605,0xc1a08040340605,0x34920d181241a02,0x1241a49069241a49,0xc10330185c1003,0x3006081200c4808,0x860020b8200608,0x901830010c00430,0x30052306030480c,0x30040206030040c,0xa080c120300402,0x70343a0e030040c,0x6804190d06a4802,0x30180c060e82814,0x50281c010703202,0x30180c06030181c,0x818020c8082802,0x30280c0a030180c,0x140a05028343c05,0x500402028080a02,0x501a050a0140406,0x180a05010140504,0x342a06068080c05,0x182806030340c06,0x182806058181a06,0x540a06068181a0b,0x142806030140405,0x600a14030500c17,0x82e170285c1805,0x500c02010540c06,0x82a020d8540406,0x500c14010080c15,0x382814030302806,0x340a140a0142806,0x141a05058141605,0x900a0d028600a0d,0x81a05120340405,0x341a05010080402,0x340a24068340a24,0x900a0d028900a0d,0x81a05120081a05,0x304802010340a24,0x900414010082805,0x141a05120081a05,0x340a0d010140a05,0x342805068340a0d,0x5c0a05068141a05,0x1448050a0140405,0x5004170b8142e0c,0x906602198084802,0x34280e068504814,0x34480d12036200d,0x34180c120901a24,0x342e0d0b8901a24,0x49c1b26198364a33,0x36540d948502928,0x702e1c0b8cc1a0c,0x302f2b0e05c2814,0xcc32140a0ce5817,0x50181496864660c,0xc04030680c0403,0x3406030c05c0a0d,0x140605018340603,0xc2e05018143803,0xc3018248140605,0xc304a0100c160b,0x50301c01808941b,0x6038030c0602803,0x2c92180c0380618,0x60940b018609218,0x609218248606049,0x12806490c1243049,0xc30030c00c9403,0xc094180c00c301c,0x70604a18128604a,0x341002040710080,0x603049010201a08,0x6c92020402c1608,0x1243008011243008,0x60112e248501014,0x165e490c0201c49,0x20100d040202412,0x68100504014100d,0x200a080b8141005,0x2c920b040609205,0x2c9330168601618,0x12430490c0609218,0x12492830c0609218,0x209208248209208,0x2c3008248226249,0x68168305868161c,0xe20d0732]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_3 : List (List Nat) := [[w104,w151,w162,w174,w221,w251,w271],[w104,w151,w162,w174,w251,w271],[w22,w104,w162,w174,w251,w271],[w104,w156,w162,w174,w221,w251,w271],[w8,w104,w162,w174,w221,w251,w271],[w104,w159,w162,w174,w221,w251,w271],[w104,w162,w163,w174,w221,w251,w271],[w44,w104,w162,w174,w221,w251,w271],[w104,w162,w164,w174,w221,w251,w271],[w104,w162,w174,w221,w251,w267,w271],[w10,w104,w162,w174,w221,w251,w271],[w48,w104,w162,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_3 : LevelN true n106_T 8 n106_d8_3 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x80402010080402,0x80402058080402,0x80402010080402,0x80402010080402,0x80402010080433,0x8041801008040b,0x80402010083802,0xa6602010082802,0x4d00402010380402,0x8942d0582c164a,0x8320205808040b,0x2c160b058681602,0x8160b0582c340b,0x80419010600402,0x1466a4a0c128a04a,0x640402014d8304a,0x804020c8080402,0x1426e1901008043d,0x34040201008a051,0x81a02068082706,0x340525068081b24,0x6004190c82c1a02,0xa74029c80a7002,0x60260b0c4ec043d,0x2c340b9e0681730,0x4c163d05cf43413,0x6283400c4fc313e,0x5107a3da1d08303d,0x4c320b05834161b,0x6c161b05860161b,0x641a0b0d82c360b,0x64c40d0c0342e26,0x1881a6293034c40d,0x2c340b0c02c300d,0x514166205868161a,0x1883148a38628c18,0x9296623152a9218,0x80c0d030303402,0x68340d070681a0d,0x901a0b068601a24,0x340c0d03068480b,0x34480d124a24e0d,0x600c1c0e0502806,0x18040b0e0183018,0x2c0c020306c341b,0x38cc0e03068340b,0x2c0c18030629806,0x18340b034f0341a,0x1828060a02c0c1a,0x60160633018340b,0x70300603070161c,0x18174e0c198314d,0x53c340b3302c3406,0x80d51031980d50,0x502806880342814,0x183414030300414,0x702814030602814,0x5428060d8540406,0x5028060582c0c02,0x781b520a0500c0e,0x54160d0c034481f,0x1828060a0501615,0x901a24948501a14,0x6816060c018300d,0x182806030682a06,0x1d00c1a0a02c0c0b,0x18280b0a8541606,0x60e8180e0702806,0x541615030182b53,0x182806aa0502a0b,0x80e0d038081814,0x342e0e070341a0d,0x3016330682c1a18,0x1c192a068301a0c,0x381c07068340e0d,0x1c30180c01c381a,0x6c341b03808161c,0x6828070d0680407,0x60160b03d540e14,0x4f4341a0581c3007,0x1c341a038681607,0x380e0e0581c0e1a,0x260161a0c02c1607,0x1c0e0c060613018,0x2c340b0d02c1818,0x300e07060300e07,0x806020182c0405,0xc18020100eac02,0x1406030180c0602,0x1406050100c0a03,0x80605018140633,0xc0403059241649,0x892020100c9249,0x2c920b2482c920b,0x83602019241649,0xc28020100c0402,0x380402018700402,0x830024c0080403,0xca003010080403,0x2603003288700618,0x80402010080402,0x81050289403802,0x200408010200408,0x2c04020402c0402,0x200402010600408,0x55c0402040500402,0x80408070080408,0x201008058080558,0x81002040081008,0x2004080b8081002,0x8044a040209402,0x2c160b0102c0402,0x8040b0582c160b,0x2094020c0080408,0x209408ac928104a,0x80402010080418,0x144a15a01008049a,0xc0403170800a50,0xc060d01808060d,0xc0a030280c0603,0x14061c0280c0a1c,0x12416490e00c0a03,0xc92490182c061a,0x709345181267c4a,0x124f2494c1242849,0x6c9402018502803,0x603018011283603,0x701c03071e43803,0x60284a019280698,0x7006180c0500614,0x128604a4c0600618,0x503830250c09430,0x2010120f0482879,0x202a08120201018,0x502808030501050,0x202808060500408,0x90115b0a0341002,0x1400c08040604808,0x180c060c0540c18,0x2016080c0180c06,0x1830060c02c0c14,0x503014040541050,0x5030080a0202806,0x5430080c0203818,0x5010020a8540c06,0x1402a500d8540408,0x500c140a0500c15,0x50115dae0502806,0xc2808060382814,0x50075e068500602,0x1242803060082803,0x50061a2482c060b,0x50061b25008061c,0x5006140a018044a,0x1530140a00c1c14,0xc06240180c3e1e,0x500605018140624,0xc0a030a0140606,0x4fc9403249240605,0x18920624d186049,0x12806494e1253049,0x5028060a00c9403,0x6006180e00c2818,0xc09430030189498,0x200c1403050604a,0x8100d040341002,0x601608058603008,0x6004080a0501018,0x6030020c060101b,0x60100e0c060101c,0x201012090483818,0x202e080b8201008,0x5c101712020281c,0x603008040602e08,0x5030180c0603018,0x6030180c0603014,0x5010180c0203008,0x60101c0c0503014,0xb438140a0b43008,0x513a140e2785a9d]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_4 : List (List Nat) := [[w104,w162,w165,w174,w221,w251,w271],[w104,w162,w165,w221,w251,w271],[w49,w104,w162,w174,w221,w251,w271],[w49,w104,w162,w221,w251,w271],[w104,w162,w174,w207,w221,w251,w271],[w12,w104,w162,w174,w221,w251,w271],[w104,w162,w174,w214,w221,w251,w271],[w104,w162,w174,w221,w243,w251,w271],[w15,w104,w162,w174,w221,w251,w271],[w104,w136,w145,w174,w221,w251,w271],[w60,w86,w136,w174,w221,w251,w271],[w104,w119,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_4 : LevelN true n106_T 8 n106_d8_4 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x340602018381c05,0xc180c0100ebe1c,0x30060c01830060d,0xc0a030280c1803,0x14061c0280c0a0c,0x7016490e00c0a03,0x2c07600e0689213,0xe62492c9243803,0x1268e3024d00941c,0x38920c24870921c,0x1280403070380649,0x70941b01864361c,0xc281c0e00ec202,0xc30180c0703814,0x564941c019c4941c,0x6038030e0603803,0x601c0307060301c,0xc09430255881818,0x38380c18128604a,0x301c0e07030180e,0x30180c06032c60c,0x30180c06030180c,0x164380c07038192b,0x1c683350e59acb64,0x164381ca69669071,0x59ce21c060381c0c,0x70381c0e5a6d01c,0x1c4381cb5032c40c,0x3ad60c060381c0c,0x34100204030180e,0x603008010201a08,0x6010180c02c100b,0x60101b0c0081018,0x2028180c0200418,0x4818180c2603014,0x2030080b8202412,0x5c10170405c1018,0x202e170405c1808,0x6010180c05c1017,0x6030180c0603008,0x6030180c0603018,0x2130180c0603018,0x2603018041d43018,0x6030084c0603008,0x603018045881818,0x385a75168705a0e,0x60180e07030180e,0x6030180c05c3017,0x6130184c060ea18,0x381c17065881898,0x5c180c0b8302e0c,0x5c1c17064b02e0c,0x53831493a8628536,0x601c1806062a618,0x381c0c3adb4eb6c,0x8040c07038180c,0x8040201008040b,0x80402010080402,0x80402010080402,0x1280402010086602,0x2c040201128160b,0x80402010081602,0x2c2a15058081602,0x804020582c160b,0x80402010700418,0x1285a4a0a9280402,0x8056c16928a36a,0x804020d8080402,0x8056e01008040e,0x80402010080414,0x182a510adbc0402,0x80d70010080402,0x180406060080402,0x80c0b030080c0b,0x83802010183002,0x80c14010180402,0xae202010181c02,0x80402010081602,0x80402010080402,0x804020a0080c06,0x80406058189402,0x180c060302c0406,0x80406058181606,0x1282806031280402,0x8056d16928a21c,0x80414010080406,0x80c51030500402,0x80402010081602,0x80402010080402,0x80402010080402,0x80402010cc0402,0x804022502c164a,0x804020102c040b,0x2c160b0102c0402,0x8040b42a14160b,0x804020e0083002,0xb49450250080402,0x8182d25214184a,0x82802010080402,0x83602015c80402,0x81c02010080402,0x1410a85060080402,0x30480c120381c0e,0x300424060901824,0x30480d06008480d,0x4b4480c0a050180c,0x4c8c21c060901c24,0x18694763b50e6e1c,0x1843574059843573,0x186a8140a5429e0b,0x70ec1c060381c0c,0x703818ba870395a,0x3038140a0703176,0x30180e075ac181c,0xaf01b3b00aee0c,0x1d828760a5bc3676,0x381c0c070381876,0x3828140a050280e,0x5004060a0501c0e,0x502814035e41a14,0x1816060a0181802,0x602814030680c0b,0x5404060e0502806,0x500c020a8500c1b,0x7c3c24060502814,0x542a50120904824,0x180c0c0a0902850,0x904824120502814,0x1a8850030700c1c,0x180d510301a9615,0x1400c0e030300c14,0x500c060a1402a15,0x54180c07038180c,0x54a0b20a8182806,0x5028060a0502a50,0x140c0d030141c14,0x80c0f030080a0d,0x80a05028142005,0x180c02010140405,0x180a02028080a02,0x2c0c0f0302c0c10,0x140c05030140c05,0x2c0c06058180c06,0x181205030140c05,0x80a09030340a12,0x180406088142206,0x141406068140402,0x80a18028900c0a,0x6018050c0180c05,0x900c060105c3005,0x900c24198089002,0x341a06068340a06,0x940c05030140d04,0x3c0c06128140c05,0x140c05030181e06,0x141a05030181a05,0x80a0d028140a05,0x340a0d028080402,0x140c05030140c05,0x180a06030180c06,0x1404050b0140c05,0x142c0c028580c06,0x84806030082e16,0x184806120cc0448,0x400068000400,0x20e1f82800000b,0x34000d0007c001f,0x343c00068001a00,0x34000d000341a00,0x2c000f0f0000400,0x481200070343e00,0x800090f8480012,0x7c2200118443e1f,0x1a0d06de8041f,0x7c3e0a000283e0e,0x3e0d00034000d,0x78000d0687c000d,0x34000d000781a1e,0xb83e120f8483e00,0x481c0e0907c3c1e,0x7c3c1e0f838240e,0x781c1f0f87c3e1f,0x7c3c1f]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_5 : List (List Nat) := [[w72,w104,w174,w221,w251,w261,w271],[w64,w72,w104,w174,w221,w251,w271],[w72,w104,w174,w221,w251,w255,w271],[w72,w104,w119,w174,w221,w251,w271],[w72,w104,w174,w197,w221,w251,w271],[w72,w104,w174,w221,w251,w258,w271],[w72,w86,w104,w174,w221,w251,w271],[w44,w72,w104,w174,w221,w251,w271],[w72,w104,w174,w221,w251,w267,w271],[w48,w72,w104,w174,w221,w251,w271],[w72,w104,w165,w221,w251,w271],[w49,w72,w104,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_5 : LevelN true n106_T 8 n106_d8_5 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x1a000682c1600,0x3c1e000c8000b,0x343c2b000780032,0x34000d000001a00,0x6400058006400,0x8001e00008001e,0x2c1a00068001a00,0x7864320f02c6432,0x783c000f000401e,0x38240e090381c12,0x432190c86432,0xc8161d19008001e,0xc83c1e0f0c8640b,0x783c0007078641e,0x562b00078000e,0x8000d000340002,0xac5600090ac5600,0x643a2b05808001f,0x36f6021582c5600,0x3e2b158001a0d,0x34160b0007c562b,0x34000b058001a00,0x3c3c0f000341600,0x340000068001a00,0x1600068001a00,0x34000d00034001e,0x783c1f0587c240b,0x38240e090381c12,0x2c3e0b0f82c3c0b,0x7c001e0f8783e1f,0x6a00068001a14,0x78641e068780032,0x1a1e0f8003c00,0x1a0006800000d,0x3c32000d40032,0x3c00010001a1e,0x34000d000340002,0xc8401e1a8c86435,0x7800200f0783c32,0x481c0e090783c00,0xc8643219038240e,0xc804000f0000432,0x7864321a8c86a1d,0x78641e190383c1e,0x1c1e0f0001c1e,0x7801078287c001e,0x7c1a00068001a1e,0x1a0d0f8001a00,0x34000d0f0343c1e,0x8000d000080000,0x1a00068001a00,0x1a1e00034000d,0x1a00068001a0d,0x7c3e12000482420,0x321d0f87c0400,0x341b7c0107c3e1d,0x38001f0f838000d,0x7c241f0907c3e1f,0x381c120f8783c2e,0x783c1f070481c12,0x383e1f0f87c3e1f,0x341a050f8783e1e,0xc1a03040341003,0x34060d04034100d,0x141a05010141a05,0x8060d028340a0d,0x34060d018080612,0x14060501814060d,0x280060d0280c0a03,0x481003010080605,0xc2408018206603,0x2006080600c1024,0x74060d040080612,0xc3c08be80c0408,0x34100c01834101e,0x84802068201c03,0x901833012800433,0x140a140681448a0,0x140405190140a05,0x340a0d0f0143c32,0x141a050f0143c05,0x140a05028340a0d,0x780402028080a02,0x781a050f0140402,0x146405028080a02,0x5c0a1e028c80a02,0x1424050f0143c05,0xc804170b8142e0c,0x143c05010086402,0xc80432010746402,0xc83c320f0080402,0x141c1e0f014181e,0x780a0d028340a1e,0x16080d068141a05,0x80a0d028140a05,0x141a0d028343c05,0x143c1e028340a0d,0x900a0d028480a0d,0x81a05120340405,0x341a05010080402,0x140a24068340a24,0x140405120080a05,0x8041e02808040d,0x5c0a0501014041e,0x1448050f0140405,0x7804170b8142e0c,0x906602240084802,0x48040204078481e,0x200408068080408,0x81002040081002,0x80408010080412,0x8101f01008101e,0xafc02010201c02,0x96608042cc040b,0x486a35090080402,0x201008090dc6e12,0x81002040081008,0x80408010200408,0x2cc0412010081002,0x2cc102e598216608,0x80402010082408,0xd43e02010095e02,0x202414090486a37,0x786a32190d42408,0x78100d0f0786432,0x482412090783c08,0x901008090201012,0x2064081a8206408,0x8101e04008101e,0xd44808120201a08,0xc83c120f0206408,0x483c1204078101e,0xc86412040481020,0x203c08010c86432,0xc86a321a8746402,0xc83c320f0783c32,0x783c08c05fc3c1e,0x34101e040381c1e,0x201a12090202412,0x8100d040341002,0x742402040783c08,0x802412010482408,0x482408070482408,0x2010120c0482420,0x782412090482412,0x20241209048241e,0x5c1017040201008,0x202e08120203c08,0x482408090202417,0x80241e090783c08,0x783c1f090202408,0x78402d0faec3e1f,0x381c0c070383cbb,0x381c0e070381c2e,0x381c0e070381c0e,0xb8180c070381c0e,0x30180c06030180c,0x381c0e06030180c,0xb85c20171c4400e,0x385c0e100804020,0x381c0e388804181,0x381c0e076081c0e,0x482408090481a08,0x34100d04008100d,0x81012090200408,0x200412090203a12,0x2f8241e040782412,0x483012090382412,0x482412040481012,0x482412090482412,0x5c1012090482412,0x202e08090202408,0x5c10170405c1017,0x205a120b8202e08,0xb82412040b42412,0x482408170482408,0x482412040b81c12,0x381c2d168b45a0e,0x1c0e070381c0e]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_6 : List (List Nat) := [[w49,w72,w104,w221,w251,w271],[w72,w104,w174,w207,w221,w251,w271],[w12,w72,w104,w174,w221,w251,w271],[w72,w104,w174,w214,w221,w251,w271],[w72,w104,w174,w221,w243,w251,w271],[w15,w72,w104,w174,w221,w251,w271],[w104,w150,w174,w221,w251,w271],[w77,w104,w174,w221,w251,w271],[w10,w104,w136,w197,w221,w251,w271],[w104,w136,w165,w197,w221,w251,w271],[w104,w136,w174,w188,w221,w251,w271],[w104,w136,w174,w192,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_6 : LevelN true n106_T 8 n106_d8_6 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x482e12090482412,0x2f8242d090b42417,0x382e0e170397c12,0x38240e09038240c,0xb41c12070481c12,0x5c18170605c1817,0xb4ea2d0b8382e0e,0x381c0e070381c75,0x7d6602058081c0e,0x83e0201009661f,0x8040201008040d,0xdc6e1f0f8c8641f,0x8040201008041f,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010b40412,0x2cc3eb3192cc0402,0x8042d16acc6f81,0x804020e8080402,0x8058301008040e,0x8040201008041e,0x864371907c0402,0x3404020107c0402,0x80402010080402,0x80412010080402,0x80402010085a02,0x8040e01008041e,0x7d66020580b0802,0x7c040201009661f,0xdc3e1e190c83c02,0x80402010083e37,0x80402010080402,0x80402010080402,0x796632598080402,0x85a2d598dc40b3,0x83c02010080402,0xc86e320f0080402,0x2cc3e1f598081602,0x81a020f8080402,0xd43e02010080402,0x83eb95c87c3e35,0x80402010080402,0x80402010080402,0x80402010080402,0x82402010080402,0x8040201008042d,0x2e41cb30facc6ab3,0x80402010381cb3,0x7c0402010780402,0x80402010740402,0x80402010380402,0x301c0e1aae5721f,0x7c3e1f0707c1c1f,0x343e0e070343e1f,0x7c3c0e0f07c1c0e,0x30480e0f8383e0e,0x903e24060901824,0x341802120341802,0x90480c0f0781824,0x7c40760f838480e,0x6184020096144020,0x801c200f0784012,0x381c0e0703b040e,0x1d8041f0e9d8041f,0x1d83e1e3b0783e1d,0x381c0e0707c1c1f,0x381c1e0f0783c1e,0x7c3c1e190783c0e,0x780432068783c32,0x7864020f078640d,0xc8401e0f0c8241e,0x8641e190746402,0x901c1e0f0783c32,0xd43e1f0f87c281f,0xc83c320f0d46432,0x903e1f0f87c3e1e,0xd464321a8904824,0x903c1e190c8481e,0xd464321a8904824,0x381c0e0f0c8641e,0xc83c32190381c0e,0x786435190d43e32,0x81c1e0f078641e,0xac040e15808180b,0x80402010081202,0xac042b010ac042b,0x442202048601609,0x2c180b1202c4402,0x24040904808160c,0x24300c048601218,0x82202088081818,0x901824060440411,0x24040e068301a02,0x82211010241a12,0x341c0d0f834480d,0x8040901034040e,0x81a02068080402,0x8120901034040d,0x481c09090242409,0x440411010382409,0x38480e088082202,0x80603018080624,0x8582030280c0a03,0x30c12c101b081203,0x30406c16080d82c1,0x900a031201406c0,0x140605018241203,0x3000a030280c0a03,0xc0a05018144803,0x158605048142205,0x1406c402b100ac1,0x1406056080c0a03,0x840a0302b0006c1,0x242209088242209,0x1406c360b0d8211,0xc040306014060c,0xc060c060080622,0xc0a030280c1209,0xd4005018140605,0x880a220280c54a0,0x385421150380603,0x141205088145c03,0xa80a44151100a44,0x3084409018301803,0x88062204b080619,0x48242a1130406c1,0xa82203088a81203,0x9c0627150880609,0xc142a0600c442a,0x44121104830540a,0x280442a15024222a,0xc0402018a818a0,0xc06030180c0402,0x80602018080602,0xc0402018080803,0x80602018080602,0x100403018100803,0x804020182c080b,0x2c160b0102c0804,0x8060b0582c160b,0x81203060081203,0xc04090200c0403,0x100604018080802,0x105004018101203,0xc1e040100c0402,0x280802018940802,0x80802140100403,0x944a04010100404,0x3407220680c4a25,0x806030180c077d,0xc12030100c1a03,0xc1ac101834060d,0xc1a030680c1a0d,0x2c560d0180c1a2b,0x34560d0580c1a0d,0xac56c115b041a2b,0xc120315834560d,0xd8209018304212,0x3040612018480602,0xc24126080d8212,0x806210900c2422,0x3404330880c22c5,0xc1479c380c1a0d,0x8982c119e27100a,0x3071422628ccf233,0x898279]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_7 : List (List Nat) := [[w104,w136,w174,w195,w221,w251,w271],[w104,w136,w174,w197,w221,w243,w251,w271],[w104,w142,w174,w221,w251,w271],[w104,w124,w174,w221,w251,w271],[w104,w136,w174,w187,w221,w251,w271],[w104,w114,w136,w174,w221,w251,w271],[w104,w153,w174,w221,w251,w271],[w76,w104,w174,w221,w251,w271],[w104,w136,w190,w221,w251,w271],[w80,w104,w136,w221,w251,w271],[w93,w104,w136,w174,w221,w251,w271],[w86,w97,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_7 : LevelN true n106_T 8 n106_d8_7 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x4180d018301a03,0x802010600c060c,0x2800403113001a03,0xc1a030680c1201,0x2801a0d00834060d,0xa85401068054003,0x4f160b158340201,0x341601076301a0d,0xac1a2b068ac1a2b,0x45601068ac5601,0x240212008381809,0x4422a008300401,0x3000221150045471,0x4021200830022a,0x44e202008841812,0x31f0e01010cc2201,0x34038ec683c020f,0x280027119b1c660d,0x3140a0c780402a0,0x45401120301801,0xc1a2a0280c0201,0xa8540c060a8182a,0x14562a308a8541f,0x200622150a8542a,0xa810221500c242a,0x94542a110a854c1,0x230e01018a81e2a,0x411901500c1a2a,0x3c542ac5088540d,0xa8558f008a85410,0x100404150041c2a,0x304542a500a8ec22,0x8180b010a8542a,0x85602158081c2b,0xac042b010080402,0x481612158085602,0x2c24020582c040b,0x81612058481612,0x4848120e0085a12,0x8181206048180c,0x30040c010640424,0x301a0212030480c,0x34040d010381a02,0x81a02010080402,0x481a0d01034040d,0x34040d0c008240d,0x601a18068601a18,0x902420010b42402,0x38240e090381c12,0x81c020f8084802,0x140a24070901c0e,0x140a05120140a24,0x80a0f028080a05,0x80a02028082005,0x140405010080a02,0x140a05028140a02,0x2c0a0d0282c0a0d,0x159405010143005,0x240a18028600a18,0x141a05048142405,0x1424ca028080a12,0x480a12060142412,0x440a11120080a0c,0x300a02010080402,0x84824050141424,0x30040c0109004ca,0x200408650919424,0x81002040081002,0x201008010081002,0x80408010081008,0x200408010200408,0x81011010081002,0x240408010202202,0x81809010200408,0x202202010200402,0x440402040440402,0x201009088080408,0x82202010080409,0x2c160b0582c160b,0x24040204008040b,0x241009040241002,0x80428040241009,0x80411010080402,0x2c0425128944a02,0x85602070ac040c,0x300402010080409,0x85002c88ac0425,0x16004090c02c122b,0x94161f01064160b,0x24040b1402c3e0b,0x243009128240409,0x94040c0c024500c,0x305002140084a02,0x34180b010945025,0x8120d05824040e,0x2c4a0b06808160b,0x81a02058a0160d,0x940402010080409,0x81a02140081a02,0x481225048081209,0x81c12048a01c09,0xa00428010940425,0x301602128a04a0e,0x240412010302402,0x84a02010080402,0x2c1217010a00424,0x48040b058081212,0x2c500b0902c4a0b,0x244a09010241202,0x302409140301212,0x85002128084a02,0xcc0425140941828,0x83e09058240409,0xb41225048081209,0x8182d048a01809,0x8040c0f808180b,0x84802128080402,0x82211010cc0428,0xa0161f05894161f,0x44041101044040b,0x84a28128302202,0x804101283c1e02,0x94160b0582c1a25,0x484a25128241225,0x3c220f010081209,0x940402010080411,0x944a0a128284a0c,0x84824010901602,0x80402010240424,0x84a020103c0402,0x243e0b048900428,0x3c1e250103c1e02,0x24040b1402c3e0b,0x244a09078240409,0x8040c16824500c,0x81e0207808040f,0x941e25078304a0f,0x347c3e0683c1e0f,0x441e02200344840,0x34040201008220f,0xac4a3e010907e3f,0x10004251f0940591,0x944a02129000425,0x84a0f0103c1e02,0x1001a3e200940425,0x94040d0783c4a02,0xf87e3e068f81e0f,0x1001e40011008002,0x302e401f8308025,0x81e02078081e02,0xf1283c4a0f]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_8 : List (List Nat) := [[w97,w104,w125,w136,w174,w251,w271],[w104,w136,w165,w221,w234,w251,w271],[w49,w104,w136,w221,w234,w251,w271],[w12,w104,w136,w174,w234,w251,w271],[w104,w136,w174,w221,w228,w251,w271],[w104,w136,w174,w221,w232,w251,w271],[w104,w136,w174,w221,w234,w243,w251,w271],[w104,w140,w174,w221,w251,w271],[w104,w129,w174,w221,w251,w271],[w104,w136,w174,w221,w227,w251,w271],[w19,w48,w104,w136,w174,w221,w251,w271],[w81,w104,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_8 : LevelN true n106_T 8 n106_d8_8 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x80402000080400,0x2028080058,0x400010001602,0x80002028000402,0x400010080025,0x80002010140002,0x2000000405,0x80005000140002,0xa00128140005,0x140a05058080a05,0x80a02028080a05,0x240a09000140405,0x2c0005000940a00,0x141600028005005,0x141209028240a09,0x144a25128945009,0x140a0c028141805,0x241841028440a11,0x241205048142241,0x1040a41029040a41,0x142205088140a05,0x141c05208142205,0x1180acb028440a11,0x141405050148805,0x240a11208142209,0x142205048142205,0x1041411088440a11,0x3308211089042211,0x6488211208448211,0x1042205139042205,0x440a0a208440a0a,0x108c0a0511b260a,0x11c08d0021780847,0x102404020100804,0x194081702028080a,0x11cbc11088442e04,0x282e5e0b91cbc17,0x28505e051781404,0x178145e23978ca5e,0x48bc5e02010bc0a,0x11c305e050101404,0x28140a05340ca65,0x17814042f0281404,0x178085e021780994,0x2808292f0280995,0x10145e05010145e,0x8046505194140a,0x80402010080402,0x80402010080402,0x80402088080402,0x80402010080402,0x80402010080402,0x80402010080402,0x804095a02c1202,0x3c1e0f0103c0402,0x8040b05029680f,0x241e09078240402,0x805946882414cc,0x80402078080402,0x8040f0783c1e02,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x345611010080402,0x80402010080411,0x3c0402078081e02,0xac140a0683c1e0f,0x80402010080402,0x3c220201024040f,0x5c220ac90441e11,0x8c0402010080595,0x80402010080402,0x80402010081e02,0x82202010080402,0x3c04020103c0402,0x81e0f0783f2c0f,0xa80202010080402,0x4040201008022a,0x80202010080402,0x80401010080402,0x4542a008080202,0x80401010080402,0x3c1a0200828040a,0x4020a05004560f,0x280202008a8022a,0x45401010041201,0x28020100828022a,0x40402010080401,0x80202010080402,0x80401010040402,0x8020a01008020f,0x3018010503c0211,0x81e250783c1e24,0x3c3e60300140405,0x4160505815a40f,0x100a04028a8022a,0x3c1e0a3264c1464,0xb2e020883c0802,0x8c80f0503cc804,0x6600411078100401,0x6581e60088040802,0x3c020f0803cc00f,0x3c1e0f07828020a,0x8180b0103c140f,0x82202158081c2b,0xac040f010080402,0x601611158081402,0x84611088980411,0x28140c0583c1e1a,0x3c220208844040b,0x60220a060443011,0x44041101044040c,0x81e0a078302202,0x34040e06808180d,0x80402010082202,0x34040a01034040f,0x442202088342411,0x281a1f0783c1a02,0x440411088081c0a,0x44140e08848220f,0x82202088081c12,0x3c140f070440411,0x84824010904802,0x8040f010440424,0x81e0f010081e02,0x81e02010401e02,0x444802050081e02,0x82211010443e33,0x3c1e0f0783c1a0f,0x283e0f0783c1e0b,0x44041108808660a,0x481e090883c1e09,0x281811078441e11,0x442202010301811,0x442202088440402,0x440411010442202,0x3c1e33078080402,0x3c1e0f0783c140f,0xcc100801020000f,0x202408040081000,0x2010180c0201008,0x201008040202412,0x2ec100f0403c1004,0x200008040005408,0x101008040340000,0x2014080180c0808,0x10100804020109d,0x4422030400c08d3,0x140405010080a08,0x80a0b028080a0b,0x81205010141205,0x80a25010080402,0x145002010141402,0x140a02028140405,0x80a02028080a05,0x140405010140405,0x140405028140a05,0x2c0a0b0283c0a02,0x140405010141605,0x141209028240a09,0x80425010085009,0x3c4a02010080402,0x1e25]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_9 : List (List Nat) := [[w82,w104,w136,w174,w221,w251,w271],[w83,w86,w136,w174,w221,w251,w271],[w83,w104,w136,w165,w221,w251,w271],[w49,w83,w104,w136,w221,w251,w271],[w12,w83,w104,w136,w174,w251,w271],[w83,w104,w136,w174,w221,w243,w251,w271],[w104,w158,w174,w221,w251,w271],[w74,w104,w174,w221,w251,w271],[w104,w136,w194,w221,w251,w271],[w79,w104,w136,w221,w251,w271],[w104,w136,w174,w231,w251,w271],[w84,w104,w136,w174,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_9 : LevelN true n106_T 8 n106_d8_9 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x2c0a02008080405,0x40401058140401,0x80409008080209,0x8020f010080202,0x140a28010044a02,0xa85401010140a02,0x140405010140401,0x40202028040a02,0x80a0202804542a,0x141401058141605,0xa8022a008a80201,0x40201048045401,0x80202010080428,0x14020a050040202,0x141e05080404a05,0x144a05068140a11,0x944a02028140a05,0x941e05078941e05,0x140a25028940a25,0x140a05028140a05,0x940411028441a0f,0x340a3f028080402,0x141e05028140a05,0xf80a3e0283c0a02,0x140405200147c05,0x147f99028940a0f,0x940425078082e17,0x3c4a0f0103c040f,0x240a11048141e25,0x141c0504814e205,0x240a09028240a09,0x9c1209028241241,0x241205388241205,0x140a28048240a0a,0x240a05060140a0c,0x240a09208141205,0x1040a0c208241841,0x140a41029073205,0x240a05048141205,0x14de05378148205,0x141209029bc0a0a,0x241205048141241,0x2482d4049045009,0x6685009208248209,0xa0505e210a0140a,0x11cbc282f0485017,0x1788e5f2f91cbc47,0x5c86430b978140a,0x178140a2f0241209,0x48be282f060be28,0xa486282f0a0505e,0x28505e3a90c505e,0x17cbc2814028bc0a,0x178505e0b91cbc17,0x10c185e0505cbc0a,0xa0bc0a2f05c8e5e,0x10cbe472f028145e,0x28bc5f05028505f,0x178145e050a0bc75,0x8044305028500a,0x80402010300402,0x80402010080402,0x80402010080402,0x80425010080402,0x80402010080402,0x80402058080402,0x80402010080402,0x80402010084a02,0x80402010080402,0x80402010080402,0x241202010080425,0x2c160f0782c1209,0x2412090482c160b,0x945009048241209,0x7c4a0f0783c4a0f,0x94022a150043e25,0x64ec25010040a25,0x943201128084a05,0x1d84a25078401e25,0x943e0c008281401,0x1404050103c480f,0x2c0a25300304a60,0x16c2e050b8141605,0x1d822021416f3428,0x941411010940423,0x3c1e0a050284a76,0x30160207828140f,0xac042b010385602,0x82802010080402,0x2c302b010ac042b,0x68040b058081618,0x2c180b0602c280b,0x50281c010703002,0x30300c0c0301818,0x818020c8082802,0x34041406050180c,0x341c0207034180e,0x81a1f010481a12,0x341c0d0f8783c0d,0x8040d01034040e,0x81a020f0080402,0x85a1201034040d,0x481c0e090783c20,0x7c041e01038240e,0x383c0e070081c02,0x30240206060041e,0x804020b8082402,0x5c0424013040402,0x82412090482e02,0x6182c1090082418,0xb424020c0483012,0x30181260b044202,0x98202060481812,0x304180c010300419,0x24040906009820c,0x81209010881222,0x30180911025ac09,0x8180c010301809,0x8040201008180c,0x30040c0109004d6,0x359ac22010442202,0x44040c060301822,0x302202088082202,0x8180c0135818d6,0x8220206008180c,0x3c0423010080423,0x441802050084802,0x82211010443426,0x28140c1303c1e1a,0x3c220208844040c,0x30220a060459811,0x44041101044040c,0x3c140f060302202,0x2c040201008040c,0x81202048081602,0xa00428010940425,0x8181f010301602,0x900425010240433,0x7c1609198085002,0x2c3e0b1282c3e09,0x245a09128241628,0x94180c16824500c,0x4a28]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_10 : List (List Nat) := [[w100,w104,w136,w174,w201,w221,w251,w271],[w64,w100,w104,w136,w174,w221,w251,w271],[w49,w104,w136,w221,w251,w258,w271],[w104,w136,w174,w211,w221,w251,w271],[w104,w136,w174,w221,w251,w256,w271],[w104,w138,w174,w221,w251,w271],[w104,w131,w174,w221,w251,w271],[w98,w104,w136,w174,w221,w251,w271],[w85,w104,w136,w174,w221,w251,w271],[w104,w109,w136,w174,w221,w251,w271],[w86,w104,w136,w165,w221,w251,w271],[w49,w86,w104,w136,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_10 : LevelN true n106_T 8 n106_d8_10 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x1600000000000,0x481000000480000,0x80000110200000,0x4000002c0000,0x4c04000005c00,0x1c00050002c1200,0x3a000005400,0x5e00000000000,0x3000000006,0x202e000035c0000,0x1e00010215800,0xe400ac0003c0022,0x400002b15800,0xb000003e00,0x1f000000002,0x1000000000400,0x19078000003,0x3e00080000402,0x2c000000000001f,0x4800000f8000000,0x22248000018,0x160b000004c0f,0x970001c0010,0x18002f00000003a,0xc40000,0x412e974b840440f,0x341a0473e91c8e7d,0x1945243329948647,0x1945265090a45265,0x11c4e170b85c5229,0x19486172391c2e47,0xa4ca290b8a48665,0x11cfa290b8a45229,0xa486653290c8e7d,0xa4ca12148a4ca65,0x11da0470c0a45265,0xa0ca6532994cad0,0x10c1465141941465,0xa45229329948665,0x28ca0c149945265,0x80402149941429,0x80402010080402,0x80402010080402,0x80402010080402,0x81e02010080402,0x241209048080402,0x81e02078080402,0x81e02010080402,0x2c160b0783c1e0f,0x24040901008040b,0x240402010080402,0x241209048241209,0x80402010085009,0x82202010081e02,0x3c04020103c0402,0x804020103c0402,0x3c1e0f078080402,0x4180d068301a0d,0x941e0f12804542a,0x420100783c1810,0x340202120341a02,0x41a01120341a01,0x941e0f12804542a,0xac1a010803c1e10,0xac020b008341a0b,0x4540115004020d,0x480209008a8022a,0x304401090041201,0x3c1801060040222,0x441e020083c1e0f,0x941e01088040425,0x28200f078400201,0x4200f078040401,0x3016020783c020f,0xac042b010385602,0x3c2002010080402,0xac042b010402002,0x3c2602058601618,0x2c1e0f08008320f,0x3c1e020587c161f,0x3018100783c2002,0x81e02060601818,0x3c200f0103c040f,0x34040c068081e10,0x8040d01034040e,0x82002078080402,0x481a1206834040d,0x3c1e100103c1e02,0x3c040e068381a10,0x38200f07840040f,0x3c040e09038240e,0x401e02078081e02,0x804020103c200f,0x80402010080402,0x8040b01008040b,0x81202010081202,0x82202010080402,0x280402010940402,0x80402140080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80402048241209,0x2c1e0f058081602,0x804020582c160b,0x241209048241202,0x80402140241209,0x80402010940402,0x341a05078941e25,0x141601058141a01,0x34021200824020d,0x4220d010041201,0x4180d068081a11,0x140a0d02814480d,0x141a01150a8020d,0x35b005068340a0d,0xa80201068140205,0x141a0506814022a,0x40a0d008340ad8,0x45401150045401,0x5c020100830022a,0x120900119b61b033,0x80201243600201,0x341e0101090200d,0xa8022406834480d,0x901a2406890022a,0x34020d12365b224,0xac1a0106804480d,0x24020d0682c020b,0x41201090042401,0x84811008444802,0x901e0107b640401,0xa85401068340224,0x3641a2b068ac1a01,0x4020d1580456d9,0xa8022a008a8022a,0x901801008041801,0x4904800891b2d9,0x140224123644801,0x14b205070144e27,0x880a09028380a59,0x1c81205048144405,0x30e409390440a11,0x280a0a390300a0c,0x4ae140c028141872,0x880a05060141805,0x1c80a0c390141805,0x9c4e05061cb3205,0x140a72029c84e0c,0x1100a05110144405,0x148805138148805,0x144422029100a44,0x5c4405138144470,0x1c04427139c02e17,0x1204e22060309048,0x1f42e7d0911c4e0c,0x1f48e473e85c8e12,0x5c2e1723b41a047,0x5c2e17148a42e17,0x11c2447148a4520c,0xa08e12238608e18,0x1f4507d0511c147d,0x11c147d0b91c1817,0x5c2e4723830fa0a,0x30fa172385c8f2c,0xa42e7d0b91cfa47,0x1f48e7d1485c5229,0xa48ed023b408e47,0x1fda0476811da029,0x3090483f9d45229,0x14920520c]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_11 : List (List Nat) := [[w86,w104,w136,w174,w221,w243,w251,w271],[w104,w161,w174,w221,w251,w271],[w73,w104,w174,w221,w251,w271],[w87,w104,w136,w174,w221,w251,w271],[w103,w104,w136,w174,w201,w221,w251,w271],[w64,w103,w104,w136,w174,w221,w251,w271],[w48,w103,w104,w136,w174,w221,w251,w271],[w104,w136,w170,w221,w251,w271],[w50,w104,w136,w221,w251,w271],[w104,w136,w174,w217,w221,w251,w271],[w104,w136,w174,w221,w247,w251,w271],[w104,w136,w174,w221,w247,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_11 : LevelN true n106_T 8 n106_d8_11 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x448611207c1e0f,0x941e0f12804542a,0x144824120340205,0x40480200808140a,0x90142405090020c,0x90492d858904801,0x81b9b028084a25,0x3c200f120144824,0x142e05158145605,0x8180c110304417,0x4090760803c040f,0x81e480803c1e0f,0xac040e15808180b,0x80402010085602,0xac042b010ac042b,0x2c1602058601618,0x2c180b1202c3402,0x26004190c008160e,0x38300c060604818,0x83202120081818,0x901c2406030040e,0x34040e068301a02,0x81a1f010481a12,0x341c0d0f834480d,0x8040d01034040e,0x81a02068080402,0x85a1201034040d,0x481c0e09090242e,0x7c042401038240e,0x38480e070081c02,0x40480f6c8080424,0x901624068900402,0x48480912034480b,0x900402048902424,0x80402010444811,0x28480f6c8344802,0x900424120084824,0x80424010900424,0x804d9010080402,0x6709024010900424,0x9004480d0098e48,0x120904824091b2d9,0x365b2240131c3202,0x301848240301824,0x8900212009b202,0x91b2246c830480c,0x1600000000000,0x200008000480000,0x41600000080001,0x10002e000000400,0x33800030001200,42,0x200000000e00,0xa800006b8040201,0x280002040a80008,0x2006c801b600,0x200800022a,0x8020005800001f,0x40000000000000,0x641400000040008,0x41a00010080000,0x4000a,0x3e00000001600,0x2c000f001240012,0x1a00120000c00,0x62000001c0000,0x201c0e6c8000000,0x201022040200401,0x201000010041012,0x20100d000001000,0x40201010201408,0x20100804004102a,0x202412040203018,0x241004040201008,0x205408120201e08,0x200208040a81008,0x301a0d040a9b201,0x5c440d048381a0d,0x30121108824120c,0x34140a07034180d,0x24120e068885609,0xac1a2b068242211,0x24120915828140d,0x3812170485c1209,0x2422090705c120a,0x281c11048441211,0x342e0d068481c0a,0xa0140a14034562b,0x281c12108484212,0x34180d068381c0a,0x30500a050a01c0d,0x34140a07034180d,0x34560d140281428,0x28502b050281a2b,0x38140a050281428,0x8040201038140a,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80402048241209,0x8040201028040a,0x2c160b010280402,0x8040a05028140b,0x80402048081202,0x241209048080402,0x81409048241209,0x81e02010080402,0x280402010280402,0x80402088080402,0x80402050080402,0x301a0d05028140a,0x34480d120381a0d,0x340424140281428,0x30480d06809b80d,0x901a0d063701adc,0xac1a2b06834140a,0xac1a0d140281428,0x341a0b158341a0b,0x34562b06b7056dc,0xa0140a140ac140a,0x5c12da0905c12da,0x301b8176e301b412,0x5c140a070382e17,0x8501105008500e,0xa0140a140a0220a,0x28140a050281428,0x28141007028140a,0x281c0e07b70040a,0x341a0e6e028140a,0x5c1a17070341a0c,0x34182805028500d,0x341a0a050381a0c,0xa0140a140ac1a2b,0x28140d15834560d,0x5d802805028502b,0x5c140a070382ec0,0x28140a14028500e,0x1c0a05038140a]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_12 : List (List Nat) := [[w16,w104,w136,w174,w221,w271],[w104,w137,w174,w221,w251,w271],[w104,w134,w174,w221,w251,w271],[w104,w136,w175,w221,w251,w271],[w104,w136,w169,w221,w251,w271],[w104,w136,w174,w221,w246,w251,w271],[w104,w136,w149,w174,w221,w251,w271],[w104,w136,w174,w201,w221,w243,w251,w271],[w104,w112,w136,w174,w221,w251,w271],[w104,w136,w174,w186,w221,w251,w271],[w104,w118,w136,w174,w221,w251,w271],[w104,w136,w143,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_12 : LevelN true n106_T 8 n106_d8_12 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x3c200f0803c200f,0x3c1e10078401e10,0x34200f0503c1e0f,0x34480e06834180d,0x904a0f078941a24,0xac1a2b06834140a,0x28140d1283c1e25,0x381c250783c4a2b,0x281e0a0705c140a,0x3856020602c040f,0x80402158085602,0x28042b010ac0402,0x81618058605602,0x2c480b07008140a,0x28140205828140e,0x381c18120618002,0x8140207060140a,0x281c0a01028040a,0x34040c06808480a,0x8040d01034040e,0x81a02068080402,0x481a1206834040a,0x34480d010281402,0x28040e050281a1f,0x382424090b8040a,0x28040e09028140e,0x381402050081402,0x8181801090140a,0x82e02090081c12,0x900424010080402,0x4824120b8081402,0x602402050280412,0x8300a050483012,0x48481210808140a,0x81c12050281c0e,0x28040a01028040a,0x301c0212028140e,0x8440c010381c02,0x8040201008120c,0x38040a010900424,0x442202048381c09,0x281c0e120901c02,0x240409048081c0a,0x24140e048881224,0x82202088081c0e,0x90140a070440411,0x84824010904802,0x80402010900424,0x90040207b740402,0x9004026e8080410,0x381c0e120081402,0x34480205028040e,0x901624068901624,0x38140a07091badd,0x901224010281402,0x3744812120244812,0x38140a0703848dd,0x8041105008040e,0x28040a05008220a,0x8040a01028040a,0x28140a050404802,0x28140a050901edd,0x14060d0283406dd,0xc1209018381a0d,0x1406090180c0609,0x144403028440611,0xc1a05018340a03,0x3416050680c0a0e,0xc0403068340a0c,0x440a03068145605,0x141a05068141205,0x340609018340a0d,0x1404030480c0403,0x880602028440611,0xc1a050780c1e05,0x340a0a018280a0e,0xc24030480c1203,0x602403090380612,0x242209088242209,0x38c21f0707c1c11,0xa006f0a85424,0x454010fab1582a,0xa8002a308380201,0xa85400090a80a0b,0xa8104904124542a,0x3c5425150a8442a,0x2c540017004542a,0x881601000b8542a,0xa9bc01150a81e2a,0x24082a00838542a,0x180c0703b484404,0x341a080301c0e06,0x340a08069241a08,0x48100d040201c0d,0x681005040141008,0x200a08068141005,0x30160d248341005,0x81009069240408,0x201208090201608,0x89211040449202,0x1241e08079243408,0x28100a24838100d,0x1241008069241a49,0xac9205248340a2b,0xac9205248149205,0x209208249241a05,0x201c49041241049,0x7c3e1f0f85c1049,0x383e0e0707c1c1f,0x7c1a49861241a1f,0x340449248481a49,0x343e0d248083e0d,0x7dbedf0d07c1a1f,0x124920d070341c0d,0x1241e49049249249,0x34921f0682c920d,0x35be49068343e49,0x249249069241a49,0x1241649049242449,0x12424df248489212,0x489212071242412,0x4492110f808920e,0x38920d06834041f,0x7c3e1f05124141f,0x7c3e1f0f87dbedf,0x2412006f87dbe1f,0x2c0013058340000,0xc0003048001a00,0x140005000140009,0x280000d028000a00,0x160d000080005,0x24000e06834000b,0x1203010001a03,0x80a11000440a02,0x141e00078144400,0x28000a02b00000d,0x340a2b0000c1a05,0xa00028000a00,0xc0005000140005,0x480612018240609,0x242412018484403,0x441211048441211,0x80402112814022,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x440411010080402,0x241209048240402,0x80402088080409,0x2c160b0582c160b,0x8040901008040b,0x80402010081202,0x82202010082202,0x440402010440402,0x240409010080402,0x241209048241209,0x80411010085009,0x80402088080402,0x128944a25]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_13 : List (List Nat) := [[w104,w136,w152,w174,w221,w251,w271],[w70,w104,w136,w174,w221,w251,w271],[w64,w104,w125,w174,w221,w251,w271],[w12,w104,w125,w136,w174,w251,w271],[w104,w136,w165,w221,w238,w251,w271],[w49,w104,w136,w221,w238,w251,w271],[w104,w136,w174,w221,w235,w251,w271],[w104,w136,w174,w221,w237,w251,w271],[w104,w136,w174,w221,w238,w243,w251,w271],[w104,w136,w174,w221,w224,w251,w271],[w12,w21,w104,w136,w174,w251,w271],[w62,w104,w136,w165,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_13 : LevelN true n106_T 8 n106_d8_13 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x80a05010140405,0x140a02010141c0d,0x80402028080a0d,0x80402028080405,0x140402068140405,0x2c0a02028340a02,0x80a02088141802,0x140a0d028ac0a05,0x340a02010140402,0x2c1a051582c0a0b,0x340a02028ac1605,0x80402048140405,0x140402010080a58,0x8040f028080402,0x81405010081a05,0x80a02028340a02,0xa01c05090144a05,0x832020105c2405,0x380402010080402,0x944a02010945025,0x3c220f010081a25,0x2412251282c160f,0x81209090944a25,0x8220f088941e02,0x940402011600425,0x944a0a128284a0e,0x83e0d014381602,0x8040201024040d,0x85002128081e02,0x3c04090682c120d,0x941e0f06894040f,0x24040b1402c1a0b,0x244a09078240409,0x8040e09024500e,0x81e25010084a0f,0x941e0e1283c040f,0x2c160d058c44a0f,0x48164b0783c1e31,0x44160f1892c160b,0x2c160b188441e23,0x7c160b0582c1625,0xc41631188ac6231,0xc4620b1892c620d,0xc44a31078c46226,0x12c624b1883462e0,0xc41e0f1882c1631,0xc41631058c4160f,0x94960f258c4964b,0xc41c1225b801c4b,0x3c620f058c44a0f,0x181e25078941e31,0x80c02010180402,0x80402031600402,0x180406058080c06,0x80c02030080c02,0x80402030080c25,0x80c02010080402,0x80402010080406,0x80402010180c02,0x80402078080402,0x80c02030080402,0x240402010084a02,0x940c06048241206,0x18500b058180c06,0x240c060482c0c0b,0x945009048241209,0x124e249220184a06,0x442211089241c44,0x302209088441249,0x384e211089242249,0x280e07051108c46,0x249211248449249,0x124124908844120e,0x1c9246249681209,0x1242209249240e49,0x1242249049242209,0x449211248449209,0x242211088282211,0x440e07048441211,0x1244e11089273a11,0x280e11248280e11,0x280e07cf0282249,0x1c0818023400846,0x100804020102407,0x60080a038280e12,0x4422110c010ca04,0x281cd0038600ed0,0x280e2d050280804,0x194cae10b8281407,0x48140a0381c14d0,0xa00e0a03828080a,0x1c0e073281c240a,0x10ca0a050100e07,0x1940807038280865,0x280e29328280e2d,0x1c14070501c1407,0x1856650381c140a,0x6056110f8ac0c33,0x81e0f088441e11,0x3c1a0f010181e06,0xac140a1983c0c06,0x181e0f030600c11,0x3c0c100303c0c11,0x3c0c06010181e06,0x1814060f82c0c06,0x181211088442211,0x182212078240c0f,0x60220ace8441e06,0x80c11030081e2d,0x440c110303c2211,0x440c11078441e11,0x281e0f0307c1e11,0xac0c0f0303c1e06,0xa8021f1581c6607,0x4141108828022a,0x340202038280e02,0x1c0e011583c1e1f,0x2814011501c0201,0x1c1a010501c2207,0x1c3e02008280e0a,0x40e0a038040e0f,0x24022a008a8020b,0x42401048041401,0x4020a008a8022a,0x1c2207010041401,0x441e11078440202,0x42201038440e01,0x280e0f0083c0e1f,0x40e07008442201,0x3e0f078903e76,0x3c3e0f70834000d,0x184000d078941e0f,0xa802000f87c1a0b,0x1900849021245401,0x81e0f051933c0a,0x41e64320100404,0x7c3e0f0883c001f,0x3c1e0f078440200,0x180e07008281e01,0x2c16060381c0c06,0x481a110f82c160b,0x81e0f088441e11,0x3c160f0103c1e0f,0x34140a0703c1e0f,0x441e0f0882c1611,0x3c1e020783c1e11,0x3c160f0583c1e0f,0x2c140a0583c1e0f,0x3c1211088442211,0x3c220b07824220f,0x48220a070441e11,0x8c1e11088081e0e,0x441e110883c040f,0x3c22110783c1e11,0x3c2211088441e11,0x3c1e0a0783c1e0b,0x3c1e0f0783c1e0f,0x186602030081e06,0x240c06078181606,0x3c0c11088181206,0x3c220b078081e06,0x442209010080402,0x3c1e060303c2209,0x2c0c02078441e11,0x2404b40107c1606,0x81402078180c02,0x180c060581812b4,0x240c0a0302c0c06,0x2414b60483c0c06,0x1240c0f0303d6cb5,0x30820924b2c8209,0x249209248441249,0x241241049241249,0x241249138241249,0x24920a0382492cb,0x1109259249045007,0x124124104824920e,0x1048441209048241,0x12492280381c8244,0x1241241248249209,0x1241c5a048381209,0x1c9228039649242,0x1049209049245049,0x241209248249209,0x1c8209208248228,0xa00e07cf8a01207,66]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_14 : List (List Nat) := [[w49,w62,w104,w136,w221,w251,w271],[w62,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w157,w174,w221,w251,w271],[w89,w104,w136,w174,w221,w251,w271],[w49,w104,w136,w221,w251,w261,w271],[w104,w136,w174,w212,w221,w251,w271],[w104,w136,w174,w221,w251,w259,w271],[w104,w105,w136,w174,w221,w251,w271],[w105,w136,w174,w221,w251,w271],[w101,w136,w174,w221,w251,w271],[w104,w122,w136,w174,w221,w251,w271],[w104,w136,w174,w226,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_14 : LevelN true n106_T 8 n106_d8_14 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x1c24280c0a05007,0x60245e68340bc28,0x28145e090600e07,0x2412182190c245e,0xa00e172f0a00e09,0xa0bc0a0501c185e,0xa00e29218a00e28,0x1c14071401dc443,0x1c30072f0a00e0a,0x178bc5e2f1781cd0,0xa00e072f340bc43,0x28240a0501c505e,0x1c30072181c1c12,0x28bc280381c0e28,0xa0140703978145e,0x904ad21290c0e07,0x94022a150041e0f,0x99a425010040025,0x944c01128084a00,0x3484a25078401e25,0x3e61008281401,0x7cc26030034000d,0x7c3e0d0787c1e25,0x944a0b308001a00,0x16c2449091245028,0x822021416f3e28,0x180c07038281411,0x181a050301c0e06,0x141c0d068140c0d,0x340a05028141a0d,0x180c1a068141a05,0x180a0d028341a05,0x3c0c0c0682c0c10,0x180a06028080c14,0x185606028181a05,0x180a060a0182806,0x141a06048140c05,0x440c02068240c12,0x18340601018220d,0x381a0b030080c0f,0x141a06050341406,0x480c06028480a12,0x7c2e12028481c05,0x383e0e0f87c0c06,0x3c1e00030380c0e,0x1600070341a00,0x120501000160d,0x80a09000340a12,0x140400088142200,0x8000f0283c0010,0x1405050001a05,0x260b068000024,0x14000500034000b,0x1605000141600,0x140005078001e05,0x140005000140a00,0x140010028000a00,0x140005000142000,0x400a0f0282c0a0f,0x3c2e18028604405,0x3c160f0583c1e0f,0x341a012078401e10,0x194be120381c2418,0xa45265328a4be65,0x605229038a40e12,0x1c30076809c3018,0xa4be653297c1cd0,0xa40e0c148a4ca65,0x1c0e7d0b8a45207,0x4852073281cbed0,0x600e29038a4ca29,0x194ca070381c0e29,0x1c140714194ca65,0x1940e072f828ca28,0x1940e07148a45265,0x1c14070501c1c07,0x80402010080429,0x80402010080402,0x80402010080402,0x80402010080402,0x241202010080402,0x81e02010081209,0x81e02010080411,0x3c1e0f0783c0402,0x8040b0582c160f,0x80402048081202,0x241209048080402,0x85009048241209,0x81e02010080402,0x3c0402010440402,0x3c0402078080402,0x80402010080402,0x4c0e2b0783c1e0f,0x4542a008385607,0x3c1e100583c1e0b,0x80e0d038080210,0x40207038041a01,0x1c1e07058045407,0x1c1a010383c0e10,0x1c020b008280e0b,0x45401058040e0b,0x24022a008a8022a,0x42401048042401,0x41c01008881c22,0x8020f0783c1e0e,0x422010101c2207,0x3c0e10008040e07,0x3c0e01078041407,0x141e0f0083c0207,0x341a05068141e0f,0x381a0d028340b10,0x142405068144805,0x3c1e0f028944a0d,0x3c1e05080404a05,0x340a24068400a0f,0x141a0506814480d,0x340a0202830160d,0x480a0d028240a0d,0x3c2205010941205,0x3c0a02080080a11,0x14480d080141e0f,0x140a0d028281a0a,0x144a05078140a05,0x340a10080141e10,0x144a05078141a05,0x14240e028400a0f,0x941e0f0783c2e12,0x3c200f0803c4a0f,0x901c0d06c401a0d,0x941e0f12834240d,0x901a240803c1e10,0x3c4a2b068ac1a0d,0x401e0f080404a0f,0x3c4a2b068ac1a10,0x38200f078404a0f,0x3c1e0e09038240e,0x401e25078941e0f,0x8180d0103c200f,0x81a02068081c0d,0x40040f010080402,0x34240d068081a02,0x3c20020783c0412,0x81c0d07034200f,0x401e0f080081e0f,0x81c12070481c0e,0x3c040f0103c040f,0x2c1600078401e10,0x2c0013058340000,0xa00028001a00,0xa1f000140005,0xa00028001a05,0x1600078780002,0x340a09000381a0d,0x140400048142400,0x7c0002028440011,0x1a05010001e05,0x340a0a000280ba0,0x1a05000140005,0x143c00028ac0005,0x14000500014001e,0x600a1e0282c0a18,0x2c2e18028634205,0x7c161f0587c161e,0x64162b0f07c3c1f,0x44302b08864560b,0x3c1e1905844220b,0x2c222b05028322b,0x2c22111182c2218,0x283e0b0783c3e23,0x44221108844160a,0x4415a208860220f,0x28220f0883f4618,0x3c140fd20441411]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_15 : List (List Nat) := [[w104,w126,w136,w174,w221,w251,w271],[w104,w126,w136,w174,w251,w271],[w104,w136,w139,w174,w221,w251,w271],[w64,w104,w136,w165,w221,w251,w271],[w49,w64,w104,w136,w221,w251,w271],[w64,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w160,w174,w221,w251,w271],[w65,w104,w136,w174,w221,w251,w271],[w104,w136,w171,w221,w251,w271],[w51,w104,w136,w221,w251,w271],[w104,w136,w174,w218,w221,w251,w271],[w104,w136,w174,w221,w248,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_15 : LevelN true n106_T 8 n106_d8_15 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x4404020102c0402,0x80402048080402,0x80402010080409,0x80425010080411,0x245002010081402,0x2c0402010241209,0x3c1e0b010081602,0x8040b0582c160b,0x240402048081202,0x241209048241209,0x84a02010085009,0xa00402010940402,0x941e25140080402,0x2c040201008040f,0x85602bd8ac0413,0xa0042b010940409,0x81602058085602,0x940425010240409,0x601609140085002,0x2c3e0b1282c3e09,0x243009128241628,0x974fa60c02451a5,0xac0e13038ac4a28,0x80e0d03808021f,0x2c022a150041a01,0xadd4ea0f82c3e2b,0x1c1a010081c0e01,0x1c020f008280e0b,0x1c16070f82c022a,0x1c02077501c3e1f,0x41201058040e0b,0x80209008480212,0x40407088042207,0x7c0e0f0083c0e0d,0xa8022a0082c1601,0x41c01150045401,0x7c16ea058380201,0x1c3e010081c0e01,0x684880c248043e07,0x9c4e4906110b249,0x1244449111241249,0x6882259378249209,0x16b4a092c9bc2249,0x1241407071241c0e,0x124b249220380e0a,0x892e22221241c44,0x9d2e6f4b910de49,0x1248807038388827,0x38de49071244449,0x1241c5a2c924de49,0x1c9207138384e27,0x88de49110889249,0x603018111244e49,0x1c0e6f2d1bc4e6f,0x9c1c07038881c0e,0x1c24120c0602407,0x1c2418683402418,0x48be120c17c2407,0x1c1c180c0605229,0x31a0180385da018,0x60be28038a45207,0xa0305f0501f460a,0x1c30070904825a6,0x1da00e038280e0a,0x25da05f073400e18,0x1c1cd0148a52e5f,0x1cbe070717da007,0x485229038482418,0xa4be070381c0e29,0x381c070397dd65f,0x90c21f120a40e07,0x94022a150041e0f,0x69c4a1f07e901e1f,0x3e1f0f82c0200,0x403e0d00834140a,0x43e0a0f8283e01,0x34000d0007cc21f,0x184000d128942097,0x3c3e000f87c1a0b,0x882449091241e10,0x2c1e0b07038440e,0x180c070387c200f,0x1c1a050301c0e06,0x141c0d068140e0d,0x480a0d028141a0d,0x340a0d0287c1a05,0x341a0506814180d,0x340e0d0281c0e0e,0x341407060341607,0x140e05038140407,0x1c0a2b038140e0d,0x340e2b0381c0e05,0x480a0d038240a07,0x342207010341207,0x3c0e1a068080e11,0x1c1c070681c1e0d,0x480a0b038080e0a,0x142405090142405,0x7c3e170901c0e0e,0x381c070387c3e1f,0x341a020387c0e07,0x1c14070107c1a07,0x240e0d0382c0e0f,0x1c121f0901c2412,0x83e11038443e02,0x3c0e0b038341a0d,0x4440e0d0f81c1407,0x34240d0b87c1a07,0x3a9d41f0687c1a1f,0x1c1a0d0381c1c0d,0x1c1a070f8340e0d,0x1c1aea038341a1f,0x7c241f0381c0e07,0x381c12753a83e12,0x3a9d41f070480e07,0x383e1f0381c3e1f,0x30162b0fba80e07,0x24302b04838560b,0x30560c048442209,0x2c122b050281c2b,0x442209048383022,0x281c0b0702c1c09,0x24120904824160a,0x24140e048601218,0x242209088241c18,0x38140a070441211,0x2c16120b8ac5612,0x84240b050281612,0x38140a070484212,0x38560b0602c560e,0x30560c05828140b,0x28162b050281c2b,0x48161205848160a,0x28160a0582c140a,0x28140e05028140a,0x8040201008040e,0x80402010080402,0x80402010080402,0x80402010080402,0x241202010080402,0x80402048241209,0x8040201044040a,0x2c160b01008040a,0x28140a05028140b,0x81202048080402,0x241202010080402,0x241209048241209,0x8040201008040a,0x8040a01008040f,0x82202010081402,0x80402010081402,0x28140a01008040a,0x38560606018560a,0x28140b15860560c,0x80c0d03008180b,0x300c06060301a2b,0x18302b050281c2b,0x180c0a0302c0c18,0x2c0c0f0302c0c10,0x7c16060302c0c06,0x2c140a058181406,0x6012060901812ec,0x381c1803019d812,0x18040b07060140a,0x181611050080c11,0x28140a050280c0a,0x18200e050280c0a,0x181c0f03028140a,0x3028140a]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_16 : List (List Nat) := [[w104,w136,w176,w221,w251,w271],[w104,w136,w168,w221,w251,w271],[w104,w136,w174,w221,w245,w251,w271],[w104,w136,w174,w189,w221,w251,w271],[w104,w136,w165,w221,w242,w251,w271],[w104,w136,w174,w221,w239,w251,w271],[w104,w136,w174,w221,w240,w251,w271],[w104,w136,w174,w221,w242,w243,w251,w271],[w104,w141,w174,w221,w251,w271],[w104,w128,w174,w221,w251,w271],[w104,w115,w136,w174,w221,w251,w271],[w104,w136,w174,w180,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_16 : LevelN true n106_T 8 n106_d8_16 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x5c1c0d068301a0d,0xa0140a14034240d,0x28140e0687c1a0c,0x285012068481a0d,0x34300d0c034500a,0xa0140a14060140a,0x281c0e0907c2421,0x28500a14038240a,0x28140e05028140a,0x381a0d060341a1f,0x442209048481a09,0x281c0d0f8341809,0x381a22090241a0a,0x7c1a09088441209,0x241c0a050343e0d,0x481212048241209,0x241c12048281c09,0x441211048441211,0x301a0d0f828140e,0x34240d0b87c1a0d,0x34041f140281428,0x303e0d068083e0d,0x28140e0687ddaed,0x285012068481a0d,0x341eed06834500a,0x3b5da0d0682c3e0d,0xa03e0a050343e0d,0x4824090f8a0140a,0x3b5da1f09048121f,0x38240a050381c12,0x280428088280428,0x281428050285011,0x28140a05028140a,0x3b4140a05028201f,0x3b4140a050283e0f,0x80756058080a03,0xc06030100c0405,0x100403010080609,0x140605018080a03,0xc0a02018a00a03,0x2c08020180c0804,0x1008050100c1a04,0x2c0a0b0282c0a02,0xc1a030100c1605,0xc0404018080609,0xc08030200c0802,0x806170200c0822,0xc04040100c0404,0x3408020183c0802,0x100403050100403,0x10040401010040d,0x484a28128880802,0x24547109060e218,0x24540904ea01217,0xa81209048241209,0x1195209048445411,0xa8540a050a82e46,0x24122a048241209,0xa8222a048241209,0x608c46090241211,0x24042a15028142a,0xab5202048245409,0xa8122a048a81209,0x241209048241409,0x241211048a81209,0x24121115024122a,0xa8222a048a8222a,0x288c22150445409,0x4830190c048540a,0x241209048241219,0x241e09010241209,0x3c1e0f078241202,0x2412090b8281419,0x241209048241209,0x3c1209078241e09,0x60140a0903c1e0f,0x241209048241209,0x241202048241209,0x241209048241209,0x241202048841209,0x241209048240409,0x241209048241209,0x3c1209048441209,0x3c1e0f078241209,0x6424180c860240f,0x241201150845401,0x281202008241209,0x3c1ea9048040409,0xa80201050280217,0x4120904824022a,0x24020a048281209,0x2814010c03c1e12,0x245401150240201,0x41201070241201,0x45401048080209,0x4020900824022a,0x241202008841409,0x240209010244609,0x241201048241209,0x24020900824120a,0x41409048041e09,0x28140fd50042209,0xa84822151d8ec01,0x2a454080b820ec2a,0x2c54d2150a83e0f,0xa85401078045412,0xa8540815020542a,0x105401008a85422,0x190080915008222a,0x201201150a85464,0x41009150a8222a,0x4542a078a81e11,0xa8020e150a855aa,0xa8542a078a8540f,0x24322b05864162b,0x24221104824302b,0x2814191583c1e22,0x4412090c02c122b,0xb8160f078881211,0x2412090482c140a,0x2844090c0241e09,0x44121104b003009,0x281e22088242209,0x381a0d0c8341a0f,0x442209048481a09,0x281c0d0783c4409,0x24120d090241a0a,0x7c1e0f068242211,0x24120907028140d,0x3812120483c1209,0x24220907048120a,0x3c1c11048441211,0x141002010201e0a,0x441008010141002,0x200a02040200408,0x200a08028200405,0x440a02040141005,0x200408088140408,0x81009040081011,0x200405010200405,0x440a02040440a02,0x140408088140408,0x80a05040200a11,0x141605058140405,0x1404080282c0a0b,0x141005040141002,0x80417040141011,0x6ac0402010080402,0xaae0b010945025,0x81202088083e12,0x442202010942202,0x81e02010080402,0x441217010a00425,0x441611088441211,0x82211010442225,0xa016120583c1e25,0x24121108824120b,0x240409048082211,0x441211088242211,0x440402108441211,0x80402010442211,0x44220a088442202,0x80411010084a11,0x6b04a11010440411,0x1283c4a0f]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_17 : List (List Nat) := [[w104,w136,w174,w181,w221,w251,w271],[w44,w104,w136,w165,w221,w251,w271],[w44,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w193,w221,w251,w271],[w46,w104,w136,w174,w221,w251,w271],[w90,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w213,w221,w251,w271],[w104,w136,w174,w221,w251,w265,w271],[w104,w136,w174,w221,w251,w265],[w5,w104,w136,w174,w221,w251],[w104,w106,w136,w174,w221,w251,w271],[w104,w136,w174,w210,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_17 : LevelN true n106_T 8 n106_d8_17 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x6fc12015601602,0xa0220200804542a,0x80402088040402,0x280217010940402,0x4022a150040202,0x4402280882c2211,0x941612010442202,0x24020105028020b,0x41201088041c11,0x440211150042211,0x44022a008a8022a,0x845011008042201,0x440211088440401,0x442201110082202,0x8022808844020f,0x80211010440402,0x40228010082211,0x2454011402815ad,0xa82241048a82241,0x441209150441209,0xa8120920824122a,0x441209150441209,0xa8122a088a8122a,0xb82441ac9bc8211,0x104540920824122a,0x5c8242209048241,0x24122a15104142a,0x1041209208a81209,0x28142a37908de12,0xa8460904824542a,0x245409150248209,0x248209208a0122a,0xa8540920844122a,0x6ac542a140281422,0xa83e2a0f8a8482a,0xa8040104004022a,0x4540215020222a,0xa85410078a85411,0xa81c2a150075825,0x5c101fad6b4022a,0x48162a301805408,0x20540f008a8022a,0xa85422150a8102a,0x85402088a8082a,0x28542a15190c804,0xc542a1503c542a,0x24060d0280c1a05,0x2412030480c0603,0x1444030280c0a03,0xc1a05018340a03,0xc06050280c0ac0,0x2c060d0282c0a0d,0x158205048142205,0x24060d028340a0d,0xc04030480c1a03,0xd82c1018240609,0x5c06171100c2ec1,0x440611028080617,0xc1e051100c0405,0x280ac0018340a02,0x242209068141403,0x3044411048441211,0x80402010098279,0x440402010080402,0x80402088080402,0x80409010080409,0x80411010080402,0x82202010082202,0x80402010440402,0x80402010080402,0x80402010080402,0x240402010080402,0x80402010241209,0x2c160f0782c0411,0x804020102c160b,0x241209048240409,0x80428048241209,0x440402088080402,0x3c4a0f128080402,0x2c100d0283c1e08,0x201208068201605,0x80a02040341012,0x140408088142208,0x810090283c1010,0x201405050201a05,0x22b60d068141024,0x201a08040340a0d,0x141005128201012,0x141e08078141025,0x201005028200a08,0x3c0a250283c0a05,0x141a05068142005,0x200a08028200a08,0x3c2e08028204405,0x3c4a0f1283c1e0f,0x80402078401e10,0x80804010080402,0x80404010100402,0x80402020100402,0x240402010080402,0x3c0802010240804,0x100802010081e04,0x2c160f0783c1e02,0x10120401010160b,0x101204020080809,0x240809020240404,0x80828020240809,0x8040f020080402,0x81e04010082204,0x81e040103c0802,0x3c0802020080802,0x62b8180903c1e0f,0x4542115006fe12,0x3c20250783c4a22,0x901a1701004200f,0x5c2e24008340202,0xa854010b8044824,0x3c20250783c4a01,0x48161806804200f,0x6030120082c020d,0x454010c0042412,0x40540115040022a,0x42401070881201,0x884401108480209,0x480222008480222,0x41e0f0783c4221,0x440202128441e02,0x44a250783c4a01,0x28200f07840020f,0x401e0f080041201,0x481e0f0083c0210,0x48498009062ba18,0x3c1e251105c2421,0x5c48100783c2025,0x942412090482e24,0x401e0f080941e0f,0x3c1e250c0483012,0x40200f078402025,0x3c4212110484422,0x3c4a0f1283c1e0f,0x282e0a078401e10,0x481412050601424,0x3c1e0a07038140e,0x6024100783c140a,0x48242407048300c,0x3c20250783c4a17,0x94241209048200f,0x401e0f080941e0f,0x3c1e101283c1e25,0x24060f0783c1e10,0xebc0d068140609,0xc0609018340a0d,0x1406050480c1203,0x141e03078140609,0xc0a24018340a03,0x340a0b0182c0a0d,0xc04030680c1203,0x440611028080609,0xc1e050100c0405,0x280a24018400a0f,0x140a03068141403,0x3c0a09028440a03,0xc1a05068142005,0x40060f018240609,0x242e170185c4403,0x441211048441211,0x80402078401e10,0x80402010080402,0x80402010080402,0x80402010080402,0x240402010080402,0x440402010241209,0x80402010082202,0x2c160f0783c1e02,0x8120201008160b,0x80402010080409,0x241209048240409,0x80428048241209,0x80411010080402,0x82202010082202,0x82202010440402,0x80411010080402,0xf0783c1e02]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_18 : List (List Nat) := [[w29,w48,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w196,w221,w251,w271],[w136,w174,w196,w221,w251,w271],[w36,w136,w174,w221,w251,w271],[w104,w174,w200,w221,w251,w271],[w38,w104,w174,w221,w251,w271],[w104,w136,w174,w241,w251,w271],[w45,w104,w136,w174,w221,w251,w271],[w45,w104,w136,w174,w251,w271],[w49,w104,w136,w165,w221,w251],[w104,w136,w165,w196,w221,w251,w271],[w136,w165,w196,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_18 : LevelN true n106_T 8 n106_d8_18 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x45004020441001,0x5c1028040102204,0x1024040c0101004,0x3c0804020101008,0x106604150101e04,0x10081f0202c0802,0x40201020100804,0x10022d4f004082a,0x100804020a82201,0x57c1a0d02834062a,0xc5c0d068141a03,0x5c1a030680c120d,0xc120901824060c,0x240a11018440a09,0x141803068141803,0x280060d02830060d,0xc06050280c1a05,0x340a130682c0a0d,0x1422050580c1c0d,0x340a0d028340a09,0xc1c0d0480c1a05,0xc1a0201824060d,0x5c06091980c2e09,0x5c18030b8880617,0x440a020185c2e03,0x144403010142203,0x30060d0283c060f,0x241a050100c1405,0x441211048441211,0x34560906281400c,0x345c0dd70341a09,0x34560d048442209,0x88122b068ac1a2b,0x6a012090605c120d,0x244417048244409,0x5c1217110242e22,0x3444090884412c0,0x241aa006b001a22,0x441211048441211,0x301802112814022,0x8180c010310c02,0x80402010081809,0x300486010900424,0x44220204a184409,0x2190c22120910c02,0x240409048090c86,0x250c0c048881224,0x8220208808180c,0x910c24060440411,0x4c162b048605609,0x242211048b8560b,0x3856ac15ab056ac,0x38300905888122b,0x243009048241209,0x30030090c0881218,0x881622048442209,0x44120b0702c5c0b,0x882209088242209,0x375e0d068881c0e,0x241a0e090241a0e,0x7c1a0908844120e,0x241c0d070343e0d,0x24221104824240d,0x381a0e0687c1a83,0x48120904824120d,0x481212070242409,0x44121104844120e,0x2b43e0e0f8382209,0x88121956aa43219,0x442209110255219,0x2952220783d5209,0x2412ad11025520a,0x881e0f568242211,0x2446095682814ad,0x88120f0488c1209,0x258022048284409,0x441211048441211,0x80402078281e22,0x80402010080402,0x82202010082202,0x80402048080402,0x80402010381202,0x440402010440402,0x80402088080402,0x80402010080411,0x80402010080402,0x80402010080402,0x240402010080402,0x440402010241209,0x2c160b010082202,0x8040b05028160b,0x81202d48081202,0x241209048240402,0x80428048241209,0x82202010082202,0x440402010440402,0x80402128281425,0x240411010440402,0x822021102405a9,0x2c0411010440411,0x866021707c0561,0xa00433010940409,0x7c121f058246602,0x2c500b0f82c4a0b,0xa04409168244a09,0x945025113005a09,0x4824120b8482e12,0x442209070381c12,0x884412110882409,0x245c120c5883012,0x441209110304417,0x242e0c0b8301211,0x441209110484418,0x2430120c0481211,0x881222048244409,0xc2209088244409,0x300763170300aa0,0x241803172801805,0xc1203060301803,0xc22050480c1209,0x880a0c018240a11,0x141803110141803,0x14060c02a8006a0,0x141c03018880a22,0x385c0e02d93602e,0x141205088145c03,0x1100a44029100a44,0x1c44409018301803,0x8806220488807b1,0x5c2e17110880622,0x142203088141203,0x9c0627028880609,0xc14050600c4405,0x441211048300a0a,0x280440c088242209,0x28044220483018a0,0xb941b2172801222,0x89400908844122e,0x3140a05028044a0,0x6d3662204824180c,0x884409110244409,0x258022110884409,0x884422110242211,0x2422096028140c0,0x884411048441211,0x1108940a0]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_19 : List (List Nat) := [[w36,w136,w165,w221,w251,w271],[w104,w165,w200,w221,w251,w271],[w38,w104,w165,w221,w251,w271],[w104,w136,w165,w221,w241,w251,w271],[w104,w136,w165,w241,w251,w271],[w45,w104,w136,w165,w221,w251,w271],[w45,w104,w136,w165,w251,w271],[w104,w136,w165,w207,w221,w251,w271],[w27,w104,w136,w165,w221,w251,w271],[w104,w136,w165,w214,w221,w251,w271],[w29,w104,w136,w165,w221,w251,w271],[w104,w136,w165,w221,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_19 : LevelN true n106_T 8 n106_d8_19 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x301886060301886,0x30121108824440c,0x310c8606030180c,0x241222430884409,0x890c22430242211,0x881209432190c86,0x881222048881209,0x44121104830440c,0x218440c088242209,0x2b04422048301886,0xb95964172b01222,0x89580908844122e,0x39580e072b044ac,0x241222048241c0e,0x884422048881222,0x8844090884412c0,0x245c0e070b84422,0x441211048441211,0x384422070384422,0x381c0e0703b6a0e,0x381c09088441222,0x241c0e070381c0e,0x4412091120c4422,0x3844831120c1211,0x244409048381c0e,0x384409110244409,0x242209088241c22,0x381c22070441211,0x2b5527138ab41c0e,0x276609388241271,0x441209048241209,0x241209048242209,0x1195209048441211,0x24140a050284446,0x241209048241209,0x241209088242209,0x241211048441209,0x28140a111188cad,0x24120904824120a,0x24120904ed81209,0x241409048241209,0x242209048241209,0x441209048441209,0x241209088241209,0x241211048241211,0x282209048242209,0xb95a46050288c22,0x6c44409172b55367,0x244409112a76822,0x895222548242211,0x8844095482814a9,0x2422110482444ad,0x2814ad112b444ad,0x244409db08812ad,0x242209600884422,0x884411048441211,0x104124111088140a,0x248211208248211,0x242209049042209,0x248209049041209,0x1042209049042209,0x441209208441209,0x1045c5a20da0de41,0x248209049041209,0x1041241089042241,0xa0820a209c08242,0x1041209048241209,0x248211048441209,0x28142837908de5a,0x6d8120904824826f,0x241209048241209,0x441209208a01209,0x241241088241241,0x885011048248211,0x242209210a0140a,0x6d81211048441211,0x441211048441222,0x2bd3569172bc2209,0x24449a11088122e,0xa0509a11268449a,0x2444af11088129a,0xa050af112bc44af,0x8844220488812af,0x8844281408844c0,0x107025a20da8de41,0x248209049041209,0x1041241061076e41,0x1c08246209048241,0x241209141041441,0x1641209208241209,0x241241049041c09,0x28506f23118b441,0x24120904904de0a,0x241209208248209,0x241209048241241,0x241209049045009,0x24820a048248211,0x248227048245009,0xa01241049041209,0x442246140288c22,0x44181108844e211,0x38221108b2c2211,0x242211088441209,0x241209088442209,0x442211050442211,0x1c4b4f7389c4b40a,0x241211088442209,0x888c467b8242211,0x44220905028140a,0x242211048242211,0x28140a2d1188c5a,0x44120908824120a,0x282211088242209,0x9c1209088441209,0x28440a088242209,0x1041446050288db8,0x24020e2d104186f,0x1041201008248209,0x104820900828820a,0x4e041211048241,0x24120900804820a,0x241409048040209,0x104120920824020a,0x28140137908de5a,0x240209008240201,0x1040209048041201,0x240209008240209,0x24120104824820a,0x24020a04824020a,0x241209208248211,0x6e4020900824820a,0x44220100828140a,0x440228088440228,0x45011088045011,0x240211008440209,0xa02211008442211,0x241201140442201,0x41c0e070301c0e,0x441201088442211,0x41846230301211,0x44221100804140a,0x381211088240211,0x4140a008388c46,0x42209008441201,0x241411008440211,0x442209008441211,0x288dba008281209,0x381c0c07038020a,0x4180c11030020e,0x301801140281428,0x30180c00830180c,0x281801060304e27,0x38020c00838140e,0x281428008381c22,0x381c0e070380228,0x41c27138381c01,0x38020e05038140e,0x44428008881401,0x880209008880209,0x44422008884e01,0xa0220a048041c22,0xa0140a140440209,0x281c0adc804140a,0x4140a056e8020e,0x38140a138284e27,0x138041c0a]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_20 : List (List Nat) := [[w104,w136,w165,w221,w243,w251],[w4,w104,w136,w165,w221,w251],[w104,w136,w174,w219,w221,w251,w271],[w104,w136,w174,w221,w249,w251,w271],[w104,w136,w174,w216,w221,w251,w271],[w27,w49,w104,w136,w174,w221,w251,w271],[w49,w104,w136,w207,w221,w251,w271],[w49,w104,w136,w221,w251,w270,w271],[w12,w49,w104,w136,w221,w251,w271],[w27,w49,w104,w136,w221,w251,w271],[w49,w104,w136,w214,w221,w251,w271],[w29,w49,w104,w136,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_20 : LevelN true n106_T 8 n106_d8_20 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x33040e065ae400e,0x64c1822110304422,0x33780cdd833340c,0x881c220609c4e0c,0x3b3c0e110881c22,0x9c1dbe076f41d9f,0x884422110884427,0x884427110884422,0x6fc4422138884e22,0x9c44271170b83c0,0x38140e0703b7022,0x381c0a070281c0a,0x38140a05028440e,0x381c0c07038440e,0x30180c11030180e,0x9c4e0c140281428,0x381c0e110381c0c,0x9c4e0e140281428,0x88500a11028500e,0xa014281109c4e22,0x8040201008040a,0x100401008100801,0x100402008080802,0x40402010080404,0x40804008040402,0x41404050100401,0x2c1602020100402,0x4020a05004160b,0x80209008240202,0x40404008240801,0x40209008100204,0x80202010101401,0x41404010041e04,0x440202008280202,0x280801020080802,0x4140a008040402,0x41c120c0303012,0xa0140a140042412,0x4040c0685c0401,0x5c18ff7f830180d,0x482401008281401,0x340228050285001,0x481601068481618,0x4140a00861feff,0x41201140041401,0x3fc0212008240212,0x384401090480212,0x8020e008380201,0xa02201010a0220a,0x28020a050a0140a,0x40020a05028020a,0x41e01048041401,0x8040105028140a,0xa85402010080402,0x80402010085402,0x8040201008042a,0xa80402150080402,0x8042a048a85409,0x80402150440411,0xa8160b0582c0402,0x245402150a8140a,0xa80402010a8122a,0xa8122a048a81202,0x8142a150a8122a,0xa82202010a80402,0x445402150440402,0x80402088a8042a,0xa80402088085402,0x44020415028142a,0x102204020940804,0x1010040b8204a01,0x101401020480818,0x4080a040102408,0x280209020100822,0x100404198100204,0x1008040207c080b,0x104404078100804,0x440804088b4ea09,0x100804088100811,0x440804088102204,0x100804088100811,0x178fe7f2f0281429,0x194505e7597cbeeb,0x194bc282f048ca2d,0x245a65328b4bc65,0x3acbd6c2f9781209,0x30bc172f0a0bc2d,0x178bc5e2f178505e,0xa0bc0a2f1fcbc65,0x17824650c194505e,0x195d65e32994bc28,0x178be0a050a0be65,0xa0bc0a051945028,0x1945065051781465,0x178146514178520a,0x194146514194bc65,0x105a043e810ea04,0x19408040201008eb,0x101404090105204,0x1f4221108b00080a,0x101475759f4ea75,0x194ca293a828080a,0x28080c050301429,0x2b860a0b8281404,0x1008e405028140a,0x285265328a4140a,0x28080a020381412,0x28140ae2028300a,0x10146514828ca0a,0x28080a05028080a,0x194140a050a0ca04,0x28080a05028ca0a,0xa0505e05010140a,0xa0bc12140a0bc2d,0x178185e141782e5e,0x48be282f060be28,0x178140a328a0505e,0xa0500a2f0281428,0x17cbeeb2f1fcfe5e,0x194525e32994bceb,0x17cbc09048245265,0x650bc5e16bacbd6d,0xa4bc652f0a0bc5e,0x194505e14178145e,0x17cca65149796c65,0x194505e2f8281428,0x178ca5e14828ca0a,0x280865051945065,0x102404050118004,0x30140a0205c140a,0x2814040c0281404,0xa01465050280812,0x281404050281404,0xb408f7021d4080a,0x10080402011d604,0x3ac221108c000865,0x10147575bdcea75,0x28ea6532bdc1404,0x28080405028140a,0x28140a75994caeb,0x28ca0a02028ca0a,0x281404050101429,0x4fe01051941465,0xa002eb0097c025e,0x45001050041401,0x10c02282f004140a,0x17cbc09048045a01,0x1785001073acbc0c,0x178bc2800828bc0a,0x4fe5e21978bc5e,0x28142800804bc0a,0x28145e14004140a,0x28025f2197dd65e,0xa0020a05178020a,0x4140a14004140a,0x28145e05178140a,0x4140105178140a,0xa0020a00804140a,0x281401140041401,0x280228050280228,0x10500a05004500a,0x4506505004140a,0x4140a008a0ca0a,0x38020e00830020c,0x45004008280801,0x38221100b000265,0x10140e07038180e,0x41865328301404,0x28080405004140a,0x28140107194ca0e,0x28020432810ca01,0x194020a050281404,0x20a]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_21 : List (List Nat) := [[w49,w104,w136,w221,w243,w251,w271],[w15,w49,w104,w136,w221,w251,w271],[w104,w136,w174,w221,w230,w251,w271],[w104,w136,w174,w206,w221,w251,w271],[w31,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w207,w221,w243,w251,w271],[w102,w136,w174,w221,w251,w271],[w91,w136,w174,w221,w251,w271],[w104,w132,w174,w221,w251,w271],[w67,w104,w174,w221,w251,w271],[w104,w136,w174,w221,w243,w270,w271],[w104,w136,w174,w221,w251,w268,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_21 : LevelN true n106_T 8 n106_d8_21 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x41c01060041801,0x48022800828020e,0x44401148058001,0x8802c0600058029,0x381c0c07038440e,0x30022805028500e,0x302e01060302e0c,0x28020c060a4520c,0x4500a050a0020a,0x600212070601c12,0x281401070a4520e,0xa0500a050a00201,0x28500a050a01401,0x28140105028020a,0x28520a148a4020a,0x4520114804140a,0xa40212008a402c0,0x41829148042e29,0x485229008605229,0x1941401051945001,0x38520105028ca28,0x41c013e8041801,0x19402430099402eb,0x9c4401600a40229,0x10c1ceb3e8301c7d,0x194ca0c1490cca65,0x10c020a050045229,0xa4ca651490cca65,0x28ca65008281401,0x4146500828ca65,0x28520a051945201,0x140405028080a05,0x80a02010140a05,0x80402010140405,0x80a02078140405,0x80a05028140a05,0x141e05010140405,0x3c0a0f028080a0f,0x140405058141605,0x240a0f028080a02,0x141e05078140405,0x804170b81451b7,0x80402010140405,0x80402010081e02,0x81e05010080402,0x3c0a02010440a02,0x3c1e0f078140402,0x8040201008040f,0x80401008a85401,0x80402008080402,0x40402010080402,0x4542a008040402,0x8b002058080401,0x8040200838040b,0x4160f0782c0402,0x24020200804140a,0x45401010041201,0x24022a008a8022a,0x80402140040201,0x81e02008280402,0x80202010080402,0x4020a078040202,0x8040f008a01e02,0x3c1e010583c1e01,0x3c0228008240228,0x4220f010041201,0x3c1e11008080411,0x804010783c1e01,0x7061f015b81602,0x8040201004542a,0x81401078081e02,0x3c0401150a80201,0x41e0f0783c040f,0xa8022a00804140a,0x45001150045401,0x81e0f010a00201,0x8040f010041e0f,0x41e0f0783c0201,0x84a0f078943f6f,0x3c4a60300cc0433,0x4161f0587c4a0f,0xb4122d048a8022a,0x3c1e282d888505b,0x81e0f078080202,0x3c1e1100844040a,0x3c140f0783c020a,0x81e0f088081e01,0x3c1e0f078440425,0x281e0f0783c1e0a,0x303e0206030040f,0x81811010301802,0x3c040c010084602,0x441802050082002,0x442226010443e22,0x7c200f078400423,0x8221101030140a,0x281811080441e11,0x440411010301811,0x3c1810088082202,0x341a19068401e0a,0x94220d120441a19,0x401e0f080942211,0x34561112028140d,0x3c2025088444a11,0x44560a05034200f,0x40220f088442211,0x3f8617088284411,0x441411050441e11,0x641a0d078281e10,0x44240d088381a0d,0x3c1e10128442225,0x48220d050284810,0x404a1108894220d,0x38140a068401e0f,0x441e11088442211,0x382411050382210,0x28220a0883c220f,0xac160f0503c2011,0x2c3011158641619,0x981611118441611,0x28140b0803c1e0b,0x4416110c0ac221f,0x90200f078401611,0x442211088ac140a,0x284411080441e11,0x441e1107f103011,0x281e1008828220a,0x1d83e243b1d8480f,0x28c80a320904464,0x1d84876121d81464,0x28c86406028180a,0x190140a05028140a,0x190c8e4051903e22,0x29a41f6907c140a,0x28140a05190c80a,0x190c86432190140a,0x190c86432088c822,0x190c80a11028c864,0x8146401028140a,0x28c80a05028c864,0x3c1e0f050a01464,0x90c80a05028c80a,0xa802190f8903219,0x40141108828022a,0x281402008401e0f,0x28140106804040a,0x441401150a80201,0x4200f078401411,0x2c020a05028140d,0x45401008281401,0x24022a008a8022a,0x42401048041401,0x42201008881411,0x80211078441e0a,0x42201010282211,0x400211008282211,0x40401050281e0f,0x44020f008281e0f,17]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_22 : List (List Nat) := [[w104,w107,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w253,w271],[w104,w136,w174,w221,w222,w251,w271],[w27,w104,w136,w174,w221,w243,w251,w271],[w27,w104,w136,w174,w221,w243,w271],[w15,w27,w104,w136,w174,w221,w271],[w104,w136,w174,w221,w233,w251,w271],[w28,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w214,w221,w243,w251,w271],[w104,w135,w174,w221,w251,w271],[w69,w104,w174,w221,w251,w271],[w104,w136,w172,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_22 : LevelN true n106_T 8 n106_d8_22 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x2c0405028080405,0x140a02028080b70,0x140405010080a05,0x140402078140402,0x140405028080a02,0x80a0d028080a0b,0x81205010141a05,0x80a02010080a02,0x140402088140402,0x8040a028080410,0x140a05028141a05,0x2c0a0f028080a02,0x140405058141605,0x880a100283c0a02,0x804020b85c0a28,0x3c2002010080402,0x7c0571058081e28,0x80401150a80384,0x42002078080402,0x340202010a05002,0x46601010a01401,0x81e0f01004542a,0x2c1a010583c1e10,0x28020b008a0500b,0x4540105804140b,0x24022a008a8022a,0x42401048045001,0x41201008885009,0x281e020503c0428,0x404020883c0401,0x40402078080211,0x4140a0783c2001,0x3c020a0783c0211,0x7c321f0f8080401,0x28022a150043e1f,0x281402008282211,0x3c1e2512804040a,0xa80201050280225,0x4141108828022a,0x2c020a050281425,0x2814011283c1e25,0x24022a008a80201,0x44a01048041401,0x4020a008a8022a,0x282211010041401,0x441e11078440202,0x42201050442201,0x28140f0083c1e02,0x281e25008442201,0x3c4a0f1283c020a,0x4542a008941e25,0x941e11008101e0f,0x802020883c0825,0x3c4a0a078041e0f,0xcc041f3b094020f,0x7cec0f07bdc6602,0x7c1e0f0f82c3e0b,0x1901e64020240809,0x8146411028c822,0x104a25010441e04,0x281e0f0503cc80f,0x3c140f0783c1e0f,0x28c80a051901e0f,0x190c80a32028c80c,0x28c80a05190c864,0x8140a320381c0a,0x281464050281464,0x1d83ef73b1d83e0a,0x190c80a323dcec64,0x2814767b9d9ee0a,0x28c81f69190140a,0x3483ed20f828c864,0x190c86405028140a,0x190c9c632714c864,0x2814643202b700a,0x71c040a05190040a,0x3c1e64051901464,0x3c1e0f0783c1e0f,0x3cdc0f0783c1e0f,0x3cdc6e0103cdc0f,0x3c1e6e0503c1e02,0x3cdc0f370941e6e,0x3c1e6e371b8dc6e,0x901e0f370281e6e,0x88dc1f0f891641f,0x281e6e3703cdc24,0x1b83e1f37028140a,0x28140a079b8dc0f,0x28dc6e371b8dc0a,0x3cdc0f05028dc0a,0x80a05010140a6e,0x80a02028340a05,0x80a02028080a02,0x80405010140402,0x140a05050140405,0x80a02028080a05,0x140405050141405,0x280a0a0282c0a0b,0x140405010140405,0x940a02028240a0a,0x280a0a050142e05,0x80a0202808040a,0x80402010080402,0x3c0a02010080402,0x140402050140402,0x28141102808040a,0x284a0a01008140a,0x2c140a05008040a,0x28120912828140a,0x80409048281425,0x804020883c220f,0x281e0f0883c0402,0xae40b01028140a,0x81202198083e1f,0x94040f010080402,0x7c1609050081402,0x3c4a020783c0409,0x8140a05028160f,0x94120f048081209,0x8140a048281409,0x3c040f010081e02,0x3c140f050281e02,0x4140a0087c180a,0x4c060008086601,0x43e0b00804140a,0x40201008040201,0x40201dc8040201,0x28020101004020a,0x42201008080201,0x281401008281e01,0x81401088040201,0x41e0a050040401,0x3c0201050040201,0x34180d068040201,0xa02212068441c0d,0x341e0f060a02211,0x34241106828140e,0x3c1a28088445011,0x441c0a050343e0f,0x48220f088442211,0x3c1c12088281c11,0x441411050441e11,0x38560b078281e0e,0x441618088ac180b,0x3c1e0b05844220b,0xac220e05028160e,0x3016110882c2218,0xac140a070ac1e0f,0x441e11088442211,0x383011050382218,0x28220a0883c220f,0x381c0f0503c1c11,0x301809070381c0c,0x3c1809088441209,0x241c0a05038180f,0x242211048241c0e,0x28140e0703c1e0e,0x88120911824120e,0x281c09110241e09,0x441211048381c09,0x281e0e088242209,15]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_23 : List (List Nat) := [[w52,w104,w136,w221,w251,w271],[w104,w136,w174,w221,w250,w251,w271],[w104,w136,w177,w221,w251,w271],[w104,w136,w167,w221,w251,w271],[w104,w136,w174,w221,w252,w271],[w104,w136,w174,w221,w244,w251,w271],[w104,w136,w174,w221,w244,w271],[w104,w136,w174,w209,w221,w251,w271],[w29,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w221,w243,w251,w257,w271],[w104,w136,w174,w221,w251,w257,w271],[w85,w104,w136,w174,w221,w243,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_23 : LevelN true n106_T 8 n106_d8_23 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x482212088482212,0x442411088442211,0x44141107048220f,0x38241806060240e,0x3c1e0c140442228,0x445017050281c17,0x48300f078485011,0x441e1107860140a,0x281e0e08828220a,0x383e0e060383e0f,0x44220f088301811,0x81e0f078081e0f,0x3c1e0f0603c1a0f,0x38220e050281c0f,0x3c1e110883c221f,0x2c1e0f0783c1e0d,0x28141f0783c1e0f,0x24221108844220e,0x44240f048441e0f,0x44140e0883c220f,0x3c22110103c1c0e,0x3c2211078442202,0x44220f0883c2211,0x3c1e0f0803c2211,0x3c1e0f0783c1e02,0x48040c058081e0a,0x8040901048040e,0x82e02128080402,0x24240b0485c040a,0x941612010281402,0x24040b05028240b,0x242409128240409,0x28040e09024140e,0x381402050081402,0x8180b01094140a,0x81202198081c1f,0xcc0425010080402,0x881609070081402,0x82211010241c1f,0x28141f05894161f,0x88040911024040b,0x281c09168244a09,0x440411010381c09,0x28140e088082202,0x383e020602c0425,0x80402048086602,0x2804100103c0402,0x8121f058241c02,0x2c1e0f080081e0f,0x24120205828141f,0x3812100483c1202,0x81e0207038120a,0x3c200f0103c040f,0x7c040c058081e0a,0x80409010cc041f,0x84a25010080402,0x941e02010344a02,0x81402198940402,0x3c04090f82c120e,0x94160b06894040f,0x2c1e1f1282c1625,0x28141f0582c4a0f,0x24120204824040b,0x242425048244a25,0xb44a09048941e09,0x81c0e048281c09,0x441e02010441e02,0x3c04020503c0402,0x8040f0103c040a,0x441e0a050404a02,0x28140f070941e0f,0x8180b010941e0a,0x81202198081c1f,0xcc0425010080402,0x7c1609070081402,0x2c3e02050280409,0x8160a0507c1625,0xb41225048081209,0x81c0e048281c09,0x28040a01028040a,0x64321f12828140e,0x460219088643f01,0x3c040f0783c040f,0x3c1e0f088441e28,0x44500a050a01e0f,0x3c1e28078443e26,0x44220f0583c1e0f,0x28500f0783c1e0f,0x441e0f04844500a,0x442211088a01e09,0x285011078441e11,0x442202078a05011,0x4422110103c2211,0x3c140f0783c040f,0x44220f088441e0f,0x3c500f0883c220f,0xa002280083c1e0f,0x40201140045001,0x422010083c0201,0x40211008045001,0x40228078040202,0x41c0c00804500f,0x4140f060040433,0x4020a0087c1601,0x77401008040201,0x40411008100201,0x3c0201321900228,0x41e010083c0201,0x90542a060300201,0x301a01028901801,0x40201cd830180c,0x1843e2b028ac0a01,0x42e050b814c21f,0x33760c6d0a8022a,0x1d8ec76199d8660c,0x91f0f8078941e25,0x38180e6e3700424,0x3e1b8100603c140f,0x14020a05005b8f8,0x140a0d028141a05,0x340a0d0285c0a0d,0x35b805060341a05,0x301a0d068141a05,0x140a05068141a05,0x3700a0d028340a05,0x141605068141a05,0x340a0d0282c0a0d,0x15b8050b8142e05,0x240a0d028240a17,0x5c0a17060142405,0x81a336e3706617,0xcc220d010142205,0x381a0e068cdf0f8,0x3404dc050141e05,0x14200d6e3e1b80c,0x30020f028081a0a,0x402010f804c201,0x402250083c0201,0x900201060300202,0x901a0102804180c,0x145601060301801,0x40201008040201,0x466760080403bc,0x360020124004ec76,0x40201]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_24 : List (List Nat) := [[w104,w136,w174,w221,w243,w251,w260,w271],[w63,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w221,w243,w251,w266,w271],[w47,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w206,w221,w243,w251,w271],[w104,w136,w174,w221,w243,w251,w269,w271],[w13,w104,w136,w174,w221,w243,w251,w271],[w13,w104,w136,w174,w221,w251,w271],[w26,w104,w136,w174,w221,w243,w251,w271],[w104,w136,w173,w221,w251,w271],[w53,w104,w136,w221,w251,w271],[w104,w136,w174,w220,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_24 : LevelN true n106_T 8 n106_d8_24 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x3e85600158001c61,0xa855c81218448fa,0x3e0e0087c1c61,0x40201308381601,0xa80218248609201,0x381dbd073b05401,0x95a4d26902da40b,0x7c3e070383c4a0f,0x3c140f070180c0d,0x2814010301c0e06,0x38022400f240201,0x3c0201008040201,0x403cb1280403ca,0x7c020107038020d,0x25c0200158041c61,0x2c0200009841c97,0x4020100838021f,0x348020100ef80201,0x40e0169348020b,0x616ea01008040c01,0x26c02080b804022a,0x600201150a8029b,0x4022a150040212,0x42401008044401,0x4440100804022a,0x7144401168100201,0x57401008a85401,0xa85401008041201,0x4020100805fe01,0x4020e008040210,0x7c02610089003cc,0x44a01078040201,0x402c0110041201,0x4101700e1aec22,0x402120c0053a9d,0xa84401008480201,0x40201110040201,0x2ec03c6110045a04,0x5dc0201008a40201,0xcc020112734021f,0x43e01301800202,0x2c0201070043fce,0x4020100804021f,0x77e01008040201,0x42201008940201,0x41e0f00804140a,0x2814010100405cf,0x4020f008041401,0x1d9fa76079d8ec01,0x3c1e2407bf4ecfd,0x3483ed20f83dc876,0x3da40f078381e1f,0x102204088a855d0,0x7001464150045401,0x101fcf0083c1464,0x281e643203c2201,0x941e0a008040201,0x1901e0f0783c040f,0x3c1e0f051901e0a,0x94020a078041e0a,0x7c4a1f128904bd1,0x3c0201008a85401,0x3c140f05028220f,0x4140f008384a25,0x8660212e5c3f78,0x2c3e1f12980c033,0x245a09150a8161f,0x8505be08a0b62d,0x97a4010783c0401,0x280201e3894140a,0x3c140a0783c1e0a,0x80402010080402,0x8040b010080402,0x81202010081602,0x80402010240402,0x80402088080402,0x440402010384a02,0x80402140080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80402048241209,0x2c1e0f058081602,0x24040205828140b,0x241209048080402,0x85009048241209,0x940402010080402,0x945002010080402,0x9002760083c140f,0x402010f805a401,0x404010083c0201,0x1d8ec2500804500f,0x41ef700bdcec01,0x40201008043ed2,0x10020100f080201,0x190c9d20083c2201,0x4020f008041e01,0x383e24060384801,0x442209048901809,0x2848100783c2009,0x24121f070241c0a,0x401e0f080242211,0x24120907028141f,0x3812100483c1209,0x24220907038120a,0x402011048441211,0x482e1207840140f,0x3c4a12090482424,0x48200f078404a0f,0x60240e07028140e,0x3c1e2507048300c,0x2848100783c2025,0x404a0f078942e0a,0x60140a090401e0f,0x281e0a0783c1e0f,0x8040f0503c200f,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80402048241209,0x804020103c040f,0x281e0f0783c0402,0x24040201028140a,0x80402010081202,0x241209048241202,0x80402050241209,0x80402078080402,0x8040f010080411,0x8040f010082202,0x80402078080402,0x783c1e0f]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8_25 : List (List Nat) := [[w104,w136,w178,w221,w251,w271],[w104,w136,w166,w221,w251,w271],[w104,w136,w174,w215,w221,w251,w271],[w104,w110,w136,w174,w221,w251,w271],[w104,w136,w174,w208,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l8_25 : LevelN true n106_T 8 n106_d8_25 :=
  levelStep_fast (nl := 207) (nx := n106_x7) (hintWords 512 7 [0x5c1c120c0303012,0xa0140a1405c2412,0x28140e0b8a4520c,0x285012090482417,0x48302914848500a,0xa0140a14060140a,0x38440e090a45221,0x28500e09038140a,0x38140a050281428,0x38180e070a4140a,0x24120c060241c0e,0x304e27060242211,0x381c0907028140e,0x9c1c09088441209,0x241c0a050381c27,0x881227048241209,0x241c0e048281c09,0x441211048441211,0x8040213828140e,0x80402010080402,0x80402010080402,0x80402010080402,0x80402010080402,0x80409048241202,0x80402050081402,0x3c1602050080402,0x8140a05028160f,0x80409010240402,0x241209010080402,0x281209048241209,0x440402010080402,0x80402050080402,0x8041101008040a,0x280402050080402,0x3c140f050080402,0x341a050283c1e05,0x140a0d028340b79,0x144a25028900a0d,0x3c0a0d080940a0f,0x14480d0283c200f,0x2c0a0d028340a0d,0x141205068141605,0x84a09028480a0d,0x4004050883c2205,0x3c200f07814040d,0x280a24068400a10,0x140a0506814040d,0x3c0a250283c0a05,0x141a05068142005,0x400a0f028940a0f,0x3c2e170285c1805,0x3c4a0f1283c1e0f,0x80402078401e10,0x80402010080402,0x80402010080402,0x80402010080402,0x240402010080402,0x3c0402010241209,0x80402010081e02,0x28160f0783c1e02,0x8120201008160a,0x81202010080409,0x241209048240402,0x80428048241209,0x401e02010080402,0x80411010080402,0x81e02010082202,0x804020103c0402,0x3c1e02010080402,0x3c1e0f]) n106_cfg n106_l7 n106_len7 rfl (by decide +kernel)
def n106_d8 : List (List Nat) := ((((n106_d8_0 ++ (n106_d8_1 ++ n106_d8_2)) ++ (n106_d8_3 ++ (n106_d8_4 ++ n106_d8_5))) ++ ((n106_d8_6 ++ (n106_d8_7 ++ n106_d8_8)) ++ ((n106_d8_9 ++ n106_d8_10) ++ (n106_d8_11 ++ n106_d8_12)))) ++ (((n106_d8_13 ++ (n106_d8_14 ++ n106_d8_15)) ++ (n106_d8_16 ++ (n106_d8_17 ++ n106_d8_18))) ++ ((n106_d8_19 ++ (n106_d8_20 ++ n106_d8_21)) ++ ((n106_d8_22 ++ n106_d8_23) ++ (n106_d8_24 ++ n106_d8_25)))))
theorem n106_l8 : LevelN true n106_T 8 n106_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n106_l8_0 (LevelN_append n106_l8_1 n106_l8_2)) (LevelN_append n106_l8_3 (LevelN_append n106_l8_4 n106_l8_5))) (LevelN_append (LevelN_append n106_l8_6 (LevelN_append n106_l8_7 n106_l8_8)) (LevelN_append (LevelN_append n106_l8_9 n106_l8_10) (LevelN_append n106_l8_11 n106_l8_12)))) (LevelN_append (LevelN_append (LevelN_append n106_l8_13 (LevelN_append n106_l8_14 n106_l8_15)) (LevelN_append n106_l8_16 (LevelN_append n106_l8_17 n106_l8_18))) (LevelN_append (LevelN_append n106_l8_19 (LevelN_append n106_l8_20 n106_l8_21)) (LevelN_append (LevelN_append n106_l8_22 n106_l8_23) (LevelN_append n106_l8_24 n106_l8_25)))))
def n106_x8 := toC16 n106_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len8 : 305 = n106_d8.length := by decide +kernel
def n106_d9_0 : List (List Nat) := [[w95,w104,w136,w174,w221,w251,w271],[w104,w136,w162,w174,w221,w251,w271],[w104,w162,w174,w221,w251,w271],[w60,w104,w136,w174,w221,w251,w271],[w72,w104,w136,w174,w221,w251,w271],[w72,w104,w174,w221,w251,w271],[w96,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w197,w221,w251,w271],[w35,w104,w136,w174,w221,w251,w271],[w78,w104,w136,w174,w221,w251,w271],[w97,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w234,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_0 : LevelN true n106_T 9 n106_d9_0 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 512 7 [0x4141c0e068301c02,0xac1c02108ac1c02,0x8c0423010380422,0x8202b070083202,0x38560e014305610,0x38180d070ac1c02,0x81a02070341c02,0x34040201008040d,0x341a02068081a02,0x81a2b010ac1a2b,0x34560d15834560d,0x485c0216848042b,0x481c12070382424,0x38041f01090040e,0x34480e120381c02,0x3a1a0d0602c1c0c,0x601a17070381b0e,0x43c180b19834160d,0x381a0c88034180d,0x2e220d06030160d,0x44c161305c481a13,0x34260b0c82c320b,0x4c17150684c1714,0x2c180d0602e2c0d,0x843021058883013,0x2e31170982c440b,0x16017191184c1623,0x2c201a0802e341a,0x381c0e05c6c3413,0xb816190c02c260b,0x38311c170605c18,0x2c320b0c82e3a18,0x47c1c0e8f064160e,0x48419200643a0b0d,0x48e440c0c830320c,0x30180c06496480c,0x66532809c9c2726,0x4e58139584e5419,0x64332e09830192d,0x4d66933994c6612f,0x4e433389bcd8180c,0x327619060327419,0x30160e0700a780c,0x8420d0600a0813,0x8c040c010881a0c,0x3418020c8084602,0x30053d068400410,0x8180d070081c0d,0x81c0c06830160e,0x8040201034040d,0xa7c0d010341802,0x2c1a0b06834040d,0x34160d0102c1602,0x60040b0682c1a0b,0x3030240c0b80419,0x90040c0c038300c,0x301802070083202,0x34260e068901c24,0x344212070341c0e,0x8c3e0e06888240e,0x7c1c0d1307c460d,0x381b3f0f8401a10,0x341c0e070341c0e,0x301b0e074341a0e,0x343e0d090342e0e,0x381a1f068301a33,0xb8560e068341c0d,0xac1c0d170ac1c0d,0x381a26158381a19,0x36822b07036802b,0x38560e06838560e,0x7c242e090b4241f,0x38240e090381c12,0x7c1c1f0f87c3e1f,0x43a1a1f0707c1c0e,0x641c2e070b81d04,0x3a860ea10384c0e,0xb81944060381c0e,0x328a0c0c830320c,0x645c0c070381946,0xba922ea40ba8e19,0x669b4ca58381d4a,0x540320e0753c334e,0x8180c015441c0e,0x300552170302e0e,0x881809a98381817,0x84602118081802,0x400410120300419,0x81c17060084424,0x81817010302e0e,0x3004220605c1817,0x80402010081809,0x5c0417010900424,0x4422020485c2e09,0x302e22120902e02,0x240409048081817,0x242e0c0485c1224,0x82202088081817,0x901824060440411,0x5e880d06c801a0d,0x34440d06048440c,0x301a33068cc4422,0x31800d06034180d,0x34560d158341ac0,0x4c1a0e068841a0e,0x34560d15834560d,0x30242b068ac1a2b,0x48322d10848660c,0x882554110842422,0x5586621090302555,0x84420d118cc460d,0x841a10110401b57,0x341c0c07036b021,0x306619198886621,0x8440c065643233,0x4c181207008180c,0x56c1c0c09030055a,0x8c040c010841812,0x9018020c8084602,0x30055c120400410,0x8180c070081c0c,0x30040c090081818,0x804220605c1812,0x84802120080402,0x482417060081817,0x4804120c0082412,0x602418090602418,0x902422010b42402,0x30240c090301812,0x818020c8084802,0x881a2406090180c,0x88122e068381221,0x88120c060241c0d,0x26ba09118244609,0x884410048404422,0x881c09070304409,0xb81a0d908341ac0,0x881817110341809,0x301a0c048442209,0xac120d06034180d,0x34121108824120d,0xac1a2b068ac1a2b,0x241222048641209,0x881217110244417,0x2422096005c1217,0x304411048441211,0x38042311808440c,0x2c1802af04c180b,0x30120c0157c1c0c,0x8818090600ac021,0x9418020c8300561,0x300562128400410,0x81828070081c28,0xcc040c0f808180b,0x8c0423060081202,0x900425060081802,0x2c1233010a00563,0x64160bb2008121f,0x2c3e0b1282c3e02,0x240409048081628,0x24500c048b41225,0x84a0212808182d,0x945025060a00428,0x8320d010641a02,0x8460c01044040d,0x846190108c0423,0x34040a01034040f,0x442202088345611,0x8c2223088380402,0x34560f078344c02,0x82211010ac140a,0x84611118444402,0x59422170883c2221,0x8c4602b305c220a,0x823670108c2202,0x402368010440411,0x46d202118442002,0x3ed423088380423,0x1e0a]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9_1 : List (List Nat) := [[w19,w104,w136,w174,w221,w251,w271],[w83,w104,w136,w174,w221,w251,w271],[w100,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w258,w271],[w6,w104,w136,w174,w221,w251,w271],[w86,w104,w136,w174,w221,w251,w271],[w103,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w271,w272],[w0,w104,w136,w174,w221,w251,w271],[w92,w104,w136,w174,w221,w251,w271],[w104,w123,w136,w174,w221,w251,w271],[w104,w136,w174,w201,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_1 : LevelN true n106_T 9 n106_d9_1 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 512 7 [0x8c4623010304602,0x3846231180ad626,0x8c04210888c056c,0x8c0423118084411,0xada0f08008200f,0x301423010381423,0x81833010306602,0x8c0423010440433,0x90040f0108c1802,0xcc4c11198081402,0x84611088980411,0x2814331303c1e33,0x3c220208844040c,0x30220a06046dc11,0x44041101044040c,0x81e0a078302202,0x8320b070084623,0x841222010381658,0x301802110244202,0x94200208096de02,0x38040e145c00419,0x340419058083228,0x300409010340419,0x640423060084602,0x85002b88340425,0x2c04090682c120d,0x34162505834040b,0x812090102c500b,0xa2e4090b8244a09,0x83225015cc2e09,0x5d45002140084b74,0x82010010945025,0x30057609830180e,0x301802bb838180c,0x30180c015e0420c,0x8c18020600af222,0x5ec320c0108c057a,0x38180c014181824,0x301802060301c02,0x8180c0600a450f,0x8040c01030040c,0x400410060403202,0x881802060081824,0x8341a01088357c,0x30180cbe840201a,0x40440211064040c,0x30180c060304410,0x30041901040040c,0x401810060301802,0x5141a0d918341a0c,0x3c1e25068901a24,0x40200f080302025,0x901a24084182010,0x3c4a2b068ac1a0d,0x40200f078404a0f,0x4c2010078401e0e,0x3c1e2515834560d,0x8820100783c2025,0x8844100803c200f,0x3c1f7e0b8302e22,0x3c200fbf83c1e0f,0x3c4a0f1288c1e10,0x3c200f08040200f,0x3c1c100803f0010,0x402002060400410,0x402010016042610,0x844100800b040e,0x8c0410010882010,0x40200f0c8082002,0x402002070402002,0x303e0206030040c,0x80402060081802,0x302010078400402,0x883e0c010300410,0x40040f07808441f,0x303e0c0f8401e0f,0x3c1e100103c1e02,0x30180c060301810,0x81e02078081e02,0x401e1007830200f,0x4c1a0e068402010,0x90440d07034260d,0x5bc1a22120841a21,0x930624118344624,0x341c24c2034180c,0x442480d06e14480e,0x34494606cf81b25,0x34480db18901a24,0x302010080304971,0xac1a0d120344810,0x34560d15834560d,0xac1a2b068ac2010,0x4020220b8882e33,0x61c2e0c0be184417,0xcc18330c8402033,0x380410060431019,0x624260c06038040e,0xb140e060381802,0x88180c01084180c,0x84602118081802,0x400410120300419,0x30040c060331624,0x8180206038040c,0x90040201008040c,0x38040e060384802,0x9800ec6038180c,0x6344824070081c1a,0x643202070381c0e,0x30198e120918002,0x84802060301c0e,0x90180c010380419,0x341a0c06834480e,0x341817600342e0e,0x301a0c140281428,0x341c0a070301c0d,0x34560d070301a0e,0xac1a2805028502b,0x34560a05034560d,0x381a0e05038140e,0x3002ec0140281428,0x382e0a050381c17,0x281c0ac78384417,0x285190070842e0e,0x28140a050281428,0x8c140e0508c1591,0x3b240e07028140e,0x401c0e050401593,0x38040e0702b280e,0x6541c0e07038040c,0xb2c0e070381c02,0x380597108381c0e,0x81c02cc0881c0e,0x3804190108c0423,0x2b3224080082024,0x38040c070081c0e,0x30180260030040e,0x84802010080402,0x301c0e050380424,0x28040e070381c0e,0x381c2412038040a,0x8140a01038140a,0x281c0e6009048c0,0x28040a010381c0a,0x28140e050081402,0x341c0d070381a24,0x881a0e0684c1a0c,0x341817108341817,0x3066230688c6770,0x30200d08033080d,0x301a0d06030180c,0x342e0d0b8301a0d,0x301a0c068cc1a33,0x301c0e06830180d,0xac1a2b068ac1a0e,0x34560d15834560d,0x5c3217198ac1a2b,0x5c180c0bb002ec0,0x646619198302e0e,0x381c0c060381c33,0x301b9a06838120c,0x341b11068341c09,0x44120909034120e,0x381a1f068881211,0x241c0e068341c0d,0x24460907024440e,0x40300e048981223,0x601c09110602009,0x38240e0c038120e,0x44120e048381a22,0x34300d0c0341211,0x241209048601a18,0x481c09090242409,0x441211048382409,0x383e0e088242209,0xb8560b0982c561f,0x2c182b158485617,0xac162e158301621,0x630562215df01626,0x48440e090ac1c2b,0x2c442205888160e,0x2c24130582c162e,0xb82413058481612,0xb4240b07038240b,0xb8441211048440b,0x2c5c0b108481c12,0xb842210588c1623,0x84420b08088200b,0x84160e07038162e,0x2c1c0b1302c440b,0x220703b3626]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9_2 : List (List Nat) := [[w37,w104,w136,w174,w221,w251,w271],[w61,w104,w136,w174,w221,w251,w271],[w104,w125,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w238,w251,w271],[w21,w104,w136,w174,w221,w251,w271],[w62,w104,w136,w174,w221,w251,w271],[w104,w130,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w261,w271],[w7,w104,w136,w174,w221,w251,w271],[w64,w104,w136,w174,w221,w251,w271],[w104,w133,w136,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w271,w273]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_2 : LevelN true n106_T 9 n106_d9_2 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 512 7 [0x341c0dce0341c0d,0x841c12070381a0c,0x7c460d1187c1c0d,0x401a100f8381a26,0x341c0e070373a1f,0x36240d068381c0e,0x7c1a120685c1c0d,0x343e0d0d034660d,0x481c0d068381a0e,0x601c0d11038240e,0x601a1806898300d,0x7c300e06838300d,0x483e12110485a12,0x7c1c12070481c0e,0x383e0e0f87c3e1f,0xac18090f8383e0e,0x88160c15888139e,0x244409070381221,0x88139f0488c1223,0x244412080242012,0x300240e048382422,0x245c2b0584c162b,0x24221104824242b,0x3856c0158885622,0x38242205838122b,0x2c2409088441222,0x241612058481612,0x481212048241209,0x258012048484409,0x441211048441211,0x81c02110381c22,0x2c040e0103005a0,0x81a02070340513,0x84c02015900409,0x85002068084a02,0x241c021188c160d,0x380422048380421,0x400410128380426,0x81c280700b4225,0x345c0b04838500e,0x8c16230702c120e,0x2c4a0b070341c02,0x381628058381ba2,0x244a09010241202,0x382409140381212,0x84ba3010984a02,0x945025070a00428,0x44322b05864162b,0x2c221105844302b,0xac461111844182b,0x28342b0783c3419,0x2c221805844560a,0x2c460b11844460e,0x7c160f0787c4626,0x4422110882c140a,0x444611118444411,0x69022180883c2221,0x8c4611d2860220a,0x28220a0883c220f,0x401e1008e981e11,0x284611d38284611,0x3c140fd408c220e,0x2c46110c82c4611,0x4446110708c160c,0x8c22220888c2221,0x4022100788c2223,0x441c0a11847520f,0x2c320b068381423,0x2c2212068441c0d,0x3c340b118442219,0x441a0a050381a0f,0x8c2223058441a0b,0x2c1e0f0688c1c0b,0x44221105828140d,0x3822120883c2211,0x8c220f07048220a,0x44141105047540f,0x81802078281e0e,0x8c160c011600426,0x840421048880423,0x160040e070084409,0x84c25080082025,0x98500e010385058,0x84c2b0104c1602,0x8040201024042b,0x85002158084a02,0x244c180982c122b,0x8c1c0b1182c1c02,0x7c260b1282c4c1f,0x240413058a01626,0x243009128240409,0x9405ac0c02451ab,0x6b45002140084a02,0x6b81a0e068945025,0x4501a0d07034180d,0x34240d0b8381a0d,0x40201a068cc1a1f,0x40200d070341c0d,0x381a21090381a10,0x34461f070344412,0x34260e0f8983e23,0x381c0e068381c0e,0x7c1c0d09034240d,0x40200e080983e0d,0x381a0e068383e10,0x402022090b4241f,0x38240e090381c12,0x7c1c1f0f840201f,0x2c5610070401c0e,0x605624a00ac1613,0x3c200b0783c162b,0x3c200f06040200f,0xac482b126bc2010,0x3c1e0b058601618,0x2c200f08038200b,0x7c161f0804c1610,0x3c200b0783c160b,0x3c200f11040200f,0x383022110882010,0x3c1e0f0783f6018,0x8c1e10078401fb1,0x40200f0782c1e0b,0x3f6410078401e10,0x401e10078382010,0x40200fda6cc2010,0x3c1c10086d41810,0x882010078882010,0x3c200f1183c200f,0x40200f080401e26,0x341a0e080401e0e,0x481a24070341b15,0x3c20250783c4a0d,0x341a2406890200f,0x941e0f128481a12,0x401c100803c2010,0x3c1e25070341c0d,0x381c100783c2025,0x3c1e0f070481c12,0x3c200f1283c4a0f,0x2f6c2b0602c1e10,0x2c2010058305613,0x883021058843022,0x2f6e230982cb00b,0x383fb9dc04c1623,0x38160e0f84c160e,0xac1613058af741f,0xac162b0c0ac4541,0x6345610085f41626,0x2c300b0c0ac1c2b,0x7c260b0582f440b,0x7c200e08040160e,0x2c44180582c3e0b,0x6376220c0402022,0x7c161005ef0300e,0x3821bd1302c1c0b,0x301bbe068381a10,0x341b16068341c0d,0x343e0d090342e0e,0x381a1f068301a33,0x341c0e068341c0d,0x88240e06884240e,0x7c460d1187c1c0d,0x401a100f8381a26,0x481a0e0703b7e1f,0x7c1a1f07034240d,0x381c1f0687c1a26,0x483e0e070381a0e,0x38241f090b8242d,0x7c3e0e09038240e,0x381c1f0707c3e1f,0x2c180b1587c1c1f,0x2c5618158301c2b,0xac182b0602c140a,0x28182b15828140e,0x2c300c15838140e,0x28140b058383013,0x381c0b0702c1c0b,0x38160e05838140e,0x605c0b05028160e,0x60140a07038302e,0x3815c007088300e,0x2f820e108601c0a,0x28140a05028160a,0x281c0a1182b840a,0x70c1c0e050281c23,0x28200e07028200a,0x1c0e]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9_3 : List (List Nat) := [[w1,w104,w136,w174,w221,w251,w271],[w68,w104,w136,w174,w221,w251,w271],[w104,w136,w163,w174,w221,w251,w271],[w104,w136,w174,w221,w242,w251,w271],[w24,w104,w136,w174,w221,w251,w271],[w44,w104,w136,w174,w221,w251,w271],[w104,w136,w164,w174,w221,w251,w271],[w104,w136,w174,w221,w251,w267,w271],[w10,w104,w136,w174,w221,w251,w271],[w48,w104,w136,w174,w221,w251,w271],[w104,w136,w165,w174,w221,w251,w271],[w104,w136,w165,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_3 : LevelN true n106_T 9 n106_d9_3 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 512 7 [0x341c0a060341c0a,0x481c0a070381a0c,0x38240e05710420e,0x28460a0702b8a22,0x403e0e050981423,0x381c0ae307c200a,0x5c1c0d068301a0d,0xa0140a14034240d,0x28140e0687c1a0c,0x481c0d170481a0d,0x343e0d140281428,0x381c0e050381a1f,0x485c2805028500e,0x48140a07038241f,0x28140a14028500e,0x2c3e0a05038140a,0x38561305838560c,0x383022058381c0b,0x2cb00b07060420b,0x4c160e0588c1623,0x381c0e0802c200e,0xac1613058ac1c0e,0xac162b0c0ac180e,0x38560c15830160c,0x2c300b0c0ac1c2b,0x38260b0582c1c0b,0x38160e0702c1c0b,0x2c5c18058381c0e,0x601c0e0c0b8302e,0x98162605838300e,0x381c0e0702c1c0b,0xb83e029702c040e,0x81802e38081802,0x80409010cc0422,0x86602128080402,0xb8160e010cc0428,0x7c1609110081c0b,0x2c3e02088440409,0x2416280587c1625,0x880421110084623,0x84425080082025,0x300500e010385022,0x8804230488c4409,0xa04409168244a09,0x440411013005a09,0xa04a22088082202,0x6424180c8602425,0x243209090842409,0x8c220c048242211,0x3c1e190c8244611,0x481217050283217,0x241211088241212,0x9812230888c220e,0x2814120c03c1e12,0x244609118881218,0x241e09118841223,0x842409057201212,0x4412110488c4609,0x2422c00488c2209,0x8c22100484023c9,0x441c09118479409,0x8c120f0503f9623,0x241823118243223,0x8c13cc1708c4623,0x884609e68384623,0x401e230488c4609,0x2846091103c2009,0x645ac00508c120e,0x645a090c8b43219,0x24221104888122d,0x2814191103c1e22,0x441209168b41219,0xb4440f078b41211,0x8c1223048b8140a,0xb4120f0488c4409,0x25802d048284409,0x441211048441211,0x81802078281e22,0x38040c0108405ce,0x241c11108082611,0x840422110084623,0xb9e11080082011,0x740220e010382221,0xa8e12014bc1602,0x80402010240412,0x850020b8084a02,0x4404090902c1217,0x481625058480411,0x8c12220102c500b,0x4812250488c4409,0x84212048a3a209,0x98011010440411,0xb84a2812f4822c0,0x30122e170ba602e,0x2444090608ba622,0x242211048244422,0x30180c0110402022,0x38442e1103812c0,0x241222110244409,0x882010110242211,0x402009170b85c2e,0x244609118244409,0x8844091108845d4,0x2412c011038120e,0x401210110401209,0x881222110244422,0x4412110484412c0,0x482022080882209,0x484948090626218,0x3c1e251105c2421,0x3020100783c2025,0x93aa100803c200f,0x4824120905c4817,0x3c1e101283c1e25,0x401e10078382010,0x9430120c0482610,0x3c2022080941e0f,0x882022080402010,0x3c1e21090882422,0x3c200feb03c1e0f,0x3c4a0f1288c1e10,0x3c200f08040200f,0x40200fec75c2010,0x40121007f641c10,0x24181008027b410,0x382010048b82010,0x8c1210048882009,0x40200fed8242009,0x402009070402009,0xb83e24990b848c0,0x244409125504409,0x401e0f080242211,0x7c4409600918024,0x3c2009088441209,0x245c1f1707c200f,0x401e10048241209,0x244422048404410,0x242209088258022,0x3c200f080441211,0x5c42121105c1812,0x84242209038240c,0x842410080401c12,0x88442d11848462d,0x481c22108484422,0x62661809088440e,0xb42e120905e9212,0x5c20101105edc17,0x4824120bb002f8e,0x402418090602412,0xb430120c0483010,0x402022110485a12,0x882422110404410,0xb44410080b44212,0x404410117705ac0,0x245c0e064d05c0e,0x3019de11774440c,0x88180911027be22,0x441222048301955,0x30440c110301211,0xb8440e048301c0e,0x27c2220703bc022,0x381c2e110381222,0x381211088244409,0x381c0e070881c22,0x881222048381c09,0x78c440911827c423,0x4012101108813e4,0x881221110884422,0x27a209110279009,0x884422048884422,0x88440e04838440e,0x24220908827cac0,0x381c22110441211,0x3819358e0384422,0x8bd00cf3f98194a,0x30440cb9032ca0c,0xb81c0c070381986,0x3b480e117a81de9,0x381dbb070881dab,0x7b445ecf58881c0e,0x79580221108845ee,0x3be3f01108bdf08,0x7d41c0efa7cfe40e,34]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9_4 : List (List Nat) := [[w104,w136,w174,w221,w251,w271,w274],[w2,w104,w136,w174,w221,w251,w271],[w49,w104,w136,w174,w221,w251,w271],[w49,w104,w136,w221,w251,w271],[w104,w136,w174,w207,w221,w251,w271],[w104,w136,w174,w221,w251,w270,w271],[w12,w104,w136,w174,w221,w251,w271],[w27,w104,w136,w174,w221,w251,w271],[w104,w136,w174,w214,w221,w251,w271],[w104,w136,w174,w221,w251,w271,w275],[w3,w104,w136,w174,w221,w251,w271],[w29,w104,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_4 : LevelN true n106_T 9 n106_d9_4 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 1024 6 [0x38120600c06012,0x282805c1204817,0x5c0c05c0c0a00a,0x301705c0a0280e,0x30170380a0380a,0x28280481204812,0x6012060120a00a,0x38120600a02812,0x38120380a0380a,0x48220a00a02828,0x280e0880e04822,0x38210480e0480e,0x280a0a00a0a108,0x29f60280a0280a,0x38230280e02823,0x29f70380e0280a,0x28100380e02810,0x300e038090380e,0x38090300e03809,0x380e038090380e,0x380941c2203809,0x7e00908c0908c09,0x40090400e03809,0x380e0380a0880e,0x240e0380e0300e,0x4411024090300c,0x380c0300c03009,0x380e0240e0280a,0x38090441102409,0x280a0380e0380e,0x2409024090240e,0x280e0242202422,0x4409038220380e,0x44090440904409,0x380e0280a0880e,0x84123001703012,0x4c120381203017,0x38120381208412,0x48230b4210480e,0x8821048c00b423,0x88c00841004810,0x61360601208822,0x84120301752c12,0x5c2d3001703012,0x5c0c05c0c05c0c,0x381205c0e05c0c,0x300120381208412,0x60120601206012,0x60120601206012,0x3002d084123002d,0x84123002208412,0x88220841230022,0x880e03812794c0,0xb5f90b4220b40e,0x380e300c00380e,0x380c084c003022,0x84c00840e084c0,0x300c0084c0084c0,0x31374740e41de5,0x5cc0c5980c5300e,0x380c61c0c5f80c,0x6b00e6940e0300e,0x380e6f00e6c00e,0x7f5fc7edfa0380e,0x3a007fc0e039fe,0x93802c028040e,0x24020cc025341f,0x30028080203002,0x802008025bc02,0xa0020cc0203c02,0x241f02c090cc02,0x380f04c0f03802,0x80f03c0216002,0x2c1f02c0f03c1f,0x84090880202c28,0x24020840208809,0xb40903c0900809,0x7e82d024287bc09,0x8c2303c1004002,0x38020380f80c02,0x81008c0f8100f,0x80f0082303c10,0x900f0a00f8140f,0x441907c2406419,0x8c110941109022,0x3c0f0401909411,0x46060400c04010,0x40190401004410,0x44190280a09207,0x44260941107c22,0x3c0f0402508c11,0x46080400e04010,0x40260401004410,0x44260280a07e09,0x440f0441104411,0x44100442204410,0x28220442204410,0x402303dfb08811,0x8c11040110400f,0x3c110281102810,0x280f8281004010,0x401182c0a0400f,0x4002040110380a,0x30020400283002,0x400204c0b04002,0x8809040020380b,0x40020880904002,0x40020401003d09,0x834280400203828,0x5381f0093902c02,0x802024020cc02,0x3c025d00200967,0xcc020a00204002,0x68c020241f02c09,0x3c10009aa03c0f,0x2c2802c1f02c0f,0x3c090080902402,0x24280880904009,0x400f040027f02d,0x80f0081008c0f,0x440f0a00f0400f,0x94230441909423,0x4426094230440c,0x44230440e09423,0x44220442304421,0x450908c0f04010,0x28230440e02823,0x7c190641907e0e,0x94110641904419,0x3c0f0642504411,0x44190280a06419,0x44110941107c26,0x7c1f03c0f07c25,0x4411044260280a,0x44220440f04411,0x3dfd7e411029f0,0x402303c1004423,0x8420f0440a0440a,0x2c028440f0280f,0xcc0253c1f0093a,0x848020300202402,0x8025c00203002,0xcc020940200802,0x2c090cc0202802,0x4c0a038020241f,0x2802160020380a,0x2c2502c1f0080a,0x880202c0a0281f,0x84020880908409,0x94090080902402,0x240a7c4090b409,0x80e038027f82d,0x28100081002a03,0x280208c2302a13,0x80e08c0a02802,0x280a850230280e,0x380e0300e03825,0xa0110300c0440e,0x3c0f0302804411,0x8c0e0280a0380c,0x8c23044230440c,0xa0110380e0440c,0x3c0f0382804411,0x8c0e0280a0380e,0x44230461508c0e,0x461608c0e08c23,0x44c00441108c11,0x280e044c00440f,0x8c220440e03811,0x44230442304617,0x3c1103e1808c21,0x8c0a0382302811,0x382308c1108c11,0x461903c0f0280f,0x281003c2304410,0x30020380208c0e,0x38020300203802,0x380b038020380b,0x868210380903802,0x86c220380903802,0x940e0090a03802,0x941000a1c0400e,0x8c2302a1e8740e,0x381f0080c02c02,0x802024020cc02,0xcc020940200802,0x2c090380202802,0x80a028020241f,0x281f02c2502c1f,0x24c00240202c0a,0xb4090940930002,0x380e0240a03809,0x38020280202802,0x380e08c0a08c0a,0xa023044250280a,0x440c0a02304419,0xa023044260a023,0x4421044230440e,0x8c230442204423,0x40110400f08c11,0x390a08c0a87c0f,0x44190380c06419,0x44110a01103019,0x301903c0f03028,0x38260440c0280a,0x3828044110a011,0x280a0382603c0f,0x4411044110440e,0x29f2045dc0440f,0x3c1103dff30011,0x28230442302811,0x3c0a03e2003823]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9_5 : List (List Nat) := [[w104,w136,w174,w221,w243,w251,w271],[w104,w136,w174,w221,w251,w271,w276],[w4,w104,w136,w174,w221,w251,w271],[w15,w104,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l9_5 : LevelN true n106_T 9 n106_d9_5 :=
  levelStep_fast (nl := 305) (nx := n106_x8) (hintWords 1024 6 [0x5400e0313b4780e,0x5a80c0880c5640c,0x88a210300c5d40c,0x300c612230300c,0x380c6200c04010,0x880e66c0e0300e,0x380e6b40e6a00e,0x4e250380e04e24,0x380e6f4100400e,0x7482272c220380e,0x88220862608822,0x88100402208627,0x380e7d1f308822,0x8a6038a20030022,0x814238b22b8a823,0x8521083c1082810,0x380e03a200380e,0x38100401004010,0x3824040100380e,0x30240381f0900c,0x940f03c2503024,0x28240400f03c10,0x400f030100380a,0x381f030100400f,0x940f03c250381f,0x281f0400f03c10,0x400f038100380a,0x3c25038100400f,0x400f03c100940f,0x380e0280a0380e,0x400f8b41008810,0x8b810088100400f,0x3c0a03c0f03c0f,0x400f8bc0f03c0a,0x401008c0f0400f,0x3c1003c100280e,0x28100380a04010,0x380e0280c0380e,0x280e0380e0280c,0x380e0280e0380e,0x380e02a300840e,0x280e02a310880e,0x3a320282302823,0x38100400a42c0e,0x300e0380e0300e,0x280a0a00c0300c,0x380c0401003028,0x380e0380e0280a,0x38280280a0a00e,0x280a0380e04010,0x88280280a0a00e,0x38220382204010,0x380e0380a029f5,0x280a0282802828,0x400a0380e0280a,0x401003c0e04010,0x3c0c0401003e33,0x401003c1304010,0x3c220401003c0e,0x3c1003c2204010,0x3e3403c1003c23,0x910b0401004010,0x915107c244f11f,0x3c0f0942209022,0x400f03c0c04025,0x7c0c0900e09010,0x3c0f0942207c22,0x7c1003c0f04025,0x3c0f0940e07c0e,0x881003c0f04025,0x3e010880e03822,0x961103c0f0400f,0x3c100400f0940f,0x381004010]) n106_cfg n106_l8 n106_len8 rfl (by decide +kernel)
def n106_d9 : List (List Nat) := ((n106_d9_0 ++ (n106_d9_1 ++ n106_d9_2)) ++ (n106_d9_3 ++ (n106_d9_4 ++ n106_d9_5)))
theorem n106_l9 : LevelN true n106_T 9 n106_d9 := (LevelN_append (LevelN_append n106_l9_0 (LevelN_append n106_l9_1 n106_l9_2)) (LevelN_append n106_l9_3 (LevelN_append n106_l9_4 n106_l9_5)))
def n106_x9 := toC16 n106_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len9 : 64 = n106_d9.length := by decide +kernel
def n106_d10_0 : List (List Nat) := [[w104,w136,w174,w221,w251,w271]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_l10_0 : LevelN true n106_T 10 n106_d10_0 :=
  levelStep_fast (nl := 64) (nx := n106_x9) (hintWords 512 7 [0x42a130883c1a0b04,0x446210f87436190b,0x4622f168ac522712,0x47e3d1d8e46e3519,0x49a4b2491c8a4320,0x4b6592b954a65127,0x4d2673298cc25f2e,0x4ee75399c4de6d35,0x50a83409fcfa7b3c,0x143]) n106_cfg n106_l9 n106_len9 rfl (by decide +kernel)
def n106_d10 : List (List Nat) := n106_d10_0
theorem n106_l10 : LevelN true n106_T 10 n106_d10 := n106_l10_0
def n106_x10 := toC16 n106_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_len10 : 1 = n106_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n106_L : LowN true n106_R n106_T 11 :=
  lowSearch n106_B n106_l10 (by decide +kernel)


def raw : Nat := 360849755916135936
def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [13]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [15, 12]⟩, ⟨.or, [16, 7]⟩, ⟨.and, [17, 14]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n106_T) (V := 13) (p0 := 48) (p1 := 50) (p2 := 58) (p3 := 59)
    (by decide +kernel) (by decide +kernel) n106_B n106_L h hlt

end PEqualNP.Outside.V_meta_127813__k13

theorem PEqualNP.Outside.V_meta_127813__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360849755916135936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360849755916135936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127813__k13.upper, PEqualNP.Outside.V_meta_127813__k13.lower⟩
