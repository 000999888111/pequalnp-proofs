import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127857__k13

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 128
def zero : Sig := 0
def one : Sig := BitVec.allOnes 128
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 128) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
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
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 128
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 128 a
def full : Nat := 0xffffffffffffffffffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000
  | _ => 0xffffffffffffffff0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^128) (hb : b < 2^128) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^128) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 128) && decide (e.2.2 < 128) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^128 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^128 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 128).all (fun r => let q := rowOf vs w r
    Nat.blt q 128 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 128).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 128).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 128 && Nat.blt p.2 128 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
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
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 128 && Nat.blt n 128 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 128) (hn : n < 128), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^128) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^128 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 128
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61) (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^128)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^128 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^128 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^128 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^128 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^128 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 61)
        (Nat.xor (Nat.shiftRight x 97) (Nat.shiftRight x 117)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨127, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨127, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨127, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨127, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨127, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨127, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨127, by omega⟩ h = true := by
      cases hb : bit ⟨127, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨127, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨127, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
def w0:=0xff00ff00ff00ff00ff00ff00ff00ff00
def w1:=0xcccccccccccccccccccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def w3:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def w4:=0xffffffff00000000ffffffff00000000
def w5:=0xffff0000ffff0000ffff0000ffff0000
def w6:=0xf0f0f0f000000000f0f0f0f000000000
def w7:=0xffffff00ffffff00ffffff00ffffff00
def w8:=0x88888888888888888888888888888888
def w9:=0xffffaaaaffffaaaaffffaaaaffffaaaa
def w10:=0xfcfcfcfc00000000fcfcfcfc00000000
def w11:=0x44444444444444444444444444444444
def w12:=0x55555500555555005555550055555500
def w13:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
def w14:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
def w15:=0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
def w16:=0xff00aa00ff00aa00ff00aa00ff00aa
def w17:=0xcccccccc00000000cccccccc00000000
def w18:=0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
def w19:=0x30303030303030303030303030303030
def w20:=0xf000f000f000f000f000f000f000f000
def w21:=0x22222222222222222222222222222222
def w22:=0xf000f000f000f000f000f000f000f0
def w23:=0x33333333000000003333333300000000
def w24:=0xffaaffaaffaaffaaffaaffaaffaaffaa
def w25:=0xff00ff0000000000ff00ff0000000000
def w26:=0xffffffaaffffffaaffffffaaffffffaa
def w27:=0xfafafafaaaaaaaaafafafafaaaaaaaaa
def w28:=0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
def w29:=0xf0f0f0f000000000f0f0f0f00000000
def w30:=0xfffff0f0ffff0000fffff0f0ffff0000
def w31:=0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
def w32:=0x55005500550055005500550055005500
def w33:=0xf0f0a0affffaaaa0f0f0a0affffaaaa
def w34:=0x50505050505050505050505050505050
def w35:=0x55555555000000005555555500000000
def w36:=0xa0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa
def w37:=0xf000f000f000f000f000f000f000f00
def w38:=0xf0f0f00ffffff000f0f0f00ffffff00
def w39:=0x8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
def w40:=0xfefefefeaaaaaaaafefefefeaaaaaaaa
def w41:=0xffccffccffccffccffccffccffccffcc
def w42:=0xf0f0f000f0f0f000f0f0f000f0f0f000
def w43:=0xfffff000fffff000fffff000fffff000
def w44:=0xff00ff0000000000ff00ff00000000
def w45:=0x33003300330033003300330033003300
def w46:=0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0
def w47:=0xfff0fff0fff0fff0fff0fff0fff0fff0
def w48:=0xffff5500ffff5500ffff5500ffff5500
def w49:=0xfff0fff000000000fff0fff00000000
def w50:=0x77777777000000007777777700000000
def w51:=0xaa00aa00aa00aa00aa00aa00aa00aa00
def w52:=0xffffff00ffff0000ffffff00ffff0000
def w53:=0xf000f00ff00ff000f000f00ff00ff00
def w54:=0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0
def w55:=0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc
def w56:=0xaa00aa00aa00aa00aa00aa00aa00aa
def w57:=0xaaaaaaaa00000000aaaaaaaa00000000
def w58:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0
def w59:=0xfafafafafafafafafafafafafafafafa
def w60:=0xcc00cc00cc00cc00cc00cc00cc00cc
def w61:=0xff00fe00ff00aa00ff00fe00ff00aa
def w62:=0xa0a0a0f0a0a0a0f0a0a0a0f0a0a0a0f0
def w63:=0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0
def w64:=0xfaaafaaafaaafaaafaaafaaafaaafaaa
def w65:=0xffffaaaa00000000ffffaaaa00000000
def w66:=0xfffffefeffffaaaafffffefeffffaaaa
def w67:=0xf000f0f0f0f0f000f000f0f0f0f0f0
def w68:=0xff00fa00ff00aa00ff00fa00ff00aa
def w69:=0x3030202ffffaaaa03030202ffffaaaa
def w70:=0xc0c0c0ccccccccc0c0c0c0ccccccccc
def w71:=0xaaffaaffaaaaaaaaaaffaaffaaaaaaaa
def w72:=0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0
def w73:=0xbbaabbaabbaabbaabbaabbaabbaabbaa
def w74:=0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0
def w75:=0xcc00cc00cc00cc00cc00cc00cc00cc00
def w76:=0xf0f00000f0f00000f0f00000f0f00000
def w77:=0xf0fff0fa00ff00aaf0fff0fa00ff00aa
def w78:=0xf8f8f8f888888888f8f8f8f888888888
def w79:=0xfffffafaffffaaaafffffafaffffaaaa
def w80:=0xf0f0f0affffffaa0f0f0f0affffffaa
def w81:=0xfff0aaa0fff0aaa0fff0aaa0fff0aaa
def w82:=0x54545454545454545454545454545454
def w83:=0x55555050555500005555505055550000
def w84:=0x77007700770077007700770077007700
def w85:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
def w86:=0xcfcccfcccfcccfcccfcccfcccfcccfcc
def w87:=0xf030f030f030f030f030f030f030f030
def w88:=0xf050f050f050f050f050f050f050f050
def w89:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
def w90:=0xf2f2f2f2f2f2f2f2f2f2f2f2f2f2f2f2
def w91:=0xf5f5f5f055555500f5f5f5f055555500
def w92:=0xf5f5f5f500000000f5f5f5f500000000
def w93:=0xfcfffcfe00ff00aafcfffcfe00ff00aa
def w94:=0xffffff0000000000ffffff0000000000
def w95:=0xff000000ff000000ff000000ff0000
def w96:=0xff00aaffffaaaa00ff00aaffffaaaa
def w97:=0xff00f000ff000000ff00f000ff0000
def w98:=0x3030300ffffff0003030300ffffff00
def w99:=0x3030302ffffffaa03030302ffffffaa
def w100:=0x32323232323232323232323232323232
def w101:=0x33332222333322223333222233332222
def w102:=0x33332222ffffaaaa33332222ffffaaaa
def w103:=0x33333300ffffff0033333300ffffff00
def w104:=0x50005000f0f0f0f050005000f0f0f0f0
def w105:=0x88aa88aa88aa88aa88aa88aa88aa88aa
def w106:=0x8fff8fff888888888fff8fff88888888
def w107:=0xaaffaaff00000000aaffaaff00000000
def w108:=0xc4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4
def w109:=0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
def w110:=0xddddddcc55555500ddddddcc55555500
def w111:=0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
def w112:=0xf000f000f0f0f0f0f000f000f0f0f0f0
def w113:=0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
def w114:=0xf0faf0faf0faf0faf0faf0faf0faf0fa
def w115:=0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
def w116:=0xfafafafa00000000fafafafa00000000
def w117:=0xfcfcfcfcccccccccfcfcfcfccccccccc
def w118:=0xff000000ff000000ff000000ff000000
def w119:=0xff22ff22ff22ff22ff22ff22ff22ff22
def w120:=0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa
def w121:=0xfff0fff0ff00ff00fff0fff0ff00ff00
def w122:=0xffff00aaffff00aaffff00aaffff00aa
def w123:=0xffffccccffff0000ffffccccffff0000
def w124:=0xfffffff0ffffff00fffffff0ffffff00
def w125:=0xee00ee00ee00ee00ee00ee00ee00ee
def w126:=0xf0f0f000f0f0f000f0f0f000f0f0f0
def w127:=0xfc00fc00fc00fc00fc00fc00fc00fc
def w128:=0xff00fc00ff000000ff00fc00ff0000
def w129:=0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa
def w130:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc
def w131:=0xf0a0f0affaaffaa0f0a0f0affaaffaa
def w132:=0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
def w133:=0xf0f5f5f000000000f0f5f5f00000000
def w134:=0x30303030f0f0f0f030303030f0f0f0f0
def w135:=0x30f030f030f030f030f030f030f030f0
def w136:=0x33003300ff00ff0033003300ff00ff00
def w137:=0x33330000333300003333000033330000
def w138:=0x3f3f3f3f000000003f3f3f3f00000000
def w139:=0x44444444cccccccc44444444cccccccc
def w140:=0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c
def w141:=0x50505050f0f0f0f050505050f0f0f0f0
def w142:=0x55505550555055505550555055505550
def w143:=0x55555550555555005555555055555500
def w144:=0x5d5d5d0c5d5d5d0c5d5d5d0c5d5d5d0c
def w145:=0x5f5f5f005f5f5f005f5f5f005f5f5f00
def w146:=0x5f5f5f0f555555005f5f5f0f55555500
def w147:=0x5f5f5f5f000000005f5f5f5f00000000
def w148:=0x70707070707070707070707070707070
def w149:=0x77777700777777007777770077777700
def w150:=0x88888888cccccccc88888888cccccccc
def w151:=0x888888cc888888cc888888cc888888cc
def w152:=0x88ff88ff8888888888ff88ff88888888
def w153:=0x8c8c8c8c888888888c8c8c8c88888888
def w154:=0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
def w155:=0xa0f0a0f0a0a0a0a0a0f0a0f0a0a0a0a0
def w156:=0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def w157:=0xa8a8a8fca8a8a8fca8a8a8fca8a8a8fc
def w158:=0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00
def w159:=0xaaaaaaff00000000aaaaaaff00000000
def w160:=0xaafaaafaaafaaafaaafaaafaaafaaafa
def w161:=0xaaffaafaaaffaaaaaaffaafaaaffaaaa
def w162:=0xaaffaafeaaffaaaaaaffaafeaaffaaaa
def w163:=0xabababaaffffffaaabababaaffffffaa
def w164:=0xafafafaaffffffaaafafafaaffffffaa
def w165:=0xafafafaf00000000afafafaf00000000
def w166:=0xafafafafaaaaaaaaafafafafaaaaaaaa
def w167:=0xbabababababababababababababababa
def w168:=0xbbbbbbbb00000000bbbbbbbb00000000
def w169:=0xbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa
def w170:=0xc0c0c0c000000000c0c0c0c000000000
def w171:=0xc0c0c0c0ccccccccc0c0c0c0cccccccc
def w172:=0xc0c0c0c0f0f0f0f0c0c0c0c0f0f0f0f0
def w173:=0xc0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0
def w174:=0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc
def w175:=0xcccc0000cccc0000cccc0000cccc0000
def w176:=0xcccc8888cccc8888cccc8888cccc8888
def w177:=0xcccccc00cccccc00cccccc00cccccc00
def w178:=0xccffccee00ff00aaccffccee00ff00aa
def w179:=0xccffccff00000000ccffccff00000000
def w180:=0xcfcfcfcf00000000cfcfcfcf00000000
def w181:=0xdd00dd00dd00dd00dd00dd00dd00dd00
def w182:=0xddddddccddddddccddddddccddddddcc
def w183:=0xdddddddd00000000dddddddd00000000
def w184:=0xeeeeeeee00000000eeeeeeee00000000
def w185:=0xf0f0a0a000000000f0f0a0a000000000
def w186:=0xf0faf0fa00aa00aaf0faf0fa00aa00aa
def w187:=0xf0fff0ff00000000f0fff0ff00000000
def w188:=0xf3f3f3f300000000f3f3f3f300000000
def w189:=0xf5f0f5f055005500f5f0f5f055005500
def w190:=0xf5f5f5f0f5f5f5f0f5f5f5f0f5f5f5f0
def w191:=0xfdfdfdfc55555500fdfdfdfc55555500
def w192:=0xff0aff0aff0aff0aff0aff0aff0aff0a
def w193:=0xff0cff0cff0cff0cff0cff0cff0cff0c
def w194:=0xff0f0000ff0f0000ff0f0000ff0f0000
def w195:=0xff0fff00ff0fff00ff0fff00ff0fff00
def w196:=0xff0fff0f00000000ff0fff0f00000000
def w197:=0xff88ff88ff88ff88ff88ff88ff88ff88
def w198:=0xffcc0000ffcc0000ffcc0000ffcc0000
def w199:=0xfff0ff00fff0ff00fff0ff00fff0ff00
def w200:=0xfffcfffcff00ff00fffcfffcff00ff00
def w201:=0xffff0f00ffffff00ffff0f00ffffff00
def w202:=0xffff2222ffff2222ffff2222ffff2222
def w203:=0xffff3300ffff3300ffff3300ffff3300
def w204:=0xffff8888ffff8888ffff8888ffff8888
def w205:=0xffffa0a0ffffa0a0ffffa0a0ffffa0a0
def w206:=0xffffaa00ffffaa00ffffaa00ffffaa00
def w207:=0xffffcc00ffffcc00ffffcc00ffffcc00
def w208:=0xfffffcfcffff0000fffffcfcffff0000
def w209:=0xfffffffcffffff00fffffffcffffff00
def w210:=0xa000a000a000a000a000a000a000a
def w211:=0x220022002200220022002200220022
def w212:=0xcc00cccccccccc00cc00cccccccccc
def w213:=0xf0000000f0000000f0000000f00000
def w214:=0xfa00fa00fa00fa00fa00fa00fa00fa
def w215:=0x1010100555555000101010055555500
def w216:=0x2020202020202020202020202020202
def w217:=0x3000300030003000300030003000300
def w218:=0x3000300ff00ff0003000300ff00ff00
def w219:=0x5050500555555000505050055555500
def w220:=0xa000a000a000a000a000a000a000a00
def w221:=0xaff0afaaaffaaaa0aff0afaaaffaaaa
def w222:=0xaff0aff0a0a0a0a0aff0aff0a0a0a0a
def w223:=0xc0c0ccc0c0c0ccc0c0c0ccc0c0c0ccc
def w224:=0xc0ccccc0c0ccccc0c0ccccc0c0ccccc
def w225:=0xcff0cff0c0c0c0c0cff0cff0c0c0c0c
def w226:=0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c
def w227:=0xf0c0f0cffccffcc0f0c0f0cffccffcc
def w228:=0xf0f00000f0f00000f0f00000f0f0000
def w229:=0xf0f0202ffff22220f0f0202ffff2222
def w230:=0xf0f0f000f0f0f000f0f0f000f0f0f00
def w231:=0xf0f0fff000000000f0f0fff00000000
def w232:=0xfcf00000fcf00000fcf00000fcf0000
def w233:=0xff00ff00ff00ff00ff00ff00ff00ff0
def w234:=0x22002200220022002200220022002200
def w235:=0x22f222f222f222f222f222f222f222f2
def w236:=0x22ff22ff2222222222ff22ff22222222
def w237:=0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a
def w238:=0x30003000f0f0f0f030003000f0f0f0f0
def w239:=0x303030f0303030f0303030f0303030f0
def w240:=0x3030f0f03030f0f03030f0f03030f0f0
def w241:=0x33223322ffaaffaa33223322ffaaffaa
def w242:=0x33303330333033303330333033303330
def w243:=0x33333300333333003333330033333300
def w244:=0x33333322ffffffaa33333322ffffffaa
def w245:=0x333333ff00000000333333ff00000000
def w246:=0x33ff22aa33ff22aa33ff22aa33ff22aa
def w247:=0x33ff33ff0000000033ff33ff00000000
def w248:=0x40404040404040404040404040404040
def w249:=0x44444444000000004444444400000000
def w250:=0x44cc44cc44cc44cc44cc44cc44cc44cc
def w251:=0x50505000f0f0f0f050505000f0f0f0f0
def w252:=0x50505050000000005050505000000000
def w253:=0x50f050f050f050f050f050f050f050f0
def w254:=0x55445544554455445544554455445544
def w255:=0x55550500555555005555050055555500
def w256:=0x55551100555511005555110055551100
def w257:=0x55554400555544005555440055554400
def w258:=0x55554444555500005555444455550000
def w259:=0x55555000555550005555500055555000
def w260:=0x55555454555500005555545455550000
def w261:=0x55555500555500005555550055550000
def w262:=0x55555500ffffff0055555500ffffff00
def w263:=0x55555554555555005555555455555500
def w264:=0x55ff55ff0000000055ff55ff00000000
def w265:=0x5d0c5d0c5d0c5d0c5d0c5d0c5d0c5d0c
def w266:=0x5f005f005f005f005f005f005f005f00
def w267:=0x5f0f5f0affffffaa5f0f5f0affffffaa
def w268:=0x5f0f5f0f550055005f0f5f0f55005500
def w269:=0x5f555f50ff55ff005f555f50ff55ff00
def w270:=0x5f5f5a5a5f5f0a0a5f5f5a5a5f5f0a0a
def w271:=0x5f5f5f0f000000005f5f5f0f00000000
def w272:=0x73007300730073007300730073007300
def w273:=0x77777070777700007777707077770000
def w274:=0x77777676777722227777767677772222
def w275:=0x888888aa888888aa888888aa888888aa
def w276:=0x88cc88cc88cc88cc88cc88cc88cc88cc
def w277:=0x88f888f888f888f888f888f888f888f8
def w278:=0x8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a
def w279:=0x8c8c8c8ccccccccc8c8c8c8ccccccccc
def w280:=0x8f8f8f88ffffff888f8f8f88ffffff88
def w281:=0xa0a0a0f000000000a0a0a0f000000000
def w282:=0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
def w283:=0xa0ffa0ffa0a0a0a0a0ffa0ffa0a0a0a0
def w284:=0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2
def w285:=0xa8fca8fca8a8a8a8a8fca8fca8a8a8a8
def w286:=0xa8fca8fca8fca8fca8fca8fca8fca8fc
def w287:=0xaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0a
def w288:=0xaa20aa20aa20aa20aa20aa20aa20aa20
def w289:=0xaa88aa88aa88aa88aa88aa88aa88aa88
def w290:=0xaaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
def w291:=0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
def w292:=0xaafaaafa00f000f0aafaaafa00f000f0
def w293:=0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
def w294:=0xafaaafaaafaaafaaafaaafaaafaaafaa
def w295:=0xafaaafaaffaaffaaafaaafaaffaaffaa
def w296:=0xbbbbbbaabbbbbbaabbbbbbaabbbbbbaa
def w297:=0xc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0cc
def w298:=0xc0c0c0f0c0c0c0f0c0c0c0f0c0c0c0f0
def w299:=0xcc00cc00cccccccccc00cc00cccccccc
def w300:=0xcc00dd0000005500cc00dd0000005500
def w301:=0xcc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c
def w302:=0xcc44cc44cc44cc44cc44cc44cc44cc44
def w303:=0xcc88cc88cc88cc88cc88cc88cc88cc88
def w304:=0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def w305:=0xccccccff00000000ccccccff00000000
def w306:=0xccccdddd00000000ccccdddd00000000
def w307:=0xcceecceecceecceecceecceecceeccee
def w308:=0xccfc00f0ccfc00f0ccfc00f0ccfc00f0
def w309:=0xccfcccfc00f000f0ccfcccfc00f000f0
def w310:=0xccfcccfcccfcccfcccfcccfcccfcccfc
def w311:=0xccff88aaccff88aaccff88aaccff88aa
def w312:=0xcecccecccecccecccecccecccecccecc
def w313:=0xcececececececececececececececece
def w314:=0xcf00cf00cf00cf00cf00cf00cf00cf00
def w315:=0xddccddcc55005500ddccddcc55005500
def w316:=0xddddd0d0dddd0000ddddd0d0dddd0000
def w317:=0xdddddd00dddddd00dddddd00dddddd00
def w318:=0xddddddcc00000000ddddddcc00000000
def w319:=0xdfccdfccdfccdfccdfccdfccdfccdfcc
def w320:=0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea
def w321:=0xecececececececececececececececec
def w322:=0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
def w323:=0xeecceecceecceecceecceecceecceecc
def w324:=0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
def w325:=0xf000f50000005500f000f50000005500
def w326:=0xf000ff00f000ff00f000ff00f000ff00
def w327:=0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0a0
def w328:=0xf0a0f0a0ffaaffaaf0a0f0a0ffaaffaa
def w329:=0xf0f0a0a0ffffaaaaf0f0a0a0ffffaaaa
def w330:=0xf0f0f0ff00000000f0f0f0ff00000000
def w331:=0xf0f0f5f500000000f0f0f5f500000000
def w332:=0xf0f2f0f2f0f2f0f2f0f2f0f2f0f2f0f2
def w333:=0xf0fc00ccf0fc00ccf0fc00ccf0fc00cc
def w334:=0xf0fcf0fc00cc00ccf0fcf0fc00cc00cc
def w335:=0xf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc
def w336:=0xf0ffa0aa00ff00aaf0ffa0aa00ff00aa
def w337:=0xf0ffa0aaf0ffa0aaf0ffa0aaf0ffa0aa
def w338:=0xf222f222f222f222f222f222f222f222
def w339:=0xf2f0f2f0f2f0f2f0f2f0f2f0f2f0f2f0
def w340:=0xf2f2f222f2f2f222f2f2f222f2f2f222
def w341:=0xf2f2f2f222222222f2f2f2f222222222
def w342:=0xf3a2f3a2f3a2f3a2f3a2f3a2f3a2f3a2
def w343:=0xf3f0f3f033003300f3f0f3f033003300
def w344:=0xf3f30000f3f30000f3f30000f3f30000
def w345:=0xf3f3a2a2f3f3a2a2f3f3a2a2f3f3a2a2
def w346:=0xf4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4
def w347:=0xf500f500f500f500f500f500f500f500
def w348:=0xf5f5f50055555500f5f5f50055555500
def w349:=0xf5f5f500f5f5f500f5f5f500f5f5f500
def w350:=0xf5f5f5f000000000f5f5f5f000000000
def w351:=0xf7f7f7f077777700f7f7f7f077777700
def w352:=0xf888f888f888f888f888f888f888f888
def w353:=0xf8f8f888f8f8f888f8f8f888f8f8f888
def w354:=0xfaaafaaaf000f000faaafaaaf000f000
def w355:=0xfaf0faf0faf0faf0faf0faf0faf0faf0
def w356:=0xfafafaaaf0f0f000fafafaaaf0f0f000
def w357:=0xfc00fc00fc00fc00fc00fc00fc00fc00
def w358:=0xfc00fc00fcfcfcfcfc00fc00fcfcfcfc
def w359:=0xfca8fca8fca8fca8fca8fca8fca8fca8
def w360:=0xfcccfcccf000f000fcccfcccf000f000
def w361:=0xfcccfcccfcccfcccfcccfcccfcccfccc
def w362:=0xfcf0fcf0cc00cc00fcf0fcf0cc00cc00
def w363:=0xfcfca8a8fcfca8a8fcfca8a8fcfca8a8
def w364:=0xfcfcfcccf0f0f000fcfcfcccf0f0f000
def w365:=0xff0c0c0cff0c0c0cff0c0c0cff0c0c0c
def w366:=0xff30ff30ff30ff30ff30ff30ff30ff30
def w367:=0xff330000ff330000ff330000ff330000
def w368:=0xff33ff3300000000ff33ff3300000000
def w369:=0xff44ff44ff44ff44ff44ff44ff44ff44
def w370:=0xff55ff5500000000ff55ff5500000000
def w371:=0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0
def w372:=0xffaaffaa00000000ffaaffaa00000000
def w373:=0xffccff00ffccff00ffccff00ffccff00
def w374:=0xffccffcc00000000ffccffcc00000000
def w375:=0xffccffccff00ff00ffccffccff00ff00
def w376:=0xfff00000fff00000fff00000fff00000
def w377:=0xfff0fff000000000fff0fff000000000
def w378:=0xfffcfffcfffcfffcfffcfffcfffcfffc
def w379:=0xffff0300ffffff00ffff0300ffffff00
def w380:=0xffff0a0affff0a0affff0a0affff0a0a
def w381:=0xffff0a0affffaaaaffff0a0affffaaaa
def w382:=0xffff0f00ffff0f00ffff0f00ffff0f00
def w383:=0xffff3300ffffff00ffff3300ffffff00
def w384:=0xffffaaaaffff0000ffffaaaaffff0000
def w385:=0xffffbbaaffffbbaaffffbbaaffffbbaa
def w386:=0xfffff8f8ffff8888fffff8f8ffff8888
def w387:=0xffffffccffffff00ffffffccffffff00
def s1_T : Nat := 0x6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e6e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
def s1_Z : List SliceD := []
theorem s1_Y : ∀ s ∈ s1_Z, SliceN true s1_R s1_T s := by
  intro s hs; cases hs
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,5,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (1,0)) (RL (3,7))) (RL (2,0))) (RN (RL (6,7)) (RL (5,7)))),RE)
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s1_D0 : BTree StP := BL []
theorem s1_I0 : LevelNT true s1_T 0 s1_D0 := levelEmpty
noncomputable def s1_G1x0:=[([w3,w108],[1,2]),([w284,w1],[1,2])]
noncomputable def s1_D1:=(BL s1_G1x0)
theorem s1_C1x0 : K true s1_T s1_t 0 s1_D0 s1_G1x0 = true := rfl
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := (LL s1_B s1_W s1_I0 s1_C1x0)
noncomputable def s1_G2x0:=[([w18,w3,w1],[1,2,5,3,0]),([w3,w14,w1],[1,2,4]),([w13,w3,w1],[3,4,2]),([w28,w3,w1],[3,4,1,5,0])]
noncomputable def s1_D2:=(BL s1_G2x0)
set_option maxHeartbeats 0 in theorem s1_C2x0 : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := rfl
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_C2x0)
noncomputable def s1_G3x0:=[([w3,w1,w2],[1,2,3,4,5,0])]
noncomputable def s1_D3:=(BL s1_G3x0)
theorem s1_C3x0 : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := rfl
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_C3x0)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 63 (rfl)
def s2_T : Nat := 0x98989898989898989898989898989898
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
def s2_Z : List SliceD := []
theorem s2_Y : ∀ s ∈ s2_Z, SliceN true s2_R s2_T s := by
  intro s hs; cases hs
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,5,s2_C.map (mkCut true s2_Z),(RN (RN (RN (RL (4,5)) (RL (4,0))) (RL (4,6))) (RN (RL (3,2)) (RL (3,1)))),RE)
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s2_D0 : BTree StP := BL []
theorem s2_I0 : LevelNT true s2_T 0 s2_D0 := levelEmpty
noncomputable def s2_G1x0:=[([w100,w3],[3,1,2]),([w82,w1],[1,2])]
noncomputable def s2_D1:=(BL s2_G1x0)
theorem s2_C1x0 : K true s2_T s2_t 0 s2_D0 s2_G1x0 = true := rfl
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := (LL s2_B s2_W s2_I0 s2_C1x0)
noncomputable def s2_G2x0:=[([w3,w1,w15],[1,2,5,4,0]),([w19,w3,w1],[2,1,3]),([w3,w1,w59],[4,3,2,5,0]),([w34,w3,w1],[4,3,1])]
noncomputable def s2_D2:=(BL s2_G2x0)
set_option maxHeartbeats 0 in theorem s2_C2x0 : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := rfl
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_C2x0)
noncomputable def s2_G3x0:=[([w3,w1,w2],[1,2,3,4,5,0])]
noncomputable def s2_D3:=(BL s2_G3x0)
theorem s2_C3x0 : K true s2_T s2_t 2 s2_D2 s2_G3x0 = true := rfl
theorem s2_I3 : LevelNT true s2_T 3 s2_D3 := (LL s2_B s2_W s2_I2 s2_C3x0)
theorem s2_L : LowN true s2_R s2_T 4 := lowSearchT s2_B s2_I3 63 (rfl)
def s3_T : Nat := 0xacacacacacacacacacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
theorem s3_Y : ∀ s ∈ s3_Z, SliceN true s3_R s3_T s := by
  intro s hs; cases hs
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,1)) (RL (5,1))) (RL (3,6))) (RN (RN (RL (2,0)) (RL (2,4))) (RL (5,4)))),RE)
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0:=[([w3,w1,w2],[2,4,5,1,3,6])]
noncomputable def s3_D2:=(BL s3_G2x0)
theorem s3_C2x0 : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_C2x0)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 63 (rfl)
def s4_T : Nat := 0x2adc2adc2adc2adc2adc2adc2adc2adc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0x33333333333333333333333333333333,4,[0,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s4_Y : ∀ s ∈ s4_Z, SliceN true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s4_B s1_B s1_L rfl,mkSlice (w:=0) s4_B s2_B s2_L rfl,mkSlice (w:=0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (0,[(0,0,2)]))) (RL (1,[(1,1,2)]))) (RN (RL (0,[])) (RL (1,[(3,1,2)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(3,0,2)]))) (RL (0,[(0,1,2)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(2,0,2)])))))
def s4_t : Tabs := (10,26,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RN (RL (4,5)) (RL (13,12))) (RN (RL (9,1)) (RL (6,0)))) (RN (RN (RL (2,0)) (RL (7,14))) (RL (9,8)))) (RN (RN (RN (RL (4,0)) (RL (9,0))) (RL (7,15))) (RN (RN (RL (13,15)) (RL (3,5))) (RL (2,1))))) (RN (RN (RN (RN (RL (11,10)) (RL (13,8))) (RN (RL (7,5)) (RL (11,1)))) (RN (RN (RL (11,15)) (RL (9,12))) (RL (3,1)))) (RN (RN (RN (RL (2,10)) (RL (3,0))) (RL (9,5))) (RN (RN (RL (4,12)) (RL (6,12))) (RL (13,1)))))),RE)
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s4_D2 : BTree StP := BL []
theorem s4_I2 : LevelNT true s4_T 2 s4_D2 := levelEmpty
noncomputable def s4_G3x0:=[([w51,w1,w54,w0],[15,6,1,2,13,12,4,8]),([w3,w1,w332,w0],[1,2,5,7,4,12,27]),([w3,w54,w0,w41],[2,7,3,4,11,15,14,12]),([w85,w1,w2,w0],[2,1,15,7,4,12,3]),([w28,w21,w15,w0],[1,5,4,9,2,28,27]),([w51,w1,w88,w0],[15,7,1,29,12]),([w290,w1,w2,w0],[2,1,15,7,4,12,3]),([w288,w1,w2,w0],[2,1,15,7,3,12,4])]
noncomputable def s4_G3x1:=[([w233,w3,w1,w0],[3,10,1,2,7,27,29]),([w3,w181,w2,w41],[2,1,3,7,4,8,10,5]),([w3,w312,w2,w0],[5,2,1,3,6,28]),([w3,w74,w0,w41],[2,1,7,28,9]),([w3,w319,w2,w0],[5,2,1,3,6,28]),([w3,w86,w2,w0],[5,2,1,3,6,28]),([w51,w1,w2,w119],[5,7,3,2,12,11,1,4]),([w3,w1,w339,w0],[5,1,2,4,12,10])]
noncomputable def s4_D3:=(BN (BL s4_G3x0) (BL s4_G3x1))
set_option maxHeartbeats 0 in theorem s4_C3x0 : K true s4_T s4_t 2 s4_D2 s4_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C3x1 : K true s4_T s4_t 2 s4_D2 s4_G3x1 = true := rfl
theorem s4_I3 : LevelNT true s4_T 3 s4_D3 := (LN (LL s4_B s4_W s4_I2 s4_C3x0) (LL s4_B s4_W s4_I2 s4_C3x1))
noncomputable def s4_G4x0:=[([w22,w28,w3,w1,w0],[10,1,14,4,9,27,8,5,32]),([w3,w1,w2,w0,w47],[5,7,1,2,27,8,3,29,0]),([w210,w3,w1,w2,w0],[14,7,2,1,4,9,12,3,30,0]),([w85,w3,w1,w2,w0],[10,6,3,4,5,11,1,7]),([w28,w21,w1,w2,w0],[4,9,3,2,1,5,8,28,29,27,0]),([w287,w3,w1,w2,w0],[14,9,6,3,4,5,27]),([w13,w51,w1,w2,w0],[10,1,3,7,15,4,2,21,22,8,29,0])]
noncomputable def s4_G4x1:=[([w127,w3,w1,w2,w0],[2,1,10,6,7,4,23,9,16,28,27]),([w21,w3,w2,w15,w0],[4,9,6,5,10,2,8,28,27,29,0]),([w242,w3,w1,w2,w0],[2,1,6,4,8,31,10]),([w3,w1,w321,w2,w0],[13,6,3,4,9,2,27]),([w3,w1,w313,w2,w0],[2,1,6,3,4,8,5]),([w216,w3,w1,w2,w0],[4,9,6,3,1,2,13,14,34]),([w156,w3,w1,w2,w0],[4,5,7,11,3,6,1]),([w278,w3,w1,w2,w0],[14,4,6,3,9,5,27]),([w3,w1,w310,w2,w0],[1,4,6,9,2,13,27,10,11,28])]
noncomputable def s4_G4x2:=[([w3,w1,w2,w0,w371],[5,7,6,3,2,21,11,27,29,0]),([w13,w3,w1,w0,w47],[10,5,11,8,3,1,30,27]),([w28,w3,w1,w0,w47],[5,8,3,14,11,6,12,29,10,27]),([w3,w1,w90,w0],[1,2,5,7,4,12,3,6]),([w21,w3,w1,w90,w0],[4,12,5,2,1,10,20,29,28,27]),([w3,w1,w54,w0],[13,5,4,6,3,12,2,14,27,35,36,0]),([w21,w3,w1,w54,w0],[4,12,6,3,13,14,5,2,20,34]),([w13,w3,w1,w15,w0],[11,9,13,2,10,1,27,4,34]),([w3,w1,w2,w0,w192],[1,2,5,7,3,6,4]),([w28,w3,w1,w15,w0],[4,9,6,1,10,3,27,28,29,0]),([w28,w19,w3,w1,w0],[4,9,14,5,1,8,27,10,35]),([w142,w1,w2,w0,w47],[15,7,2,1,12,6,8,9,30,0])]
noncomputable def s4_G4x3:=[([w3,w1,w88,w0],[13,5,7,3,6,4,12,2,27,32,0]),([w3,w1,w2,w355,w0],[5,7,1,11,4,22,6,3,29,0]),([w3,w1,w2,w0,w378],[1,2,10,6,4,8,23,5,3,9,29,0]),([w85,w1,w2,w0],[15,7,2,1,3,6,4,11,8]),([w3,w1,w114,w0],[1,2,5,7,3,6,4,11,8]),([w56,w3,w1,w114,w0],[5,14,3,4,2,1,11,19,7,29,27]),([w3,w1,w2,w0,w366],[5,7,1,6,2,27,8,3,29,0]),([w56,w3,w1,w88,w0],[5,7,3,14,2,4,30,12,19,0]),([w3,w1,w2,w115,w0],[5,7,1,2,4,8,3]),([w19,w3,w2,w0,w41],[2,1,4,7,6,24,11,25,28,27,0])]
noncomputable def s4_G4x4:=[([w3,w1,w2,w90,w0],[1,2,5,7,4,8,3])]
noncomputable def s4_G4x5:=[([w129,w3,w1,w2,w0],[14,4,3,9,5,27,17,10,12,29]),([w56,w51,w1,w2,w0],[5,3,7,6,1,29,15,0]),([w37,w3,w86,w2,w0],[1,2,10,7,3,6,4,8,16,28,27])]
noncomputable def s4_G4x6:=[([w234,w3,w1,w2,w0],[3,5,1,2,4,8,13,7,9,10,27,0]),([w211,w3,w1,w2,w0],[3,6,5,7,2,1,14,9,4,11,27,0]),([w220,w3,w1,w2,w0],[5,7,1,3,11,4,2,6,9,18,28,0]),([w3,w1,w323,w2,w0],[1,2,3,6,8,4,5]),([w3,w1,w307,w2,w0],[2,6,3,4,13,8,11,5]),([w289,w3,w1,w2,w0],[7,5,6,3,11,4,2]),([w105,w3,w1,w2,w0],[14,6,3,4,5,11,1,8]),([w282,w3,w1,w2,w0],[14,3,4,5,30,7,1,8]),([w21,w51,w1,w2,w0],[3,6,1,5,2,4,8,28,29,0]),([w45,w3,w1,w115,w0],[1,2,6,13,5,4,7,12,10,26,27,28])]
noncomputable def s4_G4x7:=[([w3,w1,w115,w0],[1,2,5,7,3,6,4,12]),([w217,w3,w1,w2,w0],[1,13,5,7,4,9,6,3,31,0]),([w3,w86,w2,w0],[1,2,5,3,6,4,8,10,11,28]),([w3,w1,w86,w2,w0],[1,2,3,6,8,4,5]),([w37,w3,w174,w2,w0],[1,2,5,7,9,3,8,16,31,0]),([w3,w1,w181,w2,w0],[5,1,2,6,3,9,4,29,28,0]),([w3,w1,w2,w114,w0],[1,2,5,7,4,8,3]),([w85,w1,w2,w0,w47],[15,7,2,1,12,6,8,3,4,29]),([w266,w3,w1,w2,w0],[1,2,5,3,7,6,27,11,28,0]),([w3,w1,w314,w2,w0],[5,1,2,6,3,24,8,28,27,0]),([w37,w3,w1,w2,w0],[1,2,5,7,6,27,8,28,0])]
noncomputable def s4_G4x8:=[([w37,w19,w3,w1,w0],[1,2,8,11,6,31,10,27]),([w37,w3,w1,w15,w0],[1,2,3,10,6,7,13,8,16,28,27]),([w3,w1,w20,w15,w0],[1,10,17,7,3,2,13,4,8,9,27,33])]
noncomputable def s4_G4x9:=[([w3,w1,w2,w347,w0],[5,7,1,3,9,18,19,12,4,29,27]),([w3,w74,w1,w0],[1,2,3,6,5,4,9,10,27,33,0]),([w3,w1,w2,w361,w0],[1,2,9,3,4,27,7,12,28]),([w21,w3,w2,w0,w41],[3,6,7,2,4,5,11,28,29,0]),([w3,w1,w2,w0,w119],[5,7,2,6,3,9,4,28,29,0]),([w226,w3,w1,w2,w0],[1,2,10,4,8,5,6,3,25,0]),([w45,w3,w74,w1,w0],[1,13,5,10,4,31,9,26,0]),([w3,w1,w2,w357,w0],[5,7,1,2,3,6,4]),([w3,w1,w20,w0,w47],[5,7,1,2,6,18,3,8,32,27,0]),([w37,w3,w1,w0,w47],[1,5,2,7,6,27,3,31,30]),([w45,w3,w2,w0,w41],[1,13,3,6,7,28,0]),([w22,w37,w3,w1,w0],[1,2,10,7,8,6,27,33,0])]
noncomputable def s4_D4:=(BN (BN (BN (BL s4_G4x0) (BL s4_G4x1)) (BN (BL s4_G4x2) (BL s4_G4x3))) (BN (BN (BL s4_G4x4) (BN (BN (BL s4_G4x5) (BL s4_G4x6)) (BL s4_G4x7))) (BN (BL s4_G4x8) (BL s4_G4x9))))
set_option maxHeartbeats 0 in theorem s4_C4x0 : K true s4_T s4_t 3 s4_D3 s4_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x1 : K true s4_T s4_t 3 s4_D3 s4_G4x1 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x2 : K true s4_T s4_t 3 s4_D3 s4_G4x2 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x3 : K true s4_T s4_t 3 s4_D3 s4_G4x3 = true := rfl
theorem s4_C4x4 : K true s4_T s4_t 3 s4_D3 s4_G4x4 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x5 : K true s4_T s4_t 3 s4_D3 s4_G4x5 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x6 : K true s4_T s4_t 3 s4_D3 s4_G4x6 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x7 : K true s4_T s4_t 3 s4_D3 s4_G4x7 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x8 : K true s4_T s4_t 3 s4_D3 s4_G4x8 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C4x9 : K true s4_T s4_t 3 s4_D3 s4_G4x9 = true := rfl
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := (LN (LN (LN (LL s4_B s4_W s4_I3 s4_C4x0) (LL s4_B s4_W s4_I3 s4_C4x1)) (LN (LL s4_B s4_W s4_I3 s4_C4x2) (LL s4_B s4_W s4_I3 s4_C4x3))) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x4) (LN (LN (LL s4_B s4_W s4_I3 s4_C4x5) (LL s4_B s4_W s4_I3 s4_C4x6)) (LL s4_B s4_W s4_I3 s4_C4x7))) (LN (LL s4_B s4_W s4_I3 s4_C4x8) (LL s4_B s4_W s4_I3 s4_C4x9))))
noncomputable def s4_G5x0:=[([w3,w1,w2,w0,w47],[1,5,7,2,6,8,11,27,31,29,12,3,0]),([w3,w1,w2,w15,w0],[2,4,1,9,6,10,13,28,8,27,7,29,0]),([w13,w3,w1,w2,w0],[10,11,5,4,13,3,27,8,29,7,1,2,28,0]),([w28,w3,w1,w2,w0],[5,4,9,7,3,1,14,29,8,27,17,28,0]),([w19,w3,w1,w2,w0],[1,2,8,4,14,6,27,28,9,10,5,29,0]),([w22,w3,w1,w2,w0],[1,2,10,5,4,6,9,27,7,3,8,16,33,29,0])]
noncomputable def s4_G5x1:=[([w21,w3,w1,w2,w0],[3,4,9,6,2,5,28,8,29,27,0]),([w3,w1,w20,w2,w0],[1,5,7,2,27,3,4,9,17,6,8,12,32,28,0]),([w51,w3,w1,w2,w0],[5,7,3,6,1,4,8,29,2,28,27,0]),([w56,w3,w1,w2,w0],[5,3,10,6,4,13,8,29,7,1,2,17,28,27,0]),([w3,w1,w2,w0,w41],[2,1,3,6,7,4,11,28,5,29,27,0]),([w45,w3,w1,w2,w0],[1,3,13,6,14,4,28,11,5,7,10,29,27,0]),([w37,w3,w1,w2,w0],[1,2,5,7,3,8,11,27,30,28,6,16,0])]
noncomputable def s4_D5:=(BN (BL s4_G5x0) (BL s4_G5x1))
set_option maxHeartbeats 0 in theorem s4_C5x0 : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem s4_C5x1 : K true s4_T s4_t 4 s4_D4 s4_G5x1 = true := rfl
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LN (LL s4_B s4_W s4_I4 s4_C5x0) (LL s4_B s4_W s4_I4 s4_C5x1))
noncomputable def s4_G6x0:=[([w3,w1,w2,w0],[1,2,5,7,3,6,4,8,29,28,0])]
noncomputable def s4_D6:=(BL s4_G6x0)
theorem s4_C6x0 : K true s4_T s4_t 5 s4_D5 s4_G6x0 = true := rfl
theorem s4_I6 : LevelNT true s4_T 6 s4_D6 := (LL s4_B s4_W s4_I5 s4_C6x0)
theorem s4_L : LowN true s4_R s4_T 7 := lowSearchT s4_B s4_I6 5 (rfl)
def s5_T : Nat := 0x8980898089808980898089808980898
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
def s5_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s5_Y : ∀ s ∈ s5_Z, SliceN true s5_R s5_T s := by
  unfold s5_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s5_B s2_B s2_L rfl,by simp⟩
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(1,1,2)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (0,[(1,0,2)])) (RL (0,[(1,1,2),(2,3,0)]))) (RL (0,[(1,0,2),(2,3,1)]))))
def s5_t : Tabs := (7,15,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RN (RL (7,15)) (RL (3,0))) (RN (RL (4,6)) (RL (7,2)))) (RN (RN (RL (3,2)) (RL (4,2))) (RN (RL (4,12)) (RL (7,1))))) (RN (RN (RN (RL (4,5)) (RL (4,1))) (RN (RL (4,0)) (RL (7,6)))) (RN (RN (RL (11,15)) (RL (7,5))) (RL (3,1))))),RE)
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0:=[([w3,w1,w2,w192],[2,8,5,6,4,3,16]),([w156,w1,w2,w0],[2,1,3,7,6,4]),([w22,w13,w3,w1],[6,1,5,12,2]),([w22,w28,w3,w1],[5,8,6,1,3,17]),([w3,w1,w90,w0],[2,1,3,7,4,6]),([w3,w1,w54,w0],[5,3,6,4,1,7,8]),([w127,w3,w1,w2],[7,2,3,1,4,11,5,16])]
noncomputable def s5_G3x1:=[([w3,w1,w2,w193],[2,3,6,4,5,8,16]),([w8,w31,w2,w0],[4,6,1,7,9]),([w3,w1,w2,w119],[5,3,4,6,1,7,9]),([w100,w3,w2,w0],[5,2,7,3,8,1,4,19]),([w82,w1,w2,w0],[2,5,7,3,1,8,4,21]),([w214,w3,w1,w2],[2,7,5,8,1,4,10,16]),([w3,w1,w2,w369],[2,8,6,4,9,3,5,16]),([w3,w1,w346,w0],[2,8,4,1,5,7,3,16]),([w3,w109,w2,w0],[2,8,6,4,1,7,5]),([w22,w3,w14,w1],[3,6,1,2,14,5]),([w22,w18,w3,w1],[3,2,6,1,8,18]),([w3,w72,w1,w0],[3,1,2,7,6,4])]
noncomputable def s5_D3:=(BN (BL s5_G3x0) (BL s5_G3x1))
set_option maxHeartbeats 0 in theorem s5_C3x0 : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C3x1 : K true s5_T s5_t 2 s5_D2 s5_G3x1 = true := rfl
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LN (LL s5_B s5_W s5_I2 s5_C3x0) (LL s5_B s5_W s5_I2 s5_C3x1))
noncomputable def s5_G4x0:=[([w3,w1,w2,w15,w0],[2,1,3,7,4,11,5,8,6,18,0]),([w22,w3,w1,w2],[3,2,8,5,7,1,4,16,0]),([w13,w3,w1,w2,w0],[5,1,7,12,6,2,4,10,3,8,0]),([w28,w3,w1,w2,w0],[5,7,8,1,6,3,4,2,13,16,0]),([w19,w3,w1,w2,w0],[3,7,2,1,4,5,6,8,15,22])]
noncomputable def s5_G4x1:=[([w3,w14,w1,w2,w0],[2,1,7,14,6,3,5,4,11,8,0]),([w8,w3,w1,w2,w0],[6,4,7,1,3,8,5,2,0]),([w3,w1,w31,w2,w0],[4,6,1,7,3,8,2,5,0]),([w21,w3,w1,w2,w0],[6,7,4,1,2,8,5,3,9,16,0]),([w11,w3,w1,w2,w0],[6,7,4,1,3,5,2,8,9,16,0]),([w34,w3,w1,w2,w0],[8,7,5,1,4,2,6,3,13,20]),([w18,w3,w1,w2,w0],[2,7,3,1,6,8,4,5,15,16,0]),([w3,w1,w2,w59,w0],[8,1,5,7,4,2,10,3,6,17,0])]
noncomputable def s5_D4:=(BN (BL s5_G4x0) (BL s5_G4x1))
set_option maxHeartbeats 0 in theorem s5_C4x0 : K true s5_T s5_t 3 s5_D3 s5_G4x0 = true := rfl
set_option maxHeartbeats 0 in theorem s5_C4x1 : K true s5_T s5_t 3 s5_D3 s5_G4x1 = true := rfl
theorem s5_I4 : LevelNT true s5_T 4 s5_D4 := (LN (LL s5_B s5_W s5_I3 s5_C4x0) (LL s5_B s5_W s5_I3 s5_C4x1))
noncomputable def s5_G5x0:=[([w3,w1,w2,w0],[2,5,6,4,1,16,3,8,7,0])]
noncomputable def s5_D5:=(BL s5_G5x0)
theorem s5_C5x0 : K true s5_T s5_t 4 s5_D4 s5_G5x0 = true := rfl
theorem s5_I5 : LevelNT true s5_T 5 s5_D5 := (LL s5_B s5_W s5_I4 s5_C5x0)
theorem s5_L : LowN true s5_R s5_T 6 := lowSearchT s5_B s5_I5 5 (rfl)
def s6_T : Nat := 0x2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := []
theorem s6_Y : ∀ s ∈ s6_Z, SliceN true s6_R s6_T s := by
  intro s hs; cases hs
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (2,1)) (RL (2,0))) (RN (RL (5,1)) (RL (3,6)))) (RN (RN (RL (5,4)) (RL (5,6))) (RN (RL (5,7)) (RL (2,6))))),RE)
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s6_D0 : BTree StP := BL []
theorem s6_I0 : LevelNT true s6_T 0 s6_D0 := levelEmpty
noncomputable def s6_G1x0:=[([w55,w2],[1,2]),([w1,w111],[1,6])]
noncomputable def s6_D1:=(BL s6_G1x0)
theorem s6_C1x0 : K true s6_T s6_t 0 s6_D0 s6_G1x0 = true := rfl
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := (LL s6_B s6_W s6_I0 s6_C1x0)
noncomputable def s6_G2x0:=[([w13,w1,w2],[1,4,3]),([w34,w1,w2],[1,4,2,7,0]),([w1,w31,w2],[3,5,1,6,2,0]),([w21,w1,w2],[7,3,1])]
noncomputable def s6_D2:=(BL s6_G2x0)
set_option maxHeartbeats 0 in theorem s6_C2x0 : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := rfl
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_C2x0)
noncomputable def s6_G3x0:=[([w3,w1,w2],[2,5,4,8,3,0])]
noncomputable def s6_D3:=(BL s6_G3x0)
theorem s6_C3x0 : K true s6_T s6_t 2 s6_D2 s6_G3x0 = true := rfl
theorem s6_I3 : LevelNT true s6_T 3 s6_D3 := (LL s6_B s6_W s6_I2 s6_C3x0)
theorem s6_L : LowN true s6_R s6_T 4 := lowSearchT s6_B s6_I3 63 (rfl)
def s7_T : Nat := 0x2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := []
theorem s7_Y : ∀ s ∈ s7_Z, SliceN true s7_R s7_T s := by
  intro s hs; cases hs
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0:=[([w3,w1,w2],[1,2,4,3])]
noncomputable def s7_D2:=(BL s7_G2x0)
theorem s7_C2x0 : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := rfl
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_C2x0)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 63 (rfl)
def s8_T : Nat := 0x2ac82ac82ac82ac82ac82ac82ac82ac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
def s8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3]),(0xcccccccccccccccccccccccccccccccc,3,[0,2,3])]
theorem s8_Y : ∀ s ∈ s8_Z, SliceN true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s8_B s1_B s1_L rfl,mkSlice (w:=4) s8_B s6_B s6_L rfl,mkSlice (w:=2) s8_B s7_B s7_L rfl,by simp⟩
def s8_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (2,[])) (RL (1,[]))) (RN (RL (0,[])) (RL (0,[(0,0,2)]))))
def s8_t : Tabs := (4,12,s8_C.map (mkCut true s8_Z),(RN (RN (RN (RN (RL (9,8)) (RL (9,5))) (RL (6,4))) (RN (RN (RL (6,2)) (RL (7,14))) (RL (9,1)))) (RN (RN (RN (RL (3,2)) (RL (6,14))) (RL (3,1))) (RN (RN (RL (11,15)) (RL (11,10))) (RL (13,15))))),RE)
theorem s8_W : TabsP true s8_R s8_T s8_t := ⟨cutsGoodT s8_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s8_D2 : BTree StP := BL []
theorem s8_I2 : LevelNT true s8_T 2 s8_D2 := levelEmpty
noncomputable def s8_G3x0:=[([w237,w14,w1,w0],[9,11,1,2,5,14]),([w60,w3,w14,w0],[1,4,3,2,13])]
noncomputable def s8_D3:=(BL s8_G3x0)
theorem s8_C3x0 : K true s8_T s8_t 2 s8_D2 s8_G3x0 = true := rfl
theorem s8_I3 : LevelNT true s8_T 3 s8_D3 := (LL s8_B s8_W s8_I2 s8_C3x0)
noncomputable def s8_G4x0:=[([w3,w75,w1,w2,w0],[1,3,4,12,2,6,8,5,7,13]),([w60,w3,w1,w2,w0],[1,4,2,3,8,5,7,13,0]),([w3,w14,w1,w0],[1,9,10,2,3,4,6,16,5,15,13,0])]
noncomputable def s8_D4:=(BL s8_G4x0)
set_option maxHeartbeats 0 in theorem s8_C4x0 : K true s8_T s8_t 3 s8_D3 s8_G4x0 = true := rfl
theorem s8_I4 : LevelNT true s8_T 4 s8_D4 := (LL s8_B s8_W s8_I3 s8_C4x0)
noncomputable def s8_G5x0:=[([w3,w1,w2,w0],[1,15,6,7,2,10,14,3,8,4,13,0])]
noncomputable def s8_D5:=(BL s8_G5x0)
theorem s8_C5x0 : K true s8_T s8_t 4 s8_D4 s8_G5x0 = true := rfl
theorem s8_I5 : LevelNT true s8_T 5 s8_D5 := (LL s8_B s8_W s8_I4 s8_C5x0)
theorem s8_L : LowN true s8_R s8_T 6 := lowSearchT s8_B s8_I5 5 (rfl)
def s9_T : Nat := 0x87808780878087808780878087808780
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4,[1,2,3])]
theorem s9_Y : ∀ s ∈ s9_Z, SliceN true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s9_B s2_B s2_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s9_t : Tabs := (1,0,s9_C.map (mkCut true s9_Z),RE,RE)
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s9_D3 : BTree StP := BL []
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := levelEmpty
noncomputable def s9_G4x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s9_D4:=(BL s9_G4x0)
theorem s9_C4x0 : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LL s9_B s9_W s9_I3 s9_C4x0)
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchT s9_B s9_I4 5 (rfl)
def s10_T : Nat := 0x2ea02ea02ea02ea02ea02ea02ea02ea
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
theorem s10_Y : ∀ s ∈ s10_Z, SliceN true s10_R s10_T s := by
  intro s hs; cases hs
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,11,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (1,0)) (RL (9,8))) (RL (6,2))) (RN (RN (RL (3,2)) (RL (5,13))) (RL (9,13)))) (RN (RN (RN (RL (6,4)) (RL (3,11))) (RL (5,4))) (RN (RL (9,11)) (RL (6,14))))),RE)
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0:=[([w3,w1,w2,w0],[1,2,4,5,7,8,10,3,6,9,11])]
noncomputable def s10_D4:=(BL s10_G4x0)
theorem s10_C4x0 : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_C4x0)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 5 (rfl)
def s11_T : Nat := 0x88a088a088a088a088a088a088a088a0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
theorem s11_Y : ∀ s ∈ s11_Z, SliceN true s11_R s11_T s := by
  intro s hs; cases hs
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,8,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (5,4)) (RL (7,13))) (RN (RL (5,3)) (RL (11,3)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (5,1)) (RL (5,9))))),RE)
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s11_D2 : BTree StP := BL []
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := levelEmpty
noncomputable def s11_G3x0:=[([w3,w1,w2,w0],[1,2,4,6,7,3,5,8])]
noncomputable def s11_D3:=(BL s11_G3x0)
theorem s11_C3x0 : K true s11_T s11_t 2 s11_D2 s11_G3x0 = true := rfl
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := (LL s11_B s11_W s11_I2 s11_C3x0)
theorem s11_L : LowN true s11_R s11_T 4 := lowSearchT s11_B s11_I3 5 (rfl)
def s12_T : Nat := 0xa8eca8eca8eca8eca8eca8eca8eca8ec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := []
theorem s12_Y : ∀ s ∈ s12_Z, SliceN true s12_R s12_T s := by
  intro s hs; cases hs
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s12_t : Tabs := (0,8,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (11,10)) (RL (11,9))) (RN (RL (2,4)) (RL (2,10))))),RE)
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0:=[([w3,w1,w2,w0],[1,2,3,5,6,4,7,8])]
noncomputable def s12_D3:=(BL s12_G3x0)
theorem s12_C3x0 : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_C3x0)
theorem s12_L : LowN true s12_R s12_T 4 := lowSearchT s12_B s12_I3 5 (rfl)
def s13_T : Nat := 0x8fa08fa08fa08fa08fa08fa08fa08fa
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := []
theorem s13_Y : ∀ s ∈ s13_Z, SliceN true s13_R s13_T s := by
  intro s hs; cases hs
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s13_t : Tabs := (0,7,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0:=[([w3,w1,w2,w0],[1,3,4,6,7,5,2])]
noncomputable def s13_D3:=(BL s13_G3x0)
theorem s13_C3x0 : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := rfl
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_C3x0)
theorem s13_L : LowN true s13_R s13_T 4 := lowSearchT s13_B s13_I3 5 (rfl)
def s14_T : Nat := 0x28a028a028a028a028a028a028a028a
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
theorem s14_Y : ∀ s ∈ s14_Z, SliceN true s14_R s14_T s := by
  intro s hs; cases hs
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,8,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (1,0)) (RL (9,11))) (RN (RL (9,8)) (RL (9,5)))) (RN (RN (RL (7,6)) (RL (7,5))) (RN (RL (1,5)) (RL (3,11))))),RE)
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s14_D2 : BTree StP := BL []
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := levelEmpty
noncomputable def s14_G3x0:=[([w3,w1,w2,w0],[1,4,5,6,2,3,7,8])]
noncomputable def s14_D3:=(BL s14_G3x0)
theorem s14_C3x0 : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := rfl
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_C3x0)
theorem s14_L : LowN true s14_R s14_T 4 := lowSearchT s14_B s14_I3 5 (rfl)
def s15_T : Nat := 0x898fa300898fa300898fa300898fa30
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,3,19)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7,[1,3,2,4]),(0xffff0000ffff0000ffff0000ffff0000,6,[0,1,2,3]),(0xcccccccccccccccccccccccccccccccc,6,[0,3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,4,1,2]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,4,[0,3,4]),(0x33333333333333333333333333333333,5,[2,0,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[3,2,0,1]),(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2,4]),(0xff000000ff000000ff000000ff0000,4,[0,1,2]),(0x55555555555555555555555555555555,4,[2,3,1,4]),(0xaa00aa00aa00aa00aa00aa00aa00aa,4,[1,4,2]),(0xcc00cc00cc00cc00cc00cc00cc00cc00,3,[0,2,4])]
theorem s15_Y : ∀ s ∈ s15_Z, SliceN true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s15_B s4_B s4_L rfl,mkSlice (w:=16) s15_B s5_B s5_L rfl,mkSlice (w:=2) s15_B s8_B s8_L rfl,mkSlice (w:=0) s15_B s9_B s9_L rfl,mkSlice (w:=6) s15_B s6_B s6_L rfl,mkSlice (w:=0) s15_B s10_B s10_L rfl,mkSlice (w:=0) s15_B s11_B s11_L rfl,mkSlice (w:=0) s15_B s12_B s12_L rfl,mkSlice (w:=8) s15_B s13_B s13_L rfl,mkSlice (w:=16) s15_B s2_B s2_L rfl,mkSlice (w:=0) s15_B s14_B s14_L rfl,mkSlice (w:=1) s15_B s2_B s2_L rfl,mkSlice (w:=10) s15_B s7_B s7_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (1,[(2,1,3),(3,4,2)]))) (RL (0,[(2,0,1),(3,4,2)]))) (RN (RN (RL (3,[])) (RL (0,[(2,0,2),(1,4,1)]))) (RL (2,[(0,1,3)])))) (RN (RN (RN (RL (8,[])) (RL (0,[(0,0,1),(3,4,2)]))) (RL (2,[(0,1,2),(3,4,0)]))) (RN (RL (12,[])) (RL (0,[(0,0,3),(3,4,2)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(2,0,1),(1,4,2)]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (11,[])) (RL (0,[(2,0,2)]))) (RL (1,[(2,2,3)])))) (RN (RN (RN (RL (2,[])) (RL (0,[(2,0,2),(3,4,3)]))) (RL (4,[(2,0,1)]))) (RN (RL (0,[(3,1,2)])) (RL (0,[(2,0,1),(3,4,3)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (3,[(1,2,3)]))) (RL (0,[(0,0,3),(1,4,1)]))) (RN (RN (RL (0,[])) (RL (1,[(0,1,2)]))) (RL (0,[(3,2,3),(1,4,1)])))) (RN (RN (RN (RL (1,[])) (RL (0,[(0,0,1)]))) (RL (0,[(3,1,3)]))) (RN (RL (2,[(0,1,2)])) (RL (0,[(0,0,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(2,0,1)]))) (RL (0,[(0,1,2)]))) (RN (RN (RL (10,[])) (RL (0,[(0,0,2)]))) (RL (0,[(3,2,3)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(2,1,2),(1,4,3)]))) (RL (0,[(1,1,2)]))) (RN (RL (1,[(2,1,2)])) (RL (3,[(3,2,3)])))))))
def s15_t : Tabs := (44,35,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (9,8)) (RL (11,1))) (RL (23,22))) (RN (RL (19,3)) (RL (27,31)))) (RN (RN (RL (4,0)) (RL (27,26))) (RN (RL (23,7)) (RL (23,31))))) (RN (RN (RN (RN (RL (9,1)) (RL (13,21))) (RL (5,1))) (RN (RL (14,6)) (RL (9,17)))) (RN (RN (RL (9,25)) (RL (4,2))) (RN (RL (27,25)) (RL (12,0)))))) (RN (RN (RN (RN (RN (RL (4,6)) (RL (5,6))) (RL (11,3))) (RN (RL (19,17)) (RL (14,8)))) (RN (RN (RL (14,10)) (RL (20,16))) (RN (RL (14,30)) (RL (4,8))))) (RN (RN (RN (RL (20,21)) (RL (12,8))) (RN (RL (5,21)) (RL (27,3)))) (RN (RN (RL (20,28)) (RL (19,18))) (RN (RL (11,10)) (RL (20,22))))))),RE)
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0:=[([w126,w18,w3,w1,w0,w5],[4,16,18,9,12,11,2,6,39,3,7]),([w3,w1,w308,w2,w0,w5],[2,1,4,20,18,13,7,29,34,6,3,36,42,44]),([w3,w1,w2,w0,w365,w5],[2,1,5,11,9,12,4,16,3,26,44,27,36,42]),([w3,w1,w2,w333,w0,w5],[1,5,3,15,4,7,13,6,16,33,36,42,41,44]),([w232,w3,w1,w87,w0,w5],[1,10,18,17,5,12,14,6,4,3,37,39,36,41,40])]
noncomputable def s15_D5:=(BL s15_G5x0)
set_option maxHeartbeats 0 in theorem s15_C5x0 : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_C5x0)
noncomputable def s15_G6x0:=[([w18,w3,w1,w2,w118,w0,w5],[1,18,21,5,2,9,11,12,37,10,6,4,26,3,8,7,27,36,44,0]),([w3,w14,w1,w2,w118,w0,w5],[1,17,3,9,11,13,10,5,21,37,2,6,36,23,12,8,7,27,39]),([w3,w1,w2,w0,w193,w5],[37,1,7,4,5,13,2,6,76,18,75,36,43]),([w3,w1,w2,w0,w373,w5],[38,1,5,40,2,15,12,4,36,19,53,7,39,37]),([w129,w1,w2,w0,w5],[46,38,2,5,11,3,10,1,58,12,8,56,39]),([w130,w3,w2,w0,w5],[46,20,38,2,1,36,10,8,3,37,39]),([w3,w1,w2,w195,w5],[37,1,7,4,2,10,61,13,5,6,11,38,43]),([w3,w1,w76,w2,w0,w199,w5],[2,1,15,4,6,38,24,32,43,8,14])]
noncomputable def s15_G6x1:=[([w3,w1,w326,w2,w5],[37,46,1,6,38,5,2,11,36,41]),([w3,w1,w335,w0,w5],[37,1,8,70,5,11,4,9,36,40,42,41,69]),([w3,w1,w2,w0,w194,w5],[38,1,2,10,3,5,21,11,43,4,19,48,35,13,47,45,36,37]),([w3,w1,w2,w0,w195,w5],[38,1,37,2,10,14,13,4,5,40,19,47,45]),([w3,w1,w87,w0,w5],[49,4,12,16,5,52,8,10,3,68,39,40,36,67,41,0])]
noncomputable def s15_G6x2:=[([w213,w3,w1,w2,w0,w5],[48,4,19,38,2,9,5,10,43,8,13,39,40,45,47,42,36]),([w60,w3,w1,w76,w2,w0,w5],[1,17,5,7,9,6,3,37,36,38,39,40,0]),([w95,w3,w14,w1,w2,w0,w5],[1,17,3,7,11,14,5,10,37,36,8,9,2,6,23,28,39]),([w95,w18,w3,w1,w2,w0,w5],[1,4,2,5,11,14,22,16,3,38,43,8,9,10,6,26,7,28,36,42,40]),([w135,w3,w1,w2,w0,w5],[37,1,4,13,2,3,39,8,72,36,44,41,43]),([w3,w1,w2,w0,w367,w5],[38,1,5,3,2,15,4,8,43,36,19,22,66,37,39]),([w126,w3,w1,w2,w0,w5],[46,39,2,11,13,4,16,7,38,3,25,42,36,0]),([w22,w3,w175,w1,w2,w0,w5],[1,17,20,3,2,7,12,37,36,38,6,40,39,0]),([w3,w1,w2,w344,w0,w5],[37,1,8,4,43,5,6,74,9,36,51,40,44]),([w22,w3,w1,w2,w0,w194,w5],[4,2,21,10,3,6,13,38,40,11,1])]
noncomputable def s15_G6x3:=[([w3,w1,w87,w2,w0,w5],[37,1,12,4,3,39,8,36,52,40,49,41,43]),([w240,w3,w1,w2,w0,w5],[37,1,8,4,7,39,2,11,64,9,36,40,44]),([w224,w3,w1,w76,w2,w0,w5],[1,11,8,4,6,5,7,16,37,22,43]),([w3,w1,w2,w0,w376,w5],[38,1,37,3,2,8,4,10,5,43,19,47,45,36]),([w3,w1,w2,w0,w199,w5],[48,5,4,9,2,38,24,14,10,19,40,47,45,43])]
noncomputable def s15_D6:=(BN (BN (BL s15_G6x0) (BL s15_G6x1)) (BN (BL s15_G6x2) (BL s15_G6x3)))
set_option maxHeartbeats 0 in theorem s15_C6x0 : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x1 : K true s15_T s15_t 5 s15_D5 s15_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x2 : K true s15_T s15_t 5 s15_D5 s15_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C6x3 : K true s15_T s15_t 5 s15_D5 s15_G6x3 = true := rfl
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LN (LN (LL s15_B s15_W s15_I5 s15_C6x0) (LL s15_B s15_W s15_I5 s15_C6x1)) (LN (LL s15_B s15_W s15_I5 s15_C6x2) (LL s15_B s15_W s15_I5 s15_C6x3)))
noncomputable def s15_G7x0:=[([w37,w3,w1,w2,w0,w5],[46,37,1,7,15,38,2,6,3,31]),([w228,w3,w1,w2,w0,w5],[37,21,3,2,15,41,63,4,6,14,9,13,38,0]),([w3,w75,w1,w2,w0,w5],[38,16,6,36,14,73,9,37,15,42,3,0]),([w60,w3,w1,w2,w0,w5],[36,17,9,6,1,71,22,3,8,38,42,37,40,0]),([w18,w3,w1,w2,w0,w5],[37,16,18,9,4,8,78,7,5,51,36,10,42,20,44,0]),([w3,w1,w2,w118,w0,w5],[46,6,15,1,41,2,3,21,11,5,12,25,9,4,60,7,36,37,0]),([w3,w1,w20,w2,w0,w5],[38,1,2,55,12,5,18,14,37,10,3,6,30,49,42,36,39,50,0]),([w3,w14,w1,w2,w0,w5],[37,1,3,7,79,17,36,9,5,8,2,6,23,10,20,22,77,0]),([w3,w175,w1,w2,w0,w5],[36,17,25,29,1,41,5,65,3,42,7,12,37,38,0])]
noncomputable def s15_G7x1:=[([w95,w3,w1,w2,w0,w5],[38,1,2,5,57,11,3,10,7,48,4,14,37,41,36,44,0]),([w22,w3,w1,w2,w0,w5],[1,10,9,4,2,50,12,37,3,38,20,7,48,18,31,36,40,62,39,0]),([w3,w1,w2,w0,w47,w5],[37,1,9,2,24,10,59,8,6,11,38,40,30,3,50,0]),([w3,w1,w76,w2,w0,w5],[1,2,3,41,54,8,5,37,15,32,6,4,38,7,39,9,36,0])]
noncomputable def s15_D7:=(BN (BL s15_G7x0) (BL s15_G7x1))
set_option maxHeartbeats 0 in theorem s15_C7x0 : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem s15_C7x1 : K true s15_T s15_t 6 s15_D6 s15_G7x1 = true := rfl
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LN (LL s15_B s15_W s15_I6 s15_C7x0) (LL s15_B s15_W s15_I6 s15_C7x1))
noncomputable def s15_G8x0:=[([w3,w1,w2,w0,w5],[1,2,15,5,3,12,45,8,9,4,6,42,41,7,0])]
noncomputable def s15_D8:=(BL s15_G8x0)
theorem s15_C8x0 : K true s15_T s15_t 7 s15_D7 s15_G8x0 = true := rfl
theorem s15_I8 : LevelNT true s15_T 8 s15_D8 := (LL s15_B s15_W s15_I7 s15_C8x0)
theorem s15_L : LowN true s15_R s15_T 9 := lowSearchT s15_B s15_I8 48 (rfl)
def s16_T : Nat := 0xaaaf5f40aaaf5f40aaaf5f40aaaf5f4
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x33333333333333333333333333333333,7,[0,2,3,4])]
theorem s16_Y : ∀ s ∈ s16_Z, SliceN true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s4_B s4_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s16_t : Tabs := (1,0,s16_C.map (mkCut true s16_Z),RE,RE)
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s16_D6 : BTree StP := BL []
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := levelEmpty
noncomputable def s16_G7x0:=[([w3,w1,w2,w0,w5],[1])]
noncomputable def s16_D7:=(BL s16_G7x0)
theorem s16_C7x0 : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := rfl
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LL s16_B s16_W s16_I6 s16_C7x0)
theorem s16_L : LowN true s16_R s16_T 8 := lowSearchT s16_B s16_I7 48 (rfl)
def s17_T : Nat := 0xaadcaadcaadcaadcaadcaadcaadcaadc
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x33333333333333333333333333333333,4,[0,3,2])]
theorem s17_Y : ∀ s ∈ s17_Z, SliceN true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s17_B s2_B s2_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s17_t : Tabs := (1,0,s17_C.map (mkCut true s17_Z),RE,RE)
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s17_D4:=(BL s17_G4x0)
theorem s17_C4x0 : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := rfl
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_C4x0)
theorem s17_L : LowN true s17_R s17_T 5 := lowSearchT s17_B s17_I4 5 (rfl)
def s18_T : Nat := 0x98ba98ba98ba98ba98ba98ba98ba98ba
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
def s18_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff00,4,[0,1,2])]
theorem s18_Y : ∀ s ∈ s18_Z, SliceN true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s18_B s2_B s2_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s18_t : Tabs := (1,0,s18_C.map (mkCut true s18_Z),RE,RE)
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s18_D3 : BTree StP := BL []
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := levelEmpty
noncomputable def s18_G4x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s18_D4:=(BL s18_G4x0)
theorem s18_C4x0 : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := rfl
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_C4x0)
theorem s18_L : LowN true s18_R s18_T 5 := lowSearchT s18_B s18_I4 5 (rfl)
def s19_T : Nat := 0xaea0aea0aea0aea0aea0aea0aea0aea
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
theorem s19_Y : ∀ s ∈ s19_Z, SliceN true s19_R s19_T s := by
  intro s hs; cases hs
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,8,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (9,8)) (RL (5,13)))) (RN (RN (RL (1,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,13))))),RE)
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0:=[([w3,w1,w2,w0],[1,4,5,8,3,2,6,7])]
noncomputable def s19_D3:=(BL s19_G3x0)
theorem s19_C3x0 : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := rfl
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_C3x0)
theorem s19_L : LowN true s19_R s19_T 4 := lowSearchT s19_B s19_I3 5 (rfl)
def s20_T : Nat := 0x9898ba309898ba309898ba309898ba30
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,5,[1,3,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff00,5,[0,1,2,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,4,1,2]),(0xff000000ff000000ff000000ff000000,4,[0,1,2]),(0x33333333333333333333333333333333,4,[2,3,0,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4])]
theorem s20_Y : ∀ s ∈ s20_Z, SliceN true s20_R s20_T s := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s20_B s17_B s17_L rfl,mkSlice (w:=8) s20_B s18_B s18_L rfl,mkSlice (w:=0) s20_B s9_B s9_L rfl,mkSlice (w:=24) s20_B s2_B s2_L rfl,mkSlice (w:=0) s20_B s19_B s19_L rfl,mkSlice (w:=0) s20_B s11_B s11_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,2)]))) (RL (0,[]))) (RN (RN (RL (2,[])) (RL (3,[]))) (RL (1,[(1,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (3,[(3,1,2)]))) (RL (0,[(1,0,2)]))) (RN (RL (1,[])) (RL (2,[(1,2,3)])))))
def s20_t : Tabs := (11,20,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (20,16))) (RL (19,7))) (RN (RL (19,17)) (RL (20,18)))) (RN (RN (RN (RL (4,0)) (RL (15,7))) (RL (15,14))) (RN (RL (5,21)) (RL (12,8))))) (RN (RN (RN (RN (RL (9,8)) (RL (11,3))) (RL (11,7))) (RN (RL (9,25)) (RL (9,1)))) (RN (RN (RN (RL (19,18)) (RL (11,10))) (RL (12,10))) (RN (RL (19,3)) (RL (5,3)))))),RE)
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0:=[([w3,w1,w2,w15,w0,w5],[11,18,8,2,6,1,4,19,7,22,21,23,24]),([w3,w1,w15,w0,w5],[2,4,10,9,6,14,16,3,12,26,13,15,17,5,21,27,28]),([w19,w3,w1,w0,w5],[30,20,10,3,9,5,29,6,21,22,1,4])]
noncomputable def s20_D5:=(BL s20_G5x0)
set_option maxHeartbeats 0 in theorem s20_C5x0 : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_C5x0)
noncomputable def s20_G6x0:=[([w3,w1,w2,w0,w5],[31,1,3,25,8,2,5,11,7,23,22,24,21,0])]
noncomputable def s20_D6:=(BL s20_G6x0)
theorem s20_C6x0 : K true s20_T s20_t 5 s20_D5 s20_G6x0 = true := rfl
theorem s20_I6 : LevelNT true s20_T 6 s20_D6 := (LL s20_B s20_W s20_I5 s20_C6x0)
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchT s20_B s20_I6 48 (rfl)
def s21_T : Nat := 0x99989998999899989998999899989998
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3])]
theorem s21_Y : ∀ s ∈ s21_Z, SliceN true s21_R s21_T s := by
  unfold s21_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s21_B s2_B s2_L rfl,by simp⟩
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s21_t : Tabs := (1,0,s21_C.map (mkCut true s21_Z),RE,RE)
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s21_D3 : BTree StP := BL []
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := levelEmpty
noncomputable def s21_G4x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s21_D4:=(BL s21_G4x0)
theorem s21_C4x0 : K true s21_T s21_t 3 s21_D3 s21_G4x0 = true := rfl
theorem s21_I4 : LevelNT true s21_T 4 s21_D4 := (LL s21_B s21_W s21_I3 s21_C4x0)
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchT s21_B s21_I4 5 (rfl)
def s22_T : Nat := 0x980098009800980098009800980098
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2])]
theorem s22_Y : ∀ s ∈ s22_Z, SliceN true s22_R s22_T s := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s22_B s2_B s2_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s22_t : Tabs := (1,0,s22_C.map (mkCut true s22_Z),RE,RE)
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s22_D4:=(BL s22_G4x0)
theorem s22_C4x0 : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_C4x0)
theorem s22_L : LowN true s22_R s22_T 5 := lowSearchT s22_B s22_I4 5 (rfl)
def s23_T : Nat := 0x98ffba0098ffba0098ffba0098ffba
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,1,17)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
def s23_Z : List SliceD := [(0xff00ff00ff00ff00ff00ff00ff00ff,5,[0,1,2,4]),(0x11111111111111111111111111111111,3,[2,3,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,4,[0,1,3,4]),(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0,3,[0,3,4]),(0xffff0000ffff0000ffff0000ffff0000,5,[0,1,2,3])]
theorem s23_Y : ∀ s ∈ s23_Z, SliceN true s23_R s23_T s := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s18_B s18_L rfl,mkSlice (w:=0) s23_B s7_B s7_L rfl,mkSlice (w:=0) s23_B s13_B s13_L rfl,mkSlice (w:=6) s23_B s7_B s7_L rfl,mkSlice (w:=16) s23_B s22_B s22_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,1,2)]))) (RL (0,[(1,0,2)]))) (RN (RL (2,[])) (RL (0,[(1,0,2),(2,4,1)])))) (RN (RN (RN (RL (3,[])) (RL (0,[(3,1,2)]))) (RL (0,[]))) (RN (RL (4,[])) (RL (0,[(3,0,2)])))))
def s23_t : Tabs := (10,18,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RL (4,6)) (RL (19,27))) (RL (20,17))) (RN (RL (8,0)) (RL (3,6)))) (RN (RN (RL (4,0)) (RL (20,16))) (RN (RL (19,18)) (RL (14,24))))) (RN (RN (RN (RN (RL (23,27)) (RL (1,17))) (RL (20,28))) (RN (RL (19,17)) (RL (8,6)))) (RN (RN (RL (1,0)) (RL (20,24))) (RN (RL (5,17)) (RL (3,2)))))),RE)
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0:=[([w100,w3,w0,w5],[9,2,1,15,8,10,16,6,14,25])]
noncomputable def s23_D4:=(BL s23_G4x0)
theorem s23_C4x0 : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := rfl
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_C4x0)
noncomputable def s23_G5x0:=[([w3,w1,w15,w0,w5],[20,4,5,2,19,3,27,7,22,21]),([w3,w1,w59,w0,w5],[19,2,8,1,5,3,6,11,23,20,4,9,13,0]),([w19,w3,w1,w0,w5],[20,4,5,2,19,3,28,7,9,1,12,22]),([w34,w3,w1,w0,w5],[19,2,8,1,11,6,26,3,5,21,12,4,7,20])]
noncomputable def s23_D5:=(BL s23_G5x0)
set_option maxHeartbeats 0 in theorem s23_C5x0 : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := rfl
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_C5x0)
noncomputable def s23_G6x0:=[([w3,w1,w2,w0,w5],[4,22,1,3,5,24,6,20,17,18,19,13,10,21,0])]
noncomputable def s23_D6:=(BL s23_G6x0)
theorem s23_C6x0 : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := rfl
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_C6x0)
theorem s23_L : LowN true s23_R s23_T 7 := lowSearchT s23_B s23_I6 48 (rfl)
def s24_T : Nat := 0x2eee2eee2eee2eee2eee2eee2eee2eee
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
def s24_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3,[0,1,3])]
theorem s24_Y : ∀ s ∈ s24_Z, SliceN true s24_R s24_T s := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s24_B s7_B s7_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s24_t : Tabs := (1,0,s24_C.map (mkCut true s24_Z),RE,RE)
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s24_D2 : BTree StP := BL []
theorem s24_I2 : LevelNT true s24_T 2 s24_D2 := levelEmpty
noncomputable def s24_G3x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s24_D3:=(BL s24_G3x0)
theorem s24_C3x0 : K true s24_T s24_t 2 s24_D2 s24_G3x0 = true := rfl
theorem s24_I3 : LevelNT true s24_T 3 s24_D3 := (LL s24_B s24_W s24_I2 s24_C3x0)
theorem s24_L : LowN true s24_R s24_T 4 := lowSearchT s24_B s24_I3 5 (rfl)
def s25_T : Nat := 0x2ce02ce02ce02ce02ce02ce02ce02ce
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,3,[0,1,3])]
theorem s25_Y : ∀ s ∈ s25_Z, SliceN true s25_R s25_T s := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s25_B s7_B s7_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s25_t : Tabs := (1,0,s25_C.map (mkCut true s25_Z),RE,RE)
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s25_D2 : BTree StP := BL []
theorem s25_I2 : LevelNT true s25_T 2 s25_D2 := levelEmpty
noncomputable def s25_G3x0:=[([w3,w1,w2,w0],[1])]
noncomputable def s25_D3:=(BL s25_G3x0)
theorem s25_C3x0 : K true s25_T s25_t 2 s25_D2 s25_G3x0 = true := rfl
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := (LL s25_B s25_W s25_I2 s25_C3x0)
theorem s25_L : LowN true s25_R s25_T 4 := lowSearchT s25_B s25_I3 5 (rfl)
def s26_T : Nat := 0x88fa88fa88fa88fa88fa88fa88fa88fa
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
theorem s26_Y : ∀ s ∈ s26_Z, SliceN true s26_R s26_T s := by
  intro s hs; cases hs
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s26_t : Tabs := (0,7,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RL (1,0)) (RL (6,2))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (11,14)) (RL (1,9))) (RL (11,10)))),RE)
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s26_D2 : BTree StP := BL []
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := levelEmpty
noncomputable def s26_G3x0:=[([w3,w1,w2,w0],[1,3,4,6,7,5,2])]
noncomputable def s26_D3:=(BL s26_G3x0)
theorem s26_C3x0 : K true s26_T s26_t 2 s26_D2 s26_G3x0 = true := rfl
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := (LL s26_B s26_W s26_I2 s26_C3x0)
theorem s26_L : LowN true s26_R s26_T 4 := lowSearchT s26_B s26_I3 5 (rfl)
def s27_T : Nat := 0x2e002e002e002e002e002e002e002e
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
def s27_Z : List SliceD := []
theorem s27_Y : ∀ s ∈ s27_Z, SliceN true s27_R s27_T s := by
  intro s hs; cases hs
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s27_t : Tabs := (0,8,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RL (1,0)) (RL (5,7))) (RN (RL (5,4)) (RL (5,9)))) (RN (RN (RL (2,0)) (RL (1,9))) (RN (RL (2,10)) (RL (2,6))))),RE)
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s27_D2 : BTree StP := BL []
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := levelEmpty
noncomputable def s27_G3x0:=[([w3,w1,w2,w0],[1,2,4,5,3,6,7,8])]
noncomputable def s27_D3:=(BL s27_G3x0)
theorem s27_C3x0 : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := rfl
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LL s27_B s27_W s27_I2 s27_C3x0)
theorem s27_L : LowN true s27_R s27_T 4 := lowSearchT s27_B s27_I3 5 (rfl)
def s28_T : Nat := 0x2ec0ee002ec0ee002ec0ee002ec0ee
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,1,9),(4,6,22)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x55555555555555555555555555555555,4,[1,2,3,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,4,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xffff0000ffff0000ffff0000ffff,4,[1,2,0,3]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3])]
theorem s28_Y : ∀ s ∈ s28_Z, SliceN true s28_R s28_T s := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s28_B s14_B s14_L rfl,mkSlice (w:=0) s28_B s24_B s24_L rfl,mkSlice (w:=4) s28_B s25_B s25_L rfl,mkSlice (w:=0) s28_B s26_B s26_L rfl,mkSlice (w:=16) s28_B s27_B s27_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s28_t : Tabs := (5,21,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (5,4))) (RL (7,22))) (RN (RN (RL (2,0)) (RL (18,16))) (RL (2,10)))) (RN (RN (RN (RL (21,22)) (RL (15,13))) (RL (19,22))) (RN (RL (5,9)) (RL (6,22))))) (RN (RN (RN (RN (RL (14,13)) (RL (17,9))) (RL (6,4))) (RN (RL (14,11)) (RL (14,10)))) (RN (RN (RN (RL (17,16)) (RL (18,22))) (RL (1,9))) (RN (RL (17,13)) (RL (5,16)))))),RE)
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s28_D1 : BTree StP := BL []
theorem s28_I1 : LevelNT true s28_T 1 s28_D1 := levelEmpty
noncomputable def s28_G2x0:=[([w125,w14,w5],[1,3,2,4])]
noncomputable def s28_D2:=(BL s28_G2x0)
theorem s28_C2x0 : K true s28_T s28_t 1 s28_D1 s28_G2x0 = true := rfl
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := (LL s28_B s28_W s28_I1 s28_C2x0)
noncomputable def s28_G3x0:=[([w125,w1,w2,w5],[1,3,6,2,11,4,0]),([w14,w31,w0,w5],[7,9,2,3,1,10,4,8,0])]
noncomputable def s28_D3:=(BL s28_G3x0)
theorem s28_C3x0 : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := rfl
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_C3x0)
noncomputable def s28_G4x0:=[([w1,w31,w2,w0,w5],[6,9,12,2,1,3,11,5,17,4,18,0]),([w3,w14,w1,w0,w5],[1,13,15,5,14,20,7,6,16,10,21,8,0])]
noncomputable def s28_D4:=(BL s28_G4x0)
theorem s28_C4x0 : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LL s28_B s28_W s28_I3 s28_C4x0)
noncomputable def s28_G5x0:=[([w3,w1,w2,w0,w5],[1,5,14,13,15,19,26,12,24,22,23,25,0])]
noncomputable def s28_D5:=(BL s28_G5x0)
theorem s28_C5x0 : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_C5x0)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchT s28_B s28_I5 48 (rfl)
def s29_T : Nat := 0x989998009899980098999800989998
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
def s29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f,6,[0,1,3,4])]
theorem s29_Y : ∀ s ∈ s29_Z, SliceN true s29_R s29_T s := by
  unfold s29_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s29_B s5_B s5_L rfl,by simp⟩
def s29_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s29_t : Tabs := (1,0,s29_C.map (mkCut true s29_Z),RE,RE)
theorem s29_W : TabsP true s29_R s29_T s29_t := ⟨cutsGoodT s29_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s29_D5 : BTree StP := BL []
theorem s29_I5 : LevelNT true s29_T 5 s29_D5 := levelEmpty
noncomputable def s29_G6x0:=[([w3,w1,w2,w0,w5],[1])]
noncomputable def s29_D6:=(BL s29_G6x0)
theorem s29_C6x0 : K true s29_T s29_t 5 s29_D5 s29_G6x0 = true := rfl
theorem s29_I6 : LevelNT true s29_T 6 s29_D6 := (LL s29_B s29_W s29_I5 s29_C6x0)
theorem s29_L : LowN true s29_R s29_T 7 := lowSearchT s29_B s29_I6 48 (rfl)
def s30_T : Nat := 0x2efeee002efeee002efeee002efeee
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,6,22)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x55555555555555555555555555555555,5,[1,2,3,4]),(0x33333333333333333333333333333333,4,[0,2,3,4]),(0x30303030303030303030303030303030,3,[0,3,4]),(0xffff0000ffff0000ffff0000ffff0000,4,[0,1,2,3]),(0xf000f000f000f000f000f000f000f0,3,[0,1,4]),(0xff000000ff000000ff000000ff0000,3,[0,1,2])]
theorem s30_Y : ∀ s ∈ s30_Z, SliceN true s30_R s30_T s := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s30_B s10_B s10_L rfl,mkSlice (w:=0) s30_B s19_B s19_L rfl,mkSlice (w:=4) s30_B s7_B s7_L rfl,mkSlice (w:=16) s30_B s27_B s27_L rfl,mkSlice (w:=4) s30_B s7_B s7_L rfl,mkSlice (w:=16) s30_B s7_B s7_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (2,[])) (RL (4,[]))) (RL (0,[]))) (RN (RN (RL (3,[])) (RL (5,[]))) (RL (1,[]))))
def s30_t : Tabs := (6,26,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (1,16))) (RN (RL (11,25)) (RL (21,23)))) (RN (RN (RL (19,22)) (RL (2,4))) (RL (12,28)))) (RN (RN (RN (RL (9,8)) (RL (14,22))) (RL (21,22))) (RN (RN (RL (12,4)) (RL (9,25))) (RL (10,8))))) (RN (RN (RN (RN (RL (12,8)) (RL (18,26))) (RN (RL (17,16)) (RL (21,29)))) (RN (RN (RL (2,0)) (RL (6,22))) (RL (15,22)))) (RN (RN (RN (RL (19,25)) (RL (18,16))) (RL (18,22))) (RN (RN (RL (17,25)) (RL (21,20))) (RL (7,22)))))),RE)
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s30_D2 : BTree StP := BL []
theorem s30_I2 : LevelNT true s30_T 2 s30_D2 := levelEmpty
noncomputable def s30_G3x0:=[([w31,w89,w0,w5],[1,11,2,4,10,3,14,9]),([w31,w2,w0,w198],[1,5,2,4,11,3,20,30]),([w173,w31,w0,w5],[1,11,2,4,10,3,14,9])]
noncomputable def s30_D3:=(BL s30_G3x0)
set_option maxHeartbeats 0 in theorem s30_C3x0 : K true s30_T s30_t 2 s30_D2 s30_G3x0 = true := rfl
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := (LL s30_B s30_W s30_I2 s30_C3x0)
noncomputable def s30_G4x0:=[([w137,w31,w2,w0,w5],[2,8,7,1,10,5,11,30,0]),([w3,w1,w89,w0,w5],[6,1,12,2,8,13,5,3,17,4,9,19,0]),([w3,w1,w2,w0,w198],[1,6,2,7,12,5,3,16,4,9,8,30,29,0]),([w31,w2,w0,w41,w5],[1,2,9,3,5,11,4,10,14,27,0]),([w3,w173,w1,w0,w5],[1,6,2,7,8,10,5,28,4,9,27,0])]
noncomputable def s30_D4:=(BL s30_G4x0)
set_option maxHeartbeats 0 in theorem s30_C4x0 : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_C4x0)
noncomputable def s30_G5x0:=[([w3,w1,w76,w2,w0,w5],[6,24,3,25,26,8,7,27,4,28]),([w1,w31,w2,w0,w5],[27,16,1,8,2,5,7,13,11,3,10,4,29,0]),([w3,w1,w2,w0,w41,w5],[1,12,13,2,3,15,18,27,17,6,9,19,28,0]),([w137,w3,w1,w2,w0,w5],[10,2,8,7,1,6,28,27,21,15,0])]
noncomputable def s30_D5:=(BL s30_G5x0)
set_option maxHeartbeats 0 in theorem s30_C5x0 : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LL s30_B s30_W s30_I4 s30_C5x0)
noncomputable def s30_G6x0:=[([w3,w1,w2,w0,w5],[1,6,12,18,22,23,29,2,7,31,32,3,15,27,11,5,0])]
noncomputable def s30_D6:=(BL s30_G6x0)
theorem s30_C6x0 : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_C6x0)
theorem s30_L : LowN true s30_R s30_T 7 := lowSearchT s30_B s30_I6 48 (rfl)
def s31_T : Nat := 0x87878780878787808787878087878780
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
def s31_Z : List SliceD := [(0xcccccccccccccccccccccccccccccccc,5,[0,2,3,4])]
theorem s31_Y : ∀ s ∈ s31_Z, SliceN true s31_R s31_T s := by
  unfold s31_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s31_B s21_B s21_L rfl,by simp⟩
def s31_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s31_t : Tabs := (1,0,s31_C.map (mkCut true s31_Z),RE,RE)
theorem s31_W : TabsP true s31_R s31_T s31_t := ⟨cutsGoodT s31_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def s31_D4 : BTree StP := BL []
theorem s31_I4 : LevelNT true s31_T 4 s31_D4 := levelEmpty
noncomputable def s31_G5x0:=[([w3,w1,w2,w0,w5],[1])]
noncomputable def s31_D5:=(BL s31_G5x0)
theorem s31_C5x0 : K true s31_T s31_t 4 s31_D4 s31_G5x0 = true := rfl
theorem s31_I5 : LevelNT true s31_T 5 s31_D5 := (LL s31_B s31_W s31_I4 s31_C5x0)
theorem s31_L : LowN true s31_R s31_T 6 := lowSearchT s31_B s31_I5 48 (rfl)
def stop_T : Nat := 0x7c0f7c0e087f082a7c0f7c0e087f082a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,1,9),(4,0,16),(5,2,34)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xffff0000ffff0000ffff0000ffff,9,[5,3,0,1,2]),(0xffffffff00000000ffffffff00000000,8,[3,4,1,0,2]),(0x55555555555555555555555555555555,7,[5,3,4,1,2]),(0xff000000ff000000ff000000ff000000,6,[5,1,0,2]),(0x30303030303030303030303030303030,5,[3,5,0,4]),(0xcccccccccccccccccccccccccccccccc,7,[5,3,4,0,2]),(0xffffffff00000000ffffffff,6,[4,0,1,3,2]),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7,[3,5,4,0,1]),(0x10101010101010101010101010101010,4,[3,5,4]),(0xff00ff00ff00ff00ff00ff00ff00ff,7,[4,0,1,5,2]),(0x11111111000000001111111100000000,4,[2,3,4]),(0x3333000000000000333300000000,4,[2,3,0]),(0x40404040404040404040404040404040,4,[3,5,4]),(0xaa000000aa000000aa000000aa000000,4,[5,1,2]),(0xff00000000000000ff0000000000,4,[1,2,0]),(0xff00000000000000ff00000000000000,4,[1,2,0]),(0x33333333333333333333333333333333,6,[2,5,3,0,4]),(0x11111111111111111111111111111111,5,[2,5,3,4]),(0xf000f000f000f000f000f000f000f0,4,[4,0,1,5]),(0xcc000000cc000000cc000000cc000000,3,[5,0,2]),(0xf0f00000f0f00000f0f00000f0f0,6,[3,5,0,1]),(0xffff000000000000ffff,4,[0,1,3,2]),(0xf000f00000000000f000f0,3,[4,0,1]),(0xcc00cc0000000000cc00cc,3,[4,0,2]),(0xcccccccc00000000cccccccc,4,[4,0,3,2]),(0xff000000ff000000ff000000ff,5,[0,1,5,2]),(0xf0f0f0f000000000f0f0f0f0,4,[4,0,1,3]),(0xff00ff0000000000ff00ff,4,[4,0,1,2]),(0xf0f00000f0f00000f0f00000f0f,4,[1,0,5,3]),(0x5555000000000000555500000000,3,[3,1,2]),(0x5555000055550000555500005555,4,[5,3,1,2]),(0xf0f0f0f000000000f0f0f0f,4,[0,1,4,3]),(0x440044004400440044004400440044,3,[4,5,2]),(0x3333000033330000333300003333,5,[2,5,3,0])]
theorem stop_Y : ∀ s ∈ stop_Z, SliceN true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s15_B s15_L rfl,mkSlice (w:=32) stop_B s16_B s16_L rfl,mkSlice (w:=0) stop_B s20_B s20_L rfl,mkSlice (w:=24) stop_B s8_B s8_L rfl,mkSlice (w:=4) stop_B s21_B s21_L rfl,mkSlice (w:=2) stop_B s23_B s23_L rfl,mkSlice (w:=0) stop_B s28_B s28_L rfl,mkSlice (w:=4) stop_B s29_B s29_L rfl,mkSlice (w:=4) stop_B s2_B s2_L rfl,mkSlice (w:=0) stop_B s30_B s30_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=32) stop_B s2_B s2_L rfl,mkSlice (w:=6) stop_B s2_B s2_L rfl,mkSlice (w:=25) stop_B s6_B s6_L rfl,mkSlice (w:=40) stop_B s1_B s1_L rfl,mkSlice (w:=56) stop_B s1_B s1_L rfl,mkSlice (w:=0) stop_B s31_B s31_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,mkSlice (w:=4) stop_B s27_B s27_L rfl,mkSlice (w:=26) stop_B s7_B s7_L rfl,mkSlice (w:=4) stop_B s5_B s5_L rfl,mkSlice (w:=0) stop_B s14_B s14_L rfl,mkSlice (w:=4) stop_B s7_B s7_L rfl,mkSlice (w:=2) stop_B s7_B s7_L rfl,mkSlice (w:=2) stop_B s25_B s25_L rfl,mkSlice (w:=0) stop_B s10_B s10_L rfl,mkSlice (w:=4) stop_B s27_B s27_L rfl,mkSlice (w:=0) stop_B s24_B s24_L rfl,mkSlice (w:=0) stop_B s12_B s12_L rfl,mkSlice (w:=32) stop_B s3_B s3_L rfl,mkSlice (w:=0) stop_B s11_B s11_L rfl,mkSlice (w:=0) stop_B s26_B s26_L rfl,mkSlice (w:=2) stop_B s7_B s7_L rfl,mkSlice (w:=0) stop_B s9_B s9_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (5,[(2,0,3)]))) (RN (RL (0,[(3,3,4),(3,5,2)])) (RL (0,[(0,2,3)])))) (RN (RN (RL (16,[])) (RL (0,[(0,0,4),(2,1,5)]))) (RN (RL (6,[(0,1,2),(1,0,1)])) (RL (1,[(3,3,4),(1,0,1)]))))) (RN (RN (RN (RL (7,[])) (RL (0,[(2,0,1),(3,5,4)]))) (RN (RL (0,[(0,0,4),(3,5,2)])) (RL (0,[(0,2,3),(3,5,0)])))) (RN (RN (RL (9,[(1,0,1)])) (RL (8,[(1,1,2),(2,3,0)]))) (RN (RL (0,[(2,3,4),(2,2,3)])) (RL (1,[(0,3,4),(1,1,3),(1,6,4),(3,0,7)])))))) (RN (RN (RN (RN (RL (25,[])) (RL (0,[(2,1,3),(1,5,2)]))) (RN (RL (0,[(1,3,4)])) (RL (2,[(1,3,4),(0,5,0),(1,2,6),(3,1,7)])))) (RN (RN (RL (12,[(1,1,2)])) (RL (0,[(1,3,4),(0,5,0),(1,1,6)]))) (RN (RL (3,[(1,1,3),(0,4,2)])) (RL (0,[(2,2,4),(0,0,4)]))))) (RN (RN (RN (RL (33,[])) (RL (0,[(0,0,3),(0,0,4)]))) (RN (RL (4,[(1,0,2)])) (RL (6,[(1,0,3)])))) (RN (RN (RL (12,[(3,0,2)])) (RL (0,[(1,1,3)]))) (RN (RL (0,[(1,3,4),(0,5,0)])) (RL (9,[(3,3,4)]))))))) (RN (RN (RN (RN (RN (RL (11,[])) (RL (2,[(1,3,4),(0,5,0)]))) (RN (RL (8,[(3,0,2)])) (RL (11,[(1,0,2),(2,3,1)])))) (RN (RN (RL (3,[(0,1,2)])) (RL (0,[(3,3,4),(3,5,0)]))) (RN (RL (8,[(1,1,2)])) (RL (9,[(3,1,4),(3,5,2)]))))) (RN (RN (RN (RL (8,[])) (RL (2,[(0,0,4),(1,2,5),(3,1,6)]))) (RN (RL (0,[(0,0,2)])) (RL (1,[(0,2,3),(3,5,0)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(2,0,2),(0,0,4)]))) (RN (RL (1,[(1,0,1),(2,5,3)])) (RL (0,[(2,2,3),(3,5,0)])))))) (RN (RN (RN (RN (RL (9,[])) (RL (7,[(0,3,4),(1,2,3),(2,6,0)]))) (RN (RL (0,[(0,0,4),(2,1,2)])) (RL (0,[(0,2,3),(1,1,2),(2,3,4)])))) (RN (RN (RL (3,[(0,1,3)])) (RL (1,[(1,0,1),(2,5,3),(1,4,6)]))) (RN (RL (4,[(1,2,3)])) (RL (1,[(1,3,4),(2,1,5)]))))) (RN (RN (RN (RL (17,[])) (RL (0,[(1,1,4)]))) (RN (RL (3,[(2,0,1),(0,1,2)])) (RL (10,[(1,1,2),(2,3,0)])))) (RN (RN (RL (11,[(3,1,2)])) (RL (0,[(0,2,3),(1,3,4),(0,6,0)]))) (RL (6,[(2,0,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (32,[])) (RL (14,[(0,0,2)]))) (RN (RL (4,[(1,2,3),(2,4,0)])) (RL (4,[(1,2,3),(2,4,1)])))) (RN (RN (RL (20,[])) (RL (0,[(2,3,4)]))) (RN (RL (7,[(0,3,4),(1,2,3)])) (RL (9,[(3,1,4)]))))) (RN (RN (RN (RL (1,[])) (RL (10,[(1,0,2),(2,3,1)]))) (RN (RL (10,[(3,1,2)])) (RL (5,[(1,2,3)])))) (RN (RN (RL (3,[(3,1,3)])) (RL (0,[(0,0,4)]))) (RN (RL (8,[(3,1,2)])) (RL (0,[(0,2,4)])))))) (RN (RN (RN (RN (RL (4,[])) (RL (2,[(1,3,4),(0,5,0),(2,2,6)]))) (RN (RL (10,[(1,0,2)])) (RL (4,[(1,0,2),(1,4,3),(3,1,5)])))) (RN (RN (RL (3,[(1,1,3),(0,4,0),(0,1,2)])) (RL (1,[(1,1,4)]))) (RN (RL (1,[(2,0,4)])) (RL (1,[(1,3,4),(1,0,1)]))))) (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,4)]))) (RN (RL (0,[(2,1,2)])) (RL (0,[(2,1,2),(3,5,0)])))) (RN (RN (RL (6,[(0,1,2)])) (RL (2,[(0,0,3),(1,1,2)]))) (RL (0,[(1,2,4)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (14,[(2,0,2)]))) (RN (RL (9,[(0,2,4)])) (RL (4,[(1,1,2),(1,4,3)])))) (RN (RN (RL (3,[(1,1,3),(0,4,0)])) (RL (0,[(3,3,4)]))) (RN (RL (1,[(1,2,4),(1,0,1)])) (RL (1,[(3,3,4),(1,5,2)]))))) (RN (RN (RN (RL (27,[])) (RL (0,[(0,0,2),(3,5,4)]))) (RN (RL (1,[(0,0,4)])) (RL (0,[(0,2,3),(1,5,1),(0,0,4)])))) (RN (RN (RL (12,[(1,1,2),(2,3,0)])) (RL (0,[(2,0,2)]))) (RN (RL (1,[(2,0,3)])) (RL (0,[(1,2,3),(0,5,0)])))))) (RN (RN (RN (RN (RL (5,[])) (RL (0,[(0,0,3)]))) (RN (RL (0,[(0,3,4)])) (RL (16,[(1,2,3)])))) (RN (RN (RL (21,[])) (RL (1,[(3,2,4),(1,0,1)]))) (RN (RL (0,[(0,0,4),(3,5,2),(3,2,3)])) (RL (0,[(0,2,4),(0,0,4)]))))) (RN (RN (RN (RL (2,[(1,1,2)])) (RL (0,[(0,1,4)]))) (RN (RL (0,[(1,2,3)])) (RL (0,[(1,1,2),(1,3,4),(0,6,0)])))) (RN (RN (RL (0,[(3,2,4),(3,5,3)])) (RL (6,[(2,1,2)]))) (RL (1,[(0,2,3),(1,5,0)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (1,[(2,0,2)]))) (RN (RL (0,[(1,3,4),(0,5,0),(2,2,3)])) (RL (11,[(3,0,2)])))) (RN (RN (RL (8,[(1,0,2)])) (RL (0,[(1,3,4),(2,0,1)]))) (RN (RL (11,[(1,0,2)])) (RL (1,[(3,3,4)]))))) (RN (RN (RN (RL (2,[])) (RL (1,[(2,0,2),(1,5,3)]))) (RN (RL (0,[(3,2,3)])) (RL (2,[(0,1,4)])))) (RN (RN (RL (11,[(1,1,2)])) (RL (0,[(0,0,4),(1,5,3)]))) (RN (RL (3,[(0,0,3)])) (RL (1,[(0,3,4),(1,1,3),(1,6,4)])))))) (RN (RN (RN (RN (RL (23,[])) (RL (1,[(0,2,3),(1,5,1)]))) (RN (RL (19,[])) (RL (7,[(0,0,1)])))) (RN (RN (RL (13,[(0,0,2)])) (RL (1,[(3,2,4)]))) (RN (RL (0,[(3,2,4)])) (RL (1,[(3,3,4),(0,5,0)]))))) (RN (RN (RN (RL (26,[])) (RL (0,[(2,0,3)]))) (RN (RL (4,[(1,0,2),(1,4,3)])) (RL (1,[(2,3,4),(1,1,4)])))) (RN (RN (RL (12,[(1,0,2)])) (RL (0,[(1,3,4),(2,2,3)]))) (RL (0,[(0,2,3),(3,5,4)])))))) (RN (RN (RN (RN (RN (RL (14,[])) (RL (0,[(0,0,4),(1,2,5)]))) (RN (RL (0,[(0,2,4),(3,5,0)])) (RL (4,[(1,1,2),(1,4,3),(3,0,5)])))) (RN (RN (RL (7,[(1,0,2)])) (RL (1,[(1,0,1),(2,5,4)]))) (RN (RL (15,[(2,0,2)])) (RL (1,[(3,3,4),(1,5,2),(1,0,1)]))))) (RN (RN (RN (RL (18,[])) (RL (0,[(2,1,3)]))) (RN (RL (0,[(3,2,4),(1,5,3)])) (RL (0,[(0,2,3),(3,5,1)])))) (RN (RN (RL (3,[(2,1,3)])) (RL (0,[(2,0,2),(2,0,3)]))) (RN (RL (3,[(2,0,3),(3,4,2)])) (RL (0,[(2,2,3),(3,5,4)])))))) (RN (RN (RN (RN (RL (15,[])) (RL (2,[(2,3,4),(1,1,2)]))) (RN (RL (0,[(2,2,4),(3,5,0)])) (RL (0,[(0,2,3),(1,1,2),(1,3,4),(0,7,0)])))) (RN (RN (RL (0,[(0,0,4),(2,2,3)])) (RL (0,[(3,1,3)]))) (RN (RL (0,[(3,2,4),(0,5,3)])) (RL (0,[(3,2,4),(0,5,0)]))))) (RN (RN (RN (RL (29,[])) (RL (0,[(0,1,4),(3,5,0)]))) (RN (RL (2,[(0,0,4)])) (RL (0,[(1,1,2),(0,5,4)])))) (RN (RN (RL (3,[(0,0,1),(0,1,2)])) (RL (0,[(0,2,3),(1,3,4),(0,6,0),(1,2,7)]))) (RL (7,[(0,3,4),(1,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (2,[(1,3,4)]))) (RN (RL (2,[(3,1,2)])) (RL (7,[(0,3,4),(1,2,3),(2,6,1)])))) (RN (RN (RL (5,[(1,1,2)])) (RL (0,[(1,3,4),(2,0,1),(2,5,6)]))) (RN (RL (1,[(1,3,4)])) (RL (0,[(3,2,4),(3,5,0)]))))) (RN (RN (RN (RL (22,[])) (RL (0,[(2,1,3),(3,5,0)]))) (RN (RL (1,[(1,1,3)])) (RL (9,[(0,3,4),(1,5,1)])))) (RN (RN (RL (6,[(1,0,1),(2,5,3)])) (RL (0,[(3,3,4),(2,0,1)]))) (RN (RL (5,[(2,1,3)])) (RL (0,[(3,2,3),(3,5,4)])))))) (RN (RN (RN (RN (RL (6,[])) (RL (0,[(0,0,3),(2,2,3)]))) (RN (RL (0,[(2,2,3)])) (RL (11,[(1,1,2),(2,3,0)])))) (RN (RN (RL (6,[(1,0,1)])) (RL (0,[(1,3,4),(0,5,0),(1,2,6)]))) (RN (RL (15,[(0,0,2)])) (RL (0,[(1,2,4),(0,5,0)]))))) (RN (RN (RN (RL (10,[(1,1,2)])) (RL (1,[(0,0,4),(1,5,3)]))) (RN (RL (0,[(0,2,4),(2,0,4)])) (RL (0,[(2,1,2),(3,5,4)])))) (RN (RN (RL (0,[(2,1,2),(0,0,4),(1,5,6)])) (RL (2,[(0,0,3)]))) (RL (8,[(1,0,2),(2,3,1)])))))) (RN (RN (RN (RN (RN (RL (31,[])) (RL (2,[(1,3,4),(0,5,0),(1,2,6)]))) (RN (RL (3,[(2,1,3),(0,1,2)])) (RL (0,[(2,0,3),(2,2,3)])))) (RN (RN (RL (4,[(1,0,3)])) (RL (5,[(1,0,2)]))) (RN (RL (2,[(0,0,4),(1,2,5)])) (RL (0,[(2,2,4)]))))) (RN (RN (RN (RL (24,[])) (RL (0,[(0,0,3),(3,5,4)]))) (RN (RL (1,[(1,2,4)])) (RL (1,[(0,2,3),(3,5,4)])))) (RN (RN (RL (12,[(3,1,2)])) (RL (0,[(0,1,3)]))) (RN (RL (17,[(3,2,3)])) (RL (0,[(1,2,3),(0,5,4)])))))) (RN (RN (RN (RN (RL (28,[])) (RL (10,[(3,0,2)]))) (RN (RL (13,[(2,0,1)])) (RL (5,[(2,0,3),(1,1,2)])))) (RN (RN (RL (3,[(1,1,3)])) (RL (0,[(0,0,1)]))) (RN (RL (1,[(1,1,3),(2,5,4)])) (RL (1,[(0,3,4),(1,1,4)]))))) (RN (RN (RN (RL (30,[])) (RL (0,[(2,0,1)]))) (RN (RL (0,[(2,0,2),(3,5,4)])) (RL (0,[(1,1,2)])))) (RN (RN (RL (3,[(1,1,3),(0,1,2)])) (RL (0,[(0,2,3),(1,3,4)]))) (RL (5,[(1,1,3)])))))))))
def stop_t : Tabs := (249,111,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (34,32)) (RL (50,54))) (RN (RL (27,26)) (RL (34,36)))) (RN (RN (RL (62,47)) (RL (50,38))) (RL (20,36)))) (RN (RN (RN (RL (11,10)) (RL (58,57))) (RN (RL (27,25)) (RL (60,52)))) (RN (RN (RL (46,47)) (RL (45,31))) (RL (44,52))))) (RN (RN (RN (RN (RL (34,2)) (RL (45,39))) (RN (RL (33,41)) (RL (60,29)))) (RN (RN (RL (5,4)) (RL (45,36))) (RL (5,36)))) (RN (RN (RN (RL (42,26)) (RL (45,13))) (RN (RL (18,2)) (RL (35,7)))) (RN (RN (RL (48,32)) (RL (61,63))) (RL (43,41)))))) (RN (RN (RN (RN (RN (RL (3,7)) (RL (17,25))) (RN (RL (42,40)) (RL (1,37)))) (RN (RN (RL (35,39)) (RL (46,52))) (RL (33,9)))) (RN (RN (RN (RL (44,36)) (RL (22,15))) (RN (RL (3,9)) (RL (48,0)))) (RN (RN (RL (1,32)) (RL (21,13))) (RL (1,2))))) (RN (RN (RN (RN (RL (16,0)) (RL (5,0))) (RN (RL (45,47)) (RL (27,13)))) (RN (RN (RL (61,47)) (RL (42,56))) (RL (44,14)))) (RN (RN (RN (RL (11,9)) (RL (11,2))) (RN (RL (20,4)) (RL (16,32)))) (RN (RN (RL (17,9)) (RL (1,41))) (RL (44,41))))))) (RN (RN (RN (RN (RN (RN (RL (1,9)) (RL (45,37))) (RN (RL (46,14)) (RL (45,12)))) (RN (RN (RL (11,26)) (RL (46,54))) (RL (46,38)))) (RN (RN (RN (RL (5,37)) (RL (33,36))) (RN (RL (48,40)) (RL (44,38)))) (RN (RN (RL (33,32)) (RL (49,53))) (RL (34,6))))) (RN (RN (RN (RN (RL (1,0)) (RL (34,0))) (RN (RL (16,2)) (RL (22,14)))) (RN (RN (RL (44,40)) (RL (20,52))) (RL (5,13)))) (RN (RN (RN (RL (11,15)) (RL (43,47))) (RN (RL (1,7)) (RL (21,32)))) (RN (RN (RL (16,24)) (RL (60,56))) (RL (46,39)))))) (RN (RN (RN (RN (RN (RL (5,7)) (RL (45,41))) (RN (RL (19,23)) (RL (5,12)))) (RN (RN (RL (33,37)) (RL (50,36))) (RL (11,13)))) (RN (RN (RN (RL (3,2)) (RL (22,54))) (RN (RL (58,26)) (RL (27,31)))) (RN (RN (RL (18,26)) (RL (5,9))) (RL (21,23))))) (RN (RN (RN (RN (RL (16,8)) (RL (48,52))) (RN (RL (20,12)) (RL (22,6)))) (RN (RN (RL (34,38)) (RL (62,63))) (RL (48,36)))) (RN (RN (RN (RL (22,23)) (RL (5,15))) (RL (44,12))) (RN (RN (RL (42,10)) (RL (1,13))) (RL (3,0)))))))),RE)
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y (rfl),RTree.allB_ok (rfl),RTree.allB_ok (rfl)⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0:=[([w61,w8,w63,w10],[4,6,3,11,17,19,9])]
noncomputable def stop_D3:=(BL stop_G3x0)
theorem stop_C3x0 : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_C3x0)
noncomputable def stop_G4x0:=[([w8,w2,w93,w0,w4],[9,3,53,4,14,11,154,17,19,114]),([w8,w63,w10,w0,w66],[2,18,17,11,3,19,4,12,21,6,141,0]),([w61,w8,w2,w10],[9,6,14,53,4,11,13,19,17,312]),([w61,w8,w2,w10,w40],[2,3,4,11,17,19,15,9,114,166,0]),([w8,w162,w2,w10,w0],[2,3,53,15,6,4,12,23,154,19,122,143]),([w8,w2,w10,w93,w0],[9,3,11,17,14,19,4,53,154,114]),([w61,w3,w1,w63,w10],[2,3,4,11,9,13,15,16,19,112,117,0]),([w8,w163,w2,w10,w0],[1,2,19,11,9,4,6,12,23,3,122,112]),([w274,w2,w10,w40,w0],[17,3,2,53,12,152,19,9,119,134,112]),([w16,w106,w1,w2,w4],[26,3,9,11,21,1,20,55,114]),([w99,w8,w2,w10,w0],[4,2,11,17,19,3,9,112])]
noncomputable def stop_D4:=(BL stop_G4x0)
set_option maxHeartbeats 0 in theorem stop_C4x0 : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_C4x0)
noncomputable def stop_G5x0:=[([w68,w13,w1,w6,w27,w4],[1,4,3,17,9,23,141,119,16,56,10,352,133]),([w98,w8,w3,w2,w10,w0],[3,31,11,15,6,23,1,14,4,12,21,53,19,113,112,0]),([w267,w3,w1,w2,w0,w4],[4,3,2,9,1,141,101,43,14,118,123,127,143]),([w8,w2,w10,w40,w0,w7],[3,4,17,21,53,14,38,31,12,19,8,2,114,112,116,154]),([w8,w2,w10,w0,w26,w4],[3,4,17,6,42,19,1,2,12,14,11,114,112,116,122]),([w68,w8,w1,w6,w2,w4],[6,9,1,17,3,308,166,75,4,141,309]),([w68,w11,w1,w6,w2,w4],[11,17,4,6,9,23,15,1,19,53,58,5,3,113]),([w16,w49,w8,w1,w2,w4],[26,3,20,21,9,1,114,11,4,17,55,120,0]),([w16,w49,w11,w1,w2,w4],[26,3,4,9,21,19,23,114,11,1,15,117]),([w106,w1,w2,w0,w9,w4],[18,6,1,20,2,14,37,26,114,35,55,21,136,113,0])]
noncomputable def stop_G5x1:=[([w36,w143,w1,w2,w0,w4],[1,2,14,56,13,6,5,4,9,43,112,140,135,127]),([w3,w1,w2,w10,w93,w0],[4,9,3,11,16,49,15,14,53,23,19,150,119,0]),([w270,w1,w6,w27,w0,w4],[2,14,23,1,5,11,21,18,19,4,10,110,115,141,134]),([w99,w3,w1,w2,w0,w4],[1,9,3,2,4,17,19,42,118,43,14,126,120]),([w36,w161,w1,w2,w0,w4],[1,2,4,14,13,56,17,16,43,5,127,112,143,123]),([w36,w164,w1,w2,w0,w4],[1,2,4,14,24,13,5,9,6,43,112,120,127,143]),([w8,w178,w2,w0,w4],[172,3,14,9,10,4,173,178,17]),([w8,w3,w2,w10,w0,w209],[3,15,6,4,13,31,19,11,12,23,21,1,2,154,112])]
noncomputable def stop_G5x2:=[([w128,w8,w3,w2,w10,w0],[3,13,60,6,15,49,38,2,8,12,23,21,19,154,112,0]),([w3,w1,w2,w191,w0,w4],[6,3,2,15,13,35,42,19,4,21,27,14,118,129,126,130]),([w16,w46,w3,w1,w6,w4],[66,1,3,85,9,4,5,23,119,141,10,133]),([w80,w8,w1,w2,w0,w4],[3,5,2,9,1,17,35,315,4,16,314,114,112]),([w80,w11,w1,w2,w0,w4],[3,5,16,15,23,24,13,9,4,14,135,112,1,117]),([w16,w8,w2,w10,w0,w4],[4,3,17,6,11,19,14,114,154,2,116,0]),([w8,w63,w10,w40,w0,w5],[2,38,4,14,53,41,30,36,25,12,113,11,6,112,0])]
noncomputable def stop_G5x3:=[([w280,w3,w1,w2,w0,w4],[6,3,5,1,15,9,20,13,14,21,27,120,118]),([w3,w1,w2,w93,w0,w4],[4,9,3,49,11,16,15,14,150,53,23,19,124,0]),([w3,w1,w63,w10,w0,w66],[4,2,18,3,13,11,15,16,6,19,167,112,125,116,131,0]),([w221,w3,w1,w2,w0,w4],[1,3,16,2,4,5,127,75,53,43,14,19,13,129,118,128,123,130]),([w263,w3,w1,w2,w10,w0],[13,8,3,15,2,6,4,11,9,12,21,112,19,122,126,119,117]),([w269,w3,w1,w2,w0,w4],[6,3,5,4,9,15,14,13,127,21,27,1,19]),([w16,w104,w3,w1,w2,w4],[1,4,42,9,5,16,34,137,3,85]),([w3,w162,w1,w2,w10,w0],[4,24,13,2,49,16,166,3,15,158,112,122,119,0]),([w8,w2,w10,w0,w26],[3,1,154,4,114,19,6,17,10,9,12,11,122,0]),([w3,w1,w2,w351,w0,w4],[6,3,8,5,1,56,13,4,118,62,27,69,14,129,144])]
noncomputable def stop_G5x4:=[([w16,w8,w2,w10,w0],[154,4,3,10,114,1,6,17,19,9,2,122,0]),([w3,w163,w1,w2,w10,w0],[4,3,5,2,11,9,15,6,16,112,1,19,122,126,119,0]),([w8,w2,w10,w40,w0,w66],[3,2,15,17,11,19,38,30,4,18,152,250,0]),([w12,w1,w2,w10,w40,w0],[17,15,3,2,53,6,4,8,119,114,19,21,14,115,112]),([w61,w3,w1,w2,w10],[166,2,9,15,14,11,49,17,19,4,16,23,118,0]),([w8,w2,w10,w0,w66],[24,2,18,13,154,3,17,53,11,247,4,12,1,116,122,208,114,0]),([w99,w3,w1,w2,w10,w0],[9,2,4,11,3,17,19,15,5,1,122,126,118,0]),([w61,w3,w1,w2,w10,w40],[2,4,24,11,3,23,17,288,9,15,134,112,166,0])]
noncomputable def stop_G5x5:=[([w3,w1,w2,w10,w191,w0],[6,17,3,15,2,11,19,4,13,35,126,122,120]),([w69,w8,w2,w10,w0,w9],[3,2,24,11,4,17,6,25,1,154]),([w8,w1,w2,w77,w0,w4],[3,53,13,16,9,1,14,35,4,17,20,114,112,144]),([w11,w1,w2,w77,w0,w4],[3,5,53,16,9,15,4,14,13,135,112,141]),([w69,w8,w2,w10,w0],[17,19,11,4,2,3,34,250,1,154,18,122,116,114]),([w38,w39,w3,w2,w0,w4],[15,3,21,5,9,14,13,120,127,27,19,121,117]),([w3,w1,w20,w2,w77,w4],[1,9,5,4,11,3,16,117,62,69,163,128]),([w215,w3,w1,w2,w10,w0],[3,2,15,6,5,8,4,9,13,12,21,1,19,14,122,112,126,119])]
noncomputable def stop_D5:=(BN (BN (BL stop_G5x0) (BN (BL stop_G5x1) (BL stop_G5x2))) (BN (BL stop_G5x3) (BN (BL stop_G5x4) (BL stop_G5x5))))
set_option maxHeartbeats 0 in theorem stop_C5x0 : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x1 : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x2 : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x3 : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x4 : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C5x5 : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_C5x0) (LN (LL stop_B stop_W stop_I4 stop_C5x1) (LL stop_B stop_W stop_I4 stop_C5x2))) (LN (LL stop_B stop_W stop_I4 stop_C5x3) (LN (LL stop_B stop_W stop_I4 stop_C5x4) (LL stop_B stop_W stop_I4 stop_C5x5))))
noncomputable def stop_G6x0:=[([w11,w1,w185,w2,w0,w9,w4],[2,16,15,3,141,4,27,19,114,10,14,136,143,127,125,112,222,135]),([w13,w1,w6,w27,w0,w79,w4],[4,11,1,5,30,3,17,23,7,16,141,10,18,353,115,0]),([w16,w18,w8,w2,w0,w4],[172,183,4,5,45,9,252,2,1,17,20,114]),([w8,w1,w6,w2,w0,w79,w4],[2,1,18,17,11,6,152,209,4,75,12,3,310,143,0]),([w11,w1,w6,w2,w0,w79,w4],[2,17,4,18,11,23,3,5,122,1,62,15,19,53,58,121,116,222,0]),([w3,w1,w2,w189,w0,w9,w4],[1,22,3,11,2,5,4,17,16,6,43,13,134,113,118,136,143,120]),([w3,w1,w6,w2,w348,w0,w4],[6,17,1,57,2,23,5,3,4,123,10,58,141,171,120,127,128,130]),([w3,w1,w2,w91,w0,w4],[6,17,1,56,14,8,5,49,35,4,2,11,153,28,129,130,128,144,126]),([w16,w49,w3,w1,w2,w4],[117,4,16,1,3,42,163,9,11,20,114,2,112,137,0]),([w12,w3,w1,w318,w2,w0,w4],[4,35,3,2,139,7,6,19,27,14,185,137,112,114])]
noncomputable def stop_G6x1:=[([w98,w3,w1,w2,w10,w0],[121,6,8,24,4,14,9,15,10,5,11,131,31,115,150,0]),([w3,w1,w6,w2,w91,w0,w4],[6,17,1,2,11,23,5,3,4,56,49,58,130,128,120]),([w16,w8,w1,w20,w2,w4],[178,34,17,10,3,1,9,148,20,114,40,6,26,106,11,120,112,0]),([w16,w11,w1,w20,w2,w4],[114,6,112,4,34,23,3,5,26,15,19,40,1,17,11,122,120,0]),([w102,w3,w300,w1,w2,w0,w4],[3,22,17,4,5,18,125,32,143,2,134]),([w68,w3,w1,w6,w2,w4],[117,4,9,11,17,1,3,163,23,258,127,166,112,0]),([w8,w1,w6,w2,w0,w26,w4],[2,1,17,6,9,3,5,161,35,201,4,75,12,11,114,112,0]),([w49,w8,w1,w2,w0,w9,w4],[3,2,6,20,1,18,26,37,114,4,12,17,35,55,14,21,136,120,0]),([w11,w1,w6,w2,w0,w26,w4],[16,4,6,3,23,5,9,13,14,112,1,114,15,19,10,58,11,135,122,117,0]),([w49,w11,w1,w2,w0,w9,w4],[26,3,2,18,15,21,19,37,23,114,1,4,14,136,120,117,0]),([w38,w13,w3,w1,w2,w0,w4],[4,5,11,1,10,8,6,24,9,15,112,113,21,3,74,127,121,117])]
noncomputable def stop_G6x2:=[([w8,w2,w15,w0,w65,w9,w4],[37,3,1,4,11,17,19,73,6,2,116,15,12,21,44,208]),([w46,w3,w1,w10,w0,w5],[121,132,6,133,2,33,30,119,112,113,120,130]),([w8,w2,w10,w0,w9,w4],[116,2,6,11,3,4,17,1,208,24,14,210,12,112,177,0]),([w3,w1,w2,w353,w0,w7,w4],[6,17,1,3,5,60,14,13,20,35,116,120,2,134]),([w3,w1,w2,w10,w0,w26,w4],[4,3,9,8,17,23,19,42,119,114,2,6,15,14,11,116,112,122,0]),([w12,w3,w17,w182,w2,w0,w4],[3,8,55,10,35,2,6,38,12,19,9,114,1,15,4,14,112,144,113]),([w16,w32,w3,w1,w6,w2,w4],[1,2,16,11,66,4,3,5,23,117,8,35,163,10,141,112,0]),([w3,w1,w110,w2,w0,w4],[6,17,35,4,24,8,13,10,14,2,20,28,40,42,129,118,130,126,127,128]),([w97,w53,w3,w1,w2,w4],[121,127,4,66,2,1,16,117,8,9,43,131,114,119,166]),([w33,w3,w1,w2,w27,w0,w4],[4,3,2,5,1,141,153,30,123,127])]
noncomputable def stop_G6x3:=[([w8,w2,w10,w40,w0,w5],[113,2,38,4,6,41,53,30,3,11,301,25,19,12,14,112,154,302,170,0]),([w3,w1,w2,w10,w40,w0,w7],[4,3,31,7,17,10,15,8,14,114,19,2,131,214,112,150,0]),([w12,w3,w1,w2,w350,w0,w4],[3,22,2,1,42,5,35,6,4,9,135,111,27,13,112,171,114]),([w16,w8,w17,w2,w0,w4],[172,173,4,19,10,1,178,17,2,3,114,0]),([w16,w3,w1,w20,w6,w2,w4],[1,17,42,9,23,5,117,4,3,40,10,127,119,163,0]),([w8,w3,w2,w10,w0,w7],[114,14,19,4,21,23,1,38,31,83,112,12,15,6,116,122,154,136,0]),([w3,w1,w2,w10,w0,w48],[114,14,15,6,2,133,121,33,41,36,8,112,117,120]),([w3,w1,w2,w10,w0,w379],[114,14,15,6,8,133,121,9,11,4,3,125,120,112]),([w12,w1,w6,w2,w27,w0,w4],[17,1,2,23,57,21,5,3,135,4,19,53,117,58,115,127,114]),([w157,w3,w1,w2,w0,w7,w4],[6,3,35,4,5,216,114,27,19,2,116,121,120])]
noncomputable def stop_G6x4:=[([w3,w1,w316,w2,w0,w4],[121,127,112,5,4,20,21,9,1,138,129,119]),([w29,w62,w3,w1,w0,w7,w4],[6,4,3,8,29,1,26,42,9,15,117,119,19,127,146]),([w33,w8,w1,w6,w2,w0,w4],[2,18,1,17,11,167,305,4,75,3,112,306]),([w33,w11,w1,w6,w2,w0,w4],[2,17,4,11,18,23,3,5,62,15,34,58,122,116,141,112]),([w145,w3,w1,w6,w2,w0,w4],[6,23,40,3,5,1,9,13,127,117,21,27,4,10,58,112,114,122,135,141]),([w80,w3,w1,w6,w2,w0,w4],[9,1,8,17,11,4,117,23,2,3,123,235]),([w12,w3,w1,w2,w10,w0,w7],[4,3,13,65,8,6,15,31,120,150,12,2,121,151,115,112,117]),([w12,w3,w1,w2,w10,w0,w4],[3,2,15,6,23,42,19,114,119,9,116,12,112,27,4,14,122,0])]
noncomputable def stop_G6x5:=[([w81,w3,w1,w6,w2,w0,w4],[4,2,18,125,3,23,141,127,5,10,135,112,114]),([w68,w3,w1,w6,w2,w27,w4],[11,1,4,17,3,5,163,23,19,117,58,127,166,134,260,0]),([w219,w3,w1,w6,w2,w0,w4],[1,6,17,23,5,3,13,14,9,171,133,4,19,10,58,112,120,122,135,130]),([w36,w83,w1,w2,w0,w4],[152,2,4,158,1,32,6,17,5,112,18,15,127,134,140,119]),([w255,w3,w1,w6,w2,w0,w4],[1,2,6,3,13,23,125,5,135,21,4,10,122,120,171,127,133,112,114]),([w146,w3,w1,w2,w0,w7,w4],[6,3,1,10,13,229,4,120,21,2,146]),([w8,w3,w2,w10,w0,w208],[247,3,2,11,19,4,23,21,49,38,154,116,12,6,170,119,112,122,0]),([w33,w32,w3,w1,w2,w0,w4],[1,3,22,5,4,35,32,16,125,120,143,113,0]),([w3,w1,w178,w2,w0,w4],[180,117,16,3,4,48,10,9,14,15,0]),([w3,w1,w2,w10,w0,w209],[121,150,4,6,24,3,13,131,31,15,11,2,112,115,117,120,0]),([w12,w281,w3,w1,w2,w0,w4],[1,2,13,23,6,7,3,5,8,9,19,10,21,27,4,14,34,114,118,171,135,137])]
noncomputable def stop_G6x6:=[([w229,w3,w1,w2,w0,w4],[121,141,41,125,16,12,60,135]),([w46,w3,w1,w6,w0,w9,w4],[3,1,2,4,22,5,153,113,127,133,117,120,0]),([w16,w3,w1,w2,w10,w0,w4],[4,9,3,23,11,17,19,16,14,150,2,114,15,119,116,0]),([w11,w1,w58,w6,w0,w9,w4],[2,14,6,5,113,11,132,141,3,27,116,112]),([w69,w3,w1,w2,w0,w4],[167,2,141,4,3,18,17,15,16,14,5,32,118,124]),([w143,w3,w1,w6,w2,w0,w4],[1,2,11,6,23,3,117,4,135,21,49,122,112,171,127,0]),([w12,w3,w1,w6,w190,w0,w4],[2,23,13,6,1,5,8,22,21,16,120,27,4,19,10,122,113,127,112])]
noncomputable def stop_G6x7:=[([w50,w3,w1,w42,w2,w0,w7],[6,5,60,1,40,16,8,20,112,3,9,15,14,56,2,116,134,122,119]),([w8,w17,w2,w0,w26,w4],[161,3,173,1,4,201,17,6,2,12,19,11,114]),([w244,w3,w1,w2,w0,w4],[117,3,9,4,50,2,17,1,24,5,10,161,119,120,128]),([w16,w8,w1,w6,w2,w0,w4],[16,1,6,17,3,5,14,172,2,4,114,35,112,13,178,113,0]),([w16,w11,w1,w6,w2,w0,w4],[6,16,4,23,3,5,9,14,13,112,2,114,15,10,58,141,116,117,0]),([w33,w3,w1,w20,w2,w0,w4],[1,17,34,16,23,5,125,4,3,11,2,127,122,124])]
noncomputable def stop_G6x8:=[([w153,w2,w0,w9,w4],[113,112,1,6,4,2,11,3,116]),([w128,w3,w1,w2,w10,w0],[121,49,6,14,4,24,16,13,2,15,158,166,8,9,112,115,119,0]),([w12,w3,w1,w110,w2,w0,w4],[4,35,3,22,2,10,13,8,17,114,118,144]),([w3,w161,w1,w6,w2,w0,w4],[1,66,23,16,3,117,158,49,127,112,133,143,0]),([w3,w164,w1,w6,w2,w0,w4],[1,23,9,5,3,153,16,117,127,6,4,19,10,58,120,0]),([w18,w8,w2,w0,w26,w4],[161,183,5,4,1,9,10,2,45,40,12,17,11,114,122]),([w36,w12,w1,w6,w2,w0,w4],[1,57,2,17,4,6,3,23,5,9,21,135,34,58,112,117,115,127,141]),([w12,w144,w3,w1,w2,w0,w4],[4,35,20,2,5,22,8,10,13,9,114,118,128]),([w152,w3,w2,w15,w0,w5,w4],[29,6,2,1,3,175,116,114,7,30,119,128,112,170]),([w12,w62,w3,w1,w6,w0,w4],[1,2,22,13,6,3,7,23,5,8,9,38,120,21,4,27,10,117,128,112])]
noncomputable def stop_G6x9:=[([w8,w2,w10,w0,w24,w5],[114,154,3,4,1,24,25,10,38,317,9,12,31,244,0]),([w33,w11,w1,w2,w0,w9,w4],[3,2,44,143,16,15,18,4,141,14,135]),([w285,w3,w1,w2,w0,w5,w4],[6,2,35,3,29,137,114,30,19,216,27,127,135,144]),([w3,w1,w2,w364,w0,w7,w4],[6,15,3,40,29,23,42,19,131,9,26,4,2,120,112,114]),([w81,w8,w1,w2,w0,w4],[178,5,24,44,17,1,2,18,73,6,3,11,114,20,116,120,112]),([w81,w11,w1,w2,w0,w4],[114,112,10,4,44,23,15,3,19,143,135,116,120,118]),([w33,w8,w1,w2,w0,w4],[141,3,2,48,22,18,1,17,5,35,16,28,307,116,114,4,122,112,222]),([w33,w11,w1,w2,w0,w4],[3,2,44,48,22,18,4,11,16,28,15,141,116,121,24,5,112]),([w80,w3,w1,w2,w0,w4],[117,4,9,1,11,17,2,5,3,332,13,153,28,126,235,0]),([w155,w3,w1,w15,w0,w5,w4],[6,2,5,45,14,33,7,10,36,22,20,140,69,8,51,13,119,131,137]),([w12,w3,w1,w2,w91,w0,w4],[1,3,22,2,5,8,35,13,12,4,17,27,123,118,114]),([w3,w1,w63,w10,w40,w0,w5],[4,2,7,14,25,10,30,113,36,17,11,119,116,112,0])]
noncomputable def stop_G6x10:=[([w50,w3,w1,w2,w0,w43],[191,24,5,1,6,2,119,33,20,30,45,134,144]),([w33,w35,w3,w1,w2,w0],[141,4,2,3,22,48,18,98,5,28,1,11,125,115,16,135,134]),([w12,w146,w3,w1,w2,w0,w4],[1,3,22,2,10,13,8,4,35,229,114,128,118]),([w260,w3,w1,w2,w10,w0],[152,2,4,3,11,24,6,150,49,212,112,12,15,133,236]),([w38,w3,w14,w1,w2,w0,w4],[9,5,11,15,20,1,16,8,6,131,116,27,117,121,113]),([w38,w3,w1,w2,w27,w0,w4],[1,3,8,5,15,131,115,112,74,62,53,117,14,19,13]),([w3,w1,w2,w78,w0,w7,w4],[17,6,3,35,5,8,7,116,1,14,134,89,118,120]),([w104,w3,w1,w2,w0,w9,w4],[1,2,4,5,19,16,18,34,54,127,3,101,43,13,133,112,143,123,0])]
noncomputable def stop_G6x11:=[([w16,w8,w2,w15,w0,w4],[114,14,175,4,19,6,1,10,17,5,9,2,15,20,122,116,183,0]),([w3,w72,w1,w6,w0,w7,w4],[12,15,24,5,1,8,116,9,121,112,117,10,119,133,122]),([w3,w1,w2,w78,w0,w30,w4],[17,6,3,1,5,2,7,116,69,89,14,134,8,113,118]),([w8,w3,w2,w10,w0,w200,w5],[3,38,4,6,39,154,32,11,114,12,19,2,83,112,116,0]),([w273,w3,w1,w2,w0,w4],[112,116,5,6,49,2,11,1,21,4,148]),([w84,w3,w1,w2,w30,w4],[112,5,56,134,1,3,11,2,6,45,4,49,12,21,75,122]),([w8,w2,w10,w0,w9],[3,1,2,210,18,6,11,244,154,4,17,24,12,114,177,112,208,0]),([w3,w1,w2,w10,w0,w26],[114,10,150,4,16,5,3,15,19,9,17,6,23,122,119,11,0])]
noncomputable def stop_G6x12:=[([w53,w33,w3,w1,w2,w0,w4],[18,1,5,3,15,125,16,32,4,124,127,123]),([w3,w1,w2,w78,w0,w386,w4],[17,6,3,23,5,1,2,11,116,89,49,122]),([w8,w2,w10,w0,w24,w5,w4],[3,38,4,1,2,6,25,19,29,114,12,18,14,36,112,11,31,51,116,0]),([w38,w34,w3,w1,w2,w0,w4],[5,15,6,14,1,19,9,13,127,131,24,117,27,113,121,0]),([w53,w83,w3,w1,w2,w0,w4],[1,3,32,6,7,15,125,5,9,21,4,127,135,120,0]),([w251,w12,w3,w1,w2,w0,w4],[1,13,2,40,4,7,6,21,34,5,137,3,9,27,43,135]),([w36,w38,w3,w1,w2,w0,w4],[1,24,15,14,5,17,13,131,117,143,120,0]),([w39,w3,w6,w2,w0,w7,w4],[23,21,1,83,5,3,9,8,116,119,10,112,121,253,122,0]),([w8,w2,w15,w0,w26,w4],[114,175,4,5,1,3,6,19,17,10,9,15,12,20,11,122,316,116,0])]
noncomputable def stop_G6x13:=[([w3,w1,w2,w340,w0,w7,w4],[1,12,3,17,60,13,40,7,8,5,35,56,19,2,133,118,134,116]),([w33,w3,w1,w325,w2,w0,w4],[4,35,17,5,3,18,125,32,143,2,134]),([w3,w1,w2,w10,w40,w0,w66],[4,24,2,11,3,23,212,30,17,18,15,167,112,236,152,119,134,0]),([w3,w1,w110,w2,w0,w7,w4],[6,17,3,15,13,10,4,14,35,19,8,118,120,2]),([w50,w1,w2,w64,w0,w5],[191,24,1,5,12,28,119,2,20,7,3,45,18,144]),([w16,w8,w1,w2,w25,w4],[242,3,172,16,21,114,10,6,42,9,1,5,112]),([w16,w11,w1,w2,w25,w4],[246,3,114,4,21,10,15,5,112,6,42,141,120]),([w3,w1,w2,w10,w0,w66],[152,2,4,3,150,18,17,23,19,11,6,15,167,122,119,133,0]),([w144,w3,w1,w2,w0,w7,w4],[6,5,20,4,35,22,9,10,13,40,136,120,2])]
noncomputable def stop_G6x14:=[([w23,w8,w2,w0,w26,w4],[161,3,204,5,1,4,6,23,114,10,9,12,17,34,11,122]),([w149,w3,w1,w6,w2,w0,w4],[12,31,35,4,3,116,123,114,21,8,10,14,113,112,117,120,127,0]),([w16,w46,w3,w1,w2,w4],[168,10,5,9,42,1,4,16,112,11,22,163,119,0]),([w69,w3,w1,w2,w10,w0,w9],[2,4,11,3,24,18,17,15,5,25,226,150,167,123,0]),([w12,w271,w3,w1,w2,w0,w4],[4,3,22,2,42,1,29,6,26,135,9,5,43]),([w8,w3,w2,w10,w0,w7,w4],[3,4,6,23,31,38,116,1,14,12,112,8,114,0]),([w69,w3,w1,w2,w10,w0],[167,2,17,23,11,19,18,4,3,150,5,16,15,133,0])]
noncomputable def stop_G6x15:=[([w84,w1,w2,w27,w5,w4],[112,5,3,63,1,12,2,62,4,7,53,16,323,30,45,47,29,144,205]),([w106,w3,w1,w2,w0,w5,w4],[6,1,3,2,7,114,29,20,30,26,37,59,35,55,14,36,144,119,130,0]),([w38,w8,w3,w1,w2,w0,w4],[20,31,5,14,6,1,35,13,10,114,12,4,59,21,8,120,112,117,134,0]),([w38,w11,w3,w1,w2,w0,w4],[3,31,5,6,15,24,4,14,13,121,112,113,1,8,27,23,117]),([w16,w3,w1,w2,w10,w0],[114,14,10,15,150,16,4,19,9,2,17,23,119,117,133,0]),([w3,w1,w6,w2,w336,w0,w4],[4,17,9,125,1,3,5,16,23,13,123,10,114]),([w98,w3,w1,w2,w10,w0,w7],[9,4,14,19,6,15,5,8,57,131,53,1,150,158]),([w62,w3,w1,w6,w0,w7,w4],[3,6,23,1,5,22,9,13,117,120,27,4,10,146,127,112])]
noncomputable def stop_G6x16:=[([w13,w3,w1,w6,w0,w124,w4],[4,3,6,23,5,9,56,13,117,21,127,27,24,49,112]),([w38,w13,w3,w1,w6,w0,w4],[4,11,14,9,5,8,6,23,24,117,21,74,27,10,115,113,112,127,134]),([w3,w1,w2,w77,w0,w4],[117,4,16,1,3,9,66,5,10,20,50,141,13,112,144,126,163,0]),([w36,w3,w1,w2,w0,w124,w4],[1,56,15,3,13,8,17,5,121,117,14,129,127,171,0]),([w97,w36,w3,w1,w2,w0,w4],[1,14,56,13,2,4,17,121,140,8,112,43,5,143,0]),([w29,w12,w62,w3,w1,w0,w4],[4,8,6,1,29,26,3,42,2,119,19,5,9,38,117,21,43,128]),([w133,w11,w1,w2,w0,w9,w4],[3,2,26,16,15,141,18,4,135,14,143]),([w13,w1,w6,w27,w0,w7,w4],[4,14,23,6,5,74,9,3,13,17,127,21,10,27,112,143])]
noncomputable def stop_G6x17:=[([w16,w3,w107,w1,w2,w4],[141,4,3,2,9,1,20,11,163,112,115,114,137,117,0]),([w3,w1,w6,w2,w77,w0,w4],[1,9,11,17,23,117,163,16,49,3]),([w12,w157,w3,w1,w2,w0,w4],[4,35,22,3,8,13,5,2,6,12,27,114,216,118]),([w96,w8,w1,w2,w0,w4],[172,3,10,2,16,1,6,114,143,18,11,35,5,117,122,112]),([w96,w11,w1,w2,w0,w4],[114,112,4,3,6,19,23,15,5,10,143,122,120,118]),([w3,w1,w2,w356,w0,w7,w4],[6,5,1,3,15,40,131,9,8,19,13,116,27,2,120,121,119]),([w12,w3,w1,w2,w10,w0],[145,13,4,2,3,65,114,6,15,112,9,12,57,119,150,0]),([w3,w1,w2,w91,w0,w7,w4],[6,17,3,1,34,5,15,14,121,4,120,2,118,116]),([w16,w23,w8,w2,w0,w4],[114,204,20,4,3,6,1,17,5,34,116,2,23,10,9,122,252,173]),([w13,w3,w1,w6,w0,w201,w4],[4,6,5,24,9,127,39,13,112,117,27,133,121,125,113,122])]
noncomputable def stop_D6:=(BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7))) (BN (BL stop_G6x8) (BL stop_G6x9)))) (BN (BN (BN (BL stop_G6x10) (BL stop_G6x11)) (BL stop_G6x12)) (BN (BN (BL stop_G6x13) (BL stop_G6x14)) (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BL stop_G6x17)))))
set_option maxHeartbeats 0 in theorem stop_C6x0 : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x1 : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x2 : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x3 : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x4 : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x5 : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x6 : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x7 : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x8 : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x9 : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x10 : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x11 : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x12 : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x13 : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x14 : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x15 : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x16 : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C6x17 : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x0) (LL stop_B stop_W stop_I5 stop_C6x1)) (LN (LL stop_B stop_W stop_I5 stop_C6x2) (LL stop_B stop_W stop_I5 stop_C6x3))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x4) (LL stop_B stop_W stop_I5 stop_C6x5)) (LN (LL stop_B stop_W stop_I5 stop_C6x6) (LL stop_B stop_W stop_I5 stop_C6x7))) (LN (LL stop_B stop_W stop_I5 stop_C6x8) (LL stop_B stop_W stop_I5 stop_C6x9)))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_C6x10) (LL stop_B stop_W stop_I5 stop_C6x11)) (LL stop_B stop_W stop_I5 stop_C6x12)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x13) (LL stop_B stop_W stop_I5 stop_C6x14)) (LN (LN (LL stop_B stop_W stop_I5 stop_C6x15) (LL stop_B stop_W stop_I5 stop_C6x16)) (LL stop_B stop_W stop_I5 stop_C6x17)))))
noncomputable def stop_G7x0:=[([w23,w8,w2,w0,w24,w5,w4],[161,36,114,100,4,6,47,9,2,5,61,1,10,12,18,25,38,34,11,31,13,112,122,0]),([w13,w3,w1,w6,w2,w0,w7,w4],[4,6,5,23,127,9,13,149,112,117,121,3,27,114,141,0]),([w16,w32,w3,w1,w2,w4],[112,35,22,13,2,4,10,3,85,168,16,11,8,79,117,115,231,0]),([w16,w18,w3,w1,w2,w0,w4],[168,165,16,5,4,20,194,45,9,2,1,17,46,23,114,160,0]),([w3,w1,w185,w2,w0,w9,w4],[125,143,4,3,66,18,28,1,22,48,5,16,113,10,13,140,192,127,123,0]),([w154,w3,w1,w2,w0,w7,w4],[131,112,1,5,9,10,24,6,120,22,121,136,115,127]),([w158,w3,w1,w6,w2,w0,w7,w4],[1,23,5,3,6,117,13,120,14,121,15,21,10,112,188,114,141]),([w3,w1,w54,w6,w0,w5,w4],[121,132,2,6,20,127,11,113,115,18,27,90,8,119,128]),([w3,w1,w2,w337,w0,w4],[113,118,10,1,4,16,5,9,54,141,3,17,125,123,124]),([w3,w1,w2,w331,w0,w9,w4],[141,113,2,4,3,125,18,44,6,1,107,123,116,192]),([w3,w1,w6,w2,w0,w79,w4],[125,1,18,2,23,17,11,155,3,186,152,130,127,112,192,128,134,0])]
noncomputable def stop_G7x1:=[([w8,w1,w2,w0,w26,w4],[148,5,3,20,1,201,16,142,28,6,17,161,9,12,10,11,112,114,122,0]),([w8,w1,w20,w2,w0,w9,w4],[114,220,148,17,18,20,34,3,1,6,12,2,26,112,120,113,116,0]),([w11,w1,w2,w0,w26,w4],[112,5,20,4,16,10,6,3,9,161,28,15,23,201,1,126,11,142,117,122,0]),([w11,w1,w2,w0,w122,w4],[113,112,6,11,3,4,5,115,16,9,2,129,140]),([w11,w1,w20,w2,w0,w9,w4],[114,132,112,34,4,6,3,19,113,1,15,2,26,116,0]),([w32,w3,w1,w6,w2,w0,w9,w4],[1,7,3,2,16,115,4,113,112,117,155,120,157,125,0]),([w53,w3,w1,w2,w0,w30,w4],[131,125,9,15,3,6,11,1,56,123,121,120,112,152,146,114,0]),([w13,w160,w1,w2,w0,w5,w4],[113,112,4,119,21,127,33,25,8,133,115,117,132]),([w29,w3,w1,w2,w0,w48,w4],[145,125,4,26,1,3,42,2,121,5,130,133,120]),([w268,w3,w1,w2,w0,w5,w4],[121,132,32,26,2,16,1,3,36,67,44,133,118,138,124,113]),([w18,w3,w1,w6,w0,w30,w4],[186,121,17,2,23,12,11,3,125,137,81,116,49,127,135]),([w3,w1,w309,w2,w0,w5,w4],[132,117,12,29,14,133,2,119,8,51,122,125,124,126])]
noncomputable def stop_G7x2:=[([w3,w72,w1,w2,w0,w7,w4],[114,112,1,10,4,6,5,151,9,116,119,124,0]),([w3,w168,w1,w2,w0,w7,w4],[121,112,116,9,23,6,134,114,119,122,124]),([w101,w11,w2,w0,w9,w4],[113,112,2,5,4,45,3,23,16,1,11,73,15,116]),([w29,w46,w3,w1,w0,w5,w4],[121,132,26,29,37,76,133,30,1,33,19,127,119,112,113,130]),([w82,w1,w2,w0,w9,w4],[112,113,6,2,15,5,18,4,11,16,3,132,115,129]),([w167,w1,w2,w0,w9,w4],[112,113,1,2,5,4,7,18,11,3,115,132]),([w73,w1,w2,w0,w9,w4],[112,113,1,2,5,4,7,18,50,16,3,115,138]),([w169,w1,w2,w0,w9,w4],[116,112,113,3,26,18,2,16,4,23,11,129,123]),([w138,w3,w1,w2,w0,w7,w4],[139,131,3,1,31,15,22,116,6,9,136]),([w18,w3,w1,w6,w0,w7,w4],[139,121,20,9,23,22,5,3,12,116,117,1,19,131,8,133]),([w73,w1,w2,w0,w385,w4],[112,113,1,2,5,4,7,50,18,16,3,19,138,115]),([w134,w3,w1,w2,w0,w7,w4],[145,131,1,9,5,31,15,13,6,24,65,136,10,112,120]),([w245,w3,w1,w2,w0,w7,w4],[185,131,116,3,6,117,120,24]),([w3,w1,w2,w330,w0,w7,w4],[121,117,4,26,1,24,120,3,13,146,112,114]),([w3,w1,w327,w2,w0,w5,w4],[114,117,6,4,1,10,112,127,8,128,125,124])]
noncomputable def stop_G7x3:=[([w8,w1,w6,w2,w0,w9,w4],[116,2,6,113,11,17,16,3,5,44,148,4,12,14,141,220,114,157,0]),([w3,w1,w111,w2,w0,w7,w4],[139,112,1,5,4,91,10,6,16,8,113,119,127]),([w3,w1,w184,w2,w0,w7,w4],[145,112,19,134,17,23,6,15,8,42,120,116,126,115]),([w11,w1,w6,w2,w0,w9,w4],[116,113,2,6,11,3,16,5,44,112,1,18,4,14,132,114,0]),([w3,w1,w6,w2,w0,w26,w4],[117,1,9,23,8,17,3,5,57,145,2,119,139,4,6,153,28,11,114,188,135,128,130,0]),([w3,w1,w6,w2,w0,w122,w4],[115,117,4,16,30,11,113,1,25,125,9,123]),([w49,w3,w1,w2,w0,w9,w4],[125,1,16,4,30,29,3,155,37,18,114,20,28,54,112,140,120,137,0]),([w3,w1,w20,w6,w2,w0,w9,w4],[1,17,2,18,4,125,5,113,127,51,13,132,120,155,133,119,0]),([w132,w3,w1,w6,w0,w9,w4],[141,2,4,125,18,113,17,44,11,5,3,21,132,115,119]),([w18,w12,w3,w1,w2,w0,w4],[169,139,6,10,13,20,12,22,2,45,165,120,1,4,46,112,114,0]),([w29,w12,w3,w1,w2,w0,w7,w4],[4,35,8,6,3,10,34,117,26,120,5,21,2,146,121,115,0]),([w231,w3,w1,w2,w0,w7,w4],[121,117,4,26,29,1,24,3,42,8,120,131,112,114,158]),([w155,w3,w1,w2,w0,w5,w4],[112,119,5,4,54,10,6,33,22,28,127,128,126,144,138,0])]
noncomputable def stop_G7x4:=[([w147,w3,w1,w2,w0,w7,w4],[139,121,26,31,14,1,15,3,9,21,40,141,119,137,114]),([w3,w55,w2,w0,w9,w4],[112,113,1,2,5,4,7,11,18,16,6,3,115]),([w3,w55,w2,w25,w0,w5,w4],[121,112,68,9,5,119,2,117,18,8,114,116,135,113,115,197]),([w16,w3,w1,w20,w2,w4],[1,9,10,118,4,17,168,20,160,3,11,2,5,40,42,112,23,34,114,180,117,0]),([w141,w3,w1,w2,w0,w7,w4],[131,1,9,48,15,5,6,19,31,40,142,68,121,27,28,127,112,120,140,116]),([w3,w1,w180,w2,w0,w7,w4],[145,121,26,19,1,42,4,9,48,10,14,15,112,116,120,114,131]),([w3,w1,w89,w6,w0,w5,w4],[121,113,117,20,6,5,1,125,3,8,51,13,115,119,127]),([w3,w1,w6,w2,w0,w381,w4],[115,125,4,2,18,11,25,1,113,119,192]),([w3,w1,w305,w2,w0,w7,w4],[121,117,26,4,19,120,1,48,131,114,112,158])]
noncomputable def stop_G7x5:=[([w8,w3,w1,w42,w2,w0,w7,w4],[5,31,20,1,6,112,3,34,120,114,12,21,8,10,2,148,136,117,122,0]),([w21,w3,w1,w42,w2,w0,w7,w4],[5,3,1,12,112,20,16,10,120,9,121,6,2,139,122,0]),([w3,w1,w2,w92,w0,w7],[6,17,1,149,5,15,139,3,28,142,22,114,112,134,189,151]),([w12,w3,w1,w2,w15,w0,w7,w4],[13,8,4,3,65,6,5,159,12,120,121,27,52,1,23,20,2,151,140,117,0]),([w258,w3,w1,w2,w0,w4],[112,132,2,13,4,7,116,12,3,118,138,140])]
noncomputable def stop_G7x6:=[([w13,w1,w2,w27,w0,w5,w4],[113,112,4,54,7,127,25,6,33,115,8,137,123,132]),([w16,w3,w14,w1,w2,w0,w4],[168,194,9,16,5,20,156,1,15,2,17,4,52,119,114]),([w3,w1,w2,w15,w0,w65,w9,w4],[2,18,4,3,11,5,17,23,19,115,37,135,1,143,125,44,112,116,119,137,155,0]),([w16,w3,w17,w1,w2,w0,w4],[180,117,16,3,4,10,48,17,19,2,9,50,231,168,0]),([w3,w14,w1,w6,w0,w7,w4],[139,121,6,20,5,16,22,1,3,15,117,116,9,97,10,8,131]),([w32,w3,w1,w2,w10,w0,w5],[121,132,32,6,2,16,15,3,67,133,150,7,177,112,113,0]),([w3,w1,w2,w10,w0,w9,w4],[115,2,3,113,11,155,17,24,4,112,16,14,116,133,132,120,143,0]),([w3,w1,w2,w345,w0,w9,w4],[113,165,1,5,16,2,10,18,115,4,143,136]),([w3,w1,w6,w2,w0,w202,w4],[121,113,2,125,1,11,3,41,115,112,127,0]),([w12,w151,w3,w1,w2,w0,w4],[139,112,5,3,35,145,2,7,6,12,120,126,148])]
noncomputable def stop_G7x7:=[([w3,w14,w1,w6,w0,w30,w4],[186,121,17,2,1,11,3,127,125,84,49,116,119,135,137]),([w3,w1,w2,w10,w40,w0,w5],[113,2,7,4,24,10,30,25,283,14,11,123,15,134,17,132,112,150,199,0]),([w19,w3,w71,w1,w2,w0,w5,w4],[54,26,1,3,115,119,162,122,8,121,123,127,112,137,117]),([w8,w3,w2,w10,w0,w5],[113,2,300,41,3,38,6,1,39,11,4,112,14,8,114,126,122,116,170,0]),([w12,w3,w14,w1,w2,w0,w4],[169,139,2,6,5,20,22,13,1,15,156,27,4,52,112,142,114]),([w3,w1,w2,w10,w0,w7],[6,17,4,3,147,149,8,114,23,150,57,31,19,112,134,120,15,14,2,177,0]),([w12,w3,w17,w1,w2,w0,w4],[139,3,2,4,22,10,6,48,145,117,19,120,12,43,55,112,126,142,114,0])]
noncomputable def stop_G7x8:=[([w53,w3,w1,w2,w27,w0,w5,w4],[1,3,7,5,15,11,25,131,14,117,112,123,74,17,19,57,13,115,245,121,125]),([w275,w1,w2,w0,w7,w4],[120,14,13,142,10,147,4,1,8,7,6,20,117,40,11,42,121,242,146,113,115]),([w148,w3,w1,w2,w0,w7,w4],[151,5,12,1,7,8,15,9,13,3,142,26,14,42,29,4,46,19,2,118,120,233,174,328,164]),([w50,w3,w1,w2,w0,w7,w4],[116,12,3,134,1,31,9,14,15,142,4,21,40,119,122]),([w277,w3,w1,w2,w0,w5,w4],[113,112,5,22,1,2,10,7,3,47,16,6,4,8,37,29,123,130]),([w13,w1,w2,w64,w0,w5,w4],[114,112,10,4,119,113,127,18,8,120,133,122]),([w19,w3,w1,w2,w0,w65,w9,w4],[2,18,11,1,3,5,15,17,48,115,19,37,143,125,4,44,119,112,116,113,137]),([w57,w1,w2,w64,w0,w5,w4],[131,112,19,61,5,113,25,114,26,8,2,116,124,125]),([w3,w14,w6,w117,w0,w5,w4],[121,115,2,25,41,127,11,113,16,84,8,137,116]),([w103,w3,w17,w1,w2,w0,w7,w4],[6,3,17,8,117,131,116,9,19,14,5,120,121])]
noncomputable def stop_G7x9:=[([w29,w3,w1,w113,w0,w5,w4],[113,117,12,29,1,119,37,6,134,8,125,112,114,127,122]),([w3,w1,w6,w2,w27,w0,w79,w4],[1,2,23,5,3,11,17,155,30,19,58,127,152,125,115,215,137,134,0]),([w38,w3,w1,w6,w2,w0,w7,w4],[6,1,17,15,3,5,13,117,23,9,121,10,120,127]),([w13,w3,w1,w2,w0,w43,w4],[114,112,1,10,119,4,6,2,9,18,8,127,120,133,128]),([w13,w3,w1,w2,w0,w52,w4],[114,112,1,10,119,4,6,2,5,9,18,24,8,120,133]),([w28,w3,w1,w2,w0,w52,w4],[114,112,1,137,2,42,5,15,16,21,7,133,119,120,117,123]),([w28,w71,w1,w2,w0,w5,w4],[131,112,53,15,115,2,29,7,32,22,8,117,119,137,123,113]),([w101,w3,w17,w2,w0,w9,w4],[141,2,3,125,18,4,113,115,1,15,135,112,136]),([w33,w3,w1,w6,w2,w0,w4],[155,11,23,17,3,2,1,223,4,18,125,255,16,167,134,157,0]),([w57,w3,w1,w2,w0,w43,w4],[121,112,119,23,19,6,125,131,8,120,140,143,114,130]),([w3,w292,w1,w2,w0,w5,w4],[112,113,1,2,119,5,133,6,8,124,125]),([w12,w3,w1,w182,w2,w0,w4],[169,112,2,35,20,3,10,45,6,139,13,12,185,114,0])]
noncomputable def stop_G7x10:=[([w13,w1,w2,w0,w120,w5,w4],[114,112,1,10,115,4,63,5,8,2,18,119,120,133,127]),([w3,w1,w6,w2,w186,w0,w5,w4],[1,25,30,11,4,125,121,3,115,117,113]),([w104,w3,w1,w2,w0,w5,w4],[131,127,33,7,30,1,345,6,4,137,123,2,43,38,135,0]),([w102,w3,w1,w2,w0,w9,w4],[125,132,3,2,143,4,10,18,136,115]),([w35,w3,w1,w6,w2,w0,w7],[153,1,121,5,9,23,13,10,131,6,58,3,2,117,142]),([w12,w3,w1,w6,w2,w0,w4],[1,2,57,6,3,5,23,117,13,145,35,119,4,21,12,112,28,114,139,27,58,135,153,122,134,142,0]),([w3,w1,w42,w6,w2,w0,w7,w4],[6,17,60,1,117,5,13,146,23,120,127,121]),([w22,w50,w3,w1,w2,w0,w5],[191,119,21,4,47,5,122,9,2,18,8,123,116,134]),([w39,w3,w2,w25,w0,w5,w4],[116,112,3,119,22,7,2,117,115,18,8,133,135]),([w3,w1,w2,w10,w0,w208],[6,279,2,11,24,14,49,150,4,123,152,15,134,13,18,119,137,112,177,113,158,122,0])]
noncomputable def stop_G7x11:=[([w3,w1,w317,w2,w0,w4],[120,9,14,13,147,10,139,1,2,4,21,26,112,40,121,128,119]),([w13,w3,w1,w2,w0,w30,w4],[112,119,5,4,54,6,28,49,12,56,18,81,127,137,135,116,129,349,125,123,128]),([w3,w17,w1,w6,w2,w0,w7],[145,121,17,6,5,48,10,13,15,3,117,55,8,149,131,158,119]),([w62,w3,w1,w2,w0,w7,w4],[112,1,5,4,21,10,9,120,22,65,26,136,185,134,117,127,0]),([w3,w165,w1,w2,w0,w7,w4],[121,112,1,9,19,131,26,8,42,2,120,115]),([w18,w3,w1,w2,w0,w26,w4],[145,5,165,16,139,9,28,45,4,1,10,6,46,11,114,0]),([w3,w1,w328,w2,w0,w5,w4],[114,117,4,1,9,29,2,113,3,7,42,37,125,124,123]),([w3,w1,w58,w6,w0,w9,w4],[141,4,2,125,18,3,23,17,5,132,11,113,13,127,119,0]),([w83,w3,w1,w6,w2,w0,w4],[127,11,23,21,5,3,1,2,125,152,4,12,153,186,146,27,58,135,212,122,134,112,0]),([w3,w159,w1,w2,w0,w7,w4],[121,112,1,19,131,6,117,120,158])]
noncomputable def stop_G7x12:=[([w8,w17,w2,w0,w9,w4],[116,3,220,1,2,6,17,4,73,11,173,24,12,5,10,55,251,0]),([w13,w3,w1,w2,w0,w94,w7,w4],[1,24,6,112,5,4,9,10,120,35,22,114,21,141,117]),([w39,w3,w2,w0,w9,w4],[112,113,1,2,4,7,115,3,11,136]),([w3,w1,w179,w2,w0,w9,w4],[115,125,3,113,18,2,29,4,17,19,123,1,50,116]),([w3,w1,w306,w2,w0,w9,w4],[141,113,2,4,3,125,18,115,116,123]),([w102,w3,w1,w2,w0,w4],[132,2,115,3,1,7,18,4,10,125,32,143,16,43,136,118,0]),([w33,w3,w1,w6,w2,w0,w9,w4],[2,4,11,1,18,17,125,5,44,23,141,34,3,127]),([w3,w172,w1,w2,w0,w7,w4],[139,131,1,9,40,34,15,20,22,5,12,116,114])]
noncomputable def stop_G7x13:=[([w13,w3,w1,w6,w0,w121,w5,w4],[4,7,6,5,39,33,22,11,41,117,134,119,27,34,57,13,112,137,127,125,114,115,0]),([w53,w13,w3,w1,w6,w0,w5,w4],[7,4,14,9,5,11,24,6,39,119,125,74,18,27,38,56,57,13,115,133,134,113,112,127,0]),([w29,w13,w3,w1,w0,w7,w4],[139,1,15,24,9,26,3,149,34,10,112,117,19,5,4,141]),([w3,w1,w2,w116,w0,w7,w4],[121,112,1,5,9,19,21,23,4,133,120,2,116,119]),([w3,w1,w2,w186,w0,w5,w4],[115,125,4,3,9,30,66,7,1,25,5,113,117]),([w3,w1,w6,w2,w27,w0,w9,w4],[1,2,4,11,3,115,113,119,30,153,127,125,0]),([w16,w3,w1,w6,w2,w0,w4],[117,16,4,3,50,1,5,17,23,180,9,135,194,2,153,13,114,157,119,130,160,163,0]),([w166,w1,w2,w0,w9,w4],[112,113,2,26,1,4,11,18,3,19,123,125,0]),([w36,w3,w1,w2,w0,w121,w5,w4],[1,22,7,3,15,5,11,25,121,117,123,17,57,13,112,131,143,115,0])]
noncomputable def stop_G7x14:=[([w16,w8,w1,w2,w0,w4],[148,3,10,20,16,1,172,5,179,6,17,50,178,2,9,126,112,0]),([w11,w176,w2,w0,w9,w4],[132,112,16,1,4,6,3,116,2,44,11,118,126]),([w16,w11,w1,w2,w0,w4],[112,20,4,10,16,5,9,3,172,6,15,50,23,178,2,1,113,148,117,0]),([w19,w46,w3,w1,w0,w5,w4],[121,132,127,21,2,36,113,116,18,27,8,51,13,133,114])]
noncomputable def stop_G7x15:=[([w18,w8,w2,w0,w9,w4],[116,210,5,2,18,6,35,11,183,1,4,3,38,12,17,20,22,224,0]),([w3,w14,w1,w2,w0,w26,w4],[145,156,16,5,1,9,139,34,15,20,6,17,4,102,52,11,114,113,119]),([w3,w17,w1,w2,w0,w26,w4],[139,117,9,3,4,2,145,17,19,6,82,119,11,114,126,0]),([w3,w1,w2,w188,w0,w7,w4],[139,131,3,23,31,6,22,9,116,121,136]),([w19,w12,w3,w1,w2,w0,w7,w4],[10,13,8,6,3,1,65,162,21,114,120,4,20,12,46,2,151]),([w23,w12,w3,w1,w2,w0,w7,w4],[20,6,4,13,117,5,3,22,114,26,120,10,12,2,116]),([w83,w3,w1,w2,w0,w4],[112,49,1,20,2,5,6,4,152,3,21,115,125,12,37,118,158,126,138,124])]
noncomputable def stop_G7x16:=[([w8,w2,w15,w0,w24,w5,w4],[114,175,3,1,4,5,24,25,7,10,9,15,12,20,2,6,47,31,29,243,318,0]),([w8,w3,w2,w15,w0,w7,w4],[114,14,6,13,7,4,23,1,237,31,5,116,12,3,15,8,27,175,0]),([w44,w8,w3,w2,w15,w0,w5,w4],[29,26,3,1,39,2,175,19,7,4,114,6,12,15,30,116,112,170,0]),([w3,w1,w2,w15,w0,w48,w4],[114,6,7,2,10,14,33,13,4,121,36,133,8,52,1,69,60,20,125,120,0]),([w3,w1,w311,w2,w0,w4],[113,118,3,16,7,5,1,4,44,141,17,28,18,120,130]),([w3,w1,w2,w15,w0,w52,w4],[114,137,42,6,7,33,5,23,2,4,3,13,27,52,36,117,133,119,116,120,123]),([w3,w71,w1,w2,w15,w0,w5,w4],[2,10,26,3,135,115,159,114,8,136,137,112,119,117,123,0]),([w19,w3,w1,w2,w0,w30,w4],[152,2,121,21,11,127,116,18,27,46,1,125,119,137,123,144])]
noncomputable def stop_G7x17:=[([w23,w8,w3,w2,w0,w7,w4],[114,14,116,6,4,31,38,15,3,40,5,34,23,12,21,122,136,117,204,0]),([w3,w1,w2,w10,w0,w24,w5],[114,150,4,3,132,9,25,2,7,15,334,31,115,113,133,0]),([w19,w3,w1,w2,w0,w48,w4],[121,21,10,13,2,33,14,1,40,41,36,114,133,20,46,112,120,127,139]),([w23,w3,w1,w2,w0,w48,w4],[121,125,26,20,131,114,13,116,10,124]),([w33,w3,w1,w2,w0,w9,w4],[125,143,4,2,3,44,18,1,22,48,11,16,25,28,113,138,140,123,0]),([w19,w3,w1,w2,w0,w43,w4],[114,127,40,21,10,119,9,122,20,18,46,43,1,51,133,115]),([w19,w3,w1,w2,w0,w52,w4],[114,119,21,33,1,14,41,13,2,36,42,5,117,120,27,46,19,133,116,123]),([w3,w1,w2,w343,w0,w5,w4],[131,113,28,9,11,1,14,60,5,33,36,44,112,27,138,144,130]),([w23,w3,w1,w2,w0,w43,w4],[121,125,26,20,37,119,114,116,10,134])]
noncomputable def stop_G7x18:=[([w145,w3,w1,w2,w0,w4],[120,9,15,13,139,10,3,21,31,7,1,4,145,26,118,28,40,126,0]),([w46,w3,w1,w15,w0,w5,w4],[121,132,6,44,7,2,133,33,22,30,5,20,36,27,113,136,127,112,0]),([w286,w3,w1,w2,w0,w5,w4],[121,132,5,6,44,2,16,7,35,30,133,27,3,36,118,124,138]),([w33,w3,w1,w2,w0,w4],[223,18,4,2,167,3,1,22,17,44,125,16,143,226,124,43,5,138,118,0]),([w227,w3,w1,w2,w0,w5,w4],[121,113,117,6,11,28,15,21,125,20,13,5,144]),([w239,w3,w1,w2,w0,w7,w4],[185,21,10,1,65,120,4,14,5,15,6,112,116,114,134])]
noncomputable def stop_G7x19:=[([w81,w3,w1,w2,w0,w4],[118,4,1,17,44,180,18,20,2,3,141,11,114,112,123,130,28,143,0]),([w257,w3,w1,w2,w0,w4],[112,132,1,7,4,3,116,118,140,120,138,130]),([w256,w3,w1,w2,w0,w4],[112,113,1,7,4,5,6,3,118,21,120,130,125]),([w259,w3,w1,w2,w0,w4],[112,1,5,7,20,6,4,145,3,21,118,120,125,12,126,138,130,127,114]),([w261,w3,w1,w2,w0,w4],[112,1,5,7,20,6,4,10,139,21,118,114,158,120,12,128,126,138,117]),([w3,w1,w2,w359,w0,w5,w4],[114,132,44,6,33,3,2,7,4,5,1,26,30,29,36,19,37,118,138,113,130,123]),([w246,w3,w1,w2,w0,w4],[132,118,16,3,115,10,1,14,2,4,136,143,126,123]),([w3,w14,w1,w42,w2,w0,w7,w4],[16,5,6,34,40,1,15,20,127,112,120,9,27,3,97,22,56,133,136,147]),([w3,w17,w1,w42,w2,w0,w7,w4],[17,6,8,3,15,29,117,131,19,42,120,5,4,2,136,121,0])]
noncomputable def stop_G7x20:=[([w50,w3,w1,w2,w0,w7],[6,5,1,20,191,8,45,9,116,14,151,142,4,28,134,112,15,319,0]),([w8,w1,w2,w27,w0,w5,w4],[209,112,53,3,1,30,25,113,2,12,148,123,0]),([w149,w3,w1,w2,w0,w4],[120,35,13,14,4,10,116,12,7,28,114,21,31,112,40,128,118,151,0]),([w3,w1,w2,w341,w0,w5,w4],[121,132,2,1,39,3,30,115,33,12,36,53,118,138,113,123]),([w53,w3,w1,w6,w2,w0,w9,w4],[1,18,23,5,3,17,11,125,32,16,133,4,10,119,57,13,127,115,113,114,0]),([w103,w3,w17,w1,w2,w0,w4],[139,131,17,3,50,14,6,9,19,8,117,5,55,121,136]),([w3,w1,w54,w2,w0,w7,w4],[145,5,6,1,31,16,13,15,20,68,26,121,42,112,9,127,120,115,133,147,116]),([w3,w1,w183,w2,w0,w7,w4],[139,121,17,14,4,31,1,3,6,15,40,141,119,137,114]),([w3,w1,w58,w6,w2,w0,w9,w4],[4,54,16,11,5,125,127,113,141,13,112,132,155,119]),([w3,w14,w1,w6,w2,w0,w7,w4],[16,57,15,5,6,8,131,17,116,1,117,127,121,133,113,147,156,0]),([w3,w177,w1,w6,w2,w0,w7,w4],[9,8,14,5,6,1,3,17,117,116,121,4,10,185,120])]
noncomputable def stop_G7x21:=[([w235,w3,w1,w2,w0,w5,w4],[113,112,5,1,133,20,12,2,14,29,18,8,132,121,130]),([w265,w3,w1,w2,w0,w5,w4],[131,115,2,12,20,5,113,6,33,72,28,27,46,118,138,140,133,124]),([w3,w1,w2,w78,w0,w5,w4],[113,116,2,7,25,6,3,11,5,1,17,14,118,8,32,13,124,122,0]),([w8,w3,w1,w2,w0,w94,w7,w4],[3,22,31,1,6,10,112,116,12,120,8,5,117,114,148,134]),([w272,w39,w3,w2,w0,w5,w4],[112,116,3,5,9,122,28,22,34,140,6,18,120]),([w241,w3,w1,w2,w0,w5,w4],[114,117,4,3,132,1,2,7,9,31,115,125,124,126]),([w3,w1,w6,w2,w64,w0,w5,w4],[1,2,25,131,5,113,4,127,112,17,19,125,8,51,13,132,120,119,115])]
noncomputable def stop_G7x22:=[([w84,w3,w1,w6,w2,w5,w4],[134,122,2,12,5,205,4,11,3,30,16,60,36,44,43,1,27,19,120,112,227,0]),([w18,w8,w3,w2,w0,w7,w4],[116,6,5,20,1,4,237,253,23,31,183,7,112,12,46,114,0]),([w3,w1,w2,w352,w0,w5,w4],[114,122,88,6,44,20,2,7,36,5,1,30,29,37,113,118,138,130,123]),([w8,w1,w2,w64,w0,w5,w4],[114,112,1,3,10,113,25,20,12,8,2,7,29,124,119,200,148,136,0]),([w8,w3,w1,w2,w0,w196,w5,w4],[3,2,22,10,1,6,112,30,26,116,117,12,134,76,148,126]),([w3,w1,w6,w2,w78,w0,w5,w4],[1,25,2,7,6,11,113,116,17,3,8,13,5,122,125,0]),([w18,w21,w3,w2,w0,w7,w4],[145,10,13,20,9,22,1,23,4,12,139,112,136,15,121]),([w3,w1,w2,w338,w0,w5,w4],[121,132,5,2,1,39,3,33,10,44,12,36,30,118,138,114,124]),([w3,w72,w1,w6,w0,w5,w4],[115,127,7,12,122,2,113,112,9,18,8,116,119,114,128,0]),([w34,w3,w1,w6,w2,w0,w7,w4],[23,57,6,5,8,131,9,3,127,117,27,109,139,113,112,115,133,121,142,0]),([w18,w3,w1,w2,w0,w48,w4],[139,131,33,5,2,10,6,20,22,60,4,112,1,120,46,69,114]),([w3,w1,w2,w358,w0,w5,w4],[121,159,26,1,19,77,137,37,114,4,30,275,112,128]),([w18,w3,w1,w2,w0,w52,w4],[139,133,33,5,28,4,23,7,12,2,20,22,46,112,120,116,114,119,137]),([w12,w3,w1,w6,w2,w0,w7,w4],[1,3,5,23,12,117,13,35,120,121,21,4,10,2,146,115,112,142,0])]
noncomputable def stop_G7x23:=[([w46,w3,w1,w6,w0,w5,w4],[121,127,39,22,2,5,1,33,117,41,113,112,27,8,51,13,125,128,153,124,0]),([w3,w1,w2,w10,w0,w200,w5],[121,150,4,19,6,32,131,66,114,15,57,112,280,123,117,0]),([w238,w3,w1,w2,w0,w5,w4],[131,113,2,1,6,5,41,119,127,18,27,8,51,13,137,123]),([w3,w1,w2,w360,w0,w5,w4],[121,132,34,6,86,19,2,33,30,119,112,27,131,43,138,126]),([w12,w62,w3,w1,w2,w0,w4],[112,13,1,10,8,4,65,6,45,29,21,145,22,2,120,9,12,26,114,117,0]),([w223,w3,w1,w2,w0,w7,w4],[139,3,120,9,151,5,28,7,60,116,112])]
noncomputable def stop_G7x24:=[([w8,w1,w6,w2,w0,w24,w5,w4],[7,1,2,25,6,33,3,5,161,35,200,4,12,114,38,112,11,31,13,134,0]),([w8,w3,w17,w2,w0,w7,w4],[116,3,6,1,4,31,38,14,298,15,10,151,112,173,12,19,117,114,0]),([w21,w3,w17,w2,w0,w7,w4],[145,121,17,19,10,4,15,55,1,12,14,136,23,112,114]),([w11,w1,w6,w2,w0,w24,w5,w4],[7,25,2,6,113,115,9,1,112,31,121,132,114,161,0]),([w3,w109,w1,w2,w0,w7,w4],[112,116,3,17,5,6,1,34,133,8,40,7,120,136,121]),([w39,w3,w2,w0,w7,w4],[112,1,5,3,6,4,116,9,151,28,45,21,19,0]),([w131,w3,w1,w6,w2,w0,w5,w4],[1,25,2,125,9,4,5,134,39,117,76,31,51,13,114])]
noncomputable def stop_G7x25:=[([w8,w1,w6,w2,w27,w0,w5,w4],[7,11,1,30,25,113,6,209,3,4,12,134,17,13,5,170,112,0]),([w11,w1,w6,w2,w27,w0,w5,w4],[11,7,113,30,115,132,1,135,209,112,127,137,0]),([w3,w1,w2,w116,w0,w9,w4],[115,112,1,2,11,113,4,119,6,3,348]),([w3,w1,w2,w10,w0,w9],[113,2,7,4,5,18,11,3,150,17,24,16,6,15,132,114,112,177,155,0]),([w3,w1,w2,w354,w0,w5,w4],[121,132,5,6,2,44,33,119,30,131,27,118,113,124,138,123]),([w3,w1,w6,w2,w27,w0,w7,w4],[1,23,8,7,57,17,5,3,121,4,19,10,117,58,115,114,112,146,137,127,0]),([w3,w1,w2,w117,w0,w30,w4],[152,2,121,6,23,5,3,11,33,116,21,27,84,123,122,127,125]),([w153,w3,w2,w0,w5,w4],[112,116,3,122,2,38,140,8,129,124,138,123,136,0])]
noncomputable def stop_G7x26:=[([w3,w1,w2,w342,w0,w5,w4],[114,115,12,10,20,28,113,2,44,33,72,1,4,118,138,124]),([w3,w1,w2,w349,w0,w4],[120,13,6,1,4,2,3,151,20,28,114,26,112,12,21,40,131,42,118,129,126,144,128,130]),([w3,w1,w2,w10,w0,w24,w5,w4],[4,3,7,9,2,115,114,25,121,112,18,113,31,132,120,116,0]),([w16,w3,w1,w2,w15,w0,w4],[168,159,16,4,3,7,5,23,17,114,2,52,1,20,19,115,117,179,112,160,0]),([w3,w14,w1,w2,w0,w30,w4],[152,2,116,16,9,127,7,52,119,1,8,137,135,156]),([w3,w298,w1,w2,w0,w7,w4],[169,120,9,15,13,21,4,68,1,31,26,29,121,42,116,127]),([w39,w3,w6,w2,w0,w5,w4],[115,127,39,7,9,11,122,2,134,112,6,18,116,8,119,125,340,0]),([w19,w3,w1,w2,w0,w26,w4],[145,5,162,9,1,2,17,114,4,20,15,3,6,46,11,139,119,112,142]),([w23,w3,w1,w2,w0,w26,w4],[139,3,117,16,2,4,114,5,34,9,10,6,11,119,122,112,142,0]),([w131,w3,w1,w2,w0,w5,w4],[114,125,4,9,1,3,2,5,76,131,62,31,51,117,129,124,128])]
noncomputable def stop_G7x27:=[([w16,w19,w3,w1,w2,w0,w4],[180,162,16,5,3,1,10,114,2,4,20,50,15,17,46,19,119,115,112,179]),([w16,w23,w3,w1,w2,w0,w4],[168,117,16,3,4,13,20,11,2,9,10,116,119,112,114,179,0]),([w262,w3,w1,w2,w0,w4],[120,14,9,15,139,5,10,21,37,1,28,131,112,20,40,114,117,119,123]),([w12,w3,w1,w2,w15,w0,w4],[145,2,5,6,4,7,13,3,114,12,65,26,9,52,1,69,20,42,115,228,159,120,0]),([w3,w295,w1,w6,w2,w0,w5,w4],[1,2,9,153,5,3,131,33,39,117,19,58,31,114,125,133,127,120]),([w12,w3,w159,w1,w2,w0,w4],[112,1,3,4,8,13,6,19,7,48,139,21,2,120,117,12,135,137,114,145,0])]
noncomputable def stop_G7x28:=[([w39,w3,w20,w2,w0,w5,w4],[112,119,113,5,39,2,34,18,8,7,122,121,124,127,136]),([w39,w3,w1,w2,w0,w7,w4],[112,116,3,12,5,151,9,28,120,113]),([w3,w14,w1,w2,w0,w48,w4],[139,6,5,20,1,34,22,16,2,41,40,133,112,33,27,120,52,127,114]),([w3,w17,w1,w2,w0,w48,w4],[139,131,88,3,125,6,2,19,4,120,114]),([w150,w3,w1,w2,w0,w7,w4],[121,112,1,9,116,21,3,136,70,8,124,117,142,119,122]),([w3,w14,w1,w2,w0,w43,w4],[145,119,16,34,5,1,9,15,127,112,20,27,120,103,114,133,126]),([w3,w14,w1,w2,w0,w52,w4],[139,119,16,1,41,20,9,22,5,2,10,117,120,52,114,116,133,123]),([w3,w17,w1,w2,w0,w383,w4],[139,131,25,3,125,6,19,8,120,136,114,121]),([w3,w17,w1,w2,w0,w43,w4],[145,125,6,19,17,37,119,121,120,131,130,114]),([w38,w3,w1,w2,w0,w4],[120,9,15,14,5,10,31,131,11,1,24,20,117,6,121,28,112,129,144,130,128,0]),([w29,w12,w3,w1,w2,w0,w4],[145,4,35,2,10,29,6,34,3,42,26,117,5,21,99,120,135,188,0]),([w151,w3,w1,w2,w0,w7,w4],[112,116,3,12,5,151,120,148])]
noncomputable def stop_G7x29:=[([w8,w2,w15,w0,w9,w4],[210,2,5,6,18,243,11,175,1,24,4,17,116,3,15,12,27,297,114,0]),([w3,w1,w2,w15,w0,w26,w4],[145,159,16,5,4,3,7,17,2,114,6,52,1,20,19,11,117,142,112,116,0]),([w103,w3,w1,w2,w0,w4],[120,9,14,15,139,10,5,1,31,131,6,112,4,24,145,116,28,42,119,124,126]),([w3,w171,w1,w2,w0,w7,w4],[139,121,6,22,34,3,146,9,35,136,31,1,112,116,124])]
noncomputable def stop_G7x30:=[([w12,w3,w1,w2,w190,w0,w4],[145,112,1,2,22,4,5,13,16,284,6,21,113,119,137,0]),([w3,w1,w315,w2,w0,w5,w4],[121,132,32,6,2,16,19,36,67,115,118,27,126,43,138,131]),([w16,w3,w1,w2,w25,w4],[117,4,3,16,1,194,10,5,9,2,50,112,42,114,137,160,0]),([w23,w35,w3,w1,w2,w0,w7],[114,131,20,8,10,9,6,5,15,14,42,4,117,70,24,142,115,116]),([w29,w3,w14,w1,w0,w7,w4],[139,121,26,20,1,15,22,16,8,3,117,19,5,9,116,133]),([w19,w12,w3,w1,w2,w0,w4],[145,5,2,114,6,13,3,65,1,21,26,4,20,9,12,46,43,42,119,115,162]),([w23,w12,w3,w1,w2,w0,w4],[139,3,2,114,6,22,26,5,4,34,117,10,12,21,43,70,40,119,122]),([w50,w3,w1,w20,w2,w0,w5],[119,122,5,12,33,4,2,30,7,191,321,112,116,43,38,134,123,240,0]),([w3,w108,w1,w2,w0,w7,w4],[114,116,16,28,10,7,6,22,20,13,17,133,40]),([w16,w29,w3,w1,w2,w0,w4],[168,117,16,4,1,29,3,10,34,2,5,9,112,179,160])]
noncomputable def stop_G7x31:=[([w8,w1,w2,w0,w65,w9,w4],[219,116,3,2,16,1,6,5,11,37,143,18,12,55,34,112,0]),([w11,w1,w2,w0,w65,w9,w4],[213,116,3,2,16,4,6,18,11,21,37,15,5,34,135,143,113,112,0]),([w140,w3,w1,w2,w0,w7,w4],[114,116,12,28,10,7,20,22,9,13,1,21,40,122]),([w139,w3,w1,w2,w0,w7,w4],[121,116,9,28,14,114,3,6,136,131,40,119]),([w19,w3,w1,w42,w2,w0,w7,w4],[21,10,34,9,15,151,127,16,1,20,121,3,46,14,133]),([w23,w3,w1,w42,w2,w0,w7,w4],[26,16,3,117,4,5,13,20,131,120,10,2,116,121]),([w18,w8,w2,w0,w24,w5,w4],[161,183,5,4,1,9,10,2,100,6,7,12,25,11,31,114,122,0]),([w3,w1,w2,w363,w0,w9,w4],[141,113,2,4,3,44,159,18,143,6,17,1,28,138])]
noncomputable def stop_G7x32:=[([w3,w1,w6,w2,w0,w204,w4],[116,18,225,1,17,2,11,23,205,41,122,8,134,249]),([w23,w8,w2,w0,w9,w4],[116,3,113,2,6,4,17,11,204,5,23,12,24,136,311,0]),([w3,w1,w2,w362,w0,w5,w4],[121,115,2,122,116,1,6,112,18,43,7,8,126,134]),([w8,w3,w2,w10,w0,w5,w4],[116,113,2,39,38,6,41,170,14,1,29,112,8,134,126,122,114,0]),([w12,w3,w14,w1,w2,w0,w7,w4],[5,31,169,6,13,1,20,22,15,9,136,27,4,52,2,112,142,156,114,120]),([w3,w14,w1,w2,w0,w94,w7,w4],[16,40,15,22,116,121,6,17,35,117,131,13,120,119]),([w3,w1,w2,w10,w0,w7,w4],[121,17,4,6,31,14,214,15,3,114,131,112,8,120,158,0]),([w3,w1,w2,w334,w0,w5,w4],[121,115,117,6,2,122,50,125,8,126,114]),([w136,w3,w1,w2,w0,w123,w4],[121,125,140,14,50,122,123,136,112,120]),([w12,w3,w17,w1,w2,w0,w7,w4],[3,22,8,6,4,10,48,117,19,120,121,12,2,114,136,112,142,0])]
noncomputable def stop_G7x33:=[([w8,w1,w58,w2,w0,w9,w4],[141,113,2,148,5,16,10,18,1,12,17,24,22,54,112,136]),([w11,w1,w58,w2,w0,w9,w4],[113,112,2,5,15,10,6,4,54,11,16,18,141,26,116,0]),([w3,w55,w20,w2,w0,w5,w4],[121,112,34,127,39,2,113,18,8,114,119,122,197]),([w35,w3,w1,w6,w2,w0,w9],[153,115,2,1,11,113,155,3,6,125,119,0]),([w3,w1,w2,w187,w0,w9,w4],[125,113,2,1,4,11,18,29,17,119,3,120]),([w18,w12,w3,w1,w2,w0,w7,w4],[10,31,6,20,4,22,5,165,12,120,1,116,8,46,2,114,147,131,0]),([w70,w3,w1,w2,w0,w30,w4],[186,121,6,2,5,11,49,3,33,135,137,116]),([w296,w1,w2,w0,w7,w4],[112,1,5,20,6,147,10,120,4,3,117,2,146,121,246])]
noncomputable def stop_G7x34:=[([w3,w1,w6,w2,w197,w5,w4],[225,122,9,1,62,11,7,69,205,238,119,43,6,8,326]),([w8,w3,w1,w2,w0,w30,w4],[152,112,3,2,116,1,6,12,21,49,8,125,123,148,114,0]),([w8,w3,w1,w6,w2,w0,w7,w4],[31,7,3,5,1,6,116,35,151,12,4,134,117,59,114,112,8,0]),([w21,w3,w1,w2,w0,w30,w4],[152,112,2,90,1,121,12,16,5,49,8,116,123,125,115,0]),([w11,w3,w1,w6,w2,w0,w7,w4],[31,6,15,3,5,116,121,14,23,1,114,117,112,21,8,4,10,113,149,0]),([w3,w1,w6,w2,w0,w206,w4],[131,115,125,6,121,120,8,5,32,113,112,119,127]),([w46,w3,w1,w2,w0,w9,w4],[113,112,5,1,4,2,29,10,22,37,133,155,125,127,119,0]),([w3,w1,w6,w2,w0,w48,w4],[131,125,6,1,3,88,39,2,139,13,5,121,188,120,112,133]),([w218,w3,w1,w2,w10,w0,w5],[114,14,15,9,133,7,123,5,11,150,105,6,53,18,1,49,177,0]),([w3,w1,w6,w2,w0,w207,w4],[121,115,125,6,2,122,23,134,8,112,124,136,119]),([w3,w1,w6,w2,w0,w203,w4],[131,113,8,125,6,1,93,42,120,130,112,119,127]),([w3,w1,w6,w2,w0,w43,w4],[131,125,6,1,17,127,23,51,121,8,5,120,119,112,114,133,130]),([w3,w1,w6,w2,w0,w201,w4],[131,125,6,1,3,25,39,5,13,121,120,146,112,114,115,133,0])]
noncomputable def stop_G7x35:=[([w49,w8,w3,w1,w2,w0,w5,w4],[3,2,7,1,6,20,114,29,30,26,37,12,4,117,59,35,55,14,36,123,144,124,125,0]),([w67,w8,w3,w1,w2,w0,w5,w4],[2,10,7,22,1,6,5,219,21,114,133,12,4,59,30,51,13,127,112,136,123]),([w67,w3,w1,w31,w2,w0,w5,w4],[2,10,47,22,4,16,114,9,7,15,59,6,1,117,8,51,13,112,133,135,116,123]),([w67,w21,w3,w1,w2,w0,w5,w4],[2,10,7,22,1,16,9,114,47,135,127,6,4,64,8,51,13,133,116,112,125]),([w49,w11,w3,w1,w2,w0,w5,w4],[3,2,29,6,15,114,19,135,30,26,61,37,1,4,14,36,117,144,124,0]),([w67,w11,w3,w1,w2,w0,w5,w4],[2,7,5,10,6,4,15,21,47,114,30,213,133,1,64,51,13,127,112,135]),([w13,w3,w1,w6,w0,w30,w4],[127,23,28,351,6,3,2,56,9,7,4,5,215,112,18,81,49,125,119,137,116,141,113,0]),([w3,w1,w2,w92,w0,w7,w4],[139,121,17,14,4,31,1,3,6,149,15,141]),([w28,w3,w1,w6,w0,w30,w4],[131,17,23,2,11,1,3,21,5,215,329,15,90,56,81,28,49,125,141,122,113,127,116]),([w3,w1,w113,w6,w0,w5,w4],[117,119,4,7,6,1,113,2,5,12,39,125,134,8,51,13,112,114,122,132]),([w29,w3,w1,w58,w0,w9,w4],[141,4,113,37,3,125,1,18,2,29,5,6,119,112]),([w3,w1,w329,w2,w0,w9,w4],[141,113,2,4,3,10,125,143,26,18,1,138]),([w105,w1,w6,w2,w0,w5,w4],[115,134,25,14,30,113,11,36,122,125,148,120,132]),([w70,w45,w3,w2,w0,w5,w4],[116,134,22,9,7,28,122,115,93,135,15,18,123,126]),([w36,w3,w1,w2,w0,w30,w4],[152,2,1,3,56,41,11,17,32,123,134,112,14,5,146,127,0])]
noncomputable def stop_G7x36:=[([w3,w1,w6,w2,w0,w205,w4],[115,127,125,6,36,119,12,113,11,8,112,116,134]),([w13,w1,w6,w27,w0,w5,w4],[115,127,33,39,30,14,11,7,4,36,25,74,6,119,1,38,112,137,113,0]),([w3,w55,w2,w0,w7,w4],[112,1,5,20,6,147,16,10,8,4,121,341,9,40,2,119,122]),([w133,w3,w1,w2,w0,w9,w4],[141,2,4,3,125,18,10,1,22,155,29,16,6,28,11,129,116,143,0]),([w36,w3,w1,w6,w2,w0,w7,w4],[1,57,17,3,15,8,139,121,117,34,127,112,114,137,119,0])]
noncomputable def stop_G7x37:=[([w8,w1,w2,w25,w0,w9,w4],[219,114,16,1,10,5,22,18,2,116,12,6,21,112,148,0]),([w8,w1,w2,w0,w120,w5,w4],[161,112,5,3,1,25,114,10,12,8,148,119,124,123]),([w11,w1,w2,w25,w0,w9,w4],[213,114,4,6,116,10,21,5,2,1,120,112,0]),([w3,w55,w6,w2,w0,w5,w4],[121,113,2,127,11,16,3,27,116,8,13,112,125,119,128,115,197]),([w279,w3,w2,w0,w5,w4],[112,116,1,2,122,7,140,18,8,123,126,136]),([w29,w3,w1,w2,w0,w26,w4],[145,117,4,1,16,42,29,9,2,5,3,6,11,123,112,142]),([w3,w107,w1,w2,w0,w9,w4],[125,115,3,4,1,2,155,19,112,54,119,137,120,113,116,124,0]),([w3,w170,w1,w2,w0,w7,w4],[139,131,17,3,1,22,15,6,31,112,23,19,120,34,136]),([w70,w3,w1,w2,w0,w7,w4],[139,121,6,28,22,3,5,9,136,131,40,119,116]),([w3,w297,w1,w2,w0,w7,w4],[139,3,120,9,15,5,146,12,35,31,7,117,136,116])]
noncomputable def stop_G7x38:=[([w8,w3,w1,w2,w0,w43,w4],[114,112,3,1,10,2,20,30,151,12,6,7,120,125,119,148,116,0]),([w8,w3,w1,w6,w2,w0,w30,w4],[2,152,3,11,116,6,1,12,4,125,134,59,21,127,112,170,0]),([w8,w3,w1,w2,w0,w52,w4],[114,112,116,3,10,6,1,12,2,42,7,5,120,133,119,123,117,148,122]),([w152,w3,w1,w2,w0,w5,w4],[112,116,3,32,6,1,22,30,26,54,21,55,34,127,128,114,148,0]),([w8,w3,w1,w112,w2,w0,w5,w4],[2,5,19,1,6,112,30,20,34,21,136,12,127,55,137,148,114,360,117]),([w21,w3,w1,w2,w0,w43,w4],[145,112,20,10,1,2,121,9,6,18,114,120]),([w21,w3,w1,w2,w0,w52,w4],[139,112,10,20,1,2,114,9,18,7,135,116,133,119,120,122]),([w236,w3,w1,w2,w0,w5,w4],[121,112,10,1,26,19,32,2,115,18,7,47,8,128,127,138]),([w21,w71,w1,w2,w0,w5,w4],[121,112,10,20,33,32,1,2,12,6,122,7,47,8,115,137,119,117]),([w21,w3,w1,w112,w2,w0,w5,w4],[2,5,20,1,12,112,16,121,6,9,55,136,8,137,127,135,117,122]),([w11,w3,w1,w6,w2,w0,w30,w4],[2,152,116,6,11,3,4,135,1,21,23,137,127,125,112,0]),([w283,w3,w1,w2,w0,w5,w4],[112,115,1,32,2,10,7,19,119,6,18,8,138]),([w222,w3,w1,w2,w0,w5,w4],[115,112,1,32,2,137,7,16,21,34,8,123,138]),([w225,w3,w1,w2,w0,w5,w4],[131,116,1,28,12,45,115,5,34,2,18,137,112,126]),([w3,w17,w1,w2,w0,w387,w4],[139,131,17,19,117,6,8,50,13,134,136,120,126,119]),([w3,w1,w6,w2,w0,w124,w4],[131,117,6,1,3,17,23,8,11,121,115,49,112,120,127,0])]
noncomputable def stop_G7x39:=[([w8,w17,w2,w0,w24,w5,w4],[173,200,3,25,38,9,19,6,2,1,37,29,12,11,31,114,116,134,0]),([w13,w3,w1,w42,w2,w0,w7,w4],[4,10,34,112,6,24,9,1,60,127,133,120,114]),([w3,w1,w2,w189,w0,w5,w4],[121,22,1,2,5,6,7,11,16,131,171,153,27,43,31,13,118,129,126,144,130,128,0]),([w96,w3,w1,w2,w0,w4],[117,3,4,16,2,1,10,194,5,18,11,112,114,28,128,119,0]),([w57,w3,w1,w42,w2,w0,w7,w4],[23,1,5,6,3,117,131,19,112,120,2,114,0]),([w73,w1,w6,w2,w0,w5,w4],[113,134,39,2,3,5,1,44,41,36,28,112,127,125,120,122,115]),([w13,w3,w1,w6,w0,w7,w4],[139,1,91,23,5,24,3,9,112,6,13,57,117,127,21,4,27,149,0]),([w28,w3,w1,w6,w0,w7,w4],[139,131,17,15,3,1,24,8,21,117,6,19,112,141,133]),([w3,w74,w1,w6,w0,w5,w4],[131,113,2,1,22,127,41,63,18,27,94,8,51,5,13,119,124]),([w97,w3,w1,w6,w2,w0,w4],[131,117,121,6,23,13,16,1,17,5,127,115,8,49,146,119,112,0]),([w38,w3,w1,w6,w2,w0,w4],[131,17,23,8,14,11,9,121,13,1,277,15,31,10,115,117,0])]
noncomputable def stop_D7:=(BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BN (BL stop_G7x2) (BL stop_G7x3)) (BN (BL stop_G7x4) (BL stop_G7x5)))) (BN (BL stop_G7x6) (BN (BL stop_G7x7) (BL stop_G7x8)))) (BN (BN (BN (BL stop_G7x9) (BL stop_G7x10)) (BN (BL stop_G7x11) (BN (BL stop_G7x12) (BL stop_G7x13)))) (BN (BN (BL stop_G7x14) (BN (BL stop_G7x15) (BL stop_G7x16))) (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BL stop_G7x19))))) (BN (BN (BN (BN (BL stop_G7x20) (BL stop_G7x21)) (BN (BN (BL stop_G7x22) (BL stop_G7x23)) (BN (BL stop_G7x24) (BL stop_G7x25)))) (BN (BL stop_G7x26) (BN (BL stop_G7x27) (BN (BL stop_G7x28) (BL stop_G7x29))))) (BN (BN (BL stop_G7x30) (BN (BL stop_G7x31) (BL stop_G7x32))) (BN (BN (BN (BL stop_G7x33) (BL stop_G7x34)) (BN (BL stop_G7x35) (BL stop_G7x36))) (BN (BN (BL stop_G7x37) (BL stop_G7x38)) (BL stop_G7x39))))))
set_option maxHeartbeats 0 in theorem stop_C7x0 : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x1 : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x2 : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x3 : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x4 : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x5 : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x6 : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x7 : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x8 : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x9 : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x10 : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x11 : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x12 : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x13 : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x14 : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x15 : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x16 : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x17 : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x18 : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x19 : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x20 : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x21 : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x22 : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x23 : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x24 : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x25 : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x26 : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x27 : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x28 : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x29 : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x30 : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x31 : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x32 : K true stop_T stop_t 6 stop_D6 stop_G7x32 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x33 : K true stop_T stop_t 6 stop_D6 stop_G7x33 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x34 : K true stop_T stop_t 6 stop_D6 stop_G7x34 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x35 : K true stop_T stop_t 6 stop_D6 stop_G7x35 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x36 : K true stop_T stop_t 6 stop_D6 stop_G7x36 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x37 : K true stop_T stop_t 6 stop_D6 stop_G7x37 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x38 : K true stop_T stop_t 6 stop_D6 stop_G7x38 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C7x39 : K true stop_T stop_t 6 stop_D6 stop_G7x39 = true := rfl
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x0) (LL stop_B stop_W stop_I6 stop_C7x1)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x2) (LL stop_B stop_W stop_I6 stop_C7x3)) (LN (LL stop_B stop_W stop_I6 stop_C7x4) (LL stop_B stop_W stop_I6 stop_C7x5)))) (LN (LL stop_B stop_W stop_I6 stop_C7x6) (LN (LL stop_B stop_W stop_I6 stop_C7x7) (LL stop_B stop_W stop_I6 stop_C7x8)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x9) (LL stop_B stop_W stop_I6 stop_C7x10)) (LN (LL stop_B stop_W stop_I6 stop_C7x11) (LN (LL stop_B stop_W stop_I6 stop_C7x12) (LL stop_B stop_W stop_I6 stop_C7x13)))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x14) (LN (LL stop_B stop_W stop_I6 stop_C7x15) (LL stop_B stop_W stop_I6 stop_C7x16))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x17) (LL stop_B stop_W stop_I6 stop_C7x18)) (LL stop_B stop_W stop_I6 stop_C7x19))))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x20) (LL stop_B stop_W stop_I6 stop_C7x21)) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x22) (LL stop_B stop_W stop_I6 stop_C7x23)) (LN (LL stop_B stop_W stop_I6 stop_C7x24) (LL stop_B stop_W stop_I6 stop_C7x25)))) (LN (LL stop_B stop_W stop_I6 stop_C7x26) (LN (LL stop_B stop_W stop_I6 stop_C7x27) (LN (LL stop_B stop_W stop_I6 stop_C7x28) (LL stop_B stop_W stop_I6 stop_C7x29))))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x30) (LN (LL stop_B stop_W stop_I6 stop_C7x31) (LL stop_B stop_W stop_I6 stop_C7x32))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_C7x33) (LL stop_B stop_W stop_I6 stop_C7x34)) (LN (LL stop_B stop_W stop_I6 stop_C7x35) (LL stop_B stop_W stop_I6 stop_C7x36))) (LN (LN (LL stop_B stop_W stop_I6 stop_C7x37) (LL stop_B stop_W stop_I6 stop_C7x38)) (LL stop_B stop_W stop_I6 stop_C7x39))))))
noncomputable def stop_G8x0:=[([w13,w3,w1,w6,w2,w0,w5,w4],[113,119,4,54,127,11,1,7,115,3,6,9,18,27,8,128,130,123,117,134,157,112,114,181,0]),([w154,w3,w1,w2,w0,w5,w4],[115,207,1,33,5,21,30,10,47,4,11,112,24,7,43,38,124,127,137,118,0]),([w3,w1,w2,w0,w380,w4],[118,4,21,5,36,129,128,1,2,11,140,113,18,53,125,138,123,130]),([w3,w1,w2,w0,w384,w4],[118,12,3,1,5,115,4,21,2,113,7,129,27,19,8,140,125,123])]
noncomputable def stop_G8x1:=[([w8,w1,w2,w0,w9,w4],[3,10,2,1,116,5,16,6,148,11,113,18,129,24,17,73,4,12,20,193,187,0]),([w3,w1,w31,w2,w0,w9,w4],[113,112,22,2,7,11,48,3,140,129,12,29,193]),([w11,w1,w2,w0,w9,w4],[3,5,2,6,113,18,15,24,112,11,4,16,116,17,23,129,138,27,136,126,0]),([w11,w3,w1,w2,w0,w9,w4],[113,112,24,2,7,11,115,18,129,3,140,136]),([w3,w1,w2,w0,w26,w4],[118,1,5,3,16,4,10,2,20,7,142,9,117,112,6,28,40,11,42,128,202,126,130,0]),([w3,w1,w2,w0,w122,w4],[118,1,5,9,3,129,4,10,7,113,30,16,11,117,140,14,130,0]),([w3,w1,w20,w2,w0,w9,w4],[118,1,5,16,160,4,132,20,17,3,18,7,23,34,112,114,2,29,120,125,113,128,0])]
noncomputable def stop_G8x2:=[([w8,w3,w1,w2,w25,w0,w5,w4],[114,116,36,21,1,30,7,10,22,35,54,117,12,59,6,47,5,29,112,124,313,119,129,118,123,122,0]),([w3,w1,w31,w2,w25,w0,w5,w4],[114,115,112,2,10,22,12,4,59,18,1,7,47,8,135,113,116,123,130,206,0]),([w21,w3,w1,w2,w25,w0,w5,w4],[114,115,10,54,20,16,36,30,1,12,7,22,47,112,116,64,25,135,117,113,133,119,124,118,187,0]),([w11,w3,w1,w2,w25,w0,w5,w4],[114,116,10,112,4,115,2,22,5,1,64,8,117,124,135,126,122,0]),([w3,w107,w1,w2,w0,w5,w4],[123,1,26,19,330,124,33,115,41,32,21,2,4,48,36,112,135,14,8,13,137,118,126,128,119,0]),([w3,w75,w1,w2,w0,w9,w4],[132,118,16,32,3,1,17,7,115,14,2,4,11,136,113,0]),([w29,w3,w1,w2,w0,w7,w4],[146,26,1,164,9,15,29,8,3,10,34,117,121,31,28,145,5,124,112,142,147,118,120,0])]
noncomputable def stop_G8x3:=[([w3,w72,w1,w2,w0,w5,w4],[113,2,12,7,1,355,4,5,122,116,33,112,27,8,51,13,114,115,0]),([w3,w168,w1,w2,w0,w5,w4],[116,113,12,3,7,2,61,123,115,9,18,8,112,0]),([w3,w1,w2,w59,w25,w0,w5,w4],[112,137,1,30,5,3,21,68,16,2,115,63,113,10,114,117,133,119,122,124,118,234]),([w45,w3,w1,w2,w0,w9,w4],[113,118,3,22,18,48,1,28,50,4,17,75,115,129,120,135,0]),([w138,w3,w1,w2,w0,w5,w4],[116,113,12,3,7,2,1,123,115,9,18,14,8,144,0]),([w18,w3,w1,w6,w0,w5,w4],[115,45,12,116,2,39,4,14,20,11,3,25,22,5,121,128,1,19,18,56,8,32,199,0]),([w134,w3,w1,w2,w0,w5,w4],[132,2,5,6,1,7,263,4,41,19,32,116,33,123,122,27,78,8,13,112,124,115,0]),([w3,w1,w2,w187,w0,w5,w4],[146,123,1,26,124,33,24,41,113,2,20,7,218,8,122,128,112,118,0])]
noncomputable def stop_G8x4:=[([w3,w1,w111,w2,w0,w5,w4],[113,115,6,2,16,7,5,359,126,9,27,72,22,8,140,128,112,0]),([w3,w1,w184,w2,w0,w5,w4],[115,19,6,132,2,358,25,7,126,123,18,118,8,124,130,112,0]),([w13,w3,w1,w20,w2,w0,w5,w4],[114,127,4,10,119,132,34,6,118,112,1,2,18,8,13,128,113,120,181,0]),([w3,w1,w2,w59,w0,w9,w4],[113,112,1,5,2,7,4,30,11,115,18,21,3,129,0]),([w253,w3,w1,w2,w0,w5,w4],[113,112,2,4,1,5,6,14,115,18,8,129,128,124,138,118,119]),([w46,w3,w1,w2,w0,w5,w4],[124,9,41,331,5,10,113,21,22,7,4,2,1,119,47,112,26,37,29,132,18,8,123,130,0]),([w37,w3,w1,w2,w0,w9,w4],[113,118,1,16,32,15,18,7,3,11,54,17,2,4,29,125,120,0]),([w3,w1,w6,w2,w0,w9,w4],[1,11,2,23,195,18,7,113,3,17,125,115,5,16,44,157,4,155,112,160,132,118,128,0]),([w57,w3,w1,w20,w2,w0,w5,w4],[131,113,61,37,5,19,6,30,112,117,121,18,27,13,120,132,119,118,125,196,123,130,0]),([w135,w3,w1,w2,w0,w5,w4],[132,5,2,6,1,7,124,4,44,116,41,108,33,30,122,27,115,112,123])]
noncomputable def stop_G8x5:=[([w147,w3,w1,w2,w0,w5,w4],[115,3,2,1,41,181,33,26,123,14,137,36,30,119,129,134,0]),([w101,w3,w1,w2,w0,w9,w4],[113,118,3,10,16,20,2,45,1,11,18,12,5,115,129,138,125,0]),([w141,w3,w1,w2,w0,w5,w4],[113,2,7,21,5,1,33,262,4,32,115,26,123,19,68,8,13,124,118,132,0]),([w3,w1,w180,w2,w0,w5,w4],[132,37,123,1,26,29,19,276,33,126,4,14,8,48,10,122,112,124,0]),([w3,w1,w2,w92,w0,w5],[189,33,41,36,2,113,1,115,6,25,7,128,129,118,14,124,8,140,123,130,0]),([w32,w3,w1,w2,w0,w9,w4],[112,35,22,32,2,4,3,7,113,129,115,5,118,140,138,120,0]),([w35,w3,w1,w2,w15,w0,w5,w4],[121,115,2,113,6,7,10,33,3,30,36,116,122,123,119,112]),([w3,w1,w42,w2,w0,w7,w4],[120,34,16,60,1,118,24,3,10,6,146,117,5,20,112,142,147,124,0])]
noncomputable def stop_G8x6:=[([w3,w14,w1,w6,w0,w5,w4],[116,16,115,3,15,2,7,20,1,11,25,14,22,5,121,128,130,36,38,56,8,32,126,0]),([w19,w3,w1,w6,w2,w0,w5,w4],[121,113,11,127,122,25,119,18,8,13,128,116,176,0]),([w29,w3,w1,w2,w0,w24,w5,w4],[113,117,29,4,1,37,9,3,2,7,5,25,31,123,130,129,133,112,125,203,0]),([w19,w32,w3,w1,w2,w0,w5,w4],[114,132,32,6,2,16,7,121,1,67,113,162,3,27,46,13,176,129,112,133,140,0]),([w23,w32,w3,w1,w2,w0,w5,w4],[121,115,26,2,113,22,16,67,125,70,7,116,123,134,140,0])]
noncomputable def stop_G8x7:=[([w19,w3,w1,w20,w2,w0,w5,w4],[121,113,127,122,34,25,20,18,14,119,8,13,128,176,114,0]),([w23,w3,w1,w20,w2,w0,w5,w4],[121,113,37,26,20,44,4,30,125,116,25,5,18,41,70,120,119,118,122,123,0]),([w3,w1,w2,w0,w202,w4],[118,3,12,5,60,129,10,126,7,20,2,11,125,41,16,113,130,0]),([w22,w3,w14,w1,w2,w0,w5,w4],[113,156,10,21,119,47,16,2,20,128,14,8,140,127]),([w22,w3,w17,w1,w2,w0,w5,w4],[131,125,14,25,29,132,2,78,37,8,119,122,123,130,117,134,113,124,0]),([w3,w1,w2,w10,w0,w5],[232,33,41,128,2,126,11,7,24,25,14,6,113,39,112,4,123,8,124,118,0]),([w148,w3,w1,w2,w0,w5,w4],[122,5,12,2,7,1,129,233,41,3,37,33,26,32,327,46,14,8,13,119,126,174,124,118,123,0]),([w50,w3,w1,w2,w0,w5,w4],[116,36,12,7,2,1,41,129,29,14,123,122,9,18,4,8,119,0])]
noncomputable def stop_G8x8:=[([w22,w3,w1,w6,w2,w0,w5,w4],[131,117,6,25,5,119,39,125,1,128,124,8,51,13,113,127,123,130,134,112,122]),([w53,w3,w1,w6,w2,w0,w5,w4],[131,9,15,3,66,7,218,272,121,123,1,25,39,14,11,18,57,115,118,114,133,0]),([w13,w3,w1,w2,w0,w7,w4],[142,4,10,13,22,15,24,12,139,28,112,9,149,114,26,1,119,63,2,118,124,181,147,120,117,0]),([w44,w13,w3,w1,w2,w0,w5,w4],[112,115,1,32,24,2,29,4,119,26,18,34,8,117,123,114,137,124,0]),([w28,w3,w1,w2,w0,w7,w4],[142,15,149,5,1,13,139,16,28,17,7,112,21,24,114,6,71,2,118,124,164,151,189,147,120,131,0]),([w44,w28,w3,w1,w2,w0,w5,w4],[112,115,1,2,32,24,29,137,15,16,21,34,8,117,123,133,119,0]),([w57,w3,w1,w2,w0,w7,w4],[142,23,19,48,5,1,117,6,28,121,40,139,131,9,14,27,2,118,124,112,119,196,147,149,120,0]),([w18,w3,w1,w2,w25,w0,w5,w4],[115,133,12,28,45,5,116,20,22,25,10,18,46,32,119,135,117,124,126,0]),([w3,w74,w1,w2,w0,w5,w4],[113,2,7,21,5,33,1,124,4,44,26,94,30,29,120,156,37,123,130,0]),([w158,w3,w1,w2,w0,w7,w4],[112,1,5,20,120,4,10,6,3,139,118,21,12,145,11,124,202,117,0])]
noncomputable def stop_G8x9:=[([w35,w3,w1,w6,w2,w0,w5],[123,11,1,292,39,33,36,113,21,44,2,7,10,115,153,5,38,8,130,128,122,112,129,119,0]),([w3,w1,w2,w0,w372,w5,w4],[117,6,3,4,7,2,1,115,5,118,21,123,12,137,8,135,112,138]),([w3,w1,w2,w0,w370,w5,w4],[117,115,3,12,7,2,1,123,118,6,137,8]),([w3,w1,w2,w0,w374,w5,w4],[117,6,3,4,7,126,2,10,35,21,118,115,123,8,112,137,138]),([w3,w1,w2,w0,w368,w5,w4],[116,118,12,3,4,115,7,123,117,8,122,119]),([w3,w1,w6,w2,w0,w121,w5,w4],[131,117,3,25,6,5,39,125,1,11,123,121,34,57,13,112,124,146,130,0])]
noncomputable def stop_G8x10:=[([w22,w8,w3,w1,w2,w0,w5,w4],[113,112,22,10,2,14,47,29,21,1,6,12,117,8,37,122,114,116,124,119,148,0]),([w22,w21,w3,w1,w2,w0,w5,w4],[113,112,10,2,14,68,7,16,12,47,1,8,37,29,121,115,117,122,119,132,0]),([w29,w32,w3,w1,w2,w0,w5,w4],[121,132,26,37,76,1,29,16,67,117,133,5,125,99,10,113,124,203,130,123,0]),([w3,w17,w1,w6,w2,w0,w5],[132,123,25,264,6,44,41,4,30,86,5,48,7,18,3,14,130,126,128,0]),([w3,w176,w1,w2,w0,w9,w4],[132,118,3,1,18,115,2,44,7,17,28,11,129,136,138,126,0]),([w3,w172,w1,w2,w0,w5,w4],[113,116,7,21,9,5,4,1,2,18,20,22,8,32,126,115,0]),([w3,w165,w1,w2,w0,w5,w4],[113,37,123,26,1,19,339,7,33,76,112,21,4,8,118,124,0]),([w18,w3,w1,w2,w0,w9,w4],[113,115,28,45,18,16,5,165,4,11,1,3,17,46,20,22,136,140,160,0]),([w29,w13,w3,w1,w0,w5,w4],[113,115,10,37,26,14,33,29,36,30,203,1,4,19,5,34,7,128,112,114,0]),([w3,w1,w2,w116,w0,w5,w4],[123,25,61,37,128,347,6,7,113,1,112,5,115,18,38,8,13,122,135,134,118,124,0]),([w3,w1,w113,w2,w0,w5,w4],[118,6,1,5,25,4,132,72,2,10,7,114,112,333,119,113,8,37,123,130,0])]
noncomputable def stop_G8x11:=[([w3,w1,w87,w2,w0,w5,w4],[132,118,12,5,1,3,2,7,122,116,27,46,8,124,126,119,123,115]),([w3,w14,w1,w2,w0,w9,w4],[113,115,2,16,7,5,18,1,11,156,15,17,4,3,52,20,22,136,0]),([w3,w17,w1,w2,w0,w9,w4],[115,19,2,50,132,17,4,7,16,125,10,48,55,24,3,136,113,118,160,126,0]),([w19,w35,w3,w1,w2,w0,w5,w4],[121,132,2,115,6,3,113,33,30,10,119,112,137,116]),([w3,w14,w1,w2,w25,w0,w5,w4],[115,119,25,182,116,5,22,15,10,117,16,52,38,47,32,8,133,135,118,123,126,0]),([w3,w1,w2,w188,w0,w5,w4],[116,12,3,7,2,115,39,4,128,123,9,18,38,14,8,0]),([w16,w3,w1,w2,w0,w4],[118,4,3,16,10,1,5,7,20,11,9,179,117,112,2,50,138,126,128,130,0]),([w8,w3,w2,w15,w0,w5,w4],[113,2,7,6,303,60,24,14,39,1,32,5,116,29,15,27,8,126,112,114,0]),([w3,w1,w2,w15,w0,w24,w5,w4],[114,159,10,4,9,3,132,2,7,115,25,52,1,5,31,113,129,112,133,117,184,0]),([w3,w1,w2,w15,w0,w7,w4],[147,6,10,149,13,8,7,159,214,4,3,31,114,9,52,1,20,2,121,120,184,142,112,164,0]),([w44,w3,w1,w2,w15,w0,w5,w4],[121,26,29,159,19,4,77,137,32,115,52,8,95,122,273,126,123,133,112,119,124,130,0])]
noncomputable def stop_G8x12:=[([w23,w8,w3,w2,w0,w5,w4],[116,113,3,29,6,4,2,41,32,61,21,14,8,38,126,144,130,114,0]),([w19,w3,w1,w2,w0,w24,w5,w4],[114,132,162,9,1,3,2,10,4,15,25,46,7,5,115,31,129,113,112,121,176,0]),([w23,w3,w1,w2,w0,w24,w5,w4],[114,117,4,9,115,2,7,3,113,31,129,134,112,140,125,116,123,0]),([w19,w3,w1,w2,w0,w7,w4],[147,21,10,13,3,9,31,145,1,14,15,286,121,162,4,20,46,2,114,118,124,119,176,142,112,149,190,122,120,0]),([w44,w19,w3,w1,w2,w0,w5,w4],[121,162,26,1,19,77,21,29,119,115,15,291,46,8,95,114,126,123,122,112,137,124,117,0]),([w247,w3,w1,w2,w0,w5,w4],[116,36,12,115,2,1,124,123,137,18,43,38,14,8,119]),([w23,w3,w1,w2,w0,w7,w4],[147,26,20,164,9,14,31,169,4,15,5,21,13,117,114,116,10,118,124,119,142,112,149,115,120,0]),([w243,w3,w1,w2,w0,w7,w4],[120,22,48,147,6,118,3,1,4,112,117,21,5,114,27,50,121,142,146,124,144,0])]
noncomputable def stop_G8x13:=[([w34,w3,w1,w2,w0,w9,w4],[113,112,2,1,7,4,5,11,16,129,6,3,115,0]),([w35,w3,w1,w2,w0,w9,w4],[115,112,1,2,7,4,3,47,11,129,6,125,113,0]),([w12,w3,w1,w2,w0,w4],[1,3,22,2,13,10,28,112,7,6,4,228,35,118,12,21,40,120,142,126,128,0]),([w34,w3,w1,w2,w25,w0,w5,w4],[112,119,1,3,68,6,33,5,2,28,115,113,117,71,10,114,133,124,118,123,132,221,0]),([w32,w3,w1,w2,w15,w0,w5,w4],[121,132,32,6,2,16,7,133,67,159,27,52,1,3,13,113,184,120,140,230,0])]
noncomputable def stop_G8x14:=[([w50,w3,w1,w2,w0,w5],[320,33,28,41,36,5,129,122,1,116,29,4,14,12,123,118,240,130,128,0]),([w3,w1,w2,w27,w0,w5,w4],[112,1,5,2,7,3,25,115,4,113,123,63,62,17,19,8,132,130,118,124,138,0]),([w84,w3,w1,w2,w5,w4],[325,16,60,36,124,129,2,1,122,5,45,26,19,324,8,13,126,144,128,130,227,0]),([w8,w1,w2,w0,w24,w5,w4],[148,5,3,1,20,7,200,25,9,2,6,129,239,12,10,161,31,29,112,124,122,0]),([w3,w1,w54,w2,w0,w5,w4],[113,2,7,6,5,357,20,33,32,115,26,132,126,128,68,8,13,129,119,124,118,123,0]),([w3,w1,w183,w2,w0,w5,w4],[115,3,2,6,356,10,126,123,14,137,33,36,30,119,129,130,134,0]),([w11,w1,w2,w0,w24,w5,w4],[112,24,5,4,7,25,61,6,113,2,3,115,9,31,129,124,140,118,126,0]),([w34,w3,w1,w20,w2,w0,w5,w4],[113,112,119,5,1,2,34,128,6,18,8,7,114,132,221,0]),([w35,w3,w1,w20,w2,w0,w5,w4],[121,112,1,24,29,2,39,119,9,115,18,98,8,37,113,123,117,124,118,207]),([w3,w14,w1,w6,w2,w0,w5,w4],[113,119,25,11,115,16,7,127,122,8,128,135,156,182,136,0]),([w3,w160,w1,w2,w0,w5,w4],[112,1,5,22,2,7,3,113,21,4,16,117,132,118,8,37,29,124,138,123,131,0]),([w3,w1,w2,w0,w94,w7,w4],[117,6,3,4,120,1,24,5,10,118,12,131,20,112,2,121,124,130,0])]
noncomputable def stop_G8x15:=[([w18,w8,w3,w2,w0,w5,w4],[113,116,35,5,39,6,60,2,7,1,20,22,59,38,46,8,32,13,126,174,0]),([w18,w21,w3,w2,w0,w5,w4],[113,2,115,224,16,35,20,10,7,32,1,60,9,15,38,39,22,8,126,144,0]),([w34,w3,w1,w6,w2,w0,w5,w4],[113,119,11,127,6,9,7,128,112,132,18,27,8,32,5,13,115,338,221,0]),([w3,w14,w1,w20,w2,w0,w5,w4],[113,127,16,119,25,34,122,182,128,22,8,13,121,136,0]),([w18,w3,w1,w2,w0,w7,w4],[149,12,5,45,28,4,139,23,165,10,20,6,31,13,116,147,1,9,46,131,120,142,112,190,117,0]),([w44,w18,w3,w1,w2,w0,w5,w4],[131,115,26,28,45,22,12,32,48,116,20,29,2,18,46,123,126,133,119,135,0]),([w3,w17,w1,w20,w2,w0,w5,w4],[131,132,25,19,86,30,37,125,121,29,120,18,43,55,10,122,119,118,136,113,126,123,130,0]),([w3,w1,w2,w64,w0,w5,w4],[112,1,5,7,20,2,25,4,113,3,132,124,63,17,118,267,8,128,138,123,0]),([w3,w1,w2,w0,w377,w5,w4],[117,6,7,128,1,2,5,12,113,118,22,123,112,8,135,130,138]),([w3,w1,w2,w0,w196,w5,w4],[117,6,3,29,30,1,123,22,37,137,12,112,118,135,119,0]),([w212,w3,w1,w2,w0,w5,w4],[116,125,12,3,5,140,122,7,124,8,2,118,138,117,115])]
noncomputable def stop_G8x16:=[([w132,w3,w1,w2,w0,w9,w4],[113,118,1,16,2,15,24,11,44,18,17,5,7,21,4,223,137,0]),([w3,w1,w6,w2,w0,w41,w5,w4],[121,113,117,6,28,50,7,15,21,39,43,13,5,112,123,125,134,128,122,130,0]),([w3,w1,w6,w2,w117,w0,w5,w4],[121,113,2,6,7,289,25,11,39,123,18,116,5,8,13,130,0])]
noncomputable def stop_G8x17:=[([w8,w3,w17,w2,w0,w5,w4],[116,122,299,19,4,2,38,41,35,10,1,14,73,6,87,8,55,29,126,130,0]),([w21,w3,w17,w2,w0,w5,w4],[115,2,132,251,33,41,25,38,19,4,35,1,14,10,61,12,87,8,55,144,113,0]),([w3,w109,w1,w2,w0,w5,w4],[113,116,16,7,3,5,2,140,25,112,8,115,0]),([w39,w3,w2,w0,w5,w4],[174,28,4,5,21,115,36,33,45,112,122,2,129,130,27,14,19,51,13,116,118,0]),([w3,w1,w6,w2,w0,w24,w5,w4],[125,1,9,7,39,2,25,3,5,113,66,115,4,121,62,117,153,31,13,123,132,127,128,157,130,0]),([w3,w293,w1,w2,w0,w5,w4],[112,113,2,115,3,12,7,59,18,8,140,174,128,126,118]),([w3,w1,w89,w2,w0,w5,w4],[113,118,6,1,5,16,2,7,20,15,27,8,37,29,126,117,128,123,0]),([w3,w1,w179,w2,w0,w5,w4],[123,1,26,19,259,124,126,2,113,4,21,33,77,36,115,41,14,8,241,112,119,118,0]),([w3,w1,w6,w2,w27,w0,w5,w4],[1,2,7,123,3,39,25,11,211,245,30,115,113,14,134,17,38,36,127,112,117,0]),([w3,w166,w1,w2,w0,w5,w4],[112,113,2,1,3,146,19,37,26,8,7,132,126,129,118,0])]
noncomputable def stop_G8x18:=[([w3,w1,w88,w2,w0,w5,w4],[113,118,12,1,5,3,39,2,7,115,27,8,129,132,128,117,123]),([w32,w3,w14,w1,w2,w0,w5,w4],[113,115,7,32,6,2,16,182,22,1,67,156,27,52,136,140,133,121,0]),([w18,w32,w3,w1,w2,w0,w5,w4],[113,133,32,12,115,2,20,165,6,7,67,120,1,22,16,27,46,112,140,136,121,0]),([w32,w3,w17,w1,w2,w0,w5,w4],[121,115,22,6,2,131,125,19,67,112,16,27,120,43,55,7,140,136,123,126,129,113,0]),([w34,w3,w1,w2,w0,w7,w4],[112,1,5,20,6,7,4,28,34,145,3,9,336,21,24,113,71,2,147,142,124,118,149,169,0]),([w264,w3,w1,w2,w0,w5,w4],[115,112,1,2,3,6,4,123,129,18,8,124,130,119,137]),([w35,w3,w1,w2,w0,w7,w4],[112,1,24,10,6,164,9,28,4,20,40,131,118,5,3,2,115,121,147,149,124,123,139,119,0]),([w12,w3,w1,w2,w0,w7,w4],[112,35,4,22,3,13,10,6,120,118,117,12,21,2,124,147,146,129,0]),([w19,w3,w1,w2,w0,w9,w4],[113,2,7,18,11,5,132,3,162,17,1,24,115,4,15,16,6,46,13,129,176,114,0]),([w23,w3,w1,w2,w0,w9,w4],[115,113,3,2,18,7,11,125,4,32,16,17,70,24,44,116,129,140,114,0])]
noncomputable def stop_G8x19:=[([w3,w1,w320,w2,w0,w5,w4],[112,115,1,2,3,113,7,140,16,25,8,144]),([w3,w1,w324,w2,w0,w5,w4],[112,132,2,4,115,3,25,7,73,17,61,8,144,130,126,118,138])]
noncomputable def stop_G8x20:=[([w248,w3,w1,w2,w0,w5,w4],[113,112,2,1,7,4,116,16,24,18,3,8,140,174,136]),([w249,w3,w1,w2,w0,w5,w4],[116,112,24,4,12,7,122,2,25,1,18,61,8,118,140,124,138,113,123,136]),([w34,w3,w55,w2,w0,w5,w4],[113,112,2,7,1,4,5,6,16,24,71,18,3,19,8,37,29,174]),([w39,w3,w1,w2,w0,w5,w4],[116,113,12,3,7,5,2,112,140,9,18,8,118,124,138,115,0]),([w150,w3,w1,w2,w0,w5,w4],[116,3,140,45,12,122,2,35,1,10,112,9,18,70,8,124,126,118,129,115,0]),([w45,w35,w3,w1,w2,w0,w5,w4],[115,112,113,28,1,22,134,9,18,50,123,135,207,116]),([w3,w14,w1,w2,w0,w7,w4],[6,10,139,34,16,102,1,15,20,31,169,7,156,5,182,116,149,147,113,52,142,112,120,117,0]),([w44,w3,w14,w1,w2,w0,w5,w4],[115,156,26,16,1,47,20,32,34,119,29,5,2,52,8,135,113,137,124,117]),([w3,w1,w2,w0,w123,w4],[118,6,3,4,87,140,2,13,7,122,116,12,28,112,21,27,138,19,37,123,0]),([w3,w17,w1,w2,w0,w7,w4],[6,17,3,139,4,10,31,82,117,48,131,19,15,147,14,120,136,142,112,149,118,164,119,145,144,0]),([w3,w301,w1,w2,w0,w5,w4],[116,118,12,5,122,4,140,46,2,8,7,126,124,138]),([w3,w177,w1,w2,w0,w7,w4],[120,9,14,13,139,10,1,4,118,21,151,116,112,124,142,146,126,117,0])]
noncomputable def stop_G8x21:=[([w3,w1,w2,w15,w0,w9,w4],[113,2,7,18,5,4,11,159,24,17,115,3,16,6,52,1,132,13,129,184,160,195,114,0]),([w37,w35,w3,w1,w2,w0,w5,w4],[121,112,132,24,15,11,9,29,137,113,6,18,40,115,123,119,207,117]),([w142,w3,w1,w2,w0,w5,w4],[112,113,2,35,7,5,6,3,128,40,37,29,132,129,118,117]),([w3,w304,w1,w2,w0,w5,w4],[116,113,9,7,5,2,118,1,128,8,144,126]),([w3,w171,w1,w2,w0,w5,w4],[116,113,12,7,14,10,2,9,18,8,34,128,121,115,0])]
noncomputable def stop_G8x22:=[([w19,w3,w1,w2,w25,w0,w5,w4],[114,119,25,78,21,1,41,36,33,2,30,29,120,162,46,51,5,115,126,122,118,176,133,123,130,0]),([w3,w1,w2,w0,w204,w4],[118,6,1,5,3,60,129,7,122,28,19,26,249,18,2,144,322,128,0]),([w23,w35,w3,w1,w2,w0,w5],[115,113,3,2,6,7,33,293,123,70,14,8,129,112,130,0]),([w29,w3,w14,w1,w0,w5,w4],[113,116,16,29,10,37,26,34,19,22,20,5,9,8,7,128,126,0]),([w3,w108,w1,w2,w0,w5,w4],[113,116,16,7,2,5,15,6,144,128,25,22,8,32,126,114,115,0])]
noncomputable def stop_G8x23:=[([w140,w3,w1,w2,w0,w5,w4],[113,116,12,7,24,2,5,122,9,18,22,8,32,129,115,0]),([w3,w1,w2,w0,w65,w9,w4],[125,1,3,16,2,4,11,115,48,18,7,5,47,37,112,6,28,113,118,196,135,0]),([w139,w3,w1,w2,w0,w5,w4],[113,116,3,7,12,2,32,122,9,18,14,8,129,114,115,0]),([w3,w1,w2,w15,w25,w0,w5,w4],[114,6,78,25,7,2,4,10,36,135,133,33,30,159,116,52,126,51,29,117,123,119,122,184,0]),([w3,w14,w1,w2,w0,w24,w5,w4],[113,156,10,115,9,7,2,1,5,15,20,4,52,72,31,129,112,182,114,136,0]),([w3,w17,w1,w2,w0,w24,w5,w4],[115,125,3,9,7,4,2,24,132,31,123,129,112,134,124,117,113,126,136,0]),([w22,w19,w3,w1,w2,w0,w5,w4],[113,162,10,21,119,47,12,2,122,128,22,8,127,121]),([w22,w23,w3,w1,w2,w0,w5,w4],[131,117,113,26,5,37,14,22,12,119,125,8,13,116,134,122,123]),([w34,w39,w3,w2,w0,w5,w4],[113,112,2,1,7,5,4,6,115,71,18,3,8,126,122]),([w3,w1,w2,w10,w0,w5,w4],[123,25,232,41,128,6,126,2,7,199,115,3,4,18,14,118,8,124,112,134,0]),([w3,w17,w1,w2,w0,w375,w5,w4],[115,125,6,19,134,25,122,50,123,32,82,117,124,136,0])]
noncomputable def stop_G8x24:=[([w3,w1,w58,w2,w0,w9,w4],[118,1,5,16,4,10,113,24,2,18,141,7,17,22,54,112,132,6,11,29,125,181,0]),([w3,w167,w1,w2,w0,w5,w4],[112,113,2,24,1,5,4,7,21,3,8,122,115,126,0]),([w3,w75,w1,w6,w2,w0,w5,w4],[121,115,25,14,2,122,1,116,18,43,7,8,123,118,134,117,135,157,130,126,124,0]),([w60,w3,w1,w6,w2,w0,w5,w4],[121,116,2,122,5,115,125,6,80,8,126,134,123,135,112,124,0]),([w73,w1,w2,w0,w5,w4],[248,41,36,6,2,113,1,124,24,7,126,5,4,257,28,112,14,51,13,128,118,130,0]),([w3,w73,w1,w2,w0,w5,w4],[112,113,1,24,2,4,248,3,28,124,118,0]),([w3,w169,w1,w2,w0,w5,w4],[115,112,113,2,24,10,126,3,8,7,116,129,0]),([w70,w3,w1,w6,w2,w0,w5,w4],[121,115,25,2,122,39,116,11,123,135,6,18,7,8,126,130,0])]
noncomputable def stop_G8x25:=[([w8,w3,w1,w6,w2,w0,w5,w4],[113,116,2,7,3,6,11,1,5,12,4,123,59,14,8,32,13,122,114,112,117,134,157,130,0]),([w3,w1,w31,w6,w2,w0,w5,w4],[121,132,2,25,4,115,3,113,33,11,36,30,59,1,112,206,122]),([w21,w3,w1,w6,w2,w0,w5,w4],[121,132,2,25,1,157,11,12,115,4,64,18,113,7,8,123,122,128,130,0]),([w11,w3,w1,w6,w2,w0,w5,w4],[113,116,7,2,6,3,11,4,5,122,112,1,64,14,8,32,114,135,128,115,0]),([w3,w1,w2,w59,w0,w7,w4],[112,1,5,149,8,7,21,17,4,20,3,10,346,63,6,28,24,2,169,147,151,0]),([w136,w3,w17,w1,w2,w0,w5,w4],[121,115,14,25,50,122,136,19,123,9,18,117,55,7,82,134,120,114,0]),([w49,w3,w1,w2,w0,w5,w4],[123,26,1,24,269,124,30,4,7,20,77,9,137,198,135,119,2,18,43,38,14,36,129,112,126,144,118,0]),([w3,w1,w20,w6,w2,w0,w5,w4],[121,127,39,25,1,198,2,41,128,33,113,118,8,120,119,112,117,157,123,0]),([w3,w294,w1,w2,w0,w5,w4],[112,113,1,2,5,3,9,7,128,18,19,40,29,132,124,129,118,138]),([w3,w1,w2,w0,w30,w4],[118,6,1,3,5,56,4,11,2,146,112,12,125,49,123,27,28,129,144,126,130,0]),([w3,w1,w6,w2,w0,w7,w4],[6,17,1,164,23,8,3,121,57,117,5,146,13,31,28,14,115,120,4,142,112,147,118,119,123,0]),([w230,w3,w1,w2,w0,w7,w4],[120,9,15,13,146,1,118,145,24,112,6,117,7,27,20,3,142,147,124,131,0]),([w67,w3,w1,w2,w0,w5,w4],[117,21,4,7,5,2,1,12,10,22,78,124,125,127,133,8,51,13,118,129,112,126,144,138,0])]
noncomputable def stop_G8x26:=[([w22,w13,w3,w1,w2,w0,w5,w4],[113,112,10,1,4,2,119,47,127,18,8,124,128,114,117,0]),([w3,w1,w2,w92,w0,w5,w4],[115,14,2,1,41,7,12,128,25,189,123,18,36,8,0]),([w252,w3,w1,w2,w0,w5,w4],[112,1,5,2,3,7,123,6,113,33,4,21,115,25,19,8,118,126,124,138,132,0]),([w22,w57,w3,w1,w2,w0,w5,w4],[131,112,61,113,5,6,14,2,68,1,8,119,117,134,123,130,124,125,0])]
noncomputable def stop_G8x27:=[([w13,w3,w1,w2,w25,w0,w5,w4],[114,119,4,10,22,6,33,115,2,30,112,117,63,43,47,5,124,181,133,118,113,0]),([w28,w3,w1,w2,w25,w0,w5,w4],[114,115,25,22,133,15,2,16,7,112,1,5,30,117,71,123,189,119,118,113,0]),([w3,w55,w2,w0,w5,w4],[197,16,126,2,24,5,7,4,14,113,26,112,9,342,129,36,8,51,13,130,0]),([w51,w3,w1,w6,w2,w0,w5,w4],[121,132,15,14,30,11,6,16,115,112,117,134,2,62,27,7,125,113,157,123,130,120,0]),([w45,w3,w1,w2,w24,w5,w4],[113,118,22,3,9,1,28,2,50,4,62,7,51,5,115,129,124]),([w56,w3,w1,w6,w2,w0,w5,w4],[117,113,4,7,3,9,30,11,25,1,115,123,2,79,125,134,157,130,0]),([w32,w3,w1,w2,w41,w5,w4],[112,113,35,7,20,28,6,50,3,2,43,37,118,21,5,115,124]),([w82,w3,w1,w2,w0,w5,w4],[112,113,2,7,15,5,6,3,128,115,8,126,132,129,0]),([w254,w3,w1,w2,w0,w5,w4],[112,113,24,2,35,7,4,5,6,3,28,118,115]),([w36,w3,w1,w6,w2,w0,w5,w4],[115,2,1,3,7,25,123,113,192,4,11,17,14,8,134,112,130,117,114,0])]
noncomputable def stop_G8x28:=[([w3,w303,w1,w2,w0,w5,w4],[116,118,3,9,32,140,1,2,122,8,7,126,138]),([w276,w3,w1,w2,w0,w5,w4],[116,16,3,122,45,5,115,124,2,35,8,126]),([w29,w3,w1,w2,w0,w9,w4],[113,37,29,4,1,195,18,3,10,34,11,125,16,5,6,129,160,203,0]),([w3,w1,w2,w25,w0,w9,w4],[125,1,3,16,7,4,115,10,2,5,18,160,47,112,114,120,118,0]),([w3,w170,w1,w2,w0,w5,w4],[116,140,3,25,122,7,4,2,6,15,18,39,19,118,1,38,14,8,124,123,115,138,113,0]),([w3,w1,w322,w2,w0,w5,w4],[112,132,1,2,5,115,3,18,9,8,124,118,138]),([w3,w291,w1,w2,w0,w5,w4],[112,132,35,2,4,115,7,118,12,3,8,138]),([w3,w174,w1,w2,w0,w5,w4],[116,113,12,7,3,2,124,140,18,8,115]),([w70,w3,w1,w2,w0,w5,w4],[116,28,122,12,45,5,3,115,9,18,39,14,32,123,118,124,0]),([w3,w1,w2,w0,w120,w5,w4],[112,1,5,24,117,2,4,10,25,124,115,8,125,114,138,118,126,128,0])]
noncomputable def stop_G8x29:=[([w3,w1,w2,w197,w5,w4],[118,6,1,5,3,129,2,122,69,45,43,19,26,238,9,8,144,239,128,0]),([w8,w3,w1,w20,w2,w0,w5,w4],[114,122,6,34,3,2,1,7,20,30,29,112,26,120,12,113,59,116,37,118,198,119,148,0]),([w8,w3,w1,w2,w0,w7,w4],[142,3,10,13,1,116,31,35,14,6,112,7,147,151,59,20,118,124,164,148,114,149,120,0]),([w44,w8,w3,w1,w2,w0,w5,w4],[116,112,1,32,19,26,30,21,29,54,34,7,12,55,117,123,122,114,137,119,124,148,0]),([w3,w1,w31,w20,w2,w0,w5,w4],[114,132,112,72,2,34,3,12,4,59,18,1,8,7,29,122,113,206,115,135]),([w3,w1,w31,w2,w0,w7,w4],[112,5,147,22,8,7,48,12,17,3,15,23,139,59,6,1,40,2,121,149,117,122,0]),([w21,w3,w1,w20,w2,w0,w5,w4],[114,132,20,2,10,121,1,25,34,112,33,30,120,64,7,13,113,187,122,118,0]),([w21,w3,w1,w2,w0,w7,w4],[142,20,10,147,14,13,12,17,1,8,7,112,145,139,121,6,64,2,118,124,187,149,120,117,0]),([w44,w21,w3,w1,w2,w0,w5,w4],[121,112,20,1,29,32,115,2,18,12,55,47,8,117,123,113,116,114,137,119,0]),([w11,w3,w1,w20,w2,w0,w5,w4],[114,112,122,6,34,113,3,2,19,1,64,15,4,8,29,121,116,0]),([w11,w3,w1,w2,w0,w7,w4],[112,24,5,4,6,31,7,10,116,15,147,23,40,3,1,113,64,21,142,149,124,118,117,151,0]),([w250,w3,w1,w2,w0,w5,w4],[113,116,16,3,112,2,144,8,129,136,124]),([w3,w1,w2,w0,w206,w4],[118,12,3,1,5,4,113,21,7,129,19,140,27,124,125,138,130,0]),([w18,w3,w1,w2,w0,w24,w5,w4],[113,165,5,9,7,115,4,2,10,1,20,46,72,31,129,112,114,124,117,133,136,0]),([w3,w302,w1,w2,w0,w5,w4],[116,113,14,7,2,6,118,4,122,8,129,126,136]),([w3,w1,w2,w0,w48,w4],[118,6,1,3,5,4,10,7,20,142,21,124,125,12,112,202,126,128,130,0]),([w32,w3,w1,w6,w2,w0,w5,w4],[131,35,2,6,5,3,16,41,7,188,115,112,39,121,79,27,14,58,31,51,13,117,123,124,128,130,129,153,133,0]),([w3,w1,w2,w0,w207,w4],[118,6,1,3,5,4,140,7,122,116,12,112,124,21,27,138,19,130,0]),([w3,w1,w2,w0,w203,w4],[118,6,1,24,5,4,113,3,7,126,21,112,124,27,125,138,130,0]),([w3,w17,w1,w2,w0,w123,w4],[116,17,19,50,140,2,122,123,125,6,13,55,134,126,130,138,0]),([w130,w3,w1,w2,w0,w5,w4],[116,28,122,12,45,5,3,124,115,2,18]),([w3,w1,w2,w0,w43,w4],[118,6,1,24,5,4,10,7,3,149,124,125,12,20,112,138,126,130,0]),([w3,w1,w2,w0,w382,w4],[118,146,6,1,5,24,4,113,12,20,122,112,124,27,3,125,138]),([w3,w1,w6,w2,w0,w30,w4],[123,17,11,23,6,1,3,2,282,125,135,146,127,134,115,112,0]),([w3,w1,w2,w0,w52,w4],[118,6,1,24,5,4,10,7,3,124,117,12,21,123,20,112,138,126,128,0]),([w3,w71,w1,w2,w0,w5,w4],[112,1,24,32,28,45,10,54,22,115,26,4,123,35,47,118,126,128,138,0]),([w3,w299,w1,w2,w0,w5,w4],[116,118,12,3,32,140,1,122,8,7,2,126,138]),([w3,w1,w112,w2,w0,w5,w4],[118,6,1,5,4,24,137,48,37,7,20,112,28,117,12,127,21,256,123,27,129,144,126,128,0])]
noncomputable def stop_G8x30:=[([w3,w1,w2,w0,w205,w4],[118,12,1,5,24,4,113,36,2,7,115,129,6,16,27,8,140,125,0]),([w105,w1,w2,w0,w5,w4],[129,4,14,124,126,7,11,5,6,30,1,148,19,113,115,36,13,118,130,120,128,0]),([w45,w3,w1,w6,w2,w0,w5,w4],[131,113,28,25,1,50,14,5,125,6,7,44,18,80,117,123,128,122,157,130,118,120,0]),([w56,w11,w1,w2,w0,w5,w4],[112,113,24,7,11,6,3,115,12,2,8,5,140,129,126,116,0]),([w13,w3,w1,w6,w0,w5,w4],[115,1,2,350,36,33,39,7,5,11,14,24,41,128,130,63,6,27,56,8,32,127,112,0]),([w28,w3,w1,w6,w0,w5,w4],[115,2,15,344,1,16,25,7,36,24,11,5,131,6,19,39,38,56,8,32,128,211,112,117,0])]
noncomputable def stop_D8:=(BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BN (BL stop_G8x3) (BL stop_G8x4)) (BL stop_G8x5))) (BN (BL stop_G8x6) (BL stop_G8x7))) (BN (BN (BN (BL stop_G8x8) (BL stop_G8x9)) (BL stop_G8x10)) (BN (BL stop_G8x11) (BN (BL stop_G8x12) (BL stop_G8x13))))) (BN (BN (BN (BL stop_G8x14) (BN (BN (BL stop_G8x15) (BL stop_G8x16)) (BL stop_G8x17))) (BN (BL stop_G8x18) (BN (BL stop_G8x19) (BN (BL stop_G8x20) (BL stop_G8x21))))) (BN (BN (BL stop_G8x22) (BL stop_G8x23)) (BN (BN (BN (BL stop_G8x24) (BL stop_G8x25)) (BN (BL stop_G8x26) (BL stop_G8x27))) (BN (BN (BL stop_G8x28) (BL stop_G8x29)) (BL stop_G8x30))))))
set_option maxHeartbeats 0 in theorem stop_C8x0 : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x1 : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x2 : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x3 : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x4 : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x5 : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x6 : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x7 : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x8 : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x9 : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x10 : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x11 : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x12 : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x13 : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x14 : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x15 : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x16 : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x17 : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x18 : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
theorem stop_C8x19 : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x20 : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x21 : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x22 : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x23 : K true stop_T stop_t 7 stop_D7 stop_G8x23 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x24 : K true stop_T stop_t 7 stop_D7 stop_G8x24 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x25 : K true stop_T stop_t 7 stop_D7 stop_G8x25 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x26 : K true stop_T stop_t 7 stop_D7 stop_G8x26 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x27 : K true stop_T stop_t 7 stop_D7 stop_G8x27 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x28 : K true stop_T stop_t 7 stop_D7 stop_G8x28 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x29 : K true stop_T stop_t 7 stop_D7 stop_G8x29 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C8x30 : K true stop_T stop_t 7 stop_D7 stop_G8x30 = true := rfl
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x0) (LN (LL stop_B stop_W stop_I7 stop_C8x1) (LL stop_B stop_W stop_I7 stop_C8x2))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x3) (LL stop_B stop_W stop_I7 stop_C8x4)) (LL stop_B stop_W stop_I7 stop_C8x5))) (LN (LL stop_B stop_W stop_I7 stop_C8x6) (LL stop_B stop_W stop_I7 stop_C8x7))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x8) (LL stop_B stop_W stop_I7 stop_C8x9)) (LL stop_B stop_W stop_I7 stop_C8x10)) (LN (LL stop_B stop_W stop_I7 stop_C8x11) (LN (LL stop_B stop_W stop_I7 stop_C8x12) (LL stop_B stop_W stop_I7 stop_C8x13))))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x14) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x15) (LL stop_B stop_W stop_I7 stop_C8x16)) (LL stop_B stop_W stop_I7 stop_C8x17))) (LN (LL stop_B stop_W stop_I7 stop_C8x18) (LN (LL stop_B stop_W stop_I7 stop_C8x19) (LN (LL stop_B stop_W stop_I7 stop_C8x20) (LL stop_B stop_W stop_I7 stop_C8x21))))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x22) (LL stop_B stop_W stop_I7 stop_C8x23)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_C8x24) (LL stop_B stop_W stop_I7 stop_C8x25)) (LN (LL stop_B stop_W stop_I7 stop_C8x26) (LL stop_B stop_W stop_I7 stop_C8x27))) (LN (LN (LL stop_B stop_W stop_I7 stop_C8x28) (LL stop_B stop_W stop_I7 stop_C8x29)) (LL stop_B stop_W stop_I7 stop_C8x30))))))
noncomputable def stop_G9x0:=[([w3,w1,w2,w0,w47,w5,w4],[118,6,1,5,128,7,4,54,113,22,14,12,122,112,27,92,2,40,11,268,117,129,126,124,130,0]),([w19,w3,w1,w2,w0,w5,w4],[126,21,11,47,10,24,278,2,14,32,1,33,113,15,281,7,20,46,8,13,128,129,190,118,124,0]),([w23,w3,w1,w2,w0,w5,w4],[126,26,20,37,29,130,265,33,113,14,4,21,5,15,32,10,36,8,7,115,129,128,118,124,0]),([w3,w1,w2,w0,w9,w4],[1,3,2,10,4,11,5,24,118,16,7,195,28,129,18,20,138,126,128,0]),([w13,w3,w1,w2,w0,w5,w4],[129,4,54,10,354,72,32,41,33,7,113,115,26,2,1,24,22,3,63,8,13,128,126,217,118,124,130,0]),([w28,w3,w1,w2,w0,w5,w4],[129,15,2,128,343,5,7,1,16,115,25,32,24,113,6,3,122,71,38,22,8,13,130,126,118,124,0]),([w57,w3,w1,w2,w0,w5,w4],[129,61,19,37,196,130,4,7,113,33,14,21,5,32,140,10,38,36,8,126,128,118,124,0]),([w22,w3,w1,w2,w0,w5,w4],[118,21,4,10,22,1,47,5,14,30,12,7,37,128,117,112,266,28,96,124,129,126,130,0]),([w29,w3,w1,w2,w0,w5,w4],[146,26,1,37,29,130,9,15,113,3,10,7,34,5,18,38,14,8,122,128,129,126,118,124,0]),([w3,w1,w2,w25,w0,w5,w4],[124,25,35,22,287,36,130,6,4,7,30,5,10,45,54,18,28,47,129,118,126,128,0]),([w3,w1,w2,w15,w0,w5,w4],[126,6,2,7,128,10,184,32,33,199,4,3,113,24,52,1,39,20,14,8,13,129,124,118,130,0])]
noncomputable def stop_G9x1:=[([w18,w3,w1,w2,w0,w5,w4],[128,12,28,45,5,116,4,33,10,274,39,20,115,32,2,126,1,6,46,7,22,13,129,190,118,124,130,0]),([w3,w1,w2,w0,w41,w5,w4],[118,6,20,10,126,7,5,28,113,35,24,3,21,39,50,117,43,15,2,296,112,129,124,128,130,0]),([w3,w14,w1,w2,w0,w5,w4],[6,2,10,113,7,16,1,20,190,15,50,115,34,5,104,9,22,128,126,52,8,13,129,116,124,118,130,0]),([w3,w17,w1,w2,w0,w5,w4],[6,3,2,7,130,132,25,4,254,50,15,19,10,126,14,140,18,38,36,8,48,129,128,124,118,0]),([w3,w1,w2,w0,w24,w5,w4],[118,1,5,24,9,4,10,7,2,3,25,129,112,20,335,117,62,54,31,37,124,126,128,130,0]),([w34,w3,w1,w2,w0,w5,w4],[1,2,7,113,5,6,3,112,33,11,20,4,217,26,47,34,337,128,129,132,71,43,38,8,13,126,124,118,0]),([w35,w3,w1,w2,w0,w5,w4],[4,3,2,115,45,1,294,33,10,21,130,112,11,28,47,24,29,129,126,128,124,118,0])]
noncomputable def stop_G9x2:=[([w45,w3,w1,w2,w0,w5,w4],[126,22,48,124,261,33,36,26,7,28,113,1,4,21,10,5,241,2,80,13,129,118,128,0]),([w32,w3,w1,w2,w0,w5,w4],[124,35,22,32,202,36,16,26,4,45,10,2,230,47,129,112,79,54,31,13,118,126,128,0]),([w3,w1,w2,w59,w0,w5,w4],[128,1,7,30,5,112,16,25,37,41,3,113,122,234,20,63,6,211,13,129,217,126,124,118,0]),([w37,w3,w1,w2,w0,w5,w4],[146,33,41,32,124,1,7,26,24,10,113,54,3,218,2,20,96,40,13,128,129,126,118,138,122,0]),([w3,w1,w6,w2,w0,w5,w4],[6,1,11,7,25,28,290,130,39,36,5,128,123,2,45,14,4,18,32,129,126,124,118,0])]
noncomputable def stop_G9x3:=[([w3,w75,w1,w2,w0,w5,w4],[124,9,14,32,295,10,115,1,4,7,21,2,132,126,18,43,38,36,8,13,118,116,129,128,130,0]),([w60,w3,w1,w2,w0,w5,w4],[118,12,3,5,35,45,122,39,2,116,15,140,7,112,21,27,80,19,8,124,126,285,129,128,130,0]),([w8,w3,w1,w2,w0,w5,w4],[129,3,2,10,304,32,1,7,116,6,126,35,14,122,29,4,59,20,38,36,8,130,193,128,118,124,0]),([w3,w1,w31,w2,w0,w5,w4],[126,22,11,7,48,36,12,112,2,25,4,206,5,113,61,59,6,16,115,8,13,129,193,128,124,118,130,0]),([w21,w3,w1,w2,w0,w5,w4],[129,20,2,10,126,7,187,14,32,16,1,113,9,115,6,4,64,25,35,36,8,13,128,118,124,130,0]),([w11,w3,w1,w2,w0,w5,w4],[3,2,45,10,113,6,4,112,24,28,7,5,116,61,193,126,129,64,14,36,51,13,128,122,124,118,130,115,0]),([w3,w1,w20,w2,w0,w5,w4],[124,25,39,34,270,36,6,7,30,20,10,1,128,198,4,24,5,45,2,18,28,92,13,118,129,126,0]),([w3,w1,w2,w0,w7,w4],[6,1,24,5,15,14,8,7,118,10,164,9,4,124,21,31,20,28,40,13,138,126,128,0]),([w44,w3,w1,w2,w0,w5,w4],[118,26,1,19,32,130,29,4,30,21,48,54,7,12,24,20,112,271,28,129,126,128,124,0]),([w51,w3,w1,w2,w0,w5,w4],[129,15,14,77,124,7,113,12,30,115,5,118,4,21,1,11,2,62,16,26,38,36,13,138,120,126,128,130,0]),([w56,w3,w1,w2,w0,w5,w4],[118,4,3,10,129,1,115,5,9,30,7,113,25,2,79,11,124,126,128,138,130,0])]
noncomputable def stop_D9:=(BN (BL stop_G9x0) (BN (BL stop_G9x1) (BN (BL []) (BN (BL stop_G9x2) (BL stop_G9x3)))))
set_option maxHeartbeats 0 in theorem stop_C9x0 : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x1 : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x2 : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
set_option maxHeartbeats 0 in theorem stop_C9x3 : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_C9x0) (LN (LL stop_B stop_W stop_I8 stop_C9x1) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_C9x2) (LL stop_B stop_W stop_I8 stop_C9x3)))))
noncomputable def stop_G10x0:=[([w3,w1,w2,w0,w5,w4],[6,1,24,11,7,5,28,138,4,10,14,33,130,21,2,20,15,45,47,32,13,0])]
noncomputable def stop_D10:=(BL stop_G10x0)
theorem stop_C10x0 : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_C10x0)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 47 (rfl)

def target (x : Fin 6 → Bool) : Bool := (9507243888641898453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graphF : Sig := W 175377694860116292581744846050275948501
def graph : Sig := W stop_T
theorem graphF_0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem neg_graphF : neg graphF = graph := by decide +kernel
theorem nrm_graphF : nrm true graphF = graph := by
  change (if true && bit ⟨0, by omega⟩ graphF then neg graphF else graphF) = graph
  rw [graphF_0]
  simpa using neg_graphF
theorem graph_proper : proper graph := (baseOK_ok stop_B).prop
theorem graphF_proper : proper graphF := by unfold proper; decide +kernel
theorem hle01 : wiresLe ⟨0, by omega⟩ ⟨1, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle12 : wiresLe ⟨1, by omega⟩ ⟨9, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hle23 : wiresLe ⟨9, by omega⟩ ⟨11, by omega⟩ theInputs := wiresLe_of_all (by decide +kernel)
theorem hT0 : bit ⟨0, by omega⟩ graphF = true := by decide +kernel
theorem hT1 : bit ⟨1, by omega⟩ graphF = false := by decide +kernel
theorem hT2 : bit ⟨9, by omega⟩ graphF = true := by decide +kernel
theorem hT3 : bit ⟨11, by omega⟩ graphF = false := by decide +kernel
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by
  rw [←theList, List.map_ofFn]
  rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graphF = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]
  rfl
theorem countP_part {α : Type} (p : α → Bool) (l : List α) :
    l.countP p + l.countP (fun x => !p x) = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega
theorem goal_eq (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates theInputs).getD C.output zero = graphF := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let r : Row := ⟨j, hj⟩
  exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
theorem physical_true (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live true graph k theInputs.toFinset := by
  have b := baseOK_ok stop_B
  have geq := goal_eq C legal computes
  have out := get_rep (u:=true) (execute C.gates theInputs) C.output
  rw [geq] at out
  unfold Repr at out
  rw [nrm_graphF] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u:=true) C.gates theInputs legal (by simp) graph_proper
    (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a
    constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.ess a (List.mem_toFinset.mp ha)
      exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes (low : LowN true [0,1,2,3,4,5] stop_T 11) :
    ∀ k, k < 11 → ¬Live true graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper)
    steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  by_contra! small
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hnot : 2 ≤ C.gates.countP isNot := two_drops_implies_two_nots
    (fun g hg => (legal g hg).1) hle01 hle12 hle23 hT0 hT1 hT2 hT3 (goal_eq C legal correct)
  have hpart := countP_part isNot C.gates
  obtain ⟨k, hk, run⟩ := physical_true C legal correct
  exact excludes stop_L k (by omega) run
end LB


namespace Main
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableWitness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [8, 15]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 6 LB.target 13 := by
  refine ⟨tableWitness, by simp [FanInTwo, tableWitness], by decide, ?_⟩
  decide +kernel

end Main

end PEqualNP.Outside.V_meta_127857__k13

theorem PEqualNP.Outside.V_meta_127857__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9507243888641898453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9507243888641898453 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127857__k13.Main.upper, PEqualNP.Outside.V_meta_127857__k13.LB.lower⟩
